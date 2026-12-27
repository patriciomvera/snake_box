import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 13825409102) (lf 90119) (lf 90119)) (lf 7315365933) (lf 50033618231379) (lf 3260709)) (node (lf 1728691) (lf 7852204085) (lf 1794139) (lf 3490135)) (node (lf 981886983952629915) (lf 1548349) (lf 1612345848116297798) (lf 100065222246416)) (node (lf 1482925) (lf 5973286983) (lf 1099011914909499570) (lf 548899))) (node (node (node (lf 5033287691) (lf 15435874405) (lf 5033287691) (lf 5033287691)) (lf 97318524510375) (lf 1744981) (lf 3211569)) (node (lf 47832446984199) (lf 11437260579666835947542) (lf 1810525) (lf 3359079)) (node (lf 17044242358287) (lf 516155) (lf 66528037642281) (lf 95667712540696)) (node (lf 127005875314855) (lf 50033081278475) (lf 1693419987324829752) (lf 11677769774))) (node (node (node (lf 43433863536651) (lf 15704457322) (lf 43433863536651) (lf 43433863536651)) (lf 7583703085) (lf 48934106587159) (lf 3309885)) (node (lf 31338296188951) (lf 66524279136297) (lf 778327) (lf 3285391)) (node (lf 2214846493) (lf 581699) (lf 129758144512202) (lf 95667980976156)) (node (lf 15637749927) (lf 7315497035) (lf 3260675) (lf 12214730806))) (node (node (lf 2214731791) (lf 102816619602099) (lf 5973401673) (lf 3293511)) (node (lf 32437539397643) (lf 33539064422427) (lf 106994141352965631956762658) (lf 3539321)) (node (lf 88521357631641) (lf 56630687899719) (lf 1990771) (lf 100066161770526)) (node (lf 90068884478223274941366282) (lf 13893189830) (lf 3211543) (lf 14630469699)))) (node (node (node (node (lf 1543626759) (lf 126458199326806) (lf 1543626759) (lf 1543626759)) (lf 15906218155) (lf 12470512451469814947906) (lf 3211559)) (node (lf 14295474325) (lf 12685058227) (lf 12765570287955625001034) (lf 3490139)) (node (lf 85837127663781805736280076) (lf 33539064504349) (lf 127008828350631) (lf 117657408552976)) (node (lf 1368103) (lf 7047159881) (lf 66528306159669) (lf 1876003))) (node (node (node (lf 112710479126669) (lf 917605) (lf 112710479126669) (lf 112710479126669)) (lf 792729753094504590) (lf 7852466261) (lf 3326259)) (node (lf 10671562903) (lf 101717107957911) (lf 6241820701) (lf 3506535)) (node (lf 86441664369572064459407374) (lf 4228341807) (lf 128108407095464) (lf 113259898847256)) (node (lf 126456052383911) (lf 99740291179273090748661770) (lf 2007229) (lf 11677859886))) (node (node (lf 43433863667727) (lf 91882494582086001678942224) (lf 12617996333166656798742) (lf 3473729)) (node (lf 119309428072601) (lf 3825541145) (lf 6376087631) (lf 3482023)) (node (lf 2214846481) (lf 696393) (lf 1941613) (lf 113260167282716)) (node (lf 12416524425) (lf 7315628109) (lf 3350935) (lf 113262180548666))) (node (node (lf 792713258540826760) (lf 16308936883) (lf 8120901717) (lf 3342667)) (node (lf 50031738740763) (lf 11584834534455804051482) (lf 133056343867619) (lf 3359103)) (node (lf 88521290514584) (lf 56630687883271) (lf 63228563054643) (lf 117658348077086)) (node (lf 129205167038635) (lf 647245) (lf 3375389) (lf 15704342595)))) (node (node (node (node (lf 4764917767) (lf 14362280022) (lf 4764917767) (lf 4764917767)) (lf 1433647) (lf 14430150867) (lf 3244331)) (node (lf 1237015) (lf 16443187381) (lf 121510733439179) (lf 3375457)) (node (lf 8117288054694580748428) (lf 11658617006051033448476) (lf 127008761233574) (lf 126453501706256)) (node (lf 30239724199943) (lf 15638143177) (lf 16443662517) (lf 16241279011))) (node (node (node (lf 17043571204107) (lf 983141) (lf 17043571204107) (lf 17043571204107)) (lf 1450033) (lf 16443416787) (lf 3473719)) (node (lf 118208171548823) (lf 101167352135830) (lf 121510733455517) (lf 3342697)) (node (lf 87421577519247) (lf 4228243487) (lf 59930564976683) (lf 15369175064)) (node (lf 3825541159) (lf 129207314800843) (lf 15906611389) (lf 12214362166))) (node (node (lf 113810124972175) (lf 1466419) (lf 118211661586583) (lf 3178821)) (node (lf 7969822190145161576596) (lf 101717107875993) (lf 6375989279) (lf 3309941)) (node (lf 2214830105) (lf 1876169) (lf 15906726093) (lf 15369207836)) (node (lf 32438747504683) (lf 15906480269) (lf 3514795) (lf 15369453626))) (node (node (lf 1269909) (lf 16308986035) (lf 8120901657) (lf 3244369)) (node (lf 120407194837147) (lf 103916399583387) (lf 860261) (lf 3473791)) (node (lf 352291) (lf 127007486189767) (lf 1666395090623021106) (lf 126454441230366)) (node (lf 128655344107691) (lf 7583948817) (lf 3408159) (lf 117661569302606)))) (node (node (node (node (lf 109962438246537) (lf 128657491050586) (lf 109962438246537) (lf 109962438246537)) (lf 11142112670088899674150) (lf 133605361377491) (lf 3440943)) (node (lf 47832447000599) (lf 31339772796951) (lf 990912328639266970) (lf 3539297)) (node (lf 8117414157133615890572) (lf 12685107373) (lf 62129454243881) (lf 9664659472)) (node (lf 88859811084653856798556166) (lf 50033081294923) (lf 66527500640313) (lf 11677491246))) (node (node (node (lf 43432789811215) (lf 133056342933606) (lf 43432789811215) (lf 43432789811215)) (lf 3288719377) (lf 16443482325) (lf 3391803)) (node (lf 14429905047) (lf 3825655861) (lf 14832803997) (lf 3178861)) (node (lf 87971601760398) (lf 1441185969646010416) (lf 1630361895557480490) (lf 133051108442136)) (node (lf 7046897705) (lf 128657491869899) (lf 3162371) (lf 12214640694))) (node (node (lf 113260302041231) (lf 63225878470707) (lf 118761685827734) (lf 3342661)) (node (lf 1269787) (lf 101716906541208) (lf 1585318752055656480) (lf 3424633)) (node (lf 2214797329) (lf 125358554317000) (lf 62129722695729) (lf 133051376877596)) (node (lf 58827831894059) (lf 5302181903) (lf 3211535) (lf 133053390143546))) (node (node (lf 1466519) (lf 4094074931) (lf 119311374647496) (lf 3359063)) (node (lf 12550660251) (lf 103366643826842) (lf 1908965) (lf 85771570872336)) (node (lf 10773348927599370633250) (lf 126457663258823) (lf 133605898215603) (lf 10604183582)) (node (lf 7315234859) (lf 598033) (lf 3522847) (lf 126457662455886))))) (node (node (node (node (node (lf 548875) (lf 119861129461846) (lf 548875) (lf 548875)) (lf 11879686315) (lf 63227757764691) (lf 3309861)) (node (lf 945853788618670228) (lf 4094074901) (lf 51133398278219) (lf 3359067)) (node (lf 1286173) (lf 4094124085) (lf 1612345848116297766) (lf 102264245534736)) (node (lf 1876141) (lf 7047028807) (lf 133605831098546) (lf 13825064995))) (node (node (node (lf 2885902347) (lf 15436914790) (lf 2885902347) (lf 2885902347)) (lf 97318524510351) (lf 5973385299) (lf 3162419)) (node (lf 10256632915856673923078) (lf 11437260579666835849238) (lf 6241869909) (lf 3408231)) (node (lf 86441664369572614550798358) (lf 516151) (lf 108807456308923179341512744) (lf 100065759117336)) (node (lf 127005875364007) (lf 58829174300683) (lf 13872496542763149099064) (lf 15369355310))) (node (node (node (lf 25840603750407) (lf 16241279088) (lf 25840603750407) (lf 25840603750407)) (lf 3288670225) (lf 47834326425623) (lf 3350935)) (node (lf 48930482233367) (lf 66524279136281) (lf 778319) (lf 3375473)) (node (lf 18144022437905) (lf 614467) (lf 129758144512170) (lf 100066027552796)) (node (lf 12416589993) (lf 761933) (lf 3285391) (lf 133053121708086))) (node (node (lf 3288473615) (lf 12282405043) (lf 8120901719) (lf 3342663)) (node (lf 50031738724379) (lf 32439015923739) (lf 106994141370980030466244642) (lf 3187075)) (node (lf 88521357631633) (lf 56630687948871) (lf 64329148555347) (lf 102265185058846)) (node (lf 90068884532266470469812234) (lf 13893189774) (lf 3277079) (lf 827459)))) (node (node (node (node (lf 2617368583) (lf 128657222615126) (lf 2617368583) (lf 2617368583)) (lf 12685025453) (lf 12470512453668838203458) (lf 3309863)) (node (lf 99516339658901) (lf 16443154611) (lf 12765570287955625000986) (lf 3244381)) (node (lf 121506572181645) (lf 33539064438813) (lf 127558852821190) (lf 119856431841296)) (node (lf 30239724216359) (lf 14564270279) (lf 13724904574675183108148) (lf 15435874339))) (node (node (node (lf 112711552868493) (lf 1876080) (lf 112711552868493) (lf 112711552868493)) (lf 96768768688270) (lf 5973385237) (lf 3359031)) (node (lf 12282175639) (lf 101717107859607) (lf 6241755165) (lf 3539303)) (node (lf 88521357615255) (lf 4228341791) (lf 1925227) (lf 117657945423896)) (node (lf 126456052433063) (lf 120410416455883) (lf 1941725) (lf 133052584837166))) (node (node (lf 81605370651179753903570950) (lf 97318524526737) (lf 12617996332616565440534) (lf 3506497)) (node (lf 119309428007049) (lf 8120639529) (lf 6376087583) (lf 3391859)) (node (lf 2214846481) (lf 11953940565911115726914) (lf 62129722712109) (lf 117658213859356)) (node (lf 15637881001) (lf 14832738507) (lf 3416479) (lf 117660227125306))) (node (node (lf 792721505079378060) (lf 12550856883) (lf 5973385241) (lf 3457359)) (node (lf 50031738707979) (lf 11584834534455803985946) (lf 133056612303075) (lf 3383707)) (node (lf 88521290514576) (lf 98530627489893313900199942) (lf 1666395641519816786) (lf 119857371365406)) (node (lf 129205167055019) (lf 647241) (lf 3391773) (lf 917571)))) (node (node (node (node (lf 4765048839) (lf 14630559834) (lf 4765048839) (lf 4765048839)) (lf 26941189349391) (lf 133605361361107) (lf 3309867)) (node (lf 17044108140551) (lf 12685058197) (lf 121510733373595) (lf 3440993)) (node (lf 8117414157133615939732) (lf 103916399665309) (lf 1908841) (lf 128652524994576)) (node (lf 56628540203047) (lf 14564270217) (lf 1103514964915290292) (lf 983075))) (node (node (node (lf 25839664226315) (lf 1876088) (lf 25839664226315) (lf 25839664226315)) (lf 3288719405) (lf 14832836821) (lf 3506487)) (node (lf 118209782161559) (lf 101167352037526) (lf 14832853197) (lf 3359083)) (node (lf 720663361889681550) (lf 4094107697) (lf 1630362445917470794) (lf 126454038577176)) (node (lf 3825606697) (lf 119860593524939) (lf 134156258083004) (lf 113261912113206))) (node (node (lf 113811198713999) (lf 32439284441139) (lf 118761685926086) (lf 3195205)) (node (lf 7969822186296669536392) (lf 101717040857256) (lf 761945) (lf 3342709)) (node (lf 2214830097) (lf 1745101) (lf 15906726061) (lf 126454307012636)) (node (lf 58827026571307) (lf 1062970472097464460) (lf 3547567) (lf 126456320278586))) (node (node (lf 1466517) (lf 1089973376620331187) (lf 66526426767385) (lf 3162451)) (node (lf 12550643867) (lf 102816351084699) (lf 893029) (lf 3506559)) (node (lf 417827) (lf 127008023060679) (lf 134706483716307) (lf 128653464518686)) (node (lf 1417261) (lf 925773) (lf 3440927) (lf 119860592590926)))) (node (node (node (node (lf 109962438312073) (lf 14630649946) (lf 109962438312073) (lf 109962438312073)) (lf 11142112670088899674126) (lf 14698602707) (lf 3457327)) (node (lf 30238650327047) (lf 31339772698647) (lf 120960977617050) (lf 3162467)) (node (lf 1302559) (lf 12685107357) (lf 66527500755017) (lf 85772107743256)) (node (lf 88859811120682653817520134) (lf 58829174317131) (lf 1693419988130267224) (lf 113261375242286))) (node (node (node (lf 43433863553039) (lf 15436021862) (lf 43433863553039) (lf 43433863553039)) (lf 7583703087) (lf 14832803989) (lf 3506491)) (node (lf 118209782210711) (lf 3825655849) (lf 14832738461) (lf 3244397)) (node (lf 87421510402190) (lf 1441185969646010400) (lf 130307900334283) (lf 10201530392)) (node (lf 11879653543) (lf 1679437) (lf 3187075) (lf 15369420854))) (node (node (lf 113261375783055) (lf 11289668611578937106466) (lf 118211594469526) (lf 3162439)) (node (lf 17044376608779) (lf 1531963) (lf 1859683) (lf 3449251)) (node (lf 2214797329) (lf 1630279) (lf 7584194609) (lf 10469965852)) (node (lf 58827026554891) (lf 43435743043599) (lf 3244303) (lf 12483231802))) (node (node (lf 1728663) (lf 7852171315) (lf 119311374647448) (lf 3408215)) (node (lf 14698143899) (lf 103366643761306) (lf 1941733) (lf 86871082516496)) (node (lf 1417385) (lf 126458200129735) (lf 134156727894226) (lf 11677319203)) (node (lf 4094042157) (lf 925713) (lf 3178789) (lf 128656685744206))))) (node (node (node (node (node (lf 1161964990027087878) (lf 14362124374) (lf 1161964990027087878) (lf 1161964990027087878)) (lf 12684992683) (lf 63228026200147) (lf 3326245)) (node (lf 10537345173) (lf 7852236853) (lf 51133398278171) (lf 3391835)) (node (lf 51131384569883) (lf 4094124077) (lf 1612345848116068390) (lf 9664225296)) (node (lf 1876149) (lf 729161) (lf 2007157) (lf 14362001443))) (node (node (node (lf 5033385995) (lf 15704342629) (lf 5033385995) (lf 5033385995)) (lf 96218744414351) (lf 6241820755) (lf 3277107)) (node (lf 10256777031044749778950) (lf 11437260579116744491030) (lf 6241869901) (lf 3424615)) (node (lf 86441664369572614550798350) (lf 516143) (lf 108807751456828358694338600) (lf 102264782405656)) (node (lf 100067236446375) (lf 58829979607051) (lf 2007277) (lf 126455514972206))) (node (node (node (lf 43432789794823) (lf 983152) (lf 43432789794823) (lf 43432789794823)) (lf 7583703081) (lf 12617996333166656897094) (lf 3375425)) (node (lf 84628054252200188107210772) (lf 3825639449) (lf 778271) (lf 3441009)) (node (lf 2214846489) (lf 680003) (lf 129758144315562) (lf 102265050841116)) (node (lf 11879653513) (lf 893005) (lf 3293443) (lf 12214796342))) (node (node (lf 6493974569610265067656) (lf 133602945179827) (lf 5973401625) (lf 3162443)) (node (lf 32437673615371) (lf 94902964506261946789871642) (lf 133606435250403) (lf 3219847)) (node (lf 88521357598865) (lf 47834057990151) (lf 64329148555315) (lf 10603749406)) (node (lf 102816082665643) (lf 13893157006) (lf 3490073) (lf 1876035)))) (node (node (node (node (lf 4764852231) (lf 14362214486) (lf 4764852231) (lf 4764852231)) (lf 15906250925) (lf 120410953392339) (lf 3326247)) (node (lf 117108525703317) (lf 12685090997) (lf 12765570287955624935450) (lf 3293533)) (node (lf 121508719730837) (lf 4094074909) (lf 127558852821158) (lf 9664503824)) (node (lf 56628003282983) (lf 15638012103) (lf 13724918087123332661300) (lf 15704342563))) (node (node (node (lf 112161730035853) (lf 16241279077) (lf 112161730035853) (lf 112161730035853)) (lf 96768768655502) (lf 7852499029) (lf 3408183)) (node (lf 14429659287) (lf 828762948696850582) (lf 12839352759550854397980) (lf 3211625)) (node (lf 88521357615247) (lf 4228309039) (lf 59930565173323) (lf 119856968712216)) (node (lf 1384489) (lf 129206509478091) (lf 1941693) (lf 11677925422))) (node (node (lf 81605370723237347941498886) (lf 97318524493969) (lf 119311441748167) (lf 3522881)) (node (lf 6789122479188201341064) (lf 8120639513) (lf 6376054863) (lf 3424627)) (node (lf 270367) (lf 1679561) (lf 13429720636300764741676) (lf 119857237147676)) (node (lf 15637749897) (lf 15906480331) (lf 3449251) (lf 119859250413626))) (node (node (lf 792721505079378056) (lf 133603213631667) (lf 8120901705) (lf 3490127)) (node (lf 10671595675) (lf 11584834533905444192282) (lf 1876069) (lf 3408255)) (node (lf 88521156264080) (lf 98531217785703672605851654) (lf 1666395641519816754) (lf 10604027934)) (node (lf 102266259734699) (lf 925775) (lf 3490077) (lf 16241279043)))) (node (node (node (node (lf 92919001391241) (lf 15369715802) (lf 92919001391241) (lf 92919001391241)) (lf 26941189316623) (lf 14698586323) (lf 3359023)) (node (lf 30238650343447) (lf 1499191) (lf 120410684874907) (lf 3490145)) (node (lf 8117414157133615939724) (lf 12685107381) (lf 66528037642343) (lf 9664593936)) (node (lf 56628003266567) (lf 15638012041) (lf 66528306077753) (lf 100067235512366))) (node (node (node (lf 25839664226311) (lf 128658296356966) (lf 25839664226311) (lf 25839664226311)) (lf 3288719401) (lf 16443449557) (lf 3522871)) (node (lf 12282224791) (lf 100617260679318) (lf 121510733389981) (lf 3391851)) (node (lf 87971601793174) (lf 4094107681) (lf 1630362445917470762) (lf 128653061865496)) (node (lf 3288670217) (lf 128656686547147) (lf 778303) (lf 117659958689846))) (node (node (lf 113811198828687) (lf 63225610018867) (lf 972895731106496662) (lf 3227973)) (node (lf 7969822190145161576584) (lf 101717040857240) (lf 761889) (lf 3252619)) (node (lf 2214830097) (lf 1876173) (lf 1067481769849749676) (lf 128653330300956)) (node (lf 58827831877675) (lf 1695823) (lf 3383707) (lf 128655343566906))) (node (node (lf 1728661) (lf 1482805) (lf 119311441764505) (lf 3293523)) (node (lf 14698127515) (lf 846779546229620890) (lf 958565) (lf 3539327)) (node (lf 811043) (lf 127008023109831) (lf 134706483716275) (lf 10604118046)) (node (lf 3288703019) (lf 630801) (lf 3473695) (lf 13825253454)))) (node (node (node (node (lf 1812062219) (lf 133055537627226) (lf 1812062219) (lf 1812062219)) (lf 11142112670088899641358) (lf 16309215443) (lf 3506479)) (node (lf 47830836371463) (lf 30239992635415) (lf 120960977551514) (lf 3309923)) (node (lf 18144022454295) (lf 12685058205) (lf 66527500754985) (lf 86871619387416)) (node (lf 100617059377319) (lf 58829979623499) (lf 1693419988130267192) (lf 117659421818926))) (node (node (node (lf 25840603750411) (lf 15704391786) (lf 25840603750411) (lf 25840603750411)) (lf 62125695688721) (lf 9003002018649834406036) (lf 3522875)) (node (lf 963870386419859607) (lf 3825655833) (lf 995415378645057692) (lf 3309933)) (node (lf 1318945) (lf 1441185969645944864) (lf 130307900137643) (lf 86871887822876)) (node (lf 12416524455) (lf 630859) (lf 3195139) (lf 126456051843126))) (node (node (lf 113261375897743) (lf 11289920813158069854242) (lf 1777753) (lf 3211591)) (node (lf 32437673631771) (lf 33539064487979) (lf 63229100089443) (lf 3473785)) (node (lf 270361) (lf 47834058006599) (lf 7584161841) (lf 10603487262)) (node (lf 58827831861259) (lf 12322848423038629232654) (lf 3326223) (lf 13825065027))) (node (node (lf 1466523) (lf 4094107701) (lf 119311374549144) (lf 3424599)) (node (lf 120409073901723) (lf 846779546229620890) (lf 2007269) (lf 9663963152)) (node (lf 1482921) (lf 1646665) (lf 134156727894194) (lf 12214255651)) (node (lf 3288702989) (lf 12396716463577138528272) (lf 3195173) (lf 13825343566))))) (node (node (node (node (node (lf 1006706695) (lf 15369683030) (lf 1006706695) (lf 1006706695)) (lf 11611234445) (lf 63228026216531) (lf 3162407)) (node (lf 14295441557) (lf 12416622771) (lf 50033349713947) (lf 3473755)) (node (lf 85837127663781805736280084) (lf 4094124061) (lf 1612345298024710182) (lf 113259361976336)) (node (lf 125356406571176) (lf 860233) (lf 66528306159701) (lf 14630469667))) (node (node (node (lf 95118293082253) (lf 15705350250) (lf 95118293082253) (lf 95118293082253)) (lf 96768768688294) (lf 7852433491) (lf 3309875)) (node (lf 10256777044238889312262) (lf 101717107957927) (lf 6241869853) (lf 3457383)) (node (lf 86441664369572614550765582) (lf 516127) (lf 108807751488355205353373736) (lf 10201096216)) (node (lf 126455515512999) (lf 99739700883462732043010058) (lf 2007261) (lf 128654538260526))) (node (node (node (lf 43433863536647) (lf 16241328242) (lf 43433863536647) (lf 43433863536647)) (lf 7583703057) (lf 12617996333166656897046) (lf 3440961)) (node (lf 84628054252200188107210760) (lf 8120639541) (lf 6376087639) (lf 3457393)) (node (lf 2214846489) (lf 811075) (lf 129207784521898) (lf 10469531676)) (node (lf 15637815465) (lf 630797) (lf 3326211) (lf 12482797626))) (node (node (lf 720655664502898824) (lf 12550840499) (lf 66526426882073) (lf 3244363)) (node (lf 50029859659787) (lf 11584834534455804051498) (lf 128658297356515) (lf 3416479)) (node (lf 88521223381137) (lf 56630151012359) (lf 64329148424243) (lf 113260301500446)) (node (lf 129204361732267) (lf 113813011087502) (lf 3522841) (lf 15435874371)))) (node (node (node (node (lf 2617434119) (lf 133055269191766) (lf 2617434119) (lf 2617434119)) (lf 15906349229) (lf 133605092925651) (lf 3162411)) (node (lf 954862087519273109) (lf 12416622741) (lf 12765570287405265141786) (lf 3318163)) (node (lf 6936696433977169445004) (lf 4094009373) (lf 127558852591782) (lf 15369109520)) (node (lf 56628540153895) (lf 13490512009) (lf 16443662549) (lf 917539))) (node (node (node (lf 1171471) (lf 16242221170) (lf 1171471) (lf 1171471)) (lf 96218677297294) (lf 14564368595) (lf 3424567)) (node (lf 100615985504407) (lf 101167352135846) (lf 14832853205) (lf 3309929)) (node (lf 88521357582479) (lf 4228309023) (lf 59930565173291) (lf 10201374744)) (node (lf 3288670247) (lf 129207314784459) (lf 1810621) (lf 102266795671606))) (node (node (lf 96217938927759) (lf 97318457409704) (lf 119311441649815) (lf 3547567)) (node (lf 7969714099905612644488) (lf 101717107974297) (lf 6376054815) (lf 3277173)) (node (lf 2214830105) (lf 1745097) (lf 13429734148748914294828) (lf 10469810204)) (node (lf 1400875) (lf 13758980237) (lf 3482023) (lf 12483076154))) (node (node (lf 792721505079361672) (lf 16308953267) (lf 5973286937) (lf 3178833)) (node (lf 102815008792731) (lf 103916399648939) (lf 827491) (lf 3441023)) (node (lf 319523) (lf 118211393167559) (lf 1666395641519685682) (lf 15369224222)) (node (lf 128654538801323) (lf 647185) (lf 3359007) (lf 983107)))) (node (node (node (node (lf 110511187435657) (lf 126458467762266) (lf 110511187435657) (lf 110511187435657)) (lf 25841409253391) (lf 16309199059) (lf 3408175)) (node (lf 47830836387863) (lf 31339772796967) (lf 120960977617098) (lf 3514795)) (node (lf 8117414155484147122316) (lf 103916399599773) (lf 62129454243913) (lf 133050571571216)) (node (lf 88858040197222780681601030) (lf 1663051) (lf 66528305946681) (lf 102266258800686))) (node (node (node (lf 25840603766799) (lf 15435956326) (lf 25840603766799) (lf 25840603766799)) (lf 62125695688745) (lf 14564368533) (lf 3359035)) (node (lf 14429708439) (lf 1515577) (lf 14832853149) (lf 3457387)) (node (lf 87971601793166) (lf 4094042145) (lf 1630362445917274154) (lf 10201464856)) (node (lf 7046832169) (lf 128657491853515) (lf 25636356158) (lf 119858981978166))) (node (node (lf 95668115996815) (lf 63225878454323) (lf 118761685926038) (lf 3293509)) (node (lf 7969822190145161560200) (lf 101717040758936) (lf 729121) (lf 3375481)) (node (lf 270365) (lf 1876181) (lf 7584194665) (lf 10469900316)) (node (lf 32438747488267) (lf 5302214671) (lf 3162383) (lf 12483166266))) (node (node (lf 1269911) (lf 3825639475) (lf 119311441666201) (lf 3342675)) (node (lf 120409073885339) (lf 103366643826858) (lf 1876195) (lf 83572547584016)) (node (lf 368681) (lf 117661570236615) (lf 134706483585203) (lf 133051511095326)) (node (lf 4094009387) (lf 925769) (lf 3490079) (lf 15369617486)))) (node (node (node (node (lf 2885804043) (lf 14630715482) (lf 2885804043) (lf 2885804043)) (lf 11142112669538808283150) (lf 16309248211) (lf 3522863)) (node (lf 47832447049751) (lf 11437260579666835947558) (lf 120410617757850) (lf 3342691)) (node (lf 18144022454287) (lf 12684992669) (lf 66528037642313) (lf 10200834072)) (node (lf 127005338443943) (lf 58829979639883) (lf 1693419988130136120) (lf 119858445107246))) (node (node (node (lf 43432789794827) (lf 133056611369066) (lf 43432789794827) (lf 43432789794827)) (lf 3288702993) (lf 1761367) (lf 3277117)) (node (lf 1253401) (lf 8120639543) (lf 778331) (lf 3342701)) (node (lf 2214846493) (lf 1441185969377509408) (lf 129207851638955) (lf 10469269532)) (node (lf 11342766217) (lf 6241755211) (lf 3227907) (lf 128655075131446))) (node (node (lf 1187857) (lf 11289920815357093109794) (lf 5973401685) (lf 3260743)) (node (lf 50029859676187) (lf 33539064487963) (lf 106993846205060452603936802) (lf 3506553)) (node (lf 270353) (lf 56630151028807) (lf 1657386792527921200) (lf 95668115193886)) (node (lf 90067113590792198824411146) (lf 113813078204559) (lf 3162391) (lf 14362001475))) (node (node (lf 1728667) (lf 3825639445) (lf 119311240331416) (lf 3473751)) (node (lf 14698373275) (lf 102816283967642) (lf 1892455) (lf 95667175669776)) (node (lf 1876137) (lf 598087) (lf 134156727763122) (lf 12482723875)) (node (lf 7315267629) (lf 1728595) (lf 3227941) (lf 133054732320846))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1532424c41908a5 0x8ec37f484b89e6 0xfb4400484d848e 0x1402428c845109f) (w 0x140a429c341068e 0x1c6242ac16f02ea 0x10742294857848e 0xeb41ac836f10b3)) (q (w 0x2176280883a90b7 0x1a8242fc0370435 0x1bac2f748618dd6 0x48c432c64510c7) (w 0x1a9436d861890cf 0xc8c0c985070432 0x21a641d87c50f5a 0x15cc435c0ad08ad))) (q (q (w 0xdbc1ac83ad0a82 0x11742d284fd0b1e 0x21be238873290db 0x1cda438c6eb0c89) (w 0x48a439c84508e2 0x21de193887581d2 0x1de43ed84bf029a 0x15c1f14879903e)) (q (w 0x21f603b82f890f7 0x21ec1e9802b03da 0x21ee1d68545016e 0x1b7243fc05307c5) (w 0x2206353859d0b9e 0xcfc326c5d30c99 0xc9c15f82470d56 0x1c8c37b8501029a)))) (q (q (q (w 0x220e23887330e3a 0x221635286db0be5 0x2176441885d10f2 0x192a437c86f1075) (w 0x220e2fb833f0ba2 0xc8c0a682bd048e 0x1de439d871910f2 0x21bc42e85150f8a)) (q (w 0x21ec0f580b910fe 0x2444368873016e 0x15cc2ba8457092e 0xeb42a2854109b6) (w 0xd6c1ba836f06b2 0x16a42d385a509fa 0xbe242ec45d0b1e 0x1b6c36c486d81b2))) (q (q (w 0x1b12443c64710f7 0x2162362c6d90db6 0x1b8242cc45d10ba 0x1394285485d8ba6) (w 0x222e426821a9113 0xd62446c0ad08b5 0xeb442d888f88ee 0x13f444685730a82)) (q (w 0x185242dc58f0b4a 0x86c36b888d8dd6 0x1c8428a83270b36 0x1e92448c7330e3a) (w 0x1b6410d85a30a2a 0x191c2ea85cd0c2a 0x1e52449c33f0c8a 0x224a44ac3250646))))) (q (q (q (q (w 0x2246448815d059a 0x1a4a449c8630dad 0x168a44bc6d90db6 0x1dc438e8515059a) (w 0x226e28a859a9133 0x107422d80790b05 0x227e4318690913b 0x1744450c6f30b6d)) (q (w 0x229609388a38bee 0x534453c4c5064e 0x22ae37485b69153 0x22be36b88ad8baa) (w 0x1d8444c84bf0646 0x22a43b587750ef2 0x22c637586d69133 0xbc05b80b91131))) (q (q (w 0x15cc22d83e50122 0xf841d8889d09ca 0x216e42c858510b6 0x226444ec02f07c5) (w 0x11fc22b8091016e 0x1bac3484899892e 0x1a4437586e89167 0x218436b48b58b6e)) (q (w 0x145444d8501116f 0x18de37586369173 0x22ee41b83fb0e21 0x22f63ba83fb0df5) (w 0x7b443f80551152 0xf8c01783d3040e 0x20c042875a9153 0xa7417680d901c6)))) (q (q (q (w 0x173431c86a50a0e 0x16dc37686ef0b96 0x1f143ed84bf0646 0x2440e788b9103e) (w 0x195c3478602917f 0x230e1a588c182f2 0xafc462c8af0b3d 0x232625f8323118f)) (q (w 0x22fc422881b0f82 0x23243de48bf8b0a 0x22a445f883b102e 0xdd41ad85851132) (w 0x16942a084db0a8a 0xd641d685a7092e 0xcfa44cc4fd06de 0x534454c59f110e))) (q (q (w 0x1e943b882bf0476 0x225441b883b0f7a 0x23262e786a6917f 0x64c36e88cb8a0e) (w 0x22e415f87a90b3e 0x1eb411d88688dbb 0x1b743e04869908a 0x3e445f88691172)) (q (w 0x161444c82f903d6 0x73c1ba835b0b52 0xeb42a084db0a8a 0x169427e836f06b2) (w 0x61c0f381a68dbb 0x21a615a82b1037a 0x15141ba86dd0172 0xdbc1ac83ad0b4a)))))) (q (q (q (q (q (w 0x15042b9857509fa 0x216c1b78359075a 0x163c2d284fd10b2 0xc8c2db46dd8b22) (w 0x216e13787b510b3 0x226c36b85d50dd2 0x79c13781a49133 0x144428581c1030e)) (q (w 0x226440488bf86e2 0x203440885910b0a 0xec440184bf0a86 0x15041d683590dba) (w 0x226627e858f0b4a 0xadc30f885d0b45 0x1e740d282b1043e 0x61c1f281e7005e))) (q (q (w 0x142c0c481c10a26 0x161427e83710a22 0x22bc44d45a3839e 0xc842d1880910bb) (w 0x1fc03d82f90f96 0x16a42c288990b06 0x150c40688110b22 0x13f42c783ad06b2)) (q (w 0x15041d88803097e 0x16722d1c5a50dba 0x1ba415f85d50dae 0x21a42db88998f6a) (w 0x161427e84ff0a2a 0x18564388614919b 0x8ec10f88cf867e 0x4f415b879d11a3)))) (q (q (q (w 0x33c06981e7005e 0x7041ca818707ca 0xdc4288850b0312 0x1f2c19088cd1012) (w 0x1d403f807b05f2 0x20442c885a90aee 0xd642a181cf101a 0x12fc27e858f075a)) (q (w 0x1b742a083b11006 0x226442d48cd8b4a 0x22c4315485b84de 0x202428a885a9133) (w 0x1cac4668583117e 0x12fc2d1845d08e2 0xec41d6880306b2 0x161427e85410a86))) (q (q (w 0x203440885910b1e 0x125a2d1c5a50dba 0x22bc2ce485b8762 0x48a458c323057e) (w 0xc9c074859d1126 0x1da40ae82cd0f96 0x1dc05a872b05f2 0x224e25f80910156)) (q (w 0x62415b88810a05 0x1ed444982b50562 0x216c40184bf1162 0x15cc2ba88090a2a) (w 0x20342d184db09ca 0x169c2c286dd1022 0xd6c1f045a38b52 0x220615b82b08dbb))))) (q (q (q (q (w 0x14a2449c37507c1 0x2cc3df48b18382 0x11c415f84570e6a 0x145444d859d08ba) (w 0x234e20c8496919b 0x116a46ac07d0935 0x21643df48d780f2 0x175413786e910b3)) (q (w 0xdd441a88cd0dae 0x235440c84bf11ae 0x20f42d385850b06 0x10742d1880b1082) (w 0xeda466c5a31016 0x1dc23f849b069a 0xf8422d8453015a 0x2334273857306ea))) (q (q (w 0x169c27e85a31016 0x9bc15845a38b1e 0x1cd43df88cd8156 0x235615b82cd057e) (w 0x22ac2ea8645067e 0x1dcc192823b029a 0x1c4c02980510f4e 0x210441e83e307f6)) (q (w 0x46246bc5a30982 0x59c1ac83cf010a 0x1c4c3aa83710e6a 0xfec2538835059a) (w 0x1b5c26c889b0b3e 0x23662c284fd0d22 0x9bc2c185090569 0x22e441a885911b7)))) (q (q (q (w 0x19442dd869b09c6 0x16141fb83f30696 0x20943f4878d0ac2 0x1124200809106b6) (w 0x175433c86e9088a 0x163c2d485a711b2 0x13044208463107a 0x21661ad88d70b46)) (q (w 0x139c46cc07d0b05 0x126c1d5835906e2 0x237e076813691bb 0x5340ab87730eaa) (w 0x237440c8859027a 0x163c2d384fd07be 0x2354454485991ae 0x1dcc192823b029a))) (q (q (w 0x1c4c02980510f4e 0x161442c83e507f6 0x168c4208463107a 0x175419088aa90b3) (w 0xbe436b87d51153 0x161446a807f0b3e 0x130442084630b52 0x216642c85770b46)) (q (w 0x17e2455c3ad07c5 0x1b5435d45f98ba6 0x8ba2a6c54d0bfe 0x64c10c48d583d6) (w 0x237613682b091af 0xec424b85730a81 0xbda470c5a70b4a 0x8ec3a048e384da))))))) (q (q (q (q (q (q (w 0x49419f833b020a 0x178c1fe80a3064e 0x197c2dd85c30cde 0x441b683c30cb6) (w 0x111422384d90682 0xcfa082c4c108c6 0x129c3ab465f8476 0x13641fd88e59036)) (q (w 0x1a4c2608463020a 0x17342f786790c8e 0x167436b86d90baa 0x1eb419088d0820b) (w 0x4f408288450fb6 0xadc16c80bf019e 0x69408b82950562 0xbe40f38207005e))) (q (q (w 0x1d403f818707ca 0xe440c483ff00f6 0x160c28981c1072a 0xdc445f850b0a22) (w 0x15041d6835906fa 0x161427e84ff09ca 0x163c2d485a707aa 0x73c2d288e10b22)) (q (w 0x224429f889c820b 0x1ec05580b50b06 0x161427e826f10d2 0x231c3de437d839e) (w 0x1e94192823b06fa 0x20ec41b85910b0a 0x2ac137886886fb 0xafc39987bd1123)))) (q (q (q (w 0x1f4c19088c5059a 0x1304231837d03d6 0x16442c284fd1076 0x161442e437d820a) (w 0x1f044488736917f 0x118c16682bf117e 0xdf4082859109fa 0x228c43c48918982)) (q (w 0x1dc05a88bf85f2 0x234613788690122 0x2440548077117d 0x1de404f8878917f) (w 0x14444587ac91cf 0x1d6a445c02f00aa 0x36407682eb060e 0x17dc473888b0276))) (q (q (w 0x173c2e886390c36 0x1bb437886f30b96 0x211426082db0b6e 0x186c36485f491d3) (w 0x55c04f812311d7 0x64c3ad87790432 0x36407980f90476 0x1f6c0f582f90f5a)) (q (w 0x13040e788bf11d2 0x23a43ed48ed908a 0x1cec476807904e2 0x224446887c5057a) (w 0x23842c885a909fa 0x13041be8105039e 0x11241ad83e69123 0x19f430d84651116))))) (q (q (q (q (w 0x173c39d80bd0a7e 0x1bc445f85830b9a 0x24403c807b0dde 0x73c21f88e90b6e) (w 0x2f63e288450982 0x64c0ae88cf0431 0x23b43d6873b0476 0x2f43ed827103d6)) (q (w 0x73c42288d10f8a 0x27c43a40bd8982 0x1d5a43ac4c1029a 0x13042db488b860e) (w 0x233e1ad83e4917f 0x234609c8077026d 0x1b5c2ea86e9117d 0x224405e84630b3e))) (q (q (w 0x16442d4858509fa 0x2f61be810511c2 0xdf613880f905f1 0x22463af81eb0ec5) (w 0x1ebc13780b510d1 0xc84191889106fa 0x41405e8325064e 0x2f62c885a909fa)) (q (w 0x1c0c082c05107c9 0x118c45c83fb06b6 0x21a63e987db0fae 0xac2448c32110b9) (w 0xafc39987bd0152 0x224446282b7059a 0x2246260832108c6 0x8ac1fd824b0e31)))) (q (q (q (w 0x6f40c381a700aa 0x233a45cc2b1056a 0x87428388bf805e 0x6a2474c23b0326) (w 0x23b6115822f0376 0x23a43d688ef80aa 0x22e2474c83b0f8a 0x1a9430d88e9016a)) (q (w 0x1bbc37885cd0b9e 0x161427e88910b6e 0xcfa448c4c10642 0x173409e88b98c8e) (w 0x8ac36c88d10462 0xadc0d3859f00aa 0x2d415a82b1037a 0x23a446387c091d3))) (q (q (w 0x1304448884508c6 0x161443483210b0a 0xbdc2d2854309b6 0x2ac15848698b52) (w 0xafc39987bd1123 0x226c2cf82b7059a 0x13041908463115e 0x141c0c482b4918f)) (q (w 0x24422187c511d3 0x17dc247887911ce 0x17342e886850d4a 0x1bb437786f30b96) (w 0x207c3bc80e90b6e 0x130419088c71076 0x173411888b88b97 0x167c0d386d90456)))))) (q (q (q (q (q (w 0xad415882b7037a 0x4943e08091005e 0x130419088750246 0x1b66074814d08c6) (w 0xafc39b88910f81 0x1b5c2cf82b7059a 0x118c36c85ef0baa 0x172c422881b0eea)) (q (w 0xc9c457859a8b97 0x1d8c260851508c6 0x172c3e987db0fae 0x15d41cb82f710d2) (w 0x150c2a284db09ca 0x16442d48585017a 0x216447085a50b46 0x15d602a822c817b))) (q (q (w 0x168e19083230f5d 0x172e25f84c11005 0x4922eac0fb0935 0x1b660a685ef81d2) (w 0x68428781cb055d 0x12fc262876a90b3 0x21d60ec821a90d3 0x1e5a448c75f0ec6)) (q (w 0x205a45cc3250642 0x188a463c80306ea 0x5e412e85fb0dc6 0x238605d813a8c47) (w 0x157a473c2bf053d 0x157a11bc2370a42 0xc0443646c58d8a 0x51c04a812690db)))) (q (q (q (w 0x18dc32248f1865e 0x23d60d1850c91e7 0xc9c19e8865024d 0x23e618d82f891ef) (w 0x1d7c3ce80b10269 0x23f602a813691f7 0x23fe3ca80550f65 0x1a52480c3210679)) (q (w 0x240e32586958d2e 0x19b2335c6c90cd5 0x1734317466d8d2e 0x18be37586828b9b) (w 0x1b9c31c46838d22 0x241e37785b6920b 0x242625983ab0939 0x1fca447c475111d))) (q (q (w 0x186a485c79f00aa 0x192410e890d8b9e 0x1fc402a879c921f 0x13043ce49118982) (w 0x245625f88149227 0x167a48bc6eb0c55 0x245c3224919910e 0xa8c2e886329237)) (q (w 0x1b6c33e491d8bee 0x1124490c5f3123f 0x19e637586789247 0x24962cf84490dae) (w 0x1bc2493c5cd0be5 0x16dc30d89298d92 0x187a495c21d0c37 0xafc408461f8ba6))))) (q (q (q (q (w 0x68c15a492d8f6a 0x24c62598358925f 0x24ce3da84630f89 0x17da49ac6790d21) (w 0x15411545d18ba2 0x97c2e186248bef 0x201c0c345c38c02 0x24de328834a8c4b)) (q (w 0x17260bc85c90c09 0x9fe1a5827f1181 0x181617d807d05ed 0xc8c3b048c183ca) (w 0x24ee05481349273 0x13f42be493d81f2 0xcf24a0c4f7127f 0x3f409d49439206))) (q (q (w 0x251e26087ca928b 0x23fa4a4c41b08ad 0x4ea4a5c3250646 0x15340bc494d80aa) (w 0x253e27285428a9b 0x1a124a8c0fb0269 0x19ee33d89538dce 0xf924aac4e50b05)) (q (w 0xdbc1f2495786ea 0x256e33585f492b3 0x25763af832b0f2d 0x257419883290ec5) (w 0x25760d1850e8653 0x205a4afc1a3045d 0x1ba241cc839080e 0x1ba62db833d10e2)))) (q (q (q (w 0x21c63e983070ea5 0x25863ac83070fb1 0x258e19383250ebd 0x49a4b2c5150a09) (w 0x1da24b3c3271106 0x1dca4b4c4c1098a 0x25b63bb896b89ba 0x13143b7496f898a)) (q (w 0x25ce25a811092e3 0x25d627b84fd0af5 0xcc410e88eb024d 0x11d4208845692ef) (w 0x1bce34b86f292f3 0xd461a8835708f1 0x2ac4bdc26b0561 0x1b1e2e786c692fb))) (q (q (w 0x25fe3ce84630f59 0x2606102820f0a89 0xb52359c6eb0d65 0xcfa16ac2d702fa) (w 0x243c19f42d78472 0x1b324c1c5b50472 0x58409a46cd8db6 0x60416949858162)) (q (w 0x260c38542d382f6 0x1fcc48580510326 0x242e01784c3097e 0x261e3db8193102d) (w 0xbda4c4c1931305 0x26360e7898b84a2 0x1b5a4c7c6d70b41 0xa3417c49918c6e)))))))) (q (q (q (q (q (q (q (w 0x23cc1744993850e 0xbfc3e549958676 0x266637185b8932f 0x266e0bc80050bf6) (w 0x167a4cec1d303b6 0x144381499f8b0e 0x1b2a4d0c7c90ec6 0x76410f46cb8dce)) (q (w 0x661c980189347 0xcf21c9c2bf1081 0x124d2c21b0c2a 0x1a8a2dcc5bb0b72) (w 0x22642d045bb920a 0x80c0f849a78546 0xaf415f873a9353 0x26b647982ea9357))) (q (q (w 0x26be3ed81d90f59 0x126a4d8c2bf0f29 0x130c3f949b381fa 0xd6c22a49b5897e) (w 0x16d412c82ec88ab 0x174e2e9863c936f 0x4ea31ec2bd0e55 0x64c28349b98122)) (q (w 0x13a627b84e89377 0xf8a2e7c5cf0c61 0x13043f849bd8762 0x130c2e583b1137f) (w 0x270e1fd87069383 0x1ff24e2c2bf067d 0x14542d049c787f6 0x130c26287669393)))) (q (q (q (w 0x273643483b11397 0x26562da83071329 0x26524e7c1eb0455 0x131438e499584b2) (w 0x274e262876093a3 0x15c24eac5b10a81 0x12bc49849d784b2 0x127a4ecc4971263)) (q (w 0x130c4df49db81f6 0x3fc20d849e937f 0x277e03d813493bb 0x164a4f0c36f07c1) (w 0x13143af49e3886a 0x279e07f849a93cb 0x1ada4f4c4c50ee5 0x82c11546b78d92))) (q (q (w 0x6ec11549eb840a 0xa7c2e786a693db 0x26da2e7c5b50a0e 0xba22ddc5070b76) (w 0x76429b49ef84b2 0x1ad637386b493e3 0x8b24f9c37107c9 0x174c17349f5849a)) (q (w 0x27e6028816c93ef 0x3e44fdc4bf0f99 0x12fc40b49fd81f6 0x280625f881893ff) (w 0x1944339c6e30ce5 0x28162c2859e9407 0x207a332c6e30cc9 0xec424f4a0781f6))))) (q (q (q (q (w 0x1ea411c87149413 0x2836108823b1417 0x23a426c84d1415 0x10de041828f086e) (w 0x127a505c36f08b1 0x1b6c3524a0f8832 0x69c0de82b09423 0x285621983589427)) (q (w 0x115a50bc05507c5 0x3ec09d4a198716 0x287612882b49437 0x167a50fc17b05b1) (w 0x16142ce4a2188ce 0x289635b85369447 0xad2513c1bd034d 0x4d403e8a299426))) (q (q (w 0x1942516c0b51457 0x19461a580051332 0x15f24ccc2531335 0x9b415a4a2f89b6) (w 0x28ce13682fe9463 0x139a4c8c9911391 0x130c3cd44e789ee 0x250e4a184d8946b)) (q (w 0x127251bc41908ad 0xf8251cc4b3075e 0x286422d4a3b8762 0xa8448d833e9433) (w 0x170e2e18178947b 0x227e091889f09b1 0x28fe24f83cb0935 0x290626780970245)))) (q (q (q (w 0xac2521c26d0b05 0x1b9c2f8426384c6 0x22d645a84d8948b 0x1224523c9530dd9) (w 0xe843284a498b6e 0x15dc2c94a4b8732 0x246419d45778516 0x293607e82f89233)) (q (w 0x293e29c82e30ae1 0x2946228844f0879 0x6e0e4838f0035 0x1942342ca450d09) (w 0x37c2464a458802 0x3740914a53873e 0x58c4684a558656 0x25c232892294af))) (q (q (w 0x10341d949239482 0xdd422d4a5986b2 0x297605e857e94b7 0x13624f6c9ed045d) (w 0x19a252fc48b0d06 0x141d485c70c86 0x29862a885408cd3 0xd6c0824a63875a)) (q (w 0x299e0b2813894cb 0xfec37f4a6980a2 0x29b60548a6894d7 0x4da537c26d0af9) (w 0x29c6028816301de 0xbea539c2f90f2d 0x249c1504a758602 0x29e61f687a894ef)))))) (q (q (q (q (q (w 0x29ee32c83eb0695 0x1a0253ec1470e41 0x1124379c5b70de6 0x2a06451887694ff) (w 0x1d02376c6ed0b6d 0x2a162538a838636 0x115a32cc6590695 0x2a2621a8a878172)) (q (w 0x14042db89290d4d 0x1c82494c7a90a2a 0x9bc2bf4a8b8166 0x1e422b4a899512) (w 0x140445b85a0951b 0x2a3e3d287a90a2a 0x2a3a315c8b30c55 0x1e4161845b06b6))) (q (q (w 0x1e5422e84750e42 0x163c2bd84db0afe 0x2a4637885b69167 0x2a32494c9290f49) (w 0x1eb42c7857f1166 0xdec1f048b39512 0x4d2459c8b31513 0x1a5c3404a93827a)) (q (w 0x27c1978a7e8d03 0x2a5653c879a94ff 0x174c37a48b39166 0x15fa54bc5b705da) (w 0x22e42db4a9980fa 0x2a762c7857a9537 0x1e6a29dc8b30a76 0x4d43af48b387da)))) (q (q (q (w 0x18d63278634953f 0x2a862db82a10dea 0xa92551c0990586 0x139454e4aa58c6a) (w 0x114a29dc53b154f 0x1443af4aa986f2 0x15441ac4aab8dfe 0x14ee3d1853b155b)) (q (w 0x48a557c26d1171 0x1a3c3684ab1813e 0x2ace1a5858b0cae 0xac255ac5150a01) (w 0x6842864ab780f6 0x195632a834a9573 0x22c628588b10a21 0x18e631c86e70dd9))) (q (q (w 0x1e8c5564abb85d6 0x1d7a29dc53b082e 0x29f605b80ad14fa 0x2a22556c0e905d9) (w 0x3a42464abd875a 0x1b7636e8500957f 0x114c22d80b308fd 0x195e32b834a9583)) (q (w 0x2972561c2b30f29 0x1bc454d852b04e2 0x1b74378c6a70d92 0x14ec1d6854109b6) (w 0x22cc25f87a306b2 0x1e943d487ad0a2a 0x22ce1d789d88dbb 0xd6445986dd0f3d))))) (q (q (q (q (w 0x57c55546dd8f46 0x3b43a048b3829a 0x5340ab88fb0ebe 0x1e5a47dc43f027a) (w 0x2a0e07480df1506 0x102c501ca030695 0x2a6e15087948817 0x2252344c6970d11)) (q (w 0x2a5c3cb4aab955e 0x127c0e780d905e6 0xa82557c2510a8a 0x21743d44ac5813e) (w 0x23421e4ac78f4a 0x1bfc53487209593 0x11241fd80c10122 0x1b24348867f09b2))) (q (q (w 0x140435086a70dd6 0x1e943d48515151e 0x19fe0a688b48183 0x19fc3af8a650181) (w 0x3063d48a6b0f3a 0x30425080730879 0x25fc5558a790f36 0x1b742bd857f09b6)) (q (w 0xecc2a0467f8f5a 0x1b742c7867e8d43 0x18e631c82e88cff 0x2a143af87971506) (w 0x2aac3cd80c114da 0x11f41808a6b14f2 0x136c12885b30f52 0x10d4219857b0afe)))) (q (q (q (w 0x1b7429d867f08ba 0x2ad43d440c18f5a 0xb34545467f8f4a 0x1bc433f46a79362) (w 0x304554845306b6 0x163c2bd84db0f5a 0x221c19d467f8dba 0xb340ae85a10d93)) (q (w 0x223c2d987210602 0x2aac33f845d0866 0x163c3d4857f0a2a 0xd4c29d87a30182) (w 0x3063d287ad0dba 0x19fe3cd83b11511 0x140428d83e90815 0x1b6c33e86a5088a))) (q (q (w 0x1e642db83630dde 0x19fc21085610f42 0x15fc26d897f1556 0x1e943d686dd0af6) (w 0x163c3ce80c10f3e 0x216c554440b8dba 0x3ec1948aae8cfb 0xec42a2849f05e6)) (q (w 0x3043cf853b152a 0x10e433e467f8afe 0x1e7c205867f086a 0x276a060c6dd0182) (w 0x279425f879f0762 0x122a060c0c1146a 0x166a205c5b7148e 0xdd4229467d8a26))))))) (q (q (q (q (q (q (w 0x1a9655380c08cff 0x1a941ac83ad1529 0x30427285410f46 0xe409240c18a76) (w 0x1a9615e833e8a77 0x15522c9c4fd0b25 0x13e4294455589f6 0x1b6e27e89e28a53)) (q (w 0x7822bbc4fd0aed 0x13c429141e182e2 0x162e27a858a8a47 0xe9a1d4c3430751) (w 0x5c40f143a78686 0x1496278852483c7 0x1632293c4f10a4d 0x5cc12f458d89ea))) (q (q (w 0x9760b9825c84bf 0x65a12dc17304b5 0x13cc2a7419782de 0x10261a284088a9f) (w 0x66a0efc17103bd 0x5bc0cc419b82de 0xdb61a0836c8333 0x13821b5c34106d5)) (q (w 0x5d426f44e182ea 0x138e0ba84e289bf 0x25a236ec4c511e1 0x2b44bc46eb9222) (w 0x1bc626588768ddf 0x2ac243bc32311cd 0x131436c48e7865e 0x188e0b986228db3)))) (q (q (q (w 0x2242334c3430cd1 0x242c43443298652 0x23c60b8899c9123 0x248a485c3431495) (w 0xd145224911898a 0x25e625f8a5e9247 0x122e2c5c50009 0x16f400245c78b8e)) (q (w 0x16fe2df80048b7b 0x5e2002c5c10009 0x17f40bc45c18bf6 0x17f62ff81788bf7) (w 0x5e22ffc60102f1 0x194c1a541798c06 0x16de37a85b68697 0x17922f5c6e70bd5))) (q (q (w 0x1a5c2f645e58d2e 0x179e32785e68bdb 0x196a300c6e30d35 0x1b8c2eb46038dc6) (w 0x177e37185de8baf 0x183a303c6e30c0d 0x1b942de460f8dc6 0x17ee37285fa8b7b)) (q (w 0x16fa1a5c6e50695 0x1b542fe45bf8daa 0x193e36a86548bfb 0x17fa002c6c10009) (w 0x1a3c33045ff8d82 0x195634786748ca7 0x171232dc68f0d19 0x1a3c32b45c58d1e))))) (q (q (q (q (w 0x177632185dc8caf 0x18a2306c6430c19 0x190c2e346298c86 0x13861a384e08b8f) (w 0x138a26fc34709bd 0x13bc27044e3868e 0x137e27784de89c3 0x13aa271c4ef09c5)) (q (w 0x10c42bb44eb89ee 0x190e26186ea8aef 0x1b62330c4cf11cd 0x51c48846758656) (w 0x1a3e2678a7e8d1b 0x230a34bc3070675 0x28a234dc51b0a3a 0x8140f746c180f6))) (q (q (w 0x1b6617f82f90dab 0x22b432246e380fe 0x1b9e2e286268dcb 0x492375c0df0cc1) (w 0xf8237ac3dd12b6 0x3bc17c48e7876e 0x49c04e85c69223 0x26761cb83e292b7)) (q (w 0x276e1b2835d0ca1 0x1a7a4f1c6e5067d 0x6dc2e44a358b8e 0xcfc44385a0948b) (w 0x28be1288a2e910f 0x14ca523c2511101 0xffc24d4a4b8aae 0x22842e8812294bf)))) (q (q (q (w 0x29ae05b875e94cb 0x1aa2536c64d0675 0x1b9419d46a98d12 0x2a1604c844694ff) (w 0x148a544c6570d5d 0x4e2356c5fb0d5a 0x198c1b64a8b8122 0xffc22b4a8f8b8e)) (q (w 0x1b0604086c0952b 0x153a553c35b08b5 0x61a554c53303f2 0x55c4a14aab8f46) (w 0x280e5018408955f 0x115a524c39f1491 0x12ec1ac4ab18162 0x136c2b84acb8972))) (q (q (w 0x163c2078ac8959b 0x2b3e2e486be9593 0x1c82568c15d0675 0x1ec22948fb91f6) (w 0x23ea56ac45915a7 0x195434e48fb82ba 0xac232ac4e10812 0x241ee4ad7859e)) (q (w 0x150256cc3650892 0xa042c54adb89ca 0x103c2bd42818b42 0xa042cd4add8b1e) (w 0x2b7e1b9850e8503 0x2b02570c5910af9 0xf341da45738ae6 0x2b9614c825a95c7)))))) (q (q (q (q (q (w 0x1a2e327868b0959 0x14ca573c3cf00cd 0x1ac21e4c3c9077e 0x240c26c4ae98b92) (w 0xe442294aeb8676 0x2bb606083731112 0x1432145c28b0b25 0xbe2577c511071a)) (q (w 0xc1c5574af181ee 0x2bce13882fe955f 0xac257ac0850105 0x1b944804af780fa) (w 0x2bee1b1844495f3 0x2b52371c0810dc5 0xe5c24e4afd86e6 0x2c0613682ae95ff))) (q (q (w 0x12c625a84b106b1 0x12d62fe861103c1 0x126a308c1a50a19 0xebc5304b0381ea) (w 0x2c16016806894c3 0x2c1e48386cd0ad5 0x2aaa584c26b0569 0x1232585c31d063e)) (q (w 0x2bea586c4d90d06 0xbda379c6f3080e 0x160a57dc26d03d2 0x9b417c4b0f883e) (w 0x19601380649623 0x2c4e2bd80810af9 0xf8258ac6010b81 0x58c09b4b17875a)))) (q (q (q (w 0x36454f4b1980a2 0x111c2458091023a 0x47609e86810d12 0x4e254fc3750a15) (w 0x1d7c37f805114fa 0x29f609e814702b6 0x22d258dc42f10b5 0x47620388a1023a)) (q (w 0xd6258ec20903d9 0x17ec3104b1f8dde 0x19941d442498492 0x9c08743a9926e) (w 0x1194542462182ce 0x1d7c52b86fe8ccb 0x55c0a6815f0e82 0x36c4ad48b39166))) (q (q (w 0x12c424e495b824a 0x2440938a6a94af 0x18bc24483ff08b6 0x136434c86910bf2) (w 0xbc447872114fa 0x224c1f28397075a 0x29e43cd87a306ea 0x441b64a6b88ba)) (q (w 0x116253ec447088a 0x2a1633f837500f6 0x29ae53c879b14d6 0x2c6a590c36f15a9) (w 0xdc41f04b1b8866 0x2c961d888929647 0x1e7a593c5770b65 0x2c7c3904a6b94d6))))) (q (q (q (q (w 0x136422e84711642 0x1e6c3d18a6311f6 0x228434a84e914f2 0x2c94535c7ad14d6) (w 0x7b258fca790f36 0x15042a3820913ba 0x29ac58f84e90762 0x12724eeca790f36)) (q (w 0x29ae1d8885b00fe 0xec41f083711262 0x1eac3d1811d0f3e 0x2c7e3ce8a790f36) (w 0xec42a085ab14d5 0x2c7c274811d0f3e 0x1e6c4ee879d12fe 0x296a08ec7ab14f2))) (q (q (w 0xd640d2840d0172 0x2a1444983910756 0x20a2d5c1c10f46 0xe4445849dd810e) (w 0x1e8c592ca85163f 0x22d2594c375153e 0x2cae53c879b1166 0x2caa596c89709b1)) (q (w 0x1e6c5948b2b92fe 0x2ca608e84eb14f2 0xd2c009865d06d5 0xfdc1f985870a06) (w 0x1ea44948ac70a2a 0x1e9453c87990f42 0xd2a597c9071422 0x14d2598c65d07e6)))) (q (q (q (w 0x5e42a5855f03ea 0x168428186570362 0xfdc1f985870b12 0x1e843d48ac70a2a) (w 0x1b0c26e877b0f32 0x241c50888ad0dae 0x2cce3d286ed0d6a 0xdaa59ac34b0cb9)) (q (w 0x145428180131662 0x1e643d087a91252 0x241c50887a514f2 0x10fc597846908da) (w 0x24a44bf8b329253 0x1e9c59487a509ba 0x4763d587ad023a 0x24a612082450b91))) (q (q (w 0x147628e818f0a05 0x2ca63af80d90249 0x302598c09f024d 0xd6c28040c186de) (w 0xbc1f24b378aae 0x2bb620e8aec9673 0x14ac27280bd1625 0x2cf6289850e9677)) (q (w 0x114a543c41d150d 0x127a060c41d0182 0x115a59fc41f01fe 0xd3455e4b41883a) (w 0x2d0e1db8892957b 0x11e61a6835308f1 0x22d25a2c09f0de1 0x1e6c4598b4788ba))))))))) (q (q (q (q (q (q (q (q (w 0xdbc47348b394f2 0x94454d4b49869a 0x160c04880b30d4e 0x11c4390841d08ae) (w 0x241c2e684e709b2 0x2a1406088ad0d22 0x30647d8a790f36 0x2caa47dc39707cd)) (q (w 0x1eb408e88b30182 0x47632b86d08183 0x36454180e914e5 0x2a7c2d585109167) (w 0x29ce2508a6a8b57 0x2a6e53c879b0182 0x14e2595c3fb0f51 0x107c5814b4b83ba))) (q (q (w 0x1e5413588b2969b 0x4942f786dd0f2e 0x2d3e03d867e8dbb 0x223c39088a30db9) (w 0x1441d6802f0ebe 0x1bfc4498a8507ca 0xdd43d487a307f6 0x1e7c53c879b0f3a)) (q (w 0x13ac592850a96a3 0x1e6c1ba87a316a2 0x296a592c79d14f2 0x44a5a8c07f00ee) (w 0x1c84541808502ce 0x1443af86dd024a 0xb0c56146dd805e 0x62415b888f0e42)))) (q (q (q (w 0x14142d0843d14a2 0x1eb456385150b0a 0xdbc1ac84110112 0xf8c1f283ad06b6) (w 0x1d0425087a30dba 0x29e43cd80c1094e 0x22842e886d70f4a 0xfec37f89071422)) (q (w 0x1eb2044c7a9115a 0x2cbc3d6443d9666 0x7c24782ed0ad2 0x241f185c7072e) (w 0x1d7c09286f1005e 0x3cc07680d90f2e 0x196421e87a70112 0x1744344890507ee))) (q (q (w 0x1e843d488a10dda 0x128c252877b0f32 0x1e7406084a70e82 0x1eac5928a790f36) (w 0x134c06040898f3e 0x2c7c28540898112 0x14459486dc887b 0x180c53e46dd805e)) (q (w 0xf92378c3f7126e 0x111437f835b0dba 0x22842e8868107f6 0x128453c879b0f52) (w 0x101c06084a70e82 0x2263cf87ab0112 0x1ea445086810de1 0x1b7653c87990f42))))) (q (q (q (q (w 0x22606084d30111 0xdd454d84eb0b55 0x16ae53c879b0112 0xbaa378ca9b0111) (w 0x1d7a3bdc1dd060e 0xbc06c812501f6 0x1e5c3bd804c94a3 0x1d7c07f8125013a)) (q (w 0xd6c2ee844901f6 0xfdc1f286590d16 0x24141fd8a510786 0x228437685d10d02) (w 0x100c24d80d90f52 0x12843cc87a107fe 0x1e6c04484810182 0x1e9c2d5879d14f2))) (q (q (w 0x19f22eec7ab0de2 0xd6c36e850b0b0e 0x1b5c34084450786 0x17743d688ad1142) (w 0x16ac3ce84ff0182 0x25fc3d586f109d6 0x2ccc3d345ab8b56 0x29e43cd87ad14d6)) (q (w 0x16ac04480c10942 0x22606084d30f56 0x224a2d5c2c70b91 0x216458585b3079a) (w 0xd4c4588ac10af2 0x2d0c1ba87a3069a 0x1e7c25387410942 0x1e6c0448aed0182)))) (q (q (q (w 0x15cc45845dd94f2 0x15cc1a68b428ae7 0xdd43d185dd0b1e 0x29e43cd808915da) (w 0x16842ae833e8ae7 0x241c456887b0c8a 0x1eb42b989b10bbb 0x94445945738f52)) (q (w 0x1d7c3ca8a651542 0x24405886a70166 0x117423884590e42 0x29e43cd83750ae6) (w 0xa022b9c7ad0f3e 0x180436884e11496 0x1ad41fb89370cae 0x241c376848310f6))) (q (q (w 0x25fc59d87a70dba 0x1e8427f85730f3a 0x158453c879b0f32 0x1e7c25184a50112) (w 0x15ce3d487ad0182 0x195c36888af0501 0x15843cc87a107ee 0x1e7c25184a50112)) (q (w 0x15cc3d285150182 0x16722b9c7ad0f52 0x134c2b9467d850a 0x1fc24b45738182) (w 0x1b761d589090d4f 0x107c24d88a314a1 0x1b741ac837107ca 0x22406084a10f46)))))) (q (q (q (q (q (w 0x1b7653c879b0ae6 0x2a6424d46f18b1e 0x30425086dd0826 0x22437885730112) (w 0x107c46c849a8827 0x3042508a9b09ce 0x135420985730112 0x101c22340898182)) (q (w 0x104e07681328183 0xbe22b9c4070889 0x2d409a46dd84e2 0xf841d684ea8de3) (w 0x21223afc34d1162 0x18a432c477b86de 0x1e8605781388c53 0x19623d2c0510271))) (q (q (w 0x38c24547a787e6 0x129c18d874290b3 0x22be1fd87009147 0x24ca459c3ed0f65) (w 0x18bc24583ff1562 0x10ac13f497f88ba 0x41c0d981fd078e 0xcec48081078212)) (q (w 0x38c4bf86450bd2 0xe143dc877d0f62 0x7f60e7821a8213 0x2be213fc3fb0f81) (w 0xfb43e043c7860e 0x1442f4c7b30857 0x1c0213fc27f0e02 0x1e5447f804f07de)))) (q (q (q (w 0x116c1ef849e91ff 0xb343e2497f8836 0x292e23887c49363 0x8aa528c1eb05fd) (w 0x29e63ca82eb039e 0x4f432689b10675 0xc1c2d181650e46 0x4e40b187430f5e)) (q (w 0x2a0e380827f00ee 0x2a0c34c8a4b09b1 0x1edc25f84a701f2 0x594391813d01f6) (w 0x1dc09c81630e86 0x1eda525c70104fe 0x29e2541c4bf01f6 0x1a6411882390ba6))) (q (q (w 0x42418384d9155e 0x1ebc2d184a7060e 0x3e43a1816d0f6e 0x36413f80ed01f6) (w 0x23445418a4b00be 0x54c3a1410984fe 0x426525810901da 0x1eda457c8af0f81)) (q (w 0x1d0c25084a70baa 0x1c04348816309b2 0x1f0422483fb0cf2 0x1c8c3da84c108ca) (w 0x244054807b016e 0x42409b813d0276 0x17a413f83e506b6 0x29e623888b49497))))) (q (q (q (q (w 0x2a0e23882cd15d5 0x170254cc0e50b8d 0x171254dc233046a 0xb1419d4aaf81ce) (w 0x8d40bc4ac18606 0xa2417f4ac38466 0x1eec0c34ac785f6 0x2be616585c895db)) (q (w 0x15ea585c0f705f5 0xbea58fc435085e 0x139458f4b2583d6 0x2ca60108668963f) (w 0x26a611689a9045d 0x1432353c6a70939 0x1541f24b2f833e 0x2cee33c898e9667))) (q (q (w 0x1a0e26c86830911 0x19ee247867b0889 0x151c2a183cd0765 0x11ec1a7847c8767) (w 0x47608e828088f7 0x11f618d80f30225 0x8b25a1c3271141 0x14544434b5380a6)) (q (w 0x22dc28248878476 0xb3428a88b78b42 0x454038811896ab 0x2d661388b0e96af) (w 0x4925adc19f044d 0xd625aec0df0996 0x2d864848b5f86e2 0x27925b1c189045d)))) (q (q (q (w 0x173c0c481931352 0x1dc22d835b07be 0x21a424a89cb12d2 0xb6c4e689e909ba) (w 0x27443bc82c304b2 0x21a44e583ab111e 0x173e262897112d2 0x124c2e789e70ec5)) (q (w 0x173e2628869092a 0x139c2e788d90eed 0x21a424a89cd09fe 0x2d443b84495898a) (w 0x13144e58969092a 0x173e180833c892b 0x2784434897113b1 0x21a420d89cb12d2))) (q (q (w 0x24c424d48d992d2 0xd64219849a93c3 0x143c0c4821c8867 0x221c3228771111a) (w 0x25a24f4c23b067e 0x5744f44b658172 0xf94017805313ca 0x1de45b289d30586)) (q (w 0x117423b839113a2 0x1dd42da845308b6 0x27464b489cb06de 0x27424f2cb6513a5) (w 0x274643489690836 0x114c22d849513c9 0x22044e449e592d2 0x145428088610dae))))))) (q (q (q (q (q (q (w 0x13fc2738add12de 0x25a4206845708ba 0xdd43b8496f90d2 0x12543bc89d312de) (w 0xd6c03b807d08ae 0x24c4206849b13ca 0x25a44b889d106b2 0x21a446c83ab139a)) (q (w 0x199a24ac7751396 0x125445e45fd8bfa 0x144c0c489a6892b 0x15fa434c50b0a22) (w 0x131424a48bd80f2 0x23662d782f8892b 0x187c10d496993ce 0x25c605b8a1a92df))) (q (q (w 0xc1c4d3c9ad1201 0x8b41178231039e 0x28f24d6c13d0b6a 0x1e417c49c9857a) (w 0x7c24e6c13b1397 0x23b40d489d182f6 0xd4c23f49d39352 0x27a64b8849493cb)) (q (w 0x2dc4a84a1b936a 0x26fc4da8495147b 0x115c1c5837896cb 0x2d9e20d837988b6) (w 0x266a5b4c4190b05 0x16d44e44b6b83ee 0x130c4f487f09393 0x26d24f4c9b50982)))) (q (q (q (w 0xe2c26187f713c2 0x2db620d845b08ae 0x12544f4812d025e 0x26d426084c30fe2) (w 0x28fc21944c396ca 0x27a60d182b28867 0x1545b7c0b50275 0x2dce24a84c316e3)) (q (w 0x274c238837110d1 0xec417c881109d6 0x278424f849b0b5e 0x1ed404885b50c7a) (w 0x1ec03c880716e6 0x15409d80a90e56 0x18f626084950986 0x18f42bf85a70935))) (q (q (w 0x15409d807900f6 0x1544b884950986 0x125407d84950986 0x1cb45aa881a8b4f) (w 0x23b415880c9140e 0xd6c5a889ff00fa 0x1fc22b845d08b6 0x1f3409c89ad0312)) (q (w 0x200c076874d01f2 0x36425f85a70982 0x125426180550276 0xd4c0c08b048c7b) (w 0x6c23f82d902da 0x6e158819d0192 0x206c1618991136d 0x160c3968a07103a))))) (q (q (q (q (w 0x274c1d6853f111e 0x73c110801b0f6e 0x36409c89ad0c7a 0x27fc03e80f90f9a) (w 0xdbc076874d16a2 0x1fc22b845d08b6 0x130c02a813b102a 0x12fc2d38803092a)) (q (w 0x12542618a170982 0x12542608803016e 0x4d200dc4bf0b4e 0x26d424a80b716a2) (w 0x7040d242218b96 0x138a0d2c50b0a22 0x75c0048259146a 0xa8c14f850703b2))) (q (q (w 0x245c4308219043a 0x16d419f8645111a 0x1fc09943538326 0x1cb402880b11562) (w 0x130e0af815d0e16 0x4e2285c2bf103d 0x1e922d3c891016e 0x57c261870b089e)) (q (w 0x574396444f8b4e 0x116a261c0b10b4e 0x113c261813500fe 0x172c4da84950a16) (w 0x28aa227c22113fe 0x172c00d84950176 0x113c3db42218442 0x2402110c4bf0442)))) (q (q (q (w 0xd4a0a9c30702a6 0xd4e15e823902b2 0x1502227c0b70269 0x136c261c547163a) (w 0x169e05b872a8a17 0x18f624a81310de1 0x265a434c3750a21 0x223410d81cf03b2)) (q (w 0xec419f880b0c8a 0x190c384849f0472 0x57415e80b700f6 0x14401784c10b6a) (w 0x292c110813100f2 0x4c624a8b650c7a 0x130409880a90b4d 0x25441104131892a))) (q (q (w 0x4da098c131092a 0x125409885a781f6 0xdd40d241318442 0x76426e85ba8443) (w 0x18f61ff85708b77 0x266a2ddc1930b75 0x2652321c195031a 0x297440f881d057e)) (q (w 0x12fc09880d9027a 0x139c2c1881c9123 0x1edc448852b0b76 0xd6c25f879f0e9a) (w 0x1fc4ff8a2908b6 0x2d444fe80ed00fa 0x4ac06c801b01f6 0x221a095c131092a)))))) (q (q (q (q (q (w 0x8f438145bb859a 0x254630785c09123 0x25c61a08b3506d5 0x4ac4c8c0b70275) (w 0x1b2c2b7412b892a 0x265630f82188adf 0x1cb24cbc4bf0e15 0x12fc3cf49ad897e)) (q (w 0x26de12c829e8f3f 0x13dc27c8a9f1045 0x1a9611d86a493a7 0x1e7a4fec4bf0f6d) (w 0x11341f2479f8036 0x281e25f881a889b 0x207230ac6150431 0x12fc40f4a2b897e))) (q (q (w 0x266a582c2bf146b 0x143a58ec34709de 0xe3422c4b3586ea 0x1ad43514b658722) (w 0x286a5b9c5070a72 0x16d42dd412b8256 0x115c1b984328b77 0xdcc22c443388b6)) (q (w 0x4b45b689b49437 0x4c424a812b025e 0x73c18089a4936b 0x2d943af835896db) (w 0x1444287842f09ca 0xdd452d89d308b2 0x4ac4da812f09fe 0x24523afc4950262)))) (q (q (q (w 0x10bc4da83591476 0x4ac097845908b6 0x13a25bac131092a 0x2dde4da8a63083a) (w 0x281c51a85bb13fd 0x11dc51d89ad0f3e 0x116422e8b7716ea 0x26d4097813d08b6)) (q (w 0x2dd624a81310256 0x115c4d6845d0b75 0x4bc09e84110dde 0x4ac3cf84950262) (w 0x73c4b786aa8b77 0x154426d85450a02 0x14542dd835914c6 0x1e7c5038a3513fe))) (q (q (w 0x213401785b5122a 0xdbc1ad801b00a2 0x12543af8b7507be 0x4b44bf812b136a) (w 0x4ac4da8131025e 0x107427545bb892a 0xdd452d88b10ebf 0x4f458289889163)) (q (w 0x265c3cf8131005e 0x125409589b500a2 0x115c22e888692df 0x28a41598081056e) (w 0x22c44ff896f04fe 0x24543cf8a07146a 0x4f400d85b512fe 0x26d4098812f025a))))) (q (q (q (q (w 0x9fe2dd84950256 0xd341b7897f11cd 0x4bc09685bb04fe 0x26d409884950256) (w 0x16ee11c879e84ff 0x12540958051132e 0x2db417c48b1936a 0x15c412c89fb05fe)) (q (w 0x6c14a81a509b6 0xffc1ba812d027a 0x296c20e8a2b0102 0x4c424a812f136a) (w 0x22c410e86170d96 0x16d43cf827f0312 0x260a458c12b005e 0x22c44fe82b1056e))) (q (q (w 0xbc09e8a5b0102 0x4c4097827f0312 0x26d402889970f3e 0x2802458c4950256) (w 0x62428384dd0986 0x28ac274826b13fe 0x116c1ef835b04de 0x22c40d58a290102)) (q (w 0x1254097827f0036 0x6ae09589b50262 0x1aac30f85bb0439 0x16d43cf89970356) (w 0x9fc0c48051005e 0x25fc24a812b136a 0x4ac096812f136a 0x244a095c131092a)))) (q (q (q (w 0x4ea096c12b0036 0x12720d5c0fb00f6 0xf8a13fc0f1096e 0x76440585bb9382) (w 0x4f42da8307134a 0x8ec09589bf0262 0x16ec4df479f825a 0x7f417f45bb8256)) (q (w 0x27243228251111a 0x7f611d85b50d4a 0x2440fe80b50f69 0x1e7c3e580fd0276) (w 0x5940b1872b0e96 0x12541fd870900a2 0x172c4df8131027a 0x7f6260812d0256))) (q (q (w 0x3f409d86d51395 0x1a9403c82fe8d4b 0x16ec00d80fd0276 0x172c24a81fd005e) (w 0x3ec2e5401b8256 0x2d82352c12b092a 0x126c1a98809082a 0x58c25b872b0e12)) (q (w 0x201c183874b02c2 0x1ed41ad87df0f0a 0x152c58e435396de 0x2c0c5801d04a6) (w 0xbac17385370a72 0x223431b86b30432 0x1ed41a989010c8a 0xf8c1cb83e516de)))))))) (q (q (q (q (q (q (q (w 0x172c4df813d0b6a 0x16ec40581d90f0a 0x251c0fe802f0d4a 0x4b4260823b0036) (w 0x6e09584950262 0xacc096c079055d 0x4ac260880c8263 0x1ec2bf401b8036)) (q (w 0x7f60c48a1c8257 0xd4e2a183cd0a8d 0x229224ac3ef0e29 0xfb43b345bb8092) (w 0x1a961f687f68b97 0x1d2236ac3ed106d 0x1e7e3e4876701ba 0x1f5c3ba80dd0ead))) (q (q (w 0x239e2e587749163 0x1ff441b836307b9 0x24561f687f09227 0x184a4a3c9f70b6d) (w 0xbfa0efc1df0b8a 0x3ec49d496f81fa 0x260e1f6882a92ff 0x1c0a4c4c46312f1)) (q (w 0x1f224cbc7c907de 0x23040c349ad87da 0xc9c49c49b58ede 0x26d418c81869273) (w 0x1d8c16882cf12c6 0x26fe3b789390642 0x23024e0c76f030d 0xc9c4df49c98632)))) (q (q (q (w 0x27de07c813a937f 0x32409c49fb8152 0x2cb42cf49fd9562 0x69e02a81a693ff) (w 0x280617f820505f1 0x252a503c081093d 0x2bbc1bb494b87de 0xad403e86f0943b)) (q (w 0x28d627285109457 0xbda582c4e50a19 0x6f41134b6d851a 0x101c4c44b758386) (w 0x2dde18c86049313 0x5945bcc055132d 0xc844df81350276 0x79c4d44b7b9172))) (q (q (w 0x9ac5bd4b7d845e 0x7a43714b7f856a 0x28045554b8185fe 0xb4416783251172) (w 0x27ea500cb7f054e 0x150a5c1c2ff044a 0x2dea5c2c1e70aa6 0x2dfc1538a011706)) (q (w 0x27ac17d4a01937e 0x23fc09d49eb83ca 0xc8c5008325137e 0x2db247fc9bf0152) (w 0x4244df4a01850e 0x271a084c32311fe 0xfec37c49c787de 0x1c0a5bdc75716db))))) (q (q (q (q (w 0x265a5bfc7d707f6 0x3e45bf499781f2 0xc845bf4b838642 0x8ac1258b82970f) (w 0x265a5c1c9bf11fe 0x2e0c02a804f0642 0x27f24cbc9bf11fe 0x3e445c49fd815e)) (q (w 0x26fc47f89971707 0x3e43e88186932f 0x23fc19089971713 0x26fc08482d1059e) (w 0x2e261908b88932f 0x1f6443d8a050b01 0x13644c484e70d26 0x118c25381570346))) (q (q (w 0x36415b85b516fa 0x22e40f387cb0fb6 0x42416782d11712 0x3b43a2807f00fa) (w 0x26fc4cb80fb0f9a 0xad22c0c32111fe 0x22e403e8581044a 0x26fc47f8109015e)) (q (w 0x23fc4df80f9132e 0xad411289fc8b03 0x3e445c807d00fe 0x42405789970b02) (w 0x1f5a084c9bf11fe 0x68c3e987db16aa 0x42419088b90e4a 0x117403e82b50312)))) (q (q (q (w 0x1fc22d835b08ae 0x68c02d45818176 0x296c0d3469386f2 0x1fcc1f6881a834f) (w 0x1d6c238871a91ff 0x23840278b789313 0x160645c83210b02 0x1d1237fcb2b0dfd)) (q (w 0x1a7c2704997894e 0x27f6076844e937f 0x168a502c41d06f1 0x3e422745818b02) (w 0x168e1f68714889f 0xad4595c22505fd 0x10dc22b4b7984d6 0x127c51f83b4886f))) (q (q (w 0x2de41918700876b 0x3e405b813b009e 0x4240b64b798b02 0x252a5becb7900be) (w 0x264409782251612 0x16045bc8b7d01de 0x2c22097c581089e 0x2de402f82d50d26)) (q (w 0x160407c813b00aa 0xbfa16ac109016e 0x4bc07c82d50102 0xc94555412f8b02) (w 0x252e07e82fa85ab 0x6f40d381630d25 0x9ac58484370276 0x69e05d80f9089e)))))) (q (q (q (q (q (w 0x9ac5c0899305a9 0x3e458481bd112a 0x4bc44a81a70176 0x4ea097c1090b02) (w 0xb5603c81a780b6 0x248a21bc4dd0f79 0x1b22c0c3a10732 0x292c49c4693802a)) (q (w 0xece0f583b2912b 0x292a4c8c3230e85 0x7ac2a34aab8646 0x271c2d1870696f3) (w 0x1c1e0df806c8b47 0x24e24e3c9df0769 0x140c3b849df9556 0x2df628a855e9557))) (q (q (w 0x5c0674b818476 0x2c2e18d8b0a9713 0x1702572c27715c9 0x3dc24d4b8b8c06) (w 0x2e3e0ec8534971b 0x2e461c8838b1111 0x2e4e1d6855115b5 0x5ec0f385290c21)) (q (w 0xd6420b8a9c972b 0x13943b783711726 0x2c4a20bc7750b96 0x8244e085cb8b22) (w 0x222427285110382 0x13942e54a9d882e 0x2e4e13781a48b97 0x14a41a680bd0d41)))) (q (q (q (w 0x107c2be8a9d0a56 0x27040f38b930b06 0x139428881c10b96 0x162a2e5c4171112) (w 0x154c4e046a18da6 0x14440e08269153b 0x172c2a184171112 0x164454e4b9389ca)) (q (w 0x172c2a18b930afa 0x105c44485110382 0xaf44f1441789ca 0x232c54845cb82ba) (w 0x119439d488989ba 0x11c439548cb88c6 0x28ae05a8a2a953b 0x232e4658a9d1021))) (q (q (w 0x160a5c9c4650e71 0xfb43ba4b9789ce 0x105e20b87769733 0x7060e381c10459) (w 0xede1a683b707c5 0x1ed25cdc0b512f5 0x57c37d4b9d8646 0x1243d94b9f829a)) (q (w 0x196401e85c69743 0x2a762318a9c9747 0x30255fc4cb157d 0x132452940c1898e) (w 0x2b2623a8ac894a7 0x17ba29dc4d10a75 0xc8456045ef8996 0x2cc62678b309583))))) (q (q (q (q (w 0x2c725a1c4c51685 0xd145014b1d82ea 0xea61a183a89407 0x77a379c4c90de5) (w 0x3ec4e341df82e2 0x2b662668ad8938f 0x269233dc4c70cf5 0x5bc32149a5864a)) (q (w 0x1a6e278869a8c87 0x221a2e5c3230b95 0x12e45644887864a 0x199626086648973) (w 0x15ca195c32b0bdd 0xcbc59844c7898e 0x17be2648a488ae7 0x1552524c15d1505))) (q (q (w 0x176c02642098412 0xec443f4a838b7e 0x26e601789b89593 0x230a598c4a10935) (w 0x13742814ba58402 0x65e0098196974f 0x2ea637c83ef0e91 0x8b25d5c3630a09)) (q (w 0xac25d6c02f0312 0x3b437842898512 0x2d413782b4975f 0x2ece1db837a9763) (w 0x2bbc2944bb59666 0xfc438c4bb78a1a 0x2eee2b185009773 0x1bc259dcb3b0891)))) (q (q (q (w 0xf925dec0b515ee 0x2bc09a4bbf80a6 0x7b60f685429783 0x2c325e1cae90a49) (w 0x25743b84b0d894e 0x21025e2c35b06c6 0x61a5e3c8350a2a 0x28742884bc99066)) (q (w 0x2bde05a8af6943b 0x14e25e5c0b5129a 0xd6c5994bcd873e 0x2c362da8b0c979f) (w 0x34a097c12f0561 0x21e0438083085e 0x115a217cb2d0b41 0x14c03444318862))) (q (q (w 0x2f460ce82ac965b 0x15fa5e9c0b30561 0x15aa5eac26d0dc6 0xfc43ff4bd7880e) (w 0x13dc0c343f18e2e 0x986130818697b3 0x167231fc5ff0c7d 0x281c17c4bdb8a2a)) (q (w 0x7ac3024a0781fe 0x36e06d85c697bb 0x12725efc0930b8d 0x1dc17f4be181ee) (w 0x19625f2c2b117c7 0x1dc17a4be79252 0x89c105826b1612 0xd6c4924be983ca))))))) (q (q (q (q (q (q (w 0x72c3bc895d08ce 0x264c2c284e71382 0x1dc3b4857f0b06 0x28c404880b900f6) (w 0x7ac49c85b504da 0xc843b1896303ca 0x2496084871d056e 0x2443b484671675)) (q (w 0xd6c58480b90ef2 0x16d428685110a26 0x1c7415b83210ec6 0x1dc4c945b58212) (w 0x1dbc4e08261056a 0xc843b1893903ca 0x14543ba495d92c6 0x19e436b8b3b8b42))) (q (q (w 0x25a43b546798ef2 0x1da423386790182 0x2e403d80770122 0x1c7415b826b1612) (w 0x16d43b887770212 0x1d8c0f5893909d6 0x1de449289630642 0xe7c503876a8b6b)) (q (w 0x19e61908763072e 0x25a63bc82b71675 0x15ac12d85870c51 0x1d9a12dc3210ae2) (w 0xe5c33c862987ce 0x1acc283853906b6 0xa344b486d710c2 0x6240ce82251382)))) (q (q (q (w 0x1dcc0f281cf0b6a 0x258c190876303d6 0x23d43b846799272 0x158427589390cf2) (w 0x258c190876303d6 0x68c4308aaa8cf3 0x16844ae86d70312 0x258c49c85130396)) (q (w 0x15f24aec779056e 0x68c4e084e70522 0x24e41368925033a 0x1d8c4b181e503d6) (w 0x257433c49258642 0x24e40d1877112da 0x258c190876303d6 0x1b2c12d46798ac2))) (q (q (w 0x2dcc3b586a3073a 0xd6c1ff841b0a0e 0x1174239845908ae 0x9d44b687790cf2) (w 0x68c15589c10ee2 0x1db43b28189033a 0x1dcc0f281cf0646 0x258c190876303d6)) (q (w 0x24e42b081090e3a 0xe5c314425b8b6a 0x141c29c835b178a 0x25a436b88610d66) (w 0x25b43bc846712ba 0x6240d182250ee2 0x1dcc0e789390b6a 0x258c190876303d6))))) (q (q (q (q (w 0x1da42b081090e3a 0xe2c50a425b84b6 0x1dda13ac45708b6 0xbdc12dc92504b6) (w 0x9821cec3210ec6 0x1d8c4b1876f17d2 0xc644e044738642 0xa9c23945b5851a)) (q (w 0xc843b185b5073a 0x6f412d8226854f 0x24e415389630386 0x1d8c1358be484b7) (w 0xa9e49c825b0642 0x1d8c17980770561 0xa9c49c825b0642 0x11ce13582f8873b))) (q (q (w 0xe7419087631272 0x16d61cb849e873b 0xabc0ce83151381 0x79449c825b05de) (w 0x1d8c1ce82a712c6 0x2e4158425b8642 0xabe0d182ae854f 0x9821cec3ff1661)) (q (w 0x98615882b30342 0x2f62314c2590541 0x98233cca0116ea 0x68428681cb025a) (w 0x1ace18a82f88d47 0x2496450866d07b9 0x1eca49cc7f7030d 0x2224aec7f90326)))) (q (q (q (w 0x3743a649699172 0x2806544852692db 0x25b250ac4dd102d 0x254395496d81d2) (w 0x7643df4a89813e 0x29e439c4aab8f5e 0x54437b4a798036 0xc844db415582aa)) (q (w 0x38c074873c936f 0x1c8c04b87b49663 0x208c0c34a899512 0x2dce1cb85369677) (w 0x20ea4cac9950b6d 0x126a5e2c7c50326 0x2f9620c8a3f04ea 0xe361c683911091))) (q (q (w 0xe341ac84391179 0x106424d8a3f17ca 0xe4626886f4871b 0x10e61b1804907b9) (w 0x2daa37ac09f0545 0x22f610e8219003e 0x157a31cc3210c71 0x16145174be99096)) (q (w 0x28442ce88770a06 0x290a517c87b0b9a 0x2cfc20f82ff0a7e 0x8ec19e4beb81fe) (w 0xaf40a2833a97db 0x9bc09582b097df 0x4ae03c812a97e3 0x96a5f9c04912ed)))))) (q (q (q (q (w 0xcc412d4bf5864e 0x2fe60e1824e97ef 0x1ac03381c5049d 0x93e15f89e280d7) (w 0x2a324f1c26d0afd 0x60450f4a8d8102 0x2fee00d88ac943f 0x152429685411015)) (q (w 0x1da2296c39709b6 0x2ff609e814d145a 0x2ffe05780550271 0x1da2600c2cd15a1) (w 0x53439587f117fe 0x30041f6892d027a 0x16dc3268339067a 0x6c4068bff9022))) (q (q (w 0x122420284e29807 0x200c300864f0946 0x212c1d886b90d76 0x14b410087f10a82) (w 0xfdc1f983ed0a92 0x228436386890abe 0x136c40287df1522 0x2342202c01b1016)) (q (w 0x1da43848489809e 0x14b609e814d02be 0x15062af83f31749 0x203428a84051805) (w 0x2fec32246bb9022 0xcf45fe892c9807 0x1aec27f8c030672 0xb344be872a8d77)))) (q (q (q (w 0x4d2602c2b7125a 0x30260778c079396 0x203428a84050d75 0x1b142ce46bb9022) (w 0x16dc2968a6c8d8b 0x11b43d34c0b8036 0xfdc3d34c0d88d2 0x21ec606889b0b0e)) (q (w 0x1a7c271801b120e 0x1f7c60582c71252 0x1e744088785100a 0x302e40686bb0476) (w 0x167460682850b91 0x6c483887b0b42 0x20143ef8c0b0666 0x90440885150f0a))) (q (q (w 0x1aee40686bb048a 0x7ac2a185ad0c09 0xc843e583250f3a 0x1aee26d880b0d76) (w 0x302e46e807b1485 0x8ac1f181cf16e5 0x10b445a4b7380a6 0xb2c2a084691136)) (q (w 0x14b45ff833f04fa 0x19343c288050fbe 0xfdc483887b0b6e 0x2a4436388110a2a) (w 0x17ff 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1805979736741068806),(12,119308287082633),(13,95),(50,53199119357155448965939336),(53,6420241644757493858444),(67,64382089098023535004270728),(68,95663820357678),(94,134706483552362),(96,12618090910408166268950),(109,123615100178952994481725446),(130,113812742332561),(131,25942769225122153478127861994331950864809295323162),(132,12416393279),(142,62476170255734852596722090179832643650),(149,16376553623),(150,101167352037527),(151,7932924208294122405951),(152,12349530278),(169,1441184319573041169),(170,83572547657757),(188,14905419600110310195234),(203,10847005300604660940839),(204,10847144907794660253702),(205,10847144912192706764806),(210,1040455772025569454),(211,7600842272125008134288),(213,120410684514446),(224,128104850071694),(239,19949416053143706691256326),(240,10994736874783114616842),(241,10994736881380184383498),(246,8707921672960638042284),(254,100615380688935),(260,130307833036971),(272,8523413693780991590574),(283,13577348635934796931113),(292,2271877479334687806636249575604240),(295,4464535438291236159520),(301,10603716638),(302,1378164161762459699),(303,1378164162030895155),(304,69823878640316744065187990),(305,101167352160406),(314,8412710711340798935190),(319,120410080534685),(320,113652751966364216383438932),(324,851281496925184150),(325,134706416484531),(339,118209849516210),(343,1040432681274720431),(361,12416630957),(362,7600864798369817772176),(363,11806195461140489961489),(404,747772005199160331514836926478),(405,10551947470165694996494),(421,14499591248083033849922),(424,15369707734),(425,129207784546474),(437,12027664488512367419398),(438,12027736546106405347334),(444,1035946125889749142),(446,133603280773279),(454,8966167083895043580058),(456,195616893917576365164294520846),(457,128649974456375),(462,120406858768467),(467,12175256455500821782538),(468,262473514573395310948597170186),(473,8670987648019868377263),(474,1053962723422486682),(475,1053962173465305230),(483,3468267141473107181597),(484,1630361895557636173),(504,1089984369185931377),(514,4340715461670707555125489964654640),(516,1522279351986061395),(517,3468402267056396288026),(521,720663362091008142),(523,1058472916629209118),(533,12214460470),(535,36573843389498812535341088),(536,1103500670391722134),(537,69823878784448976383066262),(539,8486321992267675230262),(540,826975079550868842794516340767),(542,1040456873416532166),(550,977399330801049742),(551,118210050654367),(554,972895731106103367),(569,103366643867802),(572,14564376781),(573,14564376728),(574,990894733097410708),(580,96218006151313),(586,9664593999),(600,1026942225773822109),(602,2150183021712667094620374800023562),(604,1094492921246490777),(609,1058470170803519662),(611,12618090910408166268998),(623,194620672491619),(624,194621209362531),(625,194621209395299),(627,15705358563),(628,16242229475),(629,16242262243),(645,1058456975590146147),(654,13208413748962376736809),(657,13282160193960348811304),(658,13282196222757367775272),(659,13282196226605859799080),(660,15638003880),(662,117659488927777),(669,86441110967250403264249873),(672,4103490941441475316388018822223659590756925474),(678,269902968788123804504984715298),(679,1639371844329504812),(682,130307833036972),(695,1878064824006098994),(697,10551929453568162258958),(698,932341891634348191),(699,16443400371),(704,2028466291749516073564784185065478),(709,1675403390463148084),(710,1675405039931916340),(713,134706416484532),(721,1687696),(723,120407261962382),(725,123617129618052972596756514),(730,120410617364555),(731,28991799358),(732,1751936541212622854),(733,28412671625756449282711574),(734,1769950939722104838),(735,1787965338231586822),(736,14315123789751604543522),(737,282280554242613596177798856738),(738,1823994135250550790),(739,1842008533760032774),(740,15089887040847405711394),(741,51680737886233),(742,3449143),(743,1441255788768526368),(744,3514655),(745,3547451),(746,120960977617055),(747,3186959),(750,36574175430889938539184160),(751,3186967),(754,3514649),(755,3547417),(756,13825916982),(757,3416349),(758,3514653),(759,3948017612972844769342),(763,932341891634380959),(764,3547423),(765,14499591230488700059682),(766,12212194965348715659298),(767,14794739135668052885538),(768,3187043),(769,3187015),(770,12617998506),(771,3186983),(774,3350823),(775,3186987),(776,8560329705972183711912),(778,11843088944889862635558),(781,20334755902),(783,3547439),(784,56825896802486888877424785),(785,34458075451054643992690728),(786,963869287847886934),(788,93695994050526330485137430),(789,2892087),(791,3383643),(794,3547447),(795,3383611),(796,423371354281492506),(798,1666447868322136114),(799,11695686131284848214050),(801,255045873673483133110347685898),(806,3547457),(807,14647165200672710262850),(808,247613398103517356855681695750),(809,3318087),(810,4206317070399367184467),(811,14942313105852063088706),(812,15052993570294320398402),(813,3318109),(815,11806425148020624842784),(816,10551929453568162258970),(818,1540278906819895321),(820,32039412254177977467748358),(821,3481935),(822,3514703),(825,3187027),(826,1288079525166702606),(828,8375664084311025746090),(829,27506309415048039130251290),(830,13872496536163193389109),(831,1040450275608510671),(832,3514711),(833,28413151371729298268962848),(834,2842911),(836,3514715),(837,247616118703174372530829410332),(838,3210048754886318964761),(839,396364600662482975),(841,6494015110253986848910),(842,3514721),(843,11806195462790361382941),(845,2454431560583041301546289728946210),(848,1837532977048485940),(849,69823878815958778800079017),(850,15369617521),(851,14765744330),(852,2941275),(854,2271889873848535090615370251567138),(857,102816485359770),(858,3416427),(859,3481963),(861,963828601286582358),(864,126457998663854),(866,36574286196933771651383344),(867,3481969),(868,1697891148406128672),(869,3416435),(870,3449203),(874,15435874383),(876,1053945129088696474),(877,134706416525492),(878,133603280773274),(881,128657021952174),(882,21542715454),(883,1382641371768242182),(884,423372453860212768),(885,86441553801710807428620317),(886,27918057534),(887,14430150809),(888,100616052662426),(889,34760417753075723381891134),(890,93694961032856553415557151),(895,11678122030),(899,6494015114102747308174),(943,128658095923411),(957,8966104026902922125513),(975,7600896314770914394139),(976,824246703410585742),(978,932333094467453073),(979,15053052125886106107970),(1052,8929260079443331440723),(1060,1094495120471548102),(1061,1639370194860736556),(1062,11678122033),(1063,13825409137),(1064,1687672),(1065,196819561537603),(1066,196819561537571),(1067,79172891189297),(1068,104575551798932480008347677),(1069,1058466873409683663),(1070,36574286196931022201487422),(1071,91276186993368266130579473),(1072,3383655),(1073,3383583),(1074,2629919),(1075,97019765291200619829477398),(1076,1040455773166624934),(1077,118761685926041),(1078,102816283074587),(1079,126454038577241),(1080,1035930179346415677),(1081,10201464921),(1082,91277847263391892245962766),(1083,1396182408629731366),(1084,10552519497145815859222),(1085,3449209),(1086,103366643826839),(1087,113813010899089),(1088,100617260548153),(1089,1292567181674283040),(1090,2941215),(1091,36574175471422334782791712),(1092,34760565381074805980643366),(1093,85769423659067),(1094,3383599),(1095,1026940026482163865),(1096,6862837375892594237487),(1097,127008023109834),(1098,12214329398),(1099,3088737),(1100,3088695),(1101,13872496542763753201752),(1102,13893189647),(1103,232760535926408825896098283542),(1104,28723363902),(1105,6973711533054328791094),(1106,3468267126628559273998),(1107,17594266599438),(1108,27716730939),(1109,129206509478030),(1110,27716730942),(1111,12214992950),(1112,837756402579406875),(1113,113261912399926),(1114,423388948413792288),(1115,36573843430029008950460454),(1116,12483674175),(1117,15436218470),(1118,3367548648892281095422663763606074239930875910),(1119,13892116495),(1120,103366643802285),(1121,2028448957264014187371642338213922),(1122,4464634535077439062072),(1123,8043712770668483002454),(1124,3481959),(1125,14362542169),(1126,133603012305049),(1127,13892698183),(1128,10738720910),(1129,1094495670428688586),(1130,1058448728514674830),(1131,91277699689437103546294314),(1132,121508585685146),(1133,8966158066798841749654),(1134,1094477526137757846),(1135,87971601817742),(1136,968374535870169230),(1137,1094478076094898346),(1138,119857237327965),(1139,13825720350),(1140,108205613165563492789141574),(1141,2482463),(1142,1035927981598785678),(1143,8486434619096563007647),(1144,264949393987766175309473579014),(1145,2629947),(1146,1044962122311065775),(1147,28411970586423007132172302),(1148,102816283861146),(1149,113812742193227),(1150,932341340871843994),(1151,14631419994),(1152,1441184870067208224),(1153,2892097),(1154,3416379),(1155,28186492990),(1156,120410416455834),(1157,247615514018881117783834509318),(1158,3481903),(1159,11843088944889862602766),(1160,846779546229530781),(1161,827013467077824878019646930958),(1162,117661569523798),(1163,3383607),(1164,36574286084318489246892064),(1165,2629943),(1166,10588710352276196474902),(1167,3449175),(1168,2810143),(1169,2028466291749516060052333485178886),(1170,3468343710914586329102),(1171,2547999),(1172,15089945614031377539106),(1173,3468267135425726169102),(1174,117659958689849),(1175,1040432131183337622),(1176,125359158419656),(1177,117659958714422),(1178,2892119),(1179,14315123807345938333762),(1180,927840490828922958),(1181,87971601793177),(1182,102815075917977),(1183,133606032556210),(1184,16309330098),(1185,28413151358204204259082272),(1186,986391133402873998),(1187,3468267142023601340458),(1188,120411020517526),(1189,986391685037899935),(1190,932341340804694166),(1191,1094504467595583658),(1192,11031603344631304355874),(1193,3416411),(1194,1094503917571162290),(1195,127008023109774),(1196,118211393167502),(1197,556749474090266561228193417926154849067022),(1198,8486430115490425069607),(1199,1040432130981970062),(1200,1089973374874959933),(1201,11678236735),(1202,13208413754460270542886),(1203,28411823012470417455759374),(1204,102266259095598),(1205,8633787858466026315806),(1206,981870484633411611),(1207,986391134678106271),(1208,247614002861602096447494873094),(1209,66196252509633430609363084),(1210,16309330130),(1211,232747236229651964539936358414),(1212,3394610785512663023642),(1213,102816686727318),(1214,102816686727321),(1215,120407261962393),(1216,129206173802669),(1217,1876047),(1218,968361341596418201),(1219,8486484158686758821927),(1220,85772108242972),(1221,103366643761203),(1222,103366642786347),(1223,1855549573910167608),(1224,100066027626524),(1225,102816753819802),(1226,3468267135425726201894),(1227,837755298839748666),(1228,16616688732438838669006218255830958086),(1229,247607957051759260403119505414),(1230,13892698187),(1231,13872496542212319518776),(1232,6862832853051513225232),(1233,91277847263391892178780174),(1234,2213825487468602064910),(1235,18740564079054366466899994),(1236,1053944579131490446),(1237,10201014327),(1238,113262180835386),(1239,837765196256469035),(1240,100059383775257),(1241,990912328639144095),(1242,56826413414915290053197854),(1243,11437499272096421175334),(1244,87421509361679),(1245,13208332681418425950255),(1246,129207314800782),(1247,224308023312483),(1248,810742502202261534),(1249,113259362263118),(1250,11806461176817576706080),(1251,1053962723153674399),(1252,12550791341),(1253,103366643630231),(1254,846779544954421390),(1255,1058448728581857422),(1256,128655344099497),(1257,125908511481958),(1258,1058470172078719165),(1259,13651108582383788974135),(1260,1026941125658230984),(1261,2028456387322359838346025126608906),(1262,7859258829188887683222),(1263,1491007),(1264,1026941125658214554),(1265,1099011913835569335),(1266,119310770569368),(1267,120960977617083),(1268,1040432681274695830),(1269,842269349196808334),(1270,96218677321870),(1271,94904919870141509616984090),(1272,13355929156954310008879),(1273,127007486189710),(1274,788222854663643278),(1275,102815008735374),(1276,7637677213477405655183),(1277,102815008759950),(1278,118208238706845),(1279,36574286111356581564579872),(1280,2434166482744992868098160277864488),(1281,34458075595187426402336840),(1282,1094501167718318230),(1283,120410080772283),(1284,1058466323049865370),(1285,972895730905194646),(1286,9664077871),(1287,1094495120404332698),(1288,3449191),(1289,8486326530506415726742),(1290,8486484121854260568154),(1291,113813010899103),(1292,118211594494102),(1293,1040450275608436886),(1294,1040455773099507878),(1295,12416557208),(1296,13872496542762007986201),(1297,1693488158186733624),(1298,1914089222441615402),(1299,126456253759655),(1300,1035928531555958934),(1301,100616455323807),(1302,1035928531287408799),(1303,1042418959786412277014991396902),(1304,1094477526070509718),(1305,1094477526070542490),(1306,1094503917571063974),(1307,1094495120471548054),(1308,129207314784410),(1309,129207314800838),(1310,120410952958111),(1311,120410617782426),(1312,86441406115155582617075737),(1313,1094498968359362743),(1314,123616539322239865447612450),(1315,100615380738099),(1316,4464535454784380436505),(1317,12215115830),(1318,986391685037965471),(1319,7505387856700126030729720984199195),(1320,1058448728716075162),(1321,104576031414278396255133725),(1322,86441664356061815668711446),(1323,8412701696994047139994),(1324,68916704768358342830153928),(1325,1040449725517127830),(1326,1094490172064940138),(1327,120960977158227),(1328,129207784661197),(1329,129207784562893),(1330,3468267126628559306774),(1331,716156463458951310),(1332,932332544308986001),(1333,129207382008015),(1334,1950092727538876448),(1335,1099011914909311159),(1336,932347937874485393),(1337,129207314800733),(1338,102815746965565),(1339,10588710352276196573206),(1340,73145620441881706022551584),(1341,15052993570294521757762),(1342,6937391252185562137352696987500616),(1343,423372453860278304),(1344,28413114347620815381717014),(1345,193138595101796550231355113478),(1346,127008090284239),(1347,133605160050871),(1348,963870386016215063),(1349,87971601694743),(1350,14497276083),(1351,252563344724350999822212349958),(1352,28454928446),(1353,87421510402081),(1354,118761685434451),(1355,3468267141473241481242),(1356,123615100291544634567647238),(1357,14315123789751940145186),(1358,117657945710681),(1359,1044962122311327951),(1360,3468267139824309649430),(1361,36573474423075646063656985),(1362,15975159621249294188566),(1363,118211594076231),(1364,901329760518984575619112189995),(1365,8633913996085943459883),(1366,94904034426425421198606367),(1367,122407096840658888262115334),(1368,972895731106177177),(1369,289712427268365160154757873716),(1370,13208413754460270772294),(1371,116010826260658),(1372,1044962122311065769),(1373,3468267142023601274906),(1374,1058472370632253645),(1375,12765561280205473407007),(1376,1441184319908610073),(1377,14905419600110645796898),(1378,93694961032856553415655455),(1379,102816485294234),(1380,1058466322848276625),(1381,125359158263965),(1382,1666456664415027250),(1383,13466573562360965169186),(1384,1441185969646010393),(1385,118761685827735),(1386,14497276102),(1387,824258249557745814),(1388,103375480398456633684475911),(1389,1094504467595583690),(1390,133605831139541),(1391,1044962121573015718),(1392,133605830860978),(1393,130307833053387),(1394,1378133375638200343),(1395,7564079388915934544008),(1396,13318999609771288756258),(1397,28413151358204204259147808),(1398,819754099772031030),(1399,127008761258150),(1400,986391685037965469),(1401,133603213525146),(1402,7748434238013682426006),(1403,101167351980187),(1404,123617129618052973133660194),(1405,8966176069101918019757),(1406,127008090284233),(1407,120960977158219),(1408,1094477526137757862),(1409,120960977617053),(1410,1094503917638443174),(1411,4280162592940142247998),(1412,102816619479190),(1413,120409073991837),(1414,27506309356490795795062810),(1415,133605831172274),(1416,1094478076094898330),(1417,16376553698),(1418,13097638680886774136866),(1419,129206509478086),(1420,932332544577454225),(1421,1058466323519676623),(1422,3652689537967054733318),(1423,1094503917571219669),(1424,118761685901513),(1425,127007486197961),(1426,1058449279075868826),(1427,1062970472500002995),(1428,32039412254177977467789318),(1429,6899884020519520125071),(1430,7637744776267170939016),(1431,1044962122311000233),(1432,711654509138894875),(1433,113812742463647),(1434,1044962121573064870),(1435,13208765035231608365154),(1436,13893156879),(1437,1035926881885814886),(1438,127006881923177),(1439,133605361270971),(1440,133605160050838),(1441,3506207),(1442,86441553801713007995387935),(1443,977332802360426528),(1444,1053962174002225353),(1445,13355924648406880313355),(1446,133605428519069),(1447,1040450275608486039),(1448,127008023109787),(1449,932341891634348177),(1450,36574175471422335722242073),(1451,990895282853224588),(1452,133605831172283),(1453,1040428282691272873),(1454,86441553689108172293513230),(1455,8523422699330979070151),(1456,69823878784447326914666650),(1457,96218677100583),(1458,128107534688406),(1459,1035948325248549014),(1460,1094498968963571890),(1461,2028404386888390116774549011906566),(1462,85771571568668),(1463,100615985512590),(1464,932345739924988058),(1465,109415424419900207481585771),(1466,101716571013289),(1467,12550774954),(1468,1058470170803527855),(1469,10470162460),(1470,13577348635934797389872),(1471,12483428410),(1472,13577348635934797389871),(1473,95668183195711),(1474,129207784300717),(1475,12483428415),(1476,65289410570967669760229521),(1477,12064621012759039246370),(1478,990912328639144093),(1479,13355929156955920621615),(1480,1094503917571219657),(1481,1089954680358510679),(1482,71032915316044996990574763),(1483,1094503367748239538),(1484,10603847710),(1485,102816686727327),(1486,117659958689855),(1487,10604380193),(1488,7600878243190485016591),(1489,16617053857906804222925970538349322246),(1490,18112759891526742782501747786997104674),(1491,13208386729564038815782),(1492,113260167823388),(1493,13208337187767973437478),(1494,96768767614991),(1495,100616052662429),(1496,133602945056927),(1497,70730646931632093518160014),(1498,579425459663930110099156361358),(1499,127008760987814),(1500,79172891189327),(1501,108203177911593697836425286),(1502,101167351988383),(1503,113812742463633),(1504,824246703410593945),(1505,2434149150677748454006948261855266),(1506,1035927977906790439),(1507,1053968764226060393),(1508,98967590600824),(1509,932346290217803935),(1510,13355924648408021327914),(1511,113811198828615),(1512,6789226075725204103318),(1513,968375087236792473),(1514,9003105611335123525806),(1515,13651113095330339184727),(1516,124806650757288),(1517,13872496542763753201720),(1518,129205234262191),(1519,123615100178952994213257226),(1520,990912328102273181),(1521,102816283967639),(1522,8966144560948835467414),(1523,2292159898610742275262896285294626),(1524,911233885333066412979218939948),(1525,8966176086144348250290),(1526,11806425148020893278240),(1527,11806195463340050079769),(1528,134156727550135),(1529,232756605441688001758707834902),(1530,1294399),(1531,10603716655),(1532,101716705263788),(1533,3383358),(1534,8486466144843642617889),(1535,529891231488178980786014765104),(1536,1441218405373280281),(1537,2629694),(1538,963873132715360313),(1539,846779545021571226),(1540,846779545021571229),(1541,1094498966815834295)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcfc606c4d70b41 0x304615b8130981f 0x6240c987b5181e 0x14bc5ff879d0432) (w 0x1b1c40885150abe 0x16dc3268a91121a 0x1aec00d890710f6 0x304e49486d28a5f)) (q (w 0x167423482850b16 0x1fc260ac33b0b42 0x1c242ad83ed16e6 0x8c411d82470f3a) (w 0x1aec54886b70a5e 0x30243a5452f8036 0x4f40a681570ed2 0x2dce19c833f0602))) (q (q (w 0x302e15b8c0b1259 0x53460bc93d0ed1 0x300419d872b027a 0x14be297880c9833) (w 0x2e7453785a906f9 0x14bc19087cb17ea 0x136c35d84dd101e 0x1aee00f81e28a5f)) (q (w 0x27a25fec52d17f9 0x306e0d1812d825a 0x1aee10c86bb0439 0x21da60ecbaf0f69) (w 0x305c3954c1f8316 0x305e09e815d029a 0x30763b48c1d0e95 0x27465db89d1044d)))) (q (q (q (w 0x4f40a681571839 0x24b2610c2bf183b 0x14b419d82b7055e 0x2edc0bd86a29847) (w 0x2c0cd46a38346 0xbe2612c2190436 0x4b2613c0f304ce 0x23d40d18bb70396)) (q (w 0x14bc40484db025b 0x300e601833e9853 0x30ae2968c29125a 0xa84616c00f0331) (w 0xcec322891710ee 0x914494830304a6 0x137c34f860d1856 0x20342978785100a))) (q (q (w 0x1ed429682111022 0x26fa129cc29125a 0xc0c0c48929136e 0x1914118833b13a2) (w 0x241c456824f0b9a 0x1ed449682530a56 0x1e14402852d1852 0x6c297880909b6)) (q (w 0x94e3e58811101a 0x191419e8c210671 0x1e7411d881117f6 0x1012306c80d04a6) (w 0xc1418185c90a42 0x201426f869f0c1a 0x1f2c408852f0f0a 0x2034129879d0476))))) (q (q (q (q (w 0x303c098892c880b 0x14345db85130396 0x1b5c30f82190312 0x76445685b70c8a) (w 0x94c3ce823b080a 0x14bc40484db0f96 0x94e408880d0036 0x150423485870b35)) (q (w 0x15066028b72880b 0x94c4088bfb0c8a 0xa843038c2c8c1b 0xa142b285c110ee) (w 0x8ec1208c150b3a 0x16dc31a855d048a 0x305c00d8785100a 0x191460c86d70f6a))) (q (q (w 0x1a8c496881117f6 0x201c26d852f1012 0x183411d879d04a6 0xc0c57c4253901a) (w 0xcf432f8565860a 0x7045db460d8476 0x1a8c3ce41c18a1a 0x136c4038b9d064a)) (q (w 0xc843e5852f1012 0x125c401425384a6 0x202400d8bfe892f 0x6c127452f825a) (w 0x14bc3da88110a5a 0x1a8e01789bc8a5f 0x200c23484a31169 0x130c30683b10cb2)))) (q (q (q (w 0x1e1440287df0f96 0x1fc4395897d0f3a 0xfdc1f682b7059a 0xa5460e833f07e6) (w 0x26fe32288110036 0x1cac4e8c0ed1275 0x55c0ae87690e96 0x24b432f813d029a)) (q (w 0x1e745fd8645137e 0x30924dfc80b0a5e 0x226a57cc5c10c0e 0x181c45a8c25085a) (w 0x19642e0861f08d2 0x76430683050b6e 0x197c16582c7067a 0x120c1cb84968c1b))) (q (q (w 0x15ac29984a107fe 0x155c35b86cb116a 0x2a4437685990b2a 0x1f2c605880f080a) (w 0x1e1440287df0c1a 0xb1c19e801b04a6 0x204460e865f0596 0x1b0c32283f707e6)) (q (w 0xbc46844838dae 0x16dc30f849790ea 0x4f40a687cb0ed2 0x120c15f833f16e6) (w 0x20444df8bfb0c8a 0x120e297879d0036 0xf8a297c07714a1 0x1c24029895f0a7e)))))) (q (q (q (q (q (w 0x14fe1f687f107f6 0xb3c16889c90c49 0x167c2c2812a8ad7 0x191c43d856b153a) (w 0x28c458082b7067e 0x120c27384eb0346 0x279a2b5cc171022 0x14c4d4489b883e)) (q (w 0x1fc44dfc1a312bf 0x2a761fd870907da 0x1b624cec02f1339 0x177c2e04bff80ee) (w 0xc14007818b014a 0x18a44db856d050a 0x1e7415f82590672 0x14b40a6815d183a))) (q (q (w 0x2961298785100a 0x195c58384251169 0x10140bc85950b32 0xfdc13e83050596) (w 0x29419e833f07e6 0x16dc37686350d96 0x94c3c288050fbe 0x29636b86c30c8a)) (q (w 0x2ff419e83050a99 0x303c49682c70596 0x202428a855f07e6 0x2014052880f09ca) (w 0x1b0c32284830f0a 0x204400d8bfb0dae 0x15043e540a59016 0x2fec3228811014a)))) (q (q (q (w 0x1e7424b8768814b 0x101609e852d029a 0x24b43068a9d0f39 0xcfc12783f307ee) (w 0x1f2c2db861f080a 0x19143c288050fbe 0x14ac2738bfb0dae 0x6c05288110906)) (q (w 0x15ac1368bfe880b 0x2dcc15b892d11ba 0x13ac5fd8645080a 0x29624180a50a56) (w 0x8ac202c0531229 0x4da241c7cb03d6 0x65c2814497809e 0x1fc20cbc515156a))) (q (q (w 0x140c1af818916a6 0xd7e28a8253156a 0x15062e086070331 0xcec4db8303001e) (w 0x16dc550864d0c6a 0x157460a456b84b2 0x241c326887b0c1b 0x24b42b588110b6e)) (q (w 0x14b427f812d0f6a 0x8ec122801b0f3a 0x20143c280a50482 0x624202822c91bb) (w 0x94c54888c90a06 0x6c12387090462 0x1454052823b0f3a 0x2374202c8091022))))) (q (q (q (q (w 0x15ac29f87b491bb 0x9141208785100a 0x29411d879d0a5a 0x14fe272880f09fe) (w 0xb344f480ab0e55 0x1e7429f82b7125a 0x14fe40880a50476 0x10122b5c3ed06d5)) (q (w 0x202c00d88dd0a7e 0x8ec3ce82310906 0x202c05282470e12 0x182c329856a880b) (w 0xd7c0cb85030026 0x6c54888c9156a 0x1c24122823104a6 0x202428a8295048e))) (q (q (w 0x29411d879d025a 0x24a43d341979022 0x73c2ad853486bf 0x1adc60c83010c0a) (w 0x94c2db8a910c9a 0x65c4968811080a 0x29400d88dd0f96 0x1e14402860c832f)) (q (w 0x65c27585611022 0x8ec3ce852d0a56 0x21ec2db864d014a 0x94e202801b120e) (w 0xccc496826f1845 0x6c2db864d04a6 0x13ac052823b0f3a 0x1014295819709ce)))) (q (q (q (w 0x65e35b8534814b 0x27da052c0a51019 0x94e05a82b5044a 0x1f2c12980f905fd) (w 0x1e745fa8b9d0642 0x2e7413580a5064a 0x29605283210f96 0x29fa129c0e50b71)) (q (w 0x1512202c4c5029a 0x1544de4483875a 0x104e0548412898b 0x8a2296c09b0b71) (w 0x14fe0178229839e 0x16322b5c4a710b1 0x181c2e0458d884e 0x194e19089ee8c1b))) (q (q (w 0x130a384c30b0b81 0xe0c29344c38762 0x17023c2c5030a0e 0x7644a3479d84a6) (w 0x191419c47a78642 0x15b42c685708f6b 0x180436984df0b1b 0x15b2405c5c10b92)) (q (w 0x1a740bc84df0b12 0x10c01e85c48d3b 0x24560e8821891bb 0x8042af83870a49) (w 0x2a243b4452583f6 0x172421486a0925b 0x251e2728a1c8d43 0x836101820d0a89))))))) (q (q (q (q (q (q (w 0x15c22a2c1d905cd 0xb2c2a649ef89ba 0x2ae60e58ab8953b 0x2d4e272826515c1) (w 0x16742d084290b15 0x2b3e567854e8853 0x137437686b50a71 0x2e76024832a96e7)) (q (w 0x2c3a5fec8dd1585 0xe7c4f84b0f84de 0x26764ce853693e3 0x97a5ffc2bf0e85) (w 0xc04374425f8dce 0x49c475821e8dcf 0x30162e28ac291d7 0x302e1a083450895))) (q (q (w 0x62410a822d0111 0x97a607c231005e 0xfd432c425f82e6 0xcfa1fac46108be) (w 0x305615d82438486 0x29de04f8a770cc1 0x9e431fc63f0621 0x30661f6883c982f)) (q (w 0xd8c4dd4c1d8ff6 0x308e15c85c09843 0xfac1f4845f0ca1 0x227e06f889e984b) (w 0x13641fd84631089 0x30ae125822a9853 0x2e843b04c2f83ca 0x26ac4d887229743)))) (q (q (q (w 0x2a2404c871c9363 0x1240934c31887e 0x8b261ac0971867 0x1ba261bc24d033a) (w 0x15442414c398476 0x1a24220848a8907 0xefe1df86688883 0x2e8a495c1931255)) (q (w 0x2d7421183bd0086 0xe142fc848b091a 0x1bb42db88b512a6 0x1d5a5d1c0df094e) (w 0xc3c2e44c3b8476 0x22842208a64987b 0x129c44f4441916a 0x1a042428446913f))) (q (q (w 0x121645088b514ca 0x61a4bac975105d 0xafc3804c3f905e 0x14f45714c418e32) (w 0x1d5c06f881a8a7b 0x12ac254865895c7 0x11c02085b89887 0x31160748440808f)) (q (w 0x311e3f980e30e91 0x166a098c1a10261 0x5e2624c4f509e2 0x195c16382cb060a) (w 0x310c2d5833a9897 0x62415b82b28b57 0x29fa626c21d067e 0x29fe3bc8761057e))))) (q (q (q (q (w 0x313e401809f0f6d 0xfd2628c5d116b9 0x246c37a43f58b92 0x128c1fb86589237) (w 0xc9c48d833e98a7 0xef4246491b829a 0xef625286ed12a6 0x1eba62ac0270229)) (q (w 0xa40884c5781d2 0x315618f8c5498b3 0x210262dc23100dd 0x1fac6024c5d935e) (w 0x29a602c23b1052 0x8ec12745e18bc2 0x2a6c303819a98bf 0x318e12c863898c3))) (q (q (w 0x31960ab815f0df1 0x21da633c3ed0fad 0x64c5d5498d931a 0xafc23185a09757) (w 0x31ae00f85c498d3 0x31b618b83131381 0x20025ffcbff0eb5 0x2f22637c7b3057e)) (q (w 0x1f22576caed057e 0x55c3a44c6798ce 0xf1e0ab83c698e3 0x204c3c387e11185) (w 0x20a43f588c298e7 0x3ac2e248c38f1e 0x31de0df80d498eb 0x196263cc4030ca1)))) (q (q (q (w 0x10c09085c7077a 0x7645564c7b807a 0x294e2538a52955b 0x31f607383a5091d) (w 0x1d12101c203030d 0x2e9a529c7d514a6 0x2f6c3ed4c7f8326 0x21025edc7d30fae)) (q (w 0x20f2640c7db03b2 0x1f5a641c7d703b2 0x118c45a48919122 0x321e0ae8736990b) (w 0x32260a6815d0e39 0x121623280970909 0x61a645c0971011 0xd8c41b4c8d9056))) (q (q (w 0x1ca42388800991f 0x324e43983ed1923 0x32563eb8b9d1035 0x61a64bc4710fb5) (w 0x56c37c4c998e1e 0x1c920aac1550e36 0x324c26c415b992e 0x1ca40a887489927)) (q (w 0x1cdc0a88756992f 0x325e64b83ed1937 0x1fe264ec0ef05f5 0x10b408e46d58daa) (w 0x3286284845a993f 0xdd44e9843d08b1 0x274c21e8b4e9947 0x328a21ec4ff06ea)))))) (q (q (q (q (q (w 0xdd422c4b4f89fe 0x263e456898e9947 0xfb43f9889f0e91 0x227c40b4ca591ca) (w 0xe2c23f4ca78ea6 0x263a23fc45708b6 0x265c3e64ca98a2a 0x1b6c2188592932f)) (q (w 0xfcc1fb8c9e8863 0x22b445a885d0dae 0xfec38745938a2a 0x98e05582628db7) (w 0x1fe2387c6431329 0x2e8c40d4c9f87da 0x1fac3c788290eae 0x6840e3850c9957))) (q (q (w 0x32be3a88186995b 0x32c639b84651019 0x32ce39284650f95 0x1bc264bcc971169) (w 0x2ec0974cb581f6 0xe3627c838c825f 0x2742613c313184d 0xa546184cb782c2)) (q (w 0xba619082e89863 0xbb2175c32105d5 0xc8417242ed8642 0xb9e19082e685cb) (w 0x15aa43ac32110e9 0x584209456b897e 0x132e2658c7c8827 0x10e243ec07910f9)))) (q (q (q (w 0x13445f94439899a 0x2fbe1918bee97e7 0xb5a5f5c27117d5 0xc8c60a42d7864a) (w 0xa261468288982b 0x29da5e1c4f11785 0x133461a4a77865e 0x24ae196892a899b)) (q (w 0x2b3a61ac32d18bd 0xc8454b4acf89e6 0x93e191824e952f 0x26620bbc1770a49) (w 0x12fc44f452582e6 0x134626885ba913f 0x30a22ddc3211575 0x132449244c18982))) (q (q (w 0x133e267895a8993 0x472492c25b14fd 0x2bec5ea411d9892 0x12fe25f8ba292b7) (w 0x1bd22bdc4e50af5 0xc8431446f5865e 0x197e192865e8c53 0x15124ccc32f1589)) (q (w 0xcc426645458642 0x29fe1908aac899b 0x227a202c3270809 0xcc4268489f8282) (w 0x12fe0a084be89a3 0x1be2556cb7d1035 0x1c4a37cc70b094e 0x1c4e0ec8c83047a))))) (q (q (q (q (w 0x211255dcc0b0fbd 0x118c3e54ac59772 0x10be21787da8f97 0x2e8e281801312e1) (w 0xba221ec43d169d 0x117454a4bb981ba 0x13bc2798b8e952b 0x7ec13c81af0c46)) (q (w 0x21d453f82eb043e 0x241435a890d03b2 0x2f5607485f10bea 0x2ab640b8aad103d) (w 0x2f22194c3290ee5 0x2032605c62508c6 0x1f6a614c84508c6 0x6244b24c5f8f96))) (q (q (w 0x7f4283496586b6 0x11641ff835b0ae2 0x2f545ce41fd88ae 0xa9a5cec0490642) (w 0xc9437f4bd584d6 0x31f611d82188dff 0x4ec4a6804f0b45 0x32ee0ae87249973)) (q (w 0x284e1368a131461 0xf9265ec1630de1 0x32fe0298bb39766 0x330613580b91451) (w 0x2ac4be8a271611 0x330e0b2893c944f 0x1d5c3ba80ef1781 0x299a662c157029a)))) (q (q (q (w 0x20415a4a67809e 0x2bc5338b86998f 0x14405a89f6970f 0x258c37f83ed0f36) (w 0x13c0b646ff864a 0x4ec09a831b12c7 0x9ac05a80f905f2 0x33240848b9a9993)) (q (w 0x1bfc1938b9b84b6 0x26f407689968dff 0x92c05a81f1129a 0x2d540c4822d045e) (w 0xfb43e48b3306b6 0xb345bf842f009e 0xc843e985150e4a 0x22e45c3832704b6))) (q (q (w 0x10be37f832704b6 0x96c1908b8702b5 0x3b43a24b33864e 0x4f465d81571782) (w 0xc9c12d8b33085e 0x10be19086ff1172 0xc941938b9b0f51 0xc8421786ff8fae)) (q (w 0xfec16686f6885f 0x16ca45cc8bb110e 0xc045c08b338a92 0x1ba436185850942) (w 0x8ec456885d116a 0x2af4652876696ab 0x5a44f3806b005a 0x128404880b500f6)))))))) (q (q (q (q (q (q (q (w 0xb640e4806c957b 0x4ec156816917f2 0x8640c483ed157a 0x2694322802f111a) (w 0xc6c45c833d1286 0xbe40f481cf0602 0x330436c82ff0d66 0x10bc044823b04d6)) (q (w 0x1c6c44f872c82d3 0x329c3b841c98e3a 0x7260e482cd110e 0x1c7438d84bf0e59) (w 0xb66397871f0e4e 0xb344438c8b0ee1 0x3cc07c81c905b2 0x2240b48cc101fe))) (q (q (w 0x24241ac4169885e 0x330446541c986de 0xc6c604416982d2 0x574644871b05b3) (w 0x5a60b4813d02ae 0x8ec13586e705f1 0x5a651381688dcf 0x11ca45cc0b30149)) (q (w 0x1b0424d49a58636 0x292652484a111ca 0x1cda30ac6150679 0xc0418d8a49144e) (w 0x289e0b4842f08e6 0x3cc07c8cab0ee9 0x10bc0448a2701fe 0x33146434a2782d2)))) (q (q (q (w 0x5a60b48a27027a 0x205a513c8711871 0x29263e987711502 0x136455ec5c718a5) (w 0x13cc5d24b7f88e2 0x214c42a82cb058e 0x284432f8b8107e6 0x241c61c86450d86)) (q (w 0x11a42368515115a 0x2b2c62a4b5596aa 0x12dc4388942970f 0x314c6224b9b8942) (w 0x171c00285e3014e 0xcac021803d16fe 0x22841de86910ba2 0x2dfe0748a81115a))) (q (q (w 0x3324a4c0b31291 0x2225d2c08502ce 0x32f445d4b5596aa 0x2fe45bf877097f3) (w 0x20843f3878b052a 0x289e51388170fa6 0x44c16681670e65 0xc0443888bb0cbe)) (q (w 0x1d44568c390c8a 0x2dfe11d8b9b0936 0x118c43789490149 0x2d545138b7f08ba) (w 0x2526217808902d2 0x3154089831d030d 0x5400b8a279596 0x2ac5d28b55810a))))) (q (q (q (q (w 0x32245cf876f0e7a 0x4f44c782b70de2 0x1bc43b884d70a2a 0x252409e8157029a) (w 0x115c0524949885e 0x28a25bfc45d08c6 0x25245cdc07d00ee 0xc14602870e9293)) (q (w 0x320c53f82eb04f2 0x20a43f5878f107a 0x1f5c07485b70ba6 0x1cdc16682d68e1f) (w 0x1bc465e81610e2a 0x22d41ff8b7e97f3 0x2fe43ab88e50ad6 0x22b432287d7016a))) (q (q (w 0x301640d88a10d12 0x166c140837f1775 0xffc63d8b7f0a36 0x19a455f848f0946) (w 0xef438786d10a56 0x244021803d11ba 0x3254540867501d2 0x1e3c40d8c050eea)) (q (w 0x1b5c3eb88290fd6 0x228434485d1115a 0x1cda334c9071422 0xf1c6008a0d02ca) (w 0x1bc45fc8757060e 0x2dca387c8ad0c8a 0x1ff451d883d1906 0x210c222843906b6)))) (q (q (q (w 0xffc20d841f014a 0x128424e849b072e 0x2284340866d116a 0x22e420d8b7e8873) (w 0x10e423188731852 0x1f5c334870f0eea 0x3ec07688e48873 0x158c22280a68cd3)) (q (w 0x166c1408501059a 0xd2428d837f131e 0x1b4433785e307fa 0xf446e85b9000a) (w 0x49401b80490086 0xf0c334877514ca 0x1b5c2e886811422 0x22b44508907116a))) (q (q (w 0x2dfc06c87eb0f1e 0xa5421c807700fe 0x20dc0b4842f0112 0x2ebc3ba41699292) (w 0x4f40ab814d0eae 0x5a64a481690503 0x128c1a4c5d7126d 0x22d41fd804d07ee)) (q (w 0x8045be443987da 0x196449485c90dd2 0x217416582c7085a 0x145442988551952) (w 0x31244838a110d86 0x29222b1c8ad0dae 0x205c19584390012 0x158c3f387d30ee2)))))) (q (q (q (q (q (w 0x22d462483f307ee 0x22842e888ad0dae 0x19be60984288873 0xd261fb83490099) (w 0x22d41f983f70ac5 0x1c3e207857e8ac7 0x2f424a4c0b91611 0xc6419d8187056e)) (q (w 0x11cc45c86b30602 0x2eee395880704d6 0xc0419d82b717a9 0x118c2388bbb08e6) (w 0x2eee45686450ac6 0x191412083f70b55 0x16ae45686e9116a 0x21bc40482d117a5))) (q (q (w 0x1d4c0d685ab08c6 0xc0418d8319030e 0x208c13584730d66 0x2eec3c587e71042) (w 0x11644b28cc6835b 0x118c05280b916fe 0x241c508856308ba 0x94457a887092cb)) (q (w 0x49400f8a9705d6 0x27439982530b8e 0x24dc32c8771012e 0x2441ff8425129a) (w 0xf941ad8449088a 0xfdc45d87f900a6 0x174434085d307e6 0x22842db88b507da)))) (q (q (q (w 0x20843f3878b014a 0xb344624bbb8fa6 0x177c54b80a70ace 0x123c49b801f1406) (w 0x407584a30cea 0x1f9c21c88171492 0x174445a87d31042 0xfdc1f988a10d12)) (q (w 0x106c4f040018ee2 0xf941cb836f0002 0x1fe4029894d07c6 0x208c10883ed1176) (w 0xa545dd80b9087e 0xc0431087108003 0xcec59d8753048e 0xadc167856b067e))) (q (q (w 0xa9c40b86450d12 0x106c45688a1033a 0x331c1ff80750102 0x21bc05280b316fe) (w 0x25943e9800108c6 0x60b4842f035a 0x7ac0d6c26b05fd 0xe5c467867a8873)) (q (w 0x177c053462187c6 0x2d7453289370012 0x20143a58769077a 0x115c45085d11006) (w 0x118c238846908da 0x2844429856308ba 0x29e14a8515120e 0x115a2b1cc851011))))) (q (q (q (q (w 0x1d4c2538563168e 0x3cc07c80a7102e 0x1fc03b80d901fe 0x2972053c001085e) (w 0x32fc41c85638a56 0x22ec3fc80530c42 0x1f406c881707da 0x403f807716fe)) (q (w 0x10bc0b489651012 0xf1c12285aa8bbf 0x177c07a875310e2 0x403f807716fe) (w 0x1f4c41087e70f16 0x29e053842f12ca 0x29c15382b70bb9 0x1f403b807f16fe))) (q (q (w 0x1cf2000c001085e 0x1d9a053c157029a 0x12dc24d45ab829a 0x1dbc5c389c08bbf) (w 0xd6c22c8477029a 0x4f40c4819d0a0a 0x322405980a7173e 0x200e0a687708a0b)) (q (w 0x5400b8351144d 0x32a415b8ba501a2 0xd4604280a508c6 0x2ac13185050565) (w 0xace09e86f11912 0x1414404ccc716fd 0xacc15b82cf1952 0x14544838a1106a2)))) (q (q (q (w 0x322405580a7173e 0x1bc4401813d0de2 0x409e8169085e 0x34400c80cc8567) (w 0x67402781550033 0x1c45d782ad0272 0x32a415b807d00ee 0x4159813d08c6)) (q (w 0xde2068c42f02d2 0x2d409c807f00aa 0x2ebc3a94155814a 0x4f40aa80d102ae) (w 0x3460b480010566 0x32a20aac0f3014d 0x1fc5bf88031102 0xacc068807d00ee))) (q (q (w 0x32e2068c001085e 0x22d2159c169016a 0x1dc03f866916fe 0xace068842f0566) (w 0x176c1f583f90099 0x242e385bf0cb2 0x263c182869a809b 0x19141668c011582)) (q (w 0x312c19f4351915a 0x191403183f90dd2 0x2ac1564063915a 0xadc166819d0e6e) (w 0xc5418c8405191a 0x5a4239826b0602 0x2e921fcc0d10eea 0x101464682b7002a))))))) (q (q (q (q (q (q (w 0x31540898301063a 0x1cdc38a808502ce 0x128c048835100c6 0x206c4728a810cea) (w 0x174441487eb0f1e 0x22d41e184a11142 0x13745278124863b 0xec41f2883d005e)) (q (w 0x11141ad83630ffa 0x106c20f880d1086 0x1a9c24d839707fe 0x174445a84a1063a) (w 0x1b2c35a88a10d02 0x841d4431d8dda 0xef424780091216 0x206c54080e90cea))) (q (q (w 0x7f41ff841b09ba 0x2a1c45c884316fe 0x11a423688731852 0x284418e845d08c6) (w 0x241c2e886890d96 0x20a43c788a10dda 0xc41fe41fd8fae 0x223c5908358863b)) (q (w 0xfe40fe43a98dde 0xacc3ba8837085e 0x115c61441fd81a2 0x239445a43f988ba) (w 0x210a1fec0f301fe 0x123c2038cbf0ac6 0x13401f80210ffa 0x1fac3c78211101a)))) (q (q (q (w 0x206c1de8a651052 0x22842e881250d12 0xea40658ae6809b 0x2f4c1bc845707c6) (w 0x1cdc38a8167009a 0x4941a8802f00c6 0xef445a85d10946 0x1e3c40d81011142)) (q (w 0x1dd441588290fd6 0x1f5c03e80d90566 0x1dc03f83f907fa 0x10bc0b4883703fa) (w 0x24635404d81a2 0x7d4092806382f2 0x16ec2e882c70596 0x228453283c7080a))) (q (q (w 0x13407a8757060e 0x1fc1fc83fd0fae 0x1fac3c7842f00ee 0x34415987751052) (w 0x34414081fd01b2 0x1eb419286e6809b 0x26bc5f440d1908a 0x1af40bc82190a32)) (q (w 0xef401e88dd0c86 0x32f43bc80e90656 0x1fbc3c983fb0e32 0x174445686c31062) (w 0xc142db861f1142 0xf1c3ad8c390606 0x1eb411d83250fb6 0x210462e8b728203))))) (q (q (q (q (w 0x211c1f688010762 0x12dc3538b4d072e 0xf1c3ad8101103e 0x1f6c3d6823b064a) (w 0x13441d884501a2 0x30dc3598bc881a3 0x200438c8053185e 0x9ac42283ed07f6)) (q (w 0x2f9a080c0d1009a 0x18e41fb842304ee 0x15ac19d88b5077a 0xc1c25383c701c6) (w 0x228434488ad0c8a 0xfec1a441698642 0xa0618285c883fb 0x211a159c4b70eb5))) (q (q (w 0xffc203808304de 0x2141f18397091e 0xcac048873b005e 0x1de443c848501d2) (w 0x174440880d116e2 0x1d6c19088a10d12 0x4043ed881f02d2 0x1e4c3f78831108a)) (q (w 0x134422884f009a 0x222458788468693 0x21044d4835b0312 0x14c4de83e509ce) (w 0x22b434884c10e32 0xd463ed83211076 0xf941ad8a5f0889 0xfec269871900a6)))) (q (q (q (w 0x204406883510942 0x1f6c19088a10d02 0xd2402688450202 0xd260268845109e) (w 0x1a2445a8a950915 0x146428043519142 0xc1418185690b92 0x123c2dd8a970812)) (q (w 0x25c4010801f0ce6 0xfdc0fe8659126e 0x241c50888a10d12 0x241a884a30642) (w 0x2a041de85d10656 0x20c43f787931142 0x3a405c843f0642 0x116c1b789e083fb))) (q (q (w 0x1de40fe881f0836 0x84441983d516e2 0xd2442788450172 0x20ec06881010fb6) (w 0xd42068c04d108a 0x1de2080ca650122 0x40608083510176 0x101431c8091148d)) (q (w 0xc1c3bc832114ca 0x20421a4c7db0eb6 0x129c08083518882 0x1de43ad881f064e) (w 0x36407c80f301fe 0x972080c0d1009a 0x16ec54b84070606 0x171c010801f091e)))))) (q (q (q (q (q (w 0x128c32b86590c4e 0x21e41a8832b013a 0x1a243ad80ed0ef2 0x5a41de83f70ba2) (w 0x1fbc3c988111142 0x1f6c19080d91062 0x129c575425d903e 0x3b415b875b060e)) (q (w 0x3421a8c32115ee 0x8440fe43a99736 0xf541a887790752 0x97422b837908ba) (w 0x20ec4228295103e 0x1f6c068807f00ee 0xd220fec04d0202 0x4040fe80fb01ea))) (q (q (w 0x34606880d9009a 0x5343ad8baf0ef1 0x134068813d02ae 0x3460b08bc0809b) (w 0x40619286e505ad 0x7f60b981750ae1 0x90a12ec40713dd 0x20455b42438596)) (q (w 0xe2c1c780d28693 0xe3e03f8b7e86a3 0x160a1d4c2b70809 0x1bda1fcc07d00fe) (w 0x2f321fec15f02ba 0x5343b7442f89ba 0x121605c8be48883 0x18ec19d8a4705d1)))) (q (q (q (w 0x514394448b8c96 0x14162c7870e8983 0x158e137841d0b05 0x3fc2b5c26b0db1) (w 0x176e05c8b668b1f 0x18ee32f823b121d 0x157a339c41b13cd 0x2ae409846758476)) (q (w 0x1b96618892c8d4f 0x299a373c19310ed 0x1b9c41b470f8162 0x2dc5a046e78f82) (w 0x1c540ac87368f5b 0x175620f85d49047 0x2492373c6e70f51 0x17bc3b948398036))) (q (q (w 0x2e622f7c76b0ece 0x5343b54853829a 0x22060a6877290e3 0x1cd2429c8530b55) (w 0xfb464348ad82ba 0x2fbc04a88669173 0x186c10f48678036 0x48a30dc01b0326)) (q (w 0x33a45dc01b123a 0x1d32485c085015a 0x8ec19c490f82ae 0x24b60ab8756924b) (w 0x6c45a8c7107da 0x25c64d8833e92cb 0x186a4d7c32517d9 0x64c38049ef8092))))) (q (q (q (q (w 0x9c436c4a278e22 0x11561ff84549493 0x2c4252fc02703dd 0x3bc4c24a9581e6) (w 0xbf60e782fc956f 0x1b7255cc39f1831 0x2ae41ee4aeb81e6 0x6c0264ab98036)) (q (w 0xcec1808604809b 0x28be15f8a2e9643 0x1f025a0c1490a75 0x1dd25a3c8370326) (w 0x27be41b87c113de 0x30ca5aec2850c7d 0x1d5248ec01b123a 0x5343bc4b6782ae))) (q (q (w 0x2e6e0a68760970f 0x102a5ddc31b15d5 0x258c09d440b8036 0x6c4ff4963826a) (w 0x2f0605c82b493ff 0x49a091c01b0245 0x6c22241278036 0x136600d84d8888b)) (q (w 0x4a2092c01b0249 0x6c24641298036 0x112600d8448891b 0x111a225c01b0895) (w 0x6c24744478036 0xf7600d83dc891f 0x229247bc01b11ed 0x6c4bb48a58036)))) (q (q (q (w 0x259e00d896692ef 0x250a45ac01b1169 0x6c52a49438036 0x2a8600d8aa094ab) (w 0x2312551c01b1545 0x6c2db48c58036 0x241e00d89068b6f 0x2282376c01b0dd9)) (q (w 0x6c54848a18036 0x2a5e00d8a969523 0x22a2532c01b14c9 0x6c04448a98036) (w 0x29f600d8a7c8113 0x2162489c01b1225 0x6c44448598036 0x2c1e00d8b069113))) (q (q (w 0x21722e5c01b0b95 0x6c4b4485d8036 0x18e600d863892d3 0x1e9a127c01b049d) (w 0x6c37447a78036 0x2dce00d8b728dd3 0x31124cac01b1329 0x6c4954bd18036)) (q (w 0x2fa600d8c0e9257 0x16ea1dec01b0779 0x6c64945bb8036 0xf1e00d83c697db) (w 0x30e25f7c01b1869 0x6c6314bf98036 0x164e00d8592980b 0x23aa604c01b1951))))))))) (q (q (q (q (q (q (q (q (w 0x6c4c748eb8036 0x303e00d8c96931f 0x40255dc01b1575 0x6c00041018036) (w 0x177600d85dc8003 0x30ca540c01b1501 0x6c0b44c138036 0x6e00d868282d3)) (q (w 0x2282341c0d9091d 0x1a244504c1998a2 0x30c61158088985f 0x1d82619c6810891) (w 0x222372ca890dca 0x24842254a89845a 0xe601c81269243 0x30d6235846f0cb1))) (q (q (w 0xcec15b8c1b0111 0x3740924c39935e 0x312e2128650988b 0x2daa628c1b10431) (w 0x86c011800f0362 0x187c0938125043a 0x296a5b5c27d0bf2 0x1b041bc4c538836)) (q (w 0x3bc0b1813498c7 0x212e0ec884a98d7 0x2be25e1c1b91785 0x2dac19e4c5198a2) (w 0x31325b5c64d067e 0x4d2626c64d0c3e 0xc0c19c4c7b81da 0x75c2e281790572)))) (q (q (q (w 0x86c0c5819103a2 0xc8c326861f043a 0x55c63d8758990b 0x2a409e814d0eee) (w 0x5340ae87770e72 0x322e2e888a098f7 0xc043dacbfb0f69 0x30fe1678c3e9927)) (q (w 0x2fe2145c28b0b65 0x8c43744bf9864a 0x325e0ec8a96992b 0x28ea652c1630eb1) (w 0x8f442f4ca78716 0x4d211ec11b17ee 0x2f8a42fc13b13f2 0x1ec1da49f984d6))) (q (q (w 0x68c2884be381fe 0x102e203840a9953 0x123a655c681098d 0x1a142474cbf880e) (w 0x331612c87d68d0b 0xcaa11fc23f0b91 0x241a342c0e90d0a 0x5144334cc98d9a)) (q (w 0x332e0f58b2090cf 0x2902615c1e71855 0x1a042254a41828a 0x333e04f8a64999b) (w 0x16da2b7c56f0dd9 0x28945484a6d94da 0x33464328122944b 0x1ba441c8830249))))) (q (q (q (q (w 0x297c17d406f8386 0x334e35b8a9094bf 0x139a66ac1a9044d 0xeac5af4cd7937a) (w 0x28ea5afc3e307ca 0x9e42e14cd986e2 0x1ab60db86ac8b87 0x28923c2c2970f09)) (q (w 0x26c06d4a25873e 0x61a06dc125024e 0x123a66dc3170626 0x1efc66ec407073e) (w 0x1dda66fc7b70f66 0x1d9c3b5877319ba 0x87c389889099bb 0x843284713843a))) (q (q (w 0xef442c8abf0846 0x174409280090d12 0xe1406e8a651142 0x7544cd4423916a) (w 0x494175801f0012 0x241445085d114ca 0x1962328c3210dda 0x228242cc45f08c2)) (q (w 0x30ce1b188919866 0x1c0fd82831335 0x31c19f80c5036a 0x248c2224007824e) (w 0x138c0ca8506818b 0x65626e8836818f 0x46c5fa813f0d2d 0xa0e0d1804c836b)))) (q (q (q (w 0x338618a83191919 0x89c5ba820b1919 0xb446464ce3851a 0xa0c5844ce5859e) (w 0x1e003833a99cf 0x742f285d10c8a 0x22944508bfb14ca 0x1fac3ba8bf5028a)) (q (w 0x119c2f2c8290f1e 0x21145e080b5101a 0xaa415582b70122 0x2f06672873719ce) (w 0xbda668ccd10675 0xaa45e081e519c6 0x290a154cce70556 0x2c040d1807b09ce))) (q (q (w 0xb342f24a4383d6 0x2f5439b880d08ce 0x2d442280910156 0x1bb2154cce70552) (w 0x1a0445045e597ea 0x14e2671c4451783 0x313c3b54cd399a6 0x1f6a673c4c70892)) (q (w 0x2fd46014ce9857e 0x33b609f875a99d7 0x33be40d80e90fad 0x2a5a552caa50b6d) (w 0x14cc3f44cf184b2 0x24a2679c343068e 0x14c4ab49298606 0x20fc0ec899499eb)))))) (q (q (q (q (q (w 0x1e740924cf78fb2 0x26c15c82bb060a 0x229460186e90bf2 0xc0c2e0479d8b6e) (w 0x33e6090852d05d2 0x299455082531845 0x16dc2e9852519f2 0xaec01f80451847)) (q (w 0xcf419f879d060a 0xcea3cecbfb0c8a 0x6bc0d9829f05ba 0xc8404a8a8099f3) (w 0x2f8625b8be099f7 0x23525c4c1671711 0x33f60f5822b0376 0x43a64ec31b1939))) (q (q (w 0xc6c4884cff81e6 0x340602483dc9223 0x2a26118823b1511 0x248604f89210ae5) (w 0x111a681c3010dd1 0x241c48f88b5073a 0x341619288a0873b 0x31ec4218bf90f55)) (q (w 0x342611d87fc9a0f 0x292685c0490ee1 0x7ac2a14d0d86ea 0xcae645832a9a1f) (w 0x2f0e2af83871785 0x34460de8993030d 0x1194689c0990891 0x23f403b81389a2b)))) (q (q (q (w 0x2e0c2394d1780aa 0x217a68cc3210f2e 0x984026485f816a 0x1e8c42f8109015e) (w 0xc843cb83190636 0x9863cd8d191706 0x1e523cbc1a11611 0x986191825b04c2)) (q (w 0x292c12d479b864a 0x2d412d47a38646 0x3b44a6485f8f46 0x5b40848bca9707) (w 0x217c02a81391706 0x5b63cd825b0f46 0x1f4586812f1965 0x27dc07d87450f9a))) (q (q (w 0x4f41cb80d90642 0x285c02a894d0272 0x15409c816314ce 0x1e6c12d816d016a) (w 0x3e43e4416d8f46 0x4ec0b6825b0642 0x2cac3cd485f84b6 0xad40b683210f92)) (q (w 0x1f2442f80f904d6 0x1e8c12d832102da 0x5b612d87a3016a 0x5b60b6811b17e9) (w 0x116a3cdc3ff0889 0x1e8e1ba841d0172 0x4ac5f88d110569 0x2c44519820504da))))) (q (q (q (q (w 0x2a4242fc9e300fe 0x139437149f79192 0x9b44978a6f13c6 0x4fc60149e38556) (w 0x3cc07c87490ece 0x24bc044823b1492 0x29be3fe816d04da 0x7a457d820f129d)) (q (w 0x278c148818714de 0xadc15581bd009a 0x13043b342ab8fee 0x8ec30a80b5119a) (w 0x27e40e78a430112 0x6243fe816d0602 0x21f413682ab0562 0xaae13682ab0562))) (q (q (w 0x1fc40a284671231 0x217c05c87670b0a 0xc043fb816d016a 0xb44394880110fa) (w 0xa344fc82051272 0x28c458082b710fa 0x2f6449f42ab8556 0x9b451982051a22)) (q (w 0x15f2146c28d037a 0x217a260c26d0b52 0x1dd230ac4f70b52 0x174405381250c76) (w 0xadc017821f0c3a 0x224509850907ca 0x23041be80d9039e 0x185458888e3152a)))) (q (q (q (w 0x13dc42f829117b2 0xad415881bd0312 0xfe4588437d84da 0x13021bec37d0982) (w 0xaac1be887d0c2a 0xa3458842ab82da 0x9b613682b1056a 0x8261048b770aa9)) (q (w 0x2782146c46309b1 0x1e6a1a7c34f081a 0x59409a437d86c6 0x106465084e68983) (w 0x8ec641450996d2 0x18562ef80a68aab 0x2223f8c31b15e1 0xb3c131426184c2))) (q (q (w 0x217e1988c1284c7 0x235a48cc0ed1979 0xc9c52048d7865a 0x24fe1908c449273) (w 0x1a5a433c32310cd 0xc9463e46978642 0xd3e1ab834e93c7 0x23aa1e3c321078d)) (q (w 0xc8454048eb8662 0x22ee19788ba93f3 0x1ab225ac1710969 0xc9431d46ad89e2) (w 0x284e02a8bb48c77 0x2472519c32117a1 0x96c2f7491d865e 0x17be1a28c4a84b7))))))) (q (q (q (q (q (q (w 0x339a06dc32f01b5 0xd1463c432f887e 0x212e0fc884a9483 0x122a25fc331097d) (w 0xc9c5b5448b8642 0x290e1928c4c864f 0x108a0b4c15702d1 0xcb430d44238642)) (q (w 0x29be05c8c628c37 0x2924f7cbf713dd 0xd6c2254a818cc2 0xc545ec4af187ca) (w 0xafc3b04afb8632 0x240e481828c9603 0x255a586cbe90de9 0x16144624b2b805e))) (q (q (w 0xee01d871496d7 0x2e0e39282cd0fb5 0x2d6a5dac2c31189 0x1f225e5cb2f038e) (w 0x2f463b387f301d2 0x160a5ecccef07da 0x97a5f8c41d04e2 0x2c043bc4bf784ee)) (q (w 0x311667487ae9827 0x312e3e082bf1089 0x108a626cc6f07da 0x1a544504423894e) (w 0x91c37d4bed97da 0x2b45d24c638eea 0x242e447890a98f3 0x31f63ba80490ff9)))) (q (q (q (w 0x1112650c0ad0105 0x28442834cb386c6 0xbc30d4cbd920e 0x323e64787fc99cf) (w 0x33a63de809f0ee1 0x200245cc8b909b1 0x34661f687f916fa 0x12d268dc84d0dd1)) (q (w 0xba4173802303ea 0x1c741668778896b 0x41e1c281069a3b 0x92e125824d1381) (w 0x1cc1778b750199 0x14c12d438580f2 0x1dac0368769080e 0x128425b84bb111e))) (q (q (w 0x2eec23e80cf0eee 0x2f743b7808510fa 0x5412580a70636 0x92e0be813d1912) (w 0x26d212dc08519fd 0x92c0538c6d184e 0x10743d18b968497 0x9c452844bb84de)) (q (w 0x1efc4e288408ed3 0x35414780ce8edf 0x37c5988744819f 0x25b64b687cd051f) (w 0x1fea4dac3070e91 0x7642dd49c183b2 0x2cc662b87b6938b 0x283438a8149064d))))) (q (q (q (q (w 0x2e5e3c788290fd6 0x309e3ba813f0ead 0x140262bc09f0f89 0x41c26c4ba39746) (w 0x191434889010676 0xc842f888630bd6 0x57c38c45eb860e 0x1d6c0b187189203)) (q (w 0x33fe166871a98db 0xaec54d89150b81 0x10430d49158572 0x1dc4974d1f83ae) (w 0x13941fc4d2184de 0x103c23a84569a47 0x1cec4d58ad088eb 0x1c6e0ab871a9a4b))) (q (q (w 0x349e3ea84dd0fa5 0x235a21bc4370f7d 0x329c1ac4d2983b2 0x19b41ee4b1b9636) (w 0x34b63358a909a57 0x492697c61303c5 0x6245524c8b9916 0x34c628a8c7e954b)) (q (w 0x1dd24a1c1571285 0xd62699c7150292 0x14da58fcb1f1722 0x3a42474b918ab6) (w 0x34de66485709a6b 0xf0410085fd074d 0xdc19345fd89e6 0x2f5c4024d398472)))) (q (q (q (w 0x13d42778813105a 0x2f5e2318444900b 0xde38a80370ee9 0x16da69dc84d1805) (w 0x3fc0d64d399a72 0x1e5e3cb84e8835b 0x1c6a69ecc850b6d 0x34fe09e815d127a)) (q (w 0x30c6118823b1861 0x24826a0c23b1805 0x2ffa6a1c35b005e 0x29a6a2c2b70692) (w 0x2eda6a3c13d026a 0x14a26a4c50d0396 0x6a21cac395039a 0x15ca6a5c1bf009a))) (q (q (w 0x17e431a833f161a 0x118c4c74b0d8c9a 0x23440534d4d8a2a 0x17743ad4d4f827a) (w 0x107446d845a9aa3 0x2fd4097899091b7 0x2db63878b6c825f 0xa3c18183bd17cd)) (q (w 0x300c18082f90e8a 0x1d045b6873d14da 0x1d3c6a2812f1a82 0x1d3403f87470e7e) (w 0x2dfc54687570836 0x11a423680a5015a 0x11743ad84631312 0x115c03f8d46825f)))))) (q (q (q (q (q (w 0x4be097845d015a 0x1d6c09784630e95 0x3444584412f9312 0x2d44bd8a1f01f2) (w 0x1d143a8899117ea 0x25f44c8428f8642 0xc843a2828f0212 0xa3e05a89628213)) (q (w 0x1f43a5c92f0099 0xa3e05a828f1323 0x2ea24c8c0b51321 0xa3c5338991129a) (w 0x35043ab428f816a 0x5945bd49918212 0x4d409e899119fe 0x2bda50fc0b50eb6))) (q (q (w 0xa3c3a08a1f056e 0x187c61d821c943f 0x42451581890b6e 0x264409e8139005e) (w 0x2d41478741143e 0x34fc69e8744851f 0x8ec6a08d4f005e 0x1d1c39f874f0eae)) (q (w 0xa3c5ff87430212 0x4f42448c64943f 0x1d5a244ca1f0e82 0x4bc3ad84890bba) (w 0xa3e1478bff0212 0x1d5c084812f1aa1 0x12264f4804c825f 0xadc67f8bff0156)))) (q (q (q (w 0x16da097c75b025e 0x1d5c11d8a1f9486 0x32bc0f9817911ba 0x98c055804d0262) (w 0x4243a3873f0e9e 0x33fc15b828f0e7a 0x2ffc3ad82cb058e 0x1d044c8812f0e82)) (q (w 0x34341f24109825e 0xa3c0538108825f 0x4c602a89568213 0x1e32147c02f139d) (w 0x1cf60b88175179a 0x200239fc04f0455 0x8c42fb874187de 0x1de40e7873e8bef))) (q (q (w 0xc8409e86e88e7f 0x1c6439f8231092e 0x1de43ed82e101b2 0x2a439d473f98ba) (w 0xc843748a9302b2 0x73c3bc873f0bee 0x1f6c17080d918ba 0x1cfe18d88e28bef)) (q (w 0x238e0b881750a69 0x4ec02a804f07e1 0x341c19187c3016a 0xc843ec82f90602) (w 0x9ac3e143f197ea 0xfc419087d90646 0x1f6407c8bf487e3 0xfc642183f10642))))) (q (q (q (q (w 0x2a4445286b71339 0x22d42518a7a9323 0x300a4cec3e9186a 0x210a164c2350592) (w 0x31ec3d583f11a82 0x273c1668846939f 0x297c08a49cf8e72 0x35a08ac16701ee)) (q (w 0x5c22e80670216 0x45425084b1116a 0x266a033c167137a 0x26f42c7410b8576) (w 0x1d64187810b0f86 0xadc4e7882f00ce 0x35045fc827d0602 0x1ffc021803d005e))) (q (q (w 0xfc42db83270092 0x1e4463d823b0fda 0x266a033c7ab105a 0xc144de8cf70362) (w 0x2fe413e80670fb2 0x10c01e802f1a82 0x16dc19380490ffe 0x31ec11d87ed07e2)) (q (w 0x19e3d5882d0f22 0xf8c1cb8abd157d 0xfcc45086890fb2 0x1ffc021803d005e) (w 0xfc42db83270092 0x1e4463d823b0fda 0x1aea08ac7ab105a 0x171430981790362)))) (q (q (q (w 0x163e548890d0a56 0x8642af85310919 0x6c40dc84a701be 0x163c41f81790622) (w 0x243436388a10d12 0x35045fc827d1522 0x16dc1938043007a 0x31ec11d87ed07e2)) (q (w 0x19043d5882d0f22 0x35a08ac11505b6 0x22d400b845d010a 0xa421084a306b2) (w 0x59c1fb806b0cb2 0x1fb40f9830f0eb2 0x2fe44e7882f105a 0x1eac6a082b707e6))) (q (q (w 0x207408a8c7b07e2 0x2374021803d0b8e 0x16dc193802f00ce 0x31ec11d87ed07e2) (w 0x210c3c887ab105a 0x1fb43c88d3880cf 0x31ec3d583f1105a 0x2742033c0670e2e)) (q (w 0x19c3bb89cf02ca 0xe242cc8a00822b 0x24f44b043118372 0x1ddc4e78165022a) (w 0x210a033cd0700ce 0x19e033871707f6 0x19ba08ac2bd1805 0xe2641687910666)))))))) (q (q (q (q (q (q (q (w 0x2942298c3c50a99 0x163e033807901f2 0x19c1f88bcf1121 0x2dc4078b930122) (w 0x329424b45998152 0xfbc40e8717094e 0x16643ff8be3116a 0x3e405b880f1726)) (q (w 0x19c1f880a90b1e 0x173c17a458f98f6 0xbc115823100f2 0x2994452864501b2) (w 0x24403383f117f6 0xe5c5c8884285eb 0x1d6406f881d093e 0x272c180831b0dd2))) (q (q (w 0x1ec5488a650d6e 0x20fc04883f100ee 0x163c3bb82f5039e 0x1e429742f598f6) (w 0x29b217ac06705ea 0xb0c151452f857a 0x119e2338d128b1f 0x17e4118828f0249)) (q (w 0x30fa147c5b70dd2 0xa1c497459985a2 0x93c4bd87c28b9f 0xfc460182b7108e) (w 0x111a17ac2f518f6 0x27e440784ad084a 0x1344f480910166 0x5e465b865b0eee)))) (q (q (q (w 0xb3416587c30e72 0xc1c1828847049e 0xf0c17a87d912c2 0x19c4168791116a) (w 0x1ba413e8907123e 0x31ec1f88c03056e 0x118c059880e85eb 0x134c63d83f114f2)) (q (w 0x122417a8847095b 0xfc460182b700ce 0x93c42342f598f6 0xbd663d82f50f86) (w 0x210a320cc1b0099 0x1ce4238865b8bba 0x190415b89c90b32 0x211c63d806707e2))) (q (q (w 0x19be1c386ac8b33 0x331c5bf85a10bba 0x1c5e02684ff0346 0xc0c38b84ad0cb5) (w 0x19c3c8833b03f6 0x1914483887b18f6 0x1f6417a83f117f6 0x12b415b8640895b)) (q (w 0x19e42380670b32 0x157433e855d0711 0x1f0c15f833b1086 0x241c43d8c7b00ce) (w 0xbd41f88bfb0c8a 0x6ec2874067908e 0x82c33c42f5838e 0x29b416f8aa08713))))) (q (q (q (q (w 0x15450e43f194ca 0x16662ca8a6c895b 0x89c157838905ed 0xe5c52742af8346) (w 0x177c25b83ff093a 0x16e435c438981b2 0x340ff85590a9e 0x2e9c10f89950042)) (q (w 0x2a4446485b70c3e 0x190626e8cd30782 0x30ca32dca3500cd 0x1354246467d89ae) (w 0x1ce648a89b68e2f 0x1d6625184a5126d 0xf741cf80c70b01 0xfa449b8601008e))) (q (q (w 0xc9454888c907d6 0x31e1b18401080e 0x32ec04883210cf9 0x125c02780ef0272) (w 0x4f41fe8c890e36 0x341433680c68b03 0x1c9c38f85810e42 0x27f439540c78e5e)) (q (w 0x4f4644871b018e 0x32244fe871a818f 0xcdc2dd4581827a 0x1040eb80eb190a) (w 0x292413889548083 0x8440208cbb01de 0x322439787270e3e 0x1c8407684968083)))) (q (q (q (w 0xd941f489230082 0x4f4397871f06ba 0x101c03383ff1912 0x135400e848c8083) (w 0x3121b2c3a107ba 0xfac1f484d715b2 0x2b6c2d2857a8743 0xe841cb839f0e6a)) (q (w 0x1a04344804106ca 0x277c2db88a10cda 0x1c6c397871f0e46 0x31c39983ff07fa) (w 0x1604395840700ce 0x1a0426b84468083 0x4d439580911142 0x4f45d789df13fa))) (q (q (w 0x10464480ed1912 0x4f4644871b175e 0x1ca40768b188083 0xff4644871b0082) (w 0x4d403d85de8083 0x4f4020872d01e2 0x19a063cc890e36 0x52c38c436596d2)) (q (w 0x282416a414b8ef2 0x1cdc04c87c085ab 0xfec37c84d88743 0x1bd40d9821c8b03) (w 0x24342f985cd0316 0x160c03345a58bea 0x19f6366880a8b07 0x2104444807f154d)))))) (q (q (q (q (q (w 0x29c60146f983d6 0x8c45ea80f3056e 0x25240c486f90456 0xf540b682ab00ce) (w 0x1be65a8883b01f2 0x21fc0a584a71169 0xf540b6845708ba 0x19c26e8cd3072e)) (q (w 0x7ac42084e717e2 0x20ec1ea816d039e 0x1d6c03b807f01f2 0x2d4407f881f01e6) (w 0x1814180828e8e37 0xa3e3bc83d502da 0xf941db86f906f5 0x1744092802f11da))) (q (q (w 0x5b406c828f1142 0x1de407f807707aa 0x1de467684ff01f2 0x1f12147c0f301f2) (w 0x2d444978811199e 0x1de4676828f1076 0x1dc03e80f901e6 0xa3e1ea816d01b2)) (q (w 0xbc02a81270ef1 0x1de21bdc3d502da 0x5b40178055114a 0x325411546f987aa) (w 0xf540b683010df2 0x181237cc28f05f6 0x8c41ea816d1a06 0x1543bc82270292)))) (q (q (q (w 0x1c7e4f680530e32 0x207c60c831b0eb5 0x34c09e888f147e 0x254408873b070a) (w 0xf540b68833013e 0x1cea069c0730102 0xdec09e8143019a 0x34c15286330ba2)) (q (w 0xbfc128807900e6 0x2dd41ea816d0c0a 0x1c6402a8779005e 0xa3c0df818900a6) (w 0x1c7c0ce87c513da 0x1be404f881081a7 0x1de466a8ced14b6 0x1f144a6820b062e))) (q (q (w 0x9ac03c80811792 0xa3c30282ff158e 0x93456240d381a6 0x34c1bc414396b6) (w 0x20403c825d1022 0x1b3457980671076 0x207a0cec251120e 0x204420819d076a)) (q (w 0x16c4339419d81a6 0xbc1ee83631022 0xe5c1078bc919fa 0x6745bc83b31a1e) (w 0x20ec40088a10cda 0x99c57984e901a6 0x9ac3e283230c0a 0xc645e4419d85fe))))) (q (q (q (q (w 0x4ea105cac705f6 0x7ac105428f809e 0xdec0a1819c86f7 0x50e0f580d31002) (w 0x22842e88ced0249 0x1de406c802f01e6 0x3e45fa814301f2 0x89458441438286)) (q (w 0x9ac05a892f033a 0x2fd407c83230f8a 0x1c6402a874086f7 0x3646454385809e) (w 0x18ce57980668b63 0x21f2339ca0500cd 0x107422d857f0b52 0x16a436e46f984e2))) (q (q (w 0x1c7e13883f90afa 0x15fc1ff81491241 0xaac3e2835b0b52 0x2992390c81107aa) (w 0x1b7457580d919da 0x1de4408809f0e42 0xaac3e282710e32 0x139c5f8472187aa)) (q (w 0x50c017872106ea 0x2144029838506f6 0x27c0a488a48e43 0xf543bc82ab0f8a) (w 0xbc39086f91022 0x14c38c838506f6 0xb3c0c346f990a2 0x1cec13582ad05a2)))) (q (q (q (w 0x20cc04f80970f8a 0x33b406d42ad8122 0x145c04286590eb6 0xffc21388450106) (w 0x140414e85710ada 0x1fbc017835b0a0e 0x1cec04887931062 0x1f1438d83e1012a)) (q (w 0x241c3668a111292 0xf041cb88a10ba2 0x334c54886b70a6a 0x20ec1bd806709ba) (w 0x794156881110d2 0x13ac11283850ef2 0x73c0a188410df2 0x49206dc85101a6))) (q (q (w 0x127c40f84870292 0x36c12880810ae2 0x334c36685d1072e 0x20ec26e89071142) (w 0xab4408871b10d2 0x1de41bd8841005e 0x8940f281cf070a 0x2144029871901a6)) (q (w 0x50c37c84eb00ce 0x1de40a588a481b7 0xe14428805301b6 0x136206dc02f06f6) (w 0x318c675414396fe 0x309c374414b9826 0x1232156c7d71116 0x72c06b42d187ae))))))) (q (q (q (q (q (w 0x322a06bc3950a52 0x264063437b8092 0x1bec0a286f6870b 0x5640a4871c87af) (w 0x2f1c41e43d787ae 0x1f5c55a87d28a53 0x96415c84b48df3 0xec3fe44b58366)) (q (w 0x1bee4a780668077 0x19a20cc41900cd 0x9a4033426584ca 0x16462c8806684d3) (w 0x19a2bec57d00cd 0x1394033457f8afe 0x9c6138806689cb 0x19a275c56109d5))) (q (q (w 0x2f403345798af2 0x103e2078066817b 0x19a20fc41f00cd 0x1584139441d883a) (w 0x9be137806684e7 0x13a238dca0f00cd 0x28c403344e98ac2 0x1cae52e80668e43)) (q (w 0x19a396cadd00cd 0x2b6c03344b98972 0x1cd642480668e5f 0x19a3a0cb1300cd) (w 0x2cfc0334777950e 0x1dee3bd80668f23 0x19a3d5cb4d00cd 0x1b7403347c396b2)))) (q (q (q (w 0x1f664ad80668dbb 0x19a3f6cae100cd 0xe3403347ff946e 0x203e5f28066871b) (w 0x19a408cbeb00cd 0x2d4c033412b8256 0x20b644d8066903b 0x10c2417c8cd00cd)) (q (w 0x15ec03344318ac2 0x158e2b180668af7 0x19a41fcb0f00cd 0x121403345058a0a) (w 0xfe61fc8066890b 0x19a421caeb00cd 0x2a54033484791a6 0x21a651780669093))) (q (q (w 0x19a3d6c7ad00cd 0x158414545d58baa 0x226e4aa80668517 0x19a466cb0500cd) (w 0x158466e48d39622 0xaae155806691db 0x19a136c26d00cd 0x250403345098a12)) (q (w 0x1e8e3d180669243 0x19a4a0cbbb00cd 0x2fc403344bb8976 0x1cfe39f8066929f) (w 0x19a4aacd2300cd 0x2c7c03348db91b6 0x20162b0880492b7 0x19a2b0c5610f2d))))) (q (q (q (q (w 0x11d403347698ed2 0x1e5e690806688eb 0x19a4b0cbb100cd 0x1c7c0334947928e) (w 0xb940fa833c80cf 0xae414c85c1060a 0xb962e9864d0576 0x25ca38fc88b0fad)) (q (w 0x7644f1488b82ce 0x25ce3e6881b1032 0x32e24bdc0ed18c9 0x21424cdc0b701f2) (w 0x1c3c2d149c9857e 0x2a4426e8196939f 0x5b43fc87fb032f 0x289450a85349403))) (q (q (w 0x207a502ca910d6e 0x24bc6274a0f88c6 0x24d42634a158122 0x24d62538463051a) (w 0x28963ea88890fa5 0x25a2517c515174d 0x25ce0c481a312e6 0x1f543e98c7f0f5d)) (q (w 0xd7e1fb835e9463 0x5740204a358946 0x22d41818a348083 0x2a8251acc0314da) (w 0x1cdc3e082bd04b2 0x292612c8c96946f 0x1d82527c4a11169 0x17743e04a5d9496)))) (q (q (w 0x279253cc9b114bf 0xc3c37449e5869a 0xb2c163835f0b92 0xfdc62187c50bba) (w 0x1ec43be87b90f82 0x1d0c254889508ba 0x1d844bf872294f7 0x29ec09e814102a2)) (q (w 0x5463a184a70f6e 0x5443a181571169 0x3020a8c45d112a 0x1d40894a7b9782) (w 0x2e3418d815101ee 0x1c8c0a38a4f02a2 0x3ac9df08ba 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1035928527730253856),(2,1805979736741068806),(3,239478555724302879372056975248413221087493977796689930),(12,55616786528941771532173456),(13,3394610785512663367712),(27,711647913478316047),(28,86441110967250403264217105),(29,927820695592099855),(32,10201292833),(35,14351922710003631538191),(38,1884343),(49,2028404384168011874736454016098319),(50,53199119357155448965939336),(51,15168135282),(53,6420241644757493858444),(55,6826056503580221866120),(58,542283328332612680709229166623),(67,64382089098023535004270728),(68,11677450286),(82,1753174),(83,10604478497),(94,134704066871402),(96,12618090910408166268950),(98,465522895143708307142464802077541291606022),(99,10200817688),(103,7969808679346279465096),(104,824246153520562329),(105,932347938948333688),(107,8597155625830064529556),(109,102816082419832),(128,30789479956497),(130,113812742332561),(131,3166841946426044110890936057734487742502641690),(132,1277980),(133,2028404385679575018158957764100102),(138,279253416688222233),(142,7626485626920758319577906935300162),(145,10551816850933027127318),(146,10551816850933027127310),(147,10551816850933027094542),(148,10551816850382935736334),(149,16375799922),(150,127008761110703),(151,127007485706326),(152,1040449725315539103),(161,12987453666284765151264),(165,819742003263963166),(168,119309226704950),(169,1441184319573041169),(170,102814941667361),(173,102264782659642),(180,34155844162791870029905949),(182,639039),(187,111234457600773039487164461),(188,14905419600110310195234),(202,1035891143730880611),(203,4243237584543737692202),(204,10847144907794660253702),(205,10847144912192706764806),(206,8486344543255389225080),(210,1040455772025569454),(211,7600842272125008134288),(213,120410684514446),(214,120409074098346),(218,1441184320109928477),(224,1040455770481934478),(228,68916852360328629752225946),(239,19949416053143706691256326),(240,10994736874783114616842),(241,10994736881380184383498),(246,8707921672960638042284),(254,203417369329699),(257,1026919682966642856),(260,130307833036987),(261,842266600082194552),(262,129206173704365),(272,8523413693780991590574),(276,792729752825872427),(283,13577348635934796931113),(286,11142342353119804121105),(287,123616354638624696366809105),(289,11806461176816637050897),(292,2271877479334687806636249575604240),(293,6899870500373311791134),(295,66524144861216),(297,117570471193471488694116358),(301,6936818032816577257612),(302,111829881547431942942285874),(303,34456821090472030252384262),(304,95662746484766),(305,12282405017),(306,100617462112370),(308,12148170866),(310,842273745968218226),(311,12282388594),(312,12550824050),(313,837769598330101875),(314,8412710711340798935190),(319,120410080534685),(320,123616354679162591376637986),(321,12282355879),(324,103916131229846),(325,8707854111269780349043),(326,1585333595462623264),(327,788217356300238993),(339,118209849516210),(340,102816619552880),(341,102816619053134),(342,6862900449930501406768),(343,69823841746828046554751146),(345,121510732693532),(356,279249018171949081),(360,12765561280205808680975),(361,12416630957),(362,581898014901191381109397733520),(363,1441182670238515217),(364,102815075917981),(370,589433529093255469902198100119915325505559),(371,1414163272303001642),(372,1414163272303001626),(373,1414163272302936090),(374,1414162721943142426),(378,127006882013353),(382,846779546229489707),(392,277330306792439746886575341625),(398,831929559200759143003972558859),(403,8782530966338077492384473463119886),(404,747786512751789650465547075598),(405,3357586677029776121870),(407,846816880043695580120248672326),(420,14161477815),(421,14499591248083033849922),(423,120410953392282),(424,7416487435122425118868),(425,129207784546474),(431,34155844131266672168673314),(434,1017933926738837618),(437,12027664488512367419398),(438,12027736546106405347334),(444,1035946125889749142),(445,2914864812663677116442),(446,12618523262569463603279),(450,684594975807381527),(452,7505387888134042091692389652979739),(454,1049459124130234482),(455,85222218473561),(456,195616893917576365164294520846),(457,128649974456375),(458,1908873),(462,66194370617440249982484502),(464,819738702582046743),(467,12175256455500821782538),(468,12415631391),(473,8670987648019868377263),(474,1053962723422486682),(475,1053962173465305230),(478,50032946954266),(479,32039965665507388009037830),(483,3959816221),(484,1630361895557636173),(491,86871620321313),(494,1504245711217672206),(504,18740527172059267785285654),(506,2028461339988731621130943947096081),(508,15167873138),(510,10201727009),(514,4026990623),(516,1522279351986061395),(517,4243165518152533000218),(519,118211795902578),(521,87421711753358),(523,1058472916629209118),(524,120410953375858),(526,14430134386),(527,14698569842),(529,247615513354708236595070492701),(532,113652751966364216383176756),(533,12214460470),(535,109412029908202684592807978),(536,1103500118286581875),(537,69823878784448976383066262),(539,8634112154473641828406),(540,1058448729051619482),(542,127008761372879),(544,15369224225),(546,1540279456911474758),(547,1540279456911474710),(548,1540279456911376406),(549,1540278906820018198),(550,977399330801049742),(551,118210050654367),(554,972895727079022663),(563,12618117929805699014681),(569,103366643867802),(570,968391028141899890),(572,14564376781),(573,14564376728),(574,990894733097410708),(575,968390482211307670),(577,129206509478058),(578,8412701704139731845234),(580,101167352111254),(581,129361814882669232803545114),(582,1558296054712582170),(583,1558295504352788506),(586,9664593999),(587,788217906391629969),(598,69823804974932690222702735),(600,1026942225773822109),(602,52174531574135881641439197620817240110),(604,968391028410359922),(605,1053960524197716082),(607,30226503095050560717709341),(608,716157013416132753),(609,8670987648569691291822),(610,1058466322848276639),(611,12618090910408166268998),(612,3357663246472329019406),(613,12765628834200420605963),(614,86441406191725022686732313),(615,67962582269071984779177599206112337934),(616,355810211233259542),(620,193520221224992),(623,194620672491619),(624,194621209362531),(625,194621209395299),(626,129208120270962),(627,15705358563),(628,15436898419),(629,15705333875),(642,118211795632242),(644,70730241089731879131857010),(645,1058456975590146147),(654,13208413748962376736809),(657,13282160193960348811304),(658,2028404386284037923462673126735878),(659,13282196226605859799080),(660,128658296356969),(662,117570471175457090184601610),(663,279256165937053721),(664,32947139744630824428175394),(669,86441110967250403264249873),(670,130305953980587),(671,792729752825061391),(672,2069053383298060412922936460328966),(674,11585037196439035723823),(678,269902968788123804504984715298),(679,1639371844329504812),(682,1053944570674798635),(688,8375664083211111284851),(689,124259243843698),(690,123617129618055172626784290),(693,1053945129424240794),(695,522480784197009458),(697,10551929453568162258958),(698,932341891634348191),(699,16443400371),(700,124808731189362),(701,1099007517198532722),(702,134155586650226),(703,134154512908402),(704,106393515609144219029667872),(705,124258908258418),(709,1675403390463148084),(710,112443752355270242096021554),(711,93696215411453014768295958),(712,16443154546),(713,2454453846526764071801098437378080),(716,4464639044722635538464),(721,1687696),(722,710603878974028884937411911694),(723,120407261962382),(725,113260301500449),(728,698092029250625550),(730,120410617364555),(731,3539006),(732,1751936541212622854),(733,32989308600346),(734,1769950939722104838),(735,1787965338231586822),(736,14315123789751604543522),(737,282280554353321082217820389410),(738,1823994135250550790),(739,1842008533760032774),(740,15089887040847405711394),(741,3691380761),(742,3449143),(743,8523229028602338467990),(744,3514655),(745,3547451),(746,120960977199218),(747,3186959),(749,1035948325248549047),(750,4464621020978277187616),(751,120410617389210),(752,14462634693044667080710),(754,3408030),(755,3547417),(756,13825916982),(757,5821299172063615574813113483239450),(758,3514653),(759,247616118444883924500302872582),(763,8633913962000344662043),(764,3547423),(765,14499591230488700059682),(766,2211005499581924213504224828604426),(767,14794739135668052885538),(768,3187043),(769,3187015),(770,12617998506),(771,3186983),(774,10884029392041627942946),(775,3186987),(776,8560329705972183711912),(778,986403777719517217),(781,463901001343385614),(783,3547439),(784,62567150450249943745183770),(785,34458075451054643992690728),(786,963869287847886934),(788,11437499272096421175318),(789,2892087),(791,3383643),(793,102815746965618),(794,3547447),(795,3383611),(796,32989308665882),(797,4169216388078565064718),(798,1666447868322136114),(799,247606446115881701997610811420),(800,156548001685547127371610705115210555113506),(801,255045873673483133110347685898),(806,3547457),(807,14647165200672710262850),(808,145657469730896578290034604044681839108122),(809,11585073225236054728730),(810,4206317070399367184467),(811,14942313105852063088706),(812,15052993570294320398402),(813,1058472919313989746),(815,1441214006924009504),(816,10551929453568162258970),(818,1540278906819895321),(820,87421577199709),(821,3481935),(822,3514703),(823,33853797224860848480419874),(825,1035946125620854898),(826,1657386792527921199),(828,8375664084311025746090),(829,27506309415048039130251290),(830,573055446647536724749984978595671617896482),(831,1040450275608510671),(832,3514711),(833,1558330689328922698),(834,27506087995559712257204238),(836,3514715),(837,247616118703174372530829410332),(838,3210048754886318964761),(839,396364600662482975),(841,6494015110253986848910),(842,3514721),(843,1441184320109936669),(845,2454431560583041301546289728946210),(846,549957784193497929607120731413282958934050),(848,289712427268387664956875931682),(849,129207314800655),(850,15369617521),(851,127008761110697),(852,2941275),(854,277330306866150144393750085666),(857,102816485359770),(858,3416427),(859,3481963),(861,6126025544605040431963892701560870),(864,126457998663854),(866,36574286196933771651383344),(867,3481969),(868,1697891148406128672),(869,3416435),(870,3449203),(874,15436726374),(876,1053945129088696474),(877,15369109617),(878,103366643630194),(881,128657021952174),(882,963870386419859479),(883,93700237342158465247608882),(884,34088887386144),(885,86441553801710807428620317),(886,3407934),(887,14430150809),(888,100616052662426),(889,34760417753075723381891134),(890,11437373169657520111647),(892,108207347195519275251580986),(893,1062978720179241074),(895,100612830650426),(899,6494015114102747308174),(900,960671695881713977011655163933),(903,968370137823649937),(905,747786512751654489700100784142),(907,1558295503815581722),(909,986406529451376754),(911,102265051283517),(912,842273746773524594),(917,945869733147590762),(918,124259244089458),(919,1062978720179503218),(922,986407080079966322),(924,528169747171705617522505671126473905586210),(926,1630431714076123171),(927,842273747042017394),(928,16376414322),(933,100617260753046),(940,14315123812294747291714),(943,128658095923411),(948,1058448728514576498),(951,96722699465110240505495584),(955,118761685704818),(957,8080646800015688802418),(962,59822521210098784730594229708680224808),(968,120410080764018),(971,1040432130981847154),(973,1540347076943732806),(974,16616952421096962606098828193041743903),(975,7600896314770914394139),(976,824246703410585742),(977,1040449725315604594),(978,932333094467453073),(979,481918149437308975),(981,120960977182834),(982,118761685508210),(986,34088887451696),(993,124259512311922),(997,963872582959571002),(1004,73751411814537841759068274),(1014,124256962101362),(1016,120409074057373),(1023,986407080079573106),(1025,126454441230369),(1026,1666451723256750181),(1028,824250001341227097),(1029,503637843795665278203456558679590902759458),(1031,8412701704137785655410),(1032,1058466321506164850),(1038,1058472918307479666),(1041,83572548304929),(1046,120960977428594),(1047,101167351930994),(1052,819741997626818590),(1055,124259512279154),(1057,103366643654770),(1059,990912328974811250),(1060,846779546565058674),(1061,13429720619805338624043),(1062,11678122033),(1063,13825409137),(1064,1687672),(1065,13825720353),(1066,196819561537571),(1067,79172891189297),(1068,15052993573043837698114),(1069,1058466873409683663),(1070,4464634545523806371902),(1071,10551893420373096783894),(1072,3383655),(1073,3383583),(1074,2629919),(1075,270246216292581401),(1076,127243907139973097386860582),(1077,118761685926041),(1078,102816283074587),(1079,126454038577241),(1080,119857371365409),(1081,10201464921),(1082,11142315338119512449038),(1083,1396182408629731366),(1084,10552519497145815859222),(1085,3449209),(1086,12617998487),(1087,113813010899089),(1088,128653464518689),(1089,18740416455553384058142734),(1090,2941215),(1091,36574175471422334782791712),(1092,4243233078742872473638),(1093,542279700448223087761007190156),(1094,3383599),(1095,1026940026482163865),(1096,396364600662540310),(1097,127008023109834),(1098,12214329398),(1099,3088737),(1100,3088695),(1101,1058472920119394418),(1102,13893189647),(1103,3357703772269288071190),(1104,3506238),(1105,6973711533054328791094),(1106,279240771163570190),(1107,17594266599438),(1108,3383355),(1109,129206509478030),(1110,128653061865505),(1111,12214992950),(1112,837756402579406875),(1113,113261912399926),(1114,50583440965664),(1115,36573843430029008950460454),(1116,1585350637892862031),(1117,16926990787607296603275286),(1118,3367548648892281095422663763606074239930875910),(1119,13892116495),(1120,103366643802285),(1121,33853022344527157685223464),(1122,544999332492329016),(1123,8043712770668483002454),(1124,3481959),(1125,14362542169),(1126,1058473471284396146),(1127,13892698183),(1128,10738720910),(1129,846779546565034098),(1130,1058448728514674830),(1131,11142297321521979711530),(1132,121508585685146),(1133,1040449723704721522),(1134,14942159963120948469775),(1135,87971601817742),(1136,968374535870169230),(1137,199018853261347),(1138,119857237327965),(1139,13825720350),(1140,108205613165563492789141574),(1141,14206428078128464511811598),(1142,7018293144695921463842028973703194),(1143,8486434619096563007647),(1144,264949393987766175309473579014),(1145,2629947),(1146,1044962122311065775),(1147,2213825479221526577166),(1148,102816283861146),(1149,113812742193227),(1150,932341340871843994),(1151,14631419994),(1152,9664659489),(1153,1445722007014137888),(1154,3416379),(1155,3440702),(1156,120410416455834),(1157,68916704736807853516595336),(1158,3481903),(1159,119857237147681),(1160,102816283877533),(1161,100953792367898544210264078),(1162,64473683330875471024555292341729280034),(1163,3383607),(1164,100615985537169),(1165,3209985700644386029599),(1166,195611453197918226425913270294),(1167,3449175),(1168,15369388146),(1169,2028466291749516060052333485178886),(1170,11806425148020893351983),(1171,2547999),(1172,123616834470149993273892898),(1173,463901001410535438),(1174,10469900321),(1175,1040432131183337622),(1176,125359158419656),(1177,117659958714422),(1178,36574249204354885276139549),(1179,14315123807345938333762),(1180,1288077324264357913),(1181,87971601793177),(1182,102815075917977),(1183,10551803340134145040398),(1184,12550643826),(1185,3394597260418653487133),(1186,986391133402873998),(1187,8671010163818981802098),(1188,118210050842790),(1189,986391685037899935),(1190,932341340804694166),(1191,124259243876466),(1192,11031603344631304355874),(1193,3416411),(1194,129208119681138),(1195,127008023109774),(1196,118211393167502),(1197,8671010171516301705330),(1198,8486430115490425069607),(1199,8634008573885262643345),(1200,100616455315570),(1201,6457076583911337951382),(1202,927827291320025150),(1203,2066251526631850164238),(1204,12483674158),(1205,8633787858466026315806),(1206,8043618172539943247899),(1207,986391134678106271),(1208,11806735945873339318304),(1209,747786514412194790885234630746),(1210,15369650290),(1211,14508844000472858901004302),(1212,3394610785512663023642),(1213,87421577461793),(1214,102816686727321),(1215,120407261962393),(1216,129206173802669),(1217,1876047),(1218,968361341596418201),(1219,8486484158686758821927),(1220,85772108242972),(1221,103366643761203),(1222,93698687838145130294239270),(1223,544992735422562360),(1224,512539821209159506838587432982),(1225,102816753819802),(1226,279249568330498086),(1227,981886983817895994),(1228,11437373169657520209951),(1229,118210050777247),(1230,1010189298560023912120798412825),(1231,13872496542212319518776),(1232,6862832853051513225232),(1233,91277847263391892178780174),(1234,102816619405466),(1235,18740564079054366466899994),(1236,1053944579131490446),(1237,10201014327),(1238,113262180835386),(1239,1441214007192444960),(1240,12215058489),(1241,990912328639144095),(1242,927827290380279867),(1243,11437499272096421175334),(1244,87421509361679),(1245,13208332681418425950255),(1246,129207314800782),(1247,70730683775565250262589585),(1248,8634004010904221769771),(1249,113259362263118),(1250,481918149437284378),(1251,1053962723153674399),(1252,13824892983),(1253,103366643630231),(1254,846779544954421390),(1255,968387181327671449),(1256,87971601817753),(1257,125908511481958),(1258,1058470172078719165),(1259,13651108582383788974135),(1260,1026941125658230984),(1261,2028456387322359838346025126608906),(1262,7859258829188887683222),(1263,1491007),(1264,1026941125658214554),(1265,1360149213027319846),(1266,14564303000),(1267,120960977617083),(1268,1040432681274695830),(1269,842269349196808334),(1270,96218677321870),(1271,69519949954314326900072490),(1272,109411771653779054783848495),(1273,127007486189710),(1274,788222854663643278),(1275,2940990),(1276,409860003831472150),(1277,102815008759950),(1278,118208238706845),(1279,4464634533977927385120),(1280,70730646877534465519370282),(1281,34458075595187426402336840),(1282,569518308771681508285745709098),(1283,120410080772283),(1284,1058466323049865370),(1285,972895730905194646),(1286,9664077871),(1287,119852807954519),(1288,3449191),(1289,70730646931632093517963423),(1290,571994192503022884788084400151),(1291,113813010899103),(1292,118211594494102),(1293,1040450275608436886),(1294,1040455773099507878),(1295,55313890549840965938708494),(1296,13872496542762007986201),(1297,1693488158186733624),(1298,579425458482892557694504747046),(1299,8486322008206566809616),(1300,1035928531555958934),(1301,100616455323807),(1302,1035928531287408799),(1303,108203325485551235583762470),(1304,7261682063565781206096727329161263),(1305,3394610784961363705887),(1306,18777373906753987825028874670981791776),(1307,55011733120639569112817686),(1308,129207314784410),(1309,129207314800838),(1310,120410952958111),(1311,120410617782426),(1312,2332724718724998253256490438705158),(1313,130872972157180921396854798),(1314,123616539322239865447612450),(1315,100615380738099),(1316,4243233054552609906714),(1317,12215115830),(1318,986391685037965471),(1319,121501940957216),(1320,1058448728716075162),(1321,856725236208822013031818412063),(1322,10551803340134145040406),(1323,8412701696994047139994),(1324,68916704768358342830153928),(1325,1040449725517127830),(1326,12214255646),(1327,55010589300882320988225568),(1328,129207784661197),(1329,129207784562893),(1330,279240771163602966),(1331,788217356233130129),(1332,932332544308986001),(1333,129207382008015),(1334,34088887451680),(1335,1035946125621125294),(1336,932347937874485393),(1337,129207314800733),(1338,102815746965565),(1339,26296202859679909463449626),(1340,55011733147647972737466400),(1341,4243161012903638188054),(1342,846849518089030855946956030024),(1343,94904624852840169098043423),(1344,10552501410720838311962),(1345,193138595101796550231355113478),(1346,127008090284239),(1348,747675611052884017),(1349,87971601694743),(1350,14497276083),(1351,252563344724350999822212349958),(1352,3473470),(1353,87421510402081),(1355,32438948806682),(1356,123615100291544634567647238),(1357,14315123789751940145186),(1358,2454441465010640245104871706296354),(1359,1044962122311327951),(1360,279253966913945622),(1361,4464503913093844582425),(1362,752135226322731030),(1364,901329760518984575619112189995),(1365,8633913996085943459883),(1366,13577839586018541125680),(1367,122407096840658888262115334),(1368,972895731106177177),(1369,289712427268365160154757873716),(1370,13208413754460270772294),(1371,968376734893449369),(1372,12323478933583866413070),(1373,188030850195478),(1375,12765561280205473407007),(1376,1441184319908610073),(1377,14905419600110645796898),(1379,102816485294234),(1380,1058466322848276625),(1381,125359158263965),(1382,1666456664415027250),(1383,33853944681719847509622818),(1384,1441185969646010393),(1385,118761685827735),(1386,14497276102),(1387,824258249557745814),(1391,1044962121573015718),(1393,981870488190181403),(1394,1378133375638200343),(1395,7564079388915934544008),(1396,13318999609771288756258),(1398,819754099772031033),(1399,127008761258150),(1400,12618505269611363713046),(1402,7748434238013682426006),(1404,3367551376800435427685103380448792050972033058),(1405,124807254859944),(1406,127008090284233),(1407,120960977158219),(1408,819742001720664094),(1409,120960977617053),(1411,522480785270915134),(1412,102816619479190),(1413,120409073991837),(1414,130869429986006400537722911),(1418,13097638680886774136866),(1419,129206509478086),(1420,932332544577454225),(1421,8670996655769617293516),(1422,3652689537967054733318),(1424,11806758473767080886304),(1425,127007486197961),(1426,1058449279075868826),(1427,1062970472500002995),(1428,32039412254177977467789318),(1429,127008023109647),(1430,7637744776267170939016),(1431,1044962122311000233),(1432,8043618185727237677083),(1433,134155184078957),(1434,1044962121573064870),(1435,13208765035231608365154),(1436,13893156879),(1437,1035926881885814886),(1438,127006881923177),(1440,10551893428619366842385),(1441,3506207),(1442,86441553801713007995387935),(1443,1035927977369919527),(1444,1053962174002225353),(1445,13355924648406880313355),(1447,1040455773166624918),(1448,127008023109787),(1450,68914675383287264176119945),(1451,990895282853224588),(1453,1040428282691272873),(1454,289708194589033360018655952924),(1455,8523422703179605336206),(1456,69823878784447326914666650),(1457,96218677100583),(1458,128107534688406),(1459,128653330300961),(1461,1103448435065339960),(1463,100615985512590),(1464,932345739924988058),(1465,4243233078743140909098),(1466,101716571013289),(1467,12550774954),(1469,10470162460),(1470,13577348635934797389872),(1471,115458788237401),(1472,13577348635934797389871),(1473,102264782405689),(1474,129207784300717),(1475,10604183585),(1476,65289410557456870878118033),(1477,12064621012759039246370),(1479,13355929156955920621615),(1482,71032915316044996990574763),(1483,15975528947754618576910),(1484,10603847710),(1485,100066161770529),(1486,2312459641490674747247342876098591),(1487,10604380193),(1488,7600878300365559554063),(1489,59485062437019639940397353020015870024),(1490,6789108968389319205000),(1493,108202698242195238399959087),(1494,96768767614991),(1495,100616052662429),(1497,8634112174271495790734),(1498,4464634531777159290905),(1499,127008760987814),(1500,11584825526706189361181),(1502,101167351988383),(1503,113812742463633),(1505,61146921975065661993044060364001869858),(1506,1035927977906790439),(1508,98967590600824),(1509,1040455770481967273),(1510,13355924648408021327914),(1512,8043708259925788049435),(1513,968375087236792473),(1514,118210050850999),(1515,1540297598853333062),(1516,8043708259925787664411),(1517,13872987473606244515896),(1518,129205234262191),(1519,123615100178952994213257226),(1520,120410080764061),(1524,34088149114895),(1526,927825092296556576),(1527,544997681010171936),(1529,23878056036510077672480790),(1530,1294399),(1531,34456821090474779031453702),(1532,62126433886240),(1533,3383358),(1534,247607957051781782249547227151),(1535,100066027577372),(1536,1441218405373280281),(1537,34088618950688),(1538,517946946456313882),(1539,846779545021571226),(1540,4464621029226359275576),(1541,963869287847886937),(1542,1693419987324567585),(1543,7600761203479263510590),(1544,12282282041),(1545,100066161795102),(1546,1441182120080048145),(1547,247606446115877198397983440924),(1549,127005942538415),(1550,15705161834),(1551,11437526291494759424041),(1552,108202661326189092844003375),(1553,9135121242309525917839832591471040145752812765190),(1554,247614909666651769961151807494),(1555,86871888494625),(1556,14362214489),(1557,1058442131310518414),(1558,10847144907794660253719),(1559,2842686),(1560,765690009562366001),(1561,3800425643785434152982),(1562,15052993573043099418649),(1563,824254950418817166),(1564,96722588789153246166351904),(1566,123616354679158742280585245),(1568,100065222270992),(1569,15052993575241854238749),(1570,102266795671609),(1571,8043708243427744768027),(1572,206716307021912),(1573,12214730809),(1574,13825916985),(1575,8043744286519219970071),(1576,3367551376800435435113348226649338853659590690),(1577,1040451924875927702),(1578,8117346603139205382289),(1579,819721108717821975),(1580,66498483964537087903039633),(1581,720655664368648241),(1582,1053944579064004651),(1583,117660227149882),(1584,16949685320931284633034605010952142854),(1586,10470162465),(1587,13825949754),(1588,1693419987324821559),(1589,842260552030011537),(1590,725166959234351120),(1591,113261912113209),(1592,113260167282721),(1593,539769061058762446553242501160),(1594,122407096840672632358789126),(1595,65288783422209257534333078),(1596,7932928700348474990728),(1598,927828392173494287),(1599,108203104088588605979025455),(1600,1053944575439527979),(1601,1053944574902657067),(1602,8782530966338483356790589680271374),(1603,10201464865),(1604,10604445729),(1605,279240771163602958),(1606,98967590600816),(1607,1035941171509780551),(1608,113259898937422),(1609,103908010033200),(1611,481917599077490714),(1612,810742502202146832),(1613,85772108431393),(1614,102815747006621),(1615,126457662546022),(1616,7933045805483725889684),(1617,1040450275608486038),(1619,1058466323519627465),(1620,1040455772025577647),(1621,15827824379233628250182),(1622,1040455771018895529),(1624,117657945636953),(1625,12618036865563303231567),(1626,120408805474463),(1627,10671595673),(1629,102264782405665),(1630,463924642387050534),(1631,12765664862997775466522),(1632,1035946124346056878),(1633,102815008759953),(1634,837732760126152755),(1636,3039294),(1637,96722736381154319212675104),(1638,1932092074401251350),(1639,3210012722241076453402),(1640,18740564065534770753519638),(1641,481939041164967978),(1643,1035952723563503758),(1644,1058472920723611849),(1645,1026924631440031901),(1647,7018293144695921571928420030791706),(1648,103916399558768),(1649,396364601467912254),(1650,833266547921461360),(1651,644071375254183978),(1652,8486322015906839584791),(1655,981886980864598043),(1656,517946396431958042),(1657,199027308986435),(1658,1040449725315539089),(1660,6491138614733418638985928229855264),(1661,3357573164031870754841),(1662,1058448728514699406),(1664,12322780866295170981919),(1666,3506223),(1668,113254932553775),(1669,8486213898727913283599),(1671,1062978719843836079),(1672,8412557572458243481754),(1674,1540278906014588953),(1675,113811198836895),(1676,13577839579421807050800),(1677,783705504160907296),(1678,86871619608606),(1679,3800385095994014294027),(1682,11806600820292332257335),(1683,8634112156672665083962),(1684,91277847448039477437923375),(1685,1932087675817869326),(1686,2744382),(1687,14905446625006609326090),(1688,886401642377635721902182293551),(1689,86871083188257),(1690,12765556771658043711519),(1691,517967838720802866),(1693,783705504160874528),(1696,508940846511808544),(1697,60149335686491133622616095),(1700,127008761127078),(1701,15436406921),(1702,4464621029226292166712)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22d4250808508f9 0x11f60a889df08ba 0x32fa03ac075029a 0x39c0928a878042) (w 0x22d41bf87590b72 0x1a242e88a7b013a 0xcbc0a68a959142 0x1ee405288a10d02)) (q (w 0x1d8422e87b10efa 0xa45ab4aa78f6e 0x228c3e083fb0e02 0x223c0a688b50942) (w 0x54422e87bb154e 0x2a9e3db876113be 0x51c22e8a790f89 0x1d455389df0e46))) (q (q (w 0x10f405240758ec2 0x10945838a7d09b6 0x17ec2e4865d0cb2 0x1ef43d9833d060a) (w 0x1f0442e83ed0aba 0x1ebc3d8877d0f72 0x22843408bfb0c8a 0xe1c22e88b50786)) (q (w 0x1f142ca82cb058e 0x1964140833c90bb 0x161c3e083f706be 0xb1c165885d0b36) (w 0x1ec43be87b914be 0x1b5c32287c50f5e 0x117445a83c317f6 0xc145228c0294bf)))) (q (q (q (w 0x16242cc85950cb2 0x53452f45998b0e 0x1d603a876113be 0x67c126804f0459) (w 0x297e5258b9a948b 0xb9a003c9b1000d 0x55c3ad45f78bee 0x2a9e0ab874494f3)) (q (w 0x2af63ed8d291075 0x2b1637a89b70ec5 0x1b3c35887850b19 0xae415d85ff0b92) (w 0xafc364859c8f0b 0x4fc06f837a8d93 0xa84616829e827f 0x1edc195876095b3))) (q (q (w 0x4f44fe4adb8f5e 0x2b860ae80c695bb 0x1d4a575c19111e1 0x1e44074af382ae) (w 0x1eec57bc36507f2 0x2e844d48794960b 0x1ecc2848391005e 0x10d41ac83ab075e)) (q (w 0x1ffc2bf835b0716 0x1f43b08bf508b6 0x36441680fb00ee 0x297c423849b072e) (w 0x9d21c5c4190f76 0x1d8409180910966 0x17e420c80d91496 0x297c3dd84d90d32))))) (q (q (q (q (w 0xc841c584a108ba 0x12dc3a143918f5e 0x297452f843594aa 0x1ebc1c8880f0122) (w 0x1eec26c86990bf2 0xe2c250845d14be 0x49c00e80068723 0x223c04887230246)) (q (w 0x1ee424983cb101e 0x17e432687b10efa 0x1eec26c86990bce 0xe2c250845d14be) (w 0x1e445258bf50ec2 0x1dc50440078722 0x2c1420c867f09ce 0x1ffa1c8c0070ffe))) (q (q (w 0x30d2249c00700ee 0xfa4022803f0b8e 0x19ac34883dd09b2 0x1eba259c5f510c6) (w 0x217c3ca8769086a 0x1ec43be87b90966 0xd6c1c584a114be 0xe4439a87b30122)) (q (w 0x1d840568723072e 0x1ffc249871b016e 0xdcc4984391800e 0x1c39a8b0509ce) (w 0x1e1c8838b0f76 0xe2e201842d160d 0x1a2c1c383610a01 0x1ee43de84370716)))) (q (q (q (w 0xf0c0a881030f62 0x284422e8a5f116a 0x101c53e4361920e 0x10b442e859a8717) (w 0x1ec43dc868b08fa 0xf0c483887b0206 0x11ec0b385dd07ee 0x22d40a883fb0e02)) (q (w 0x297c0b687c10f8a 0x180c1c5439188ba 0x1ee405283910eb2 0x241c48f88b50f62) (w 0x5b422e8a5f07ee 0x16e43ac43918f82 0x4943db809301ce 0xbc3b08b1b114a))) (q (q (w 0xf94082872309d6 0xe441ba888f087a 0x17441fd83f70e02 0x13fc22e88b51142) (w 0x297c3d8877d0f72 0x1f043d9816d0f76 0xcba1c8c42b0127 0x16645ae442b952a)) (q (w 0x23140db81fb070e 0x26c44b88c01131e 0x10ac052888f0e46 0x19143e28a4b0ec2) (w 0x241c5fd84a5123e 0x11743db8895116a 0x297c3d8877d0f72 0x10ae0a881030f76)))))) (q (q (q (q (q (w 0x267c4c783870d15 0x40c3d887b91362 0xf0c483887b02a2 0x1f1452f845d116a) (w 0x12043dd888f086b 0x2c6c1b0447d8856 0xfbc3d980938126 0x11ec03a81670e02)) (q (w 0x5443dd847d014a 0x24a1b0c42b0902 0x10ac24087bb07aa 0x1ef41be849a8127) (w 0x29404987b30722 0x22d425087bb111e 0x241c48f8a5f08ba 0x10ac1b0815101e2))) (q (q (w 0x22542158481086a 0x59c52580748127 0x22bc04989e502a2 0x73c5b1829e80eb) (w 0x17343298cf1066a 0x9643768905120e 0xbe403981128127 0x46c1f6826082a3)) (q (w 0x3e421c42618f52 0x7021b0c12d09d6 0x19e41a8437d895a 0x2bec17a896306ee) (w 0x327402a807900e6 0x23545288b25044e 0x3e41be84eb03d6 0x55c2ee42f584c2)))) (q (q (q (w 0x4246058aed191a 0xc8c64e8ac70416 0x2f22105c0f91496 0xc5409e8c8d0bba) (w 0x273409b88cb1362 0x3e4105822513f6 0xbd40cf8a4b0646 0xcea105c26106c2)) (q (w 0x33344504225857e 0xbd60b285a284c3 0x5b21a8c9030449 0x24454943619306) (w 0xe461b08a6c86ef 0x10ae490808112e9 0x11043dd80d10e61 0x1d4412c80d902ba))) (q (q (w 0xf1c3d389c50dd2 0x13221ac3610112 0x11ee27b84f911ea 0x20cc1418c111a99) (w 0x13dc0c288f51676 0xd8427c818302fe 0x118c2ee447d9056 0x3c424b4493857e)) (q (w 0x57c22087511932 0x6140bf813d02ae 0x12dc3a844ad8306 0xe4418083070b66) (w 0x13f4256847b15da 0x60c0c2817f09f6 0x1a9441544ad8fa2 0xc0c1af824e8967))))) (q (q (q (q (w 0x13b42ee839108d2 0x20ac1b087e50f12 0x5fc0c28aed1066 0x32621c8c183052a) (w 0x57c22080410e1e 0x13b60c1818502fe 0x13b41c8847b0f75 0x12b440a87d1100e)) (q (w 0xd8424988328723 0x13c209447b9056 0x110402087511932 0x1eec23d815702be) (w 0x60c0c2817f08fa 0xe461c884ad102a 0x205412e82df0815 0x143425084b71676))) (q (q (w 0xc0436681890b66 0x10d448389950ea2 0x13e427e84f7078e 0x6140bf823b09f6) (w 0x2240ec882b0306 0x1343dd425d86c2 0x8ec27f89950326 0xd8404481d91056)) (q (w 0x104c4e986a48827 0x209c12e88071056 0x13ec27b839103da 0x97621587d10306) (w 0x11043988ab70ea1 0xe4612e815d02ae 0x6a43dd8a89049d 0x326454f80530002)))) (q (q (q (w 0x13e41f683fb0fee 0x6140bf883306c2 0xe4441584f70306 0x10ae47a80008827) (w 0x2a7c419800115d9 0x13e427b83ed0fee 0x60c0c2817f1a82 0x20ac20980890722)) (q (w 0x10ac044439186c2 0x55c2498bf90f76 0xc0418d87511066 0x13e427e84f70b66) (w 0x974415836109f6 0x6140c183910c4a 0x10ae250841382fe 0x60c0bf81851815))) (q (q (w 0xd840bfc8b50722 0x25fc39841838856 0x60c09e844102ba 0xd5425e84128307) (w 0x5fa0c1c18306ae 0x5fe21583610882 0x60c0bf8a710db5 0x5fe415825d0966)) (q (w 0x60e483891f15e1 0x22920c2cd410fad 0x9761ea816d1672 0xcf21aac44b0149) (w 0x304c6a04357909a 0x11441aa43618eea 0xd561ff809106b6 0xd621c8c1d90c35))))))) (q (q (q (q (q (q (w 0x5fc447435982fe 0x10ae0bf89308827 0x61a21ac17f14b1 0x5fc258418782fe) (w 0x11460bf8aca8883 0x278223dc17f13b1 0x5fc219447d82fe 0x12b60bf8b608867)) (q (w 0x203a13ac17f04e9 0x5fc52b44b182fe 0x12160bf84848967 0x336a0e4c17f0391) (w 0x5fc10144bd82fe 0x13b60bf8d108407 0x256a27bc17f16bd 0x5fc5aa44f982fe))) (q (q (w 0x13f60bf890a89f7 0x1c220bfc17f15ed 0x3843d385b90612 0x62c0c88a4904b2) (w 0x142604c858e81c3 0x300a286ccd90881 0x29d44d7458f8536 0x14e40e781d90f8e)) (q (w 0x1744322812501b2 0x185c30e888d0d6a 0x16661a383430662 0x179e17d830117f1) (w 0x1f1c2f383310b61 0x166410d81cf10ea 0x27c55d43318662 0x76466945998fbe)))) (q (q (q (w 0xc841a3834312d2 0xfbc38245b18f8e 0xd141a389d68bcf 0x185e6968d008beb) (w 0x18961a283431a69 0x185e1a183410c2d 0x144c51146798fba 0x1a960a687648cff)) (q (w 0x1b6e1a383411375 0x1f82384c98b10ed 0xd0c4a58c070d06 0x1ed418086a5068a) (w 0x1fbc5f782bf027a 0x22846698689039e 0xcb411d83470686 0x3e43b246838fd6))) (q (q (w 0x15c412882f9029a 0xd1c4838bef0d9a 0x1fbc3f5832d068a 0xcb43f782bf1926) (w 0x1a963cc87eb0476 0x249446b83011319 0x1aac326861f0c6a 0xd1c1a08193156a)) (q (w 0xafc3f5823b065a 0x144c14286c48e37 0x6240c588cd0b82 0x1b163f587810fc6) (w 0x233430881bb0e0d 0x157c03085130e0a 0x874318802f0d8e 0x8ec19682950e12))))) (q (q (q (q (w 0x152409e84e50fd6 0x1e6438d87e70df6 0xa7c11b85c28377 0x186444685cd0d86) (w 0x152430786c50376 0x73c0fb86fb03c6 0xcb400187810fc6 0xafc3f5823b05b6)) (q (w 0x1e643f4871b0fce 0x6f463b40038602 0x30c46686110e4e 0x16742cf851308ba) (w 0x244128857d0b0a 0xcb414a82a3053e 0x21ec09e84e50f32 0x144c60641bb8b9a))) (q (q (w 0x21ec0dd8189119a 0x30c39342378c32 0xd5412880d50542 0x161422e857b0afa) (w 0x173448f859d0b42 0x30e09e84e510f6 0x71c030806d0e09 0xbc4668bb7072a)) (q (w 0x8dc10c821b0312 0x1fac11d832d0006 0x1c6c3f384e5057e 0x4f43f487990fde) (w 0x144c1ca80c28007 0x62432d88cd1a92 0xc19c86470376 0xafc3f5823b065a)))) (q (q (q (w 0x1fbc38d87e709ca 0x1fac5f787e90f32 0x1b6a001c7ef0f32 0xa030c7e713ee) (w 0xe3cc86830d4a 0x17d2061c3ed0fd5 0x1f1c3cc832d1992 0x139426141bb8006)) (q (w 0x1e6419688a0846f 0x139411043398d02 0xd045eb406180c2 0x1843ef4355868a) (w 0xce43f487ef06aa 0xcb414a85b10376 0x30c3ee80030f32 0x11ec653877a8007))) (q (q (w 0x1892030c4190762 0x2ad43f741bb985e 0xd1c1a089071422 0xf540b687eb065b) (w 0xc8419643398fce 0xcb63e387eb0fce 0xbc2ab88d519e5 0x140428383dd0312)) (q (w 0x2a44508866b0d6e 0xd1c1a18341120e 0x1f743f587e70006 0xcb6191832d0672) (w 0x1f82191c3231141 0x253406c80fb091e 0x166455d87650122 0x1a0400183450686)))))) (q (q (q (q (q (w 0xcb44ab83230d12 0x14c1fd87048647 0xe00187eb0646 0x1fac00183ed0fb9) (w 0xd141a08ce28007 0x1ec41f682aa8647 0xd543f7432d8006 0xc8419cc907123e)) (q (w 0x1fac3ef832d0f8e 0x117434884d8865b 0xbc092877710c6 0x3ec3b2814d137a) (w 0x216c50484a101b2 0xcb420c80030f62 0x12ec06187dd02da 0x1ec419680c30fba))) (q (q (w 0xaac3d843558006 0x4b223dc0c30006 0x255c3f344bb89ca 0x189434388c9156a) (w 0x53434245998eca 0xd543f083450686 0x28a22d8c47b0f8e 0x2ec02a826f0f46)) (q (w 0x1ec401785b10eca 0x16c619687dd0006 0x1f9c24786a91569 0xd04470895701b2) (w 0x1ec41a283470686 0xd543f087eb0006 0x16c43f7832d0fba 0xcb43f785b10b32)))) (q (q (q (w 0x1f841a383410fba 0x11ec3e387eb06aa 0x58c2f3432d8186 0xc3d880bb026a) (w 0x8e450f435581da 0x5b43ee80550f32 0x4f4470802f06aa 0x3b409a81630e0a)) (q (w 0xd5600187b10176 0x11ee0018baf0f61 0x1c9c34084650889 0x11ec0b681611142) (w 0x1f7c1a2834107aa 0xc8c3ef446586aa 0x118c3f7447b86aa 0xd543ef847b0b33))) (q (q (w 0x11ee0b1849686ab 0x1e6407783ef0e0a 0xd5419083250f8e 0x5b2077c4650fba) (w 0xc8e19180c38186 0xcb41a283471a6d 0x1664191435584a2 0x119606183548647)) (q (w 0xd1e1a383411979 0x24bc3cc8d410fd5 0xadc0c483470fce 0x2ec23282b1056a) (w 0x55c06183230fbe 0xc3d880ef0e8e 0x3be1838bb88187 0xc8e001804d0f61))))) (q (q (q (q (w 0x30c3b28bf50375 0x36459184b28377 0x1a8c49f81250e8e 0x5345fa8b430ba2) (w 0xec419180c30eca 0x6ee3e381bb0fc2 0xd1e1d784350935 0x1d945fa81bb0cf1)) (q (w 0x2fd430b41bb8186 0x13b221ac0c30eca 0x11cc58483491302 0xec400187b11412) (w 0x6ec21a87dd01fe 0x1d1c18f8186886b 0x129c23981a11326 0x2c2413582a716a2))) (q (q (w 0xd0c542845d0036 0x30c3b2814d068a 0x1f8400187b10646 0xd0402484c88037) (w 0x30c3b28bf50686 0x11ca153c4350fc2 0x1d1c33d831b01b2 0xd043f7893508c6)) (q (w 0x1d940a683450686 0xc3d887e10186 0xa9c3ee801b0fbe 0x6e19681bb086a) (w 0x6ee00180b90f61 0xd040dd82610fbd 0x2440618bf5068a 0xd04130401b8036)))) (q (q (q (w 0x8ec19841bb868a 0x1fac0618765029a 0xc8c3f48957005e 0xa9c19c87de854f) (w 0x19e400d80c317ea 0x6e0618bf50eca 0x30c5fa8355125d 0x1ec4191801b0f32)) (q (w 0x2e43ef401b8006 0x2fd400d80910376 0xe00187b10186 0xd6200dc0ff0871) (w 0x492061c371075a 0x2f7a0ddc03f01ce 0x52460142a78006 0x11542b8431f848e))) (q (q (w 0xaa43eb43238a02 0x106c05c8432865b 0x124413a433194de 0xd06685895c8673) (w 0x33f44f58ac7030d 0x1cb41ac434383d6 0xd5620889dc868b 0x2fda1b8c5ef088d)) (q (w 0x15cc15286f5003a 0xc2fc86350cc2 0x1c540af824e8823 0xd7a21ac8450f82) (w 0xc0c234835f8006 0x12942518ab28873 0x1a3c05244558006 0x314a232c35b06ea)))))))) (q (q (q (q (q (q (q (w 0x24640d344c98172 0x17220d3c0b501da 0x29b4164823304f2 0xaf42e5899d1542) (w 0x1a5a276c00302ba 0x56416b414f829e 0x166633f857c82b3 0x13943ff8a6109f1)) (q (w 0xd6427c8a1a8b63 0x179e20e84568b87 0x2e540f6819f030d 0x22d425388fe83db) (w 0x17d61a68b948bdf 0x23fc34a84a70285 0x424428859b0dbe 0x33409e85a9022e))) (q (q (w 0x17d40c381cd0396 0x16140f688cd0a26 0x160c2bd826900e6 0xfe420e894f0ac6) (w 0xf2c2f389e508ba 0x154439783ad079e 0x16c42e1834d06a6 0x29b20a1c4e50e5a)) (q (w 0x2fec32289af1896 0x31bc6a041cb864a 0x1ee419341cd8ffa 0x12410e816f0b1e) (w 0x2a4448685b709a2 0x2fbc42841ed8006 0x8ec0f68c131496 0x11a0f6c1cd1a82)))) (q (q (q (w 0xbdc3eb40478006 0x87c1a6c1cf05ba 0x94413c8a9b008e 0x2114625829f049e) (w 0x20a43c787c1168e 0x241c2e681cd03da 0x72c1808a91121a 0x944180834c808f)) (q (w 0x206c472848c83db 0x4e21a6c71f128a 0x741a6835382c6 0x186c00485b90042) (w 0x34ec41b805103da 0xa8c04886ed12a6 0x9e454d8b471896 0x72c48385cd0dce))) (q (q (w 0x1f04108824f1052 0x7b6001878f108a 0x237410f80230249 0x2b0c0f683610a5a) (w 0x1b9c15182791536 0x93c2e6890d0ba2 0x241c54888a10396 0x1e3c4148211168e)) (q (w 0xc62588450f82 0x104c58b875e83db 0x2d3c39b8ca306ea 0x24404a80a514b6) (w 0x17443e088a50ae6 0x9e42e0434d9142 0xf4151829f0a5a 0x8cc11a834d042a))))) (q (q (q (q (w 0x241c0e5824f0b9a 0x21143e0878f1052 0x9e600181ed1896 0x300c02182150821) (w 0x27c19288a50b6e 0x740068a8e864b 0x2294532826108c2 0xd36001840714f6)) (q (w 0x146c28083810b35 0xfb419086fe86eb 0x15ea0b6c9df02da 0x16142be43218b22) (w 0x14b43ac438184a2 0x22d42e883eb0376 0x10460b680031142 0xd0a280c00313b5))) (q (q (w 0x15cc330802f01b2 0xa8449381228a37 0x1284146455182da 0xbfc0f48ce48ac7) (w 0xd2613580ff0692 0x219a2c1cb6515bd 0x1646180831b15c6 0x166e0b6871f14d9)) (q (w 0x16ec2e88213127d 0x1f5c3ba88a1055a 0x5b4613871f0eae 0x3d407d80ff01b2) (w 0x28a22d8c16d0112 0x170e03e80770422 0x1c541d88b410ff9 0xbc1158c2b041a)))) (q (q (q (w 0x79c3228863127e 0xa440de8187036a 0x5b415882b5056e 0x79c2e1808883cf) (w 0x36441f84e70afe 0x1dd403f807d00ee 0x309c3ab80ff0fae 0x79e0b680f501f6)) (q (w 0x7d40d98063127d 0x166c15685d104ae 0x228453286390b76 0x1f5c3ba88290f1e) (w 0xc613871f0eae 0x3640f3806382da 0x79e07a80ff01f6 0x63c4db82c11089))) (q (q (w 0x26c00f85b90b82 0xc246138a65127e 0x33c42e885cd0616 0x96445089070c72) (w 0x1dd406c88290f1e 0x1d5c07f87d701f6 0x79c3e0883701ea 0x19ca106c16d0006)) (q (w 0x1f403b836519ae 0xa46667880c84af 0x1dd406c802f04ae 0x8340f387c101f6) (w 0x1dd406c8c8b02da 0x3ec053816d01f6 0xa6431c41e781ea 0x1c7c3eb8a650b36)))))) (q (q (q (q (q (w 0x24bc3e0820d82da 0x1f403b80d90b62 0x309c0f3877501fe 0x1b620f3c0fb01ea) (w 0x21cc4ff42ad8552 0x211416184a1108a 0x51c3ba42c18e6e 0x1cdc2bf85850582)) (q (w 0x12c405b80ad00f2 0x51e20f81e70936 0xd44160c5df0e3d 0xc260b688450f82) (w 0x107c0f38a4f0935 0x5b43e081471852 0x107c0f385df125a 0x128461488b4828f))) (q (q (w 0x51c0f384850936 0x1dd2185c16d083e 0x4f465a8365829a 0x22420a3c1470616) (w 0x32c4185c16d07b2 0x203439b8097114a 0x18e21ecc16d029a 0x177c3eb871f1162)) (q (w 0x1216040825103ce 0x16c607785df0ead 0x121624282f51969 0x170e38a83ef0ff9) (w 0x126c61384a10611 0x79c2e18a670bbe 0x332184c08100f2 0x217c09e8c2709f6)))) (q (q (q (w 0x1cc0f38775013e 0x1e40f384c100f2 0x54c3ab44c18ffa 0x15cc3ba8161141a) (w 0x1c5401d8019027a 0x228432285d10982 0xa1c184808917f6 0x12143e0827302fa)) (q (w 0x51c3eb807900e6 0x22e200cc16d101a 0x126c250803b9962 0x2040f38bfb0d22) (w 0x660b680190ffa 0xde20a9c4330bb5 0x1e40f380190866 0x9d424d40198102))) (q (q (w 0x2040f38079147e 0x25342d8877482fb 0x1bb464189050112 0x1e4128883716e6) (w 0x51c504883d0fae 0x79c040849f072e 0x68c6a4427382da 0xb043d3428793d2)) (q (w 0x1f5c14380890613 0x12160b68a09107a 0xc2641e83090fad 0x18544588c4b19a1) (w 0x1dd404f85df0582 0x1f041848089129a 0x1e41288273090a 0x79c00c8a0909d6))))) (q (q (q (q (w 0x5f440681470102 0x2c3434c401982da 0x2114625880d0ac6 0x1f0423e86151432) (w 0x9ac4f3816d0eea 0x6403c81e7129a 0x80437442738102 0x85429b82b90216)) (q (w 0xa94021803d042e 0x1adc04f89990ae6 0x5b448385cd1522 0xae4575410b8006) (w 0x40460a821b043a 0xbc0288715141a 0x1e3c0858775128a 0x191468285d11052))) (q (q (w 0xc548890d17f6 0x4d41b2410182da 0x9d4406410b827a 0x9cc044810b0202) (w 0x1e41288a09107a 0x9ac3e08a3f13ce 0x20400c849f072e 0x2292080c16d03ce)) (q (w 0x5b43ba8c7d013e 0x4d40b28cb08217 0x224085896505aa 0x1f044f384a100f2) (w 0x79c04083b504d6 0x5b43ab8157101a 0x9cc2d78b2484e7 0x4041da89e70bbe)))) (q (q (q (w 0x5f400c81e70102 0x5f666c842a8033 0x268c07084b70ead 0x5f441e8a91121a) (w 0x1e3c24883e3005e 0x2240a387d71052 0x692139c16d0006 0xf7c0a38a0909d6)) (q (w 0xab20d2c1e7093e 0x268c3eb827584d6 0xf7c0d285110312 0x20f424f8089005e) (w 0x2824548890d09d6 0x6960b6814703ce 0x126c0d284af09ed 0x22c403141a583ce))) (q (q (w 0x2245b885df00c7 0x20dc26e8cd31906 0x51c0f38a09107a 0xf7c4d442c182da) (w 0x69416acca90346 0x127c1cb82750582 0x51c0f38a0909d6 0xe5c59985368583)) (q (w 0x9cc2b7849d0b0a 0xc0435b81a507fe 0x20f464187a71522 0x51c3eb825903ce) (w 0x29aa0d2c16d0112 0x6960d2817d82fa 0x20341ff809f0305 0x1ec4a687750836))))))) (q (q (q (q (q (q (w 0x34da0c1c16d03ce 0x1f04143883709ba 0x20f403d83ff0306 0x5b40a389bd09d6) (w 0x2a0c0a486e884e7 0x2224115800d0462 0x6240e781dd05ba 0xcb441b89a916e6)) (q (w 0xf543c78275050e 0x1ec4a687750422 0x79c4de84eb107a 0xbc1398397028e) (w 0x20da0a4c00302da 0xbfc0e78b7313e6 0x5243e082590fae 0xe5c1d5835904e6))) (q (q (w 0x26f441e8081082a 0x5b40a381e7005e 0x22220a4c02f07c6 0x20dc4d48189119e) (w 0x60c3e0892f0552 0x2040a389bd107a 0x4920c1c16d00f6 0x174435b86cb0712)) (q (w 0x228454886ed00c6 0x5b441b877509ba 0x22c42f5893e8457 0x29ac25084b70eae) (w 0xcb4699822b107a 0x20a43c7892f0552 0x25343ba8081028e 0x14c0a4807b03ce)))) (q (q (q (w 0x2292115c0030306 0x60c02981491a66 0x1dd411587c1013e 0x203403d81e7129a) (w 0x1b8a0a4c16d0836 0x15e0a48057137a 0x293418081491a35 0x60e0b6808100ae)) (q (w 0x1b8c4de8d431475 0x1444a2422b87fe 0x32342b089d484e7 0xec40d68a6b040a) (w 0x79c15684730512 0x6b6040807b028e 0x9cc3ba83650455 0x52420d880d00f6))) (q (q (w 0x60a0d6c1ad0f82 0x79c0d680571526 0xbc4d1405780f6 0xad4360818909ee) (w 0x224040841500f6 0x2ff44ca418382da 0xc548890d1346 0x60c41e41ad82da)) (q (w 0x524548890d0fae 0x15c20c1c16d00ae 0x1f0412c81a5032a 0x20f437686cb0306) (w 0x15c3eb814907fe 0x13a20c1c16d028e 0x60c2618a3b095a 0x79c20a814900ae))))) (q (q (q (q (w 0x5261608057828e 0x177a0c1c5df1161 0xa920cac1e700ae 0x1d5c07089a31372) (w 0x9645248183032a 0x24342e681490f82 0x1e3c0448a91120e 0x282441e81471052)) (q (w 0x5b43eb81e700ae 0x2a944d440e18006 0x28244a680550122 0x96407081e700ae) (w 0x3860b681470fae 0x21120a4c16d0dd9 0x65403141838ac6 0x1f02070c14701c2))) (q (q (w 0x38602b80e10582 0x29b409e8d1706c9 0xbe41808c4b02da 0x79c02b8a0904ea) (w 0x1b62080c10101c2 0x282408080e10032 0xbe202bc1e700ae 0x27ba070c1e70032)) (q (w 0x10cc19882ff039e 0x84402b87fd03ce 0x20340c189e68203 0x1dd426880910202) (w 0x15c3fe8bfb0d22 0x330c047410182da 0xa4c21d810d00b6 0x23e4d98083128a)))) (q (q (q (w 0x1cdc086c16d0a5d 0x23c05a80a90f82 0x15c07083010202 0xd92047c21103ce) (w 0x23c09e8c87127a 0x22452883b4811f 0x5b40f38057011e 0x1f041a48736811f)) (q (w 0xc6c613810b099a 0x1ff445085d1101a 0x5b452880890eea 0x15c047841b01c2) (w 0x3384070410183ce 0x1c540cf89f48307 0x229401c8089005e 0x22842e887fd0216))) (q (q (w 0xe60b68775013e 0x60c01c831b184d 0x1f0404f844b191e 0x3843ba810104ea) (w 0x23c20d880d07fe 0x79c02b88a10d02 0x31ac24a403982da 0x42e02b85a28203)) (q (w 0xb141bf82c91185 0xfa422284a90466 0x32c401d821b15a2 0xa3c66180890e6e) (w 0x4f408087570216 0x25bc09a802f039e 0x1a0448680390356 0x228454886450d22)))))) (q (q (q (q (q (w 0x1ec20d880d17f6 0x1ff40f3808f07fe 0x5b4070830100ae 0x137441e40398032) (w 0x1dd41ec87fc811f 0x114612830a81c3 0x5b453288a501ca 0x20a43c7814d0006)) (q (w 0xe43eb80570ffa 0x4063ba880d013e 0x2e94118806519c9 0x2e5c1938167002e) (w 0x1e3c044805d18fa 0xc05587751052 0xa4445401782da 0x5c1ac8c7d172e))) (q (q (w 0x20c3a584150112 0x5342db8063010a 0x38408087c10156 0x51c01c805703ce) (w 0x5e0b680190eea 0x15c0f380b902a5 0x20e00b80658836 0x1dd439b8095146d)) (q (w 0x18a070c16d0f82 0x20c0708ca1010a 0x51c01c87d703ce 0x5e00b841b0032) (w 0x2a402b82f50269 0x230a00cc1e7002e 0x12a4255823307d6 0xb243ab803b078e)))) (q (q (q (w 0x15c3fe8089034e 0x32d409e8ac10d22 0x1f5c4548645002e 0x19400c87370072) (w 0xa3c2d1403b82da 0x15c0f380b50076 0x58c2d1403b802e 0x5b4506811480c7)) (q (w 0x1d5c0318a3c80cb 0xaf41d0814f101a 0x1cdc01d87c1146e 0x15c45486450032) (w 0x5c0a380390fae 0x117c188401782da 0x2eac61982a30732 0x20a441b8b471226))) (q (q (w 0x2324450866d0ffa 0x1f0448385cd1522 0x168a00cc16d0006 0x2a401cc94d14ce) (w 0x15e0b68bfa8077 0x20e0b280510265 0x136415c830f07e9 0x1a4416b8357182a)) (q (w 0x224414878f0c8a 0x15c0b680030e2a 0x4f40b0875711ca 0x2a400b80831276) (w 0x1c7a070c80d0f82 0x5841ab805b13f6 0x4d40b6813d02ca 0x384080c0570c8a))))) (q (q (q (q (w 0xe605480390152 0x38601d80a90201 0x27ec2dc87390fad 0x17340178033006a) (w 0x2a44483892b121a 0x1eb46518837168e 0x22405488290f1e 0xce001816d0f82)) (q (w 0x1a5426c898511c9 0x312c0af82d70c96 0x1c54426803308ba 0xec04480e10106) (w 0x5b405480170072 0x250c5ea871e8067 0x23943ab845d0192 0x13201ac16d002e))) (q (q (w 0x1c7a01ac0351946 0x30a44a1830108e6 0x5b400b88e50eae 0x2a44a6884d006a) (w 0xcc06886f102ca 0xcc37881650b46 0x136434a848a8067 0x1f5c472815716fe)) (q (w 0x2a4422871f0eae 0x5c07c807f01b2 0xca01ac03301da 0x30143d640398cd2) (w 0x5b445a403b88ba 0x36438f803b0193 0x24b401c80f90fae 0x1f04406803301da)))) (q (q (q (w 0xd44422403b806a 0xec3e080f90e3e 0xd401c80ed125a 0x102a019c16d0066) (w 0x68c4b0403582da 0xee05b81428073 0x3864728c9b09b1 0x2b32080c2bd02b1)) (q (w 0x291c31c410b87fe 0x1d5c38f80e3029e 0x5b45fd864505b6 0x2240178a42822b) (w 0x253409d813d109a 0x4540768baf1232 0x206c01987370b6e 0x53a0a3c16d002e))) (q (q (w 0x19143ab814f857a 0x1cdc0a387c117f6 0x1920a9c16d0066 0x22458c8135027a) (w 0x1f040a980ed129a 0x5b40198737028e 0x2241188574828f 0x1c544118101067e)) (q (w 0xa8c3ab81891632 0x5b439b82bd029e 0x191403b80910066 0x1f042db863517f6) (w 0x4060b68147016a 0x1af42dd82010a9d 0x320c32b80eb13e2 0x10041ae8501107a))))))))) (q (q (q (q (q (q (q (q (w 0x345406083e91136 0x1e3c65880190cca 0x1ff416d87371052 0x2a4435b88a10d02) (w 0xc14a880d0742 0x1e4017808902da 0x4d409b849700f6 0x5c40d80ed0202)) (q (w 0x12540b6803313fa 0x267200cc1010ffa 0x172c60a8ac1047e 0x6409e81630e2a) (w 0x20a43c78bfb0c8a 0x5c40d80330e6e 0x5b400181010ffa 0x2ebc08080628033))) (q (q (w 0x45200cc0190f82 0x640198737016a 0x53a031c0171036 0xcc39b8bfb0c8a) (w 0x18c3e080190eae 0xc3c461401982da 0x11ac23783e9061a 0x239460782c9021a)) (q (w 0x1ff402d8c6b0eae 0x4ec00b80330e6e 0x266c04480b701f2 0x643eb844f027a) (w 0x144032405b82da 0x4ec019873700b6 0x266c04480b701f2 0x643eb844f027a)))) (q (q (q (w 0xbf410f405b82da 0x16dc536861f0602 0x252415b818902da 0x16c3e0826b17aa) (w 0x4ec044813d005e 0x3e405b899b089e 0x16e0b680190fae 0x321c45a891111c9)) (q (w 0x1f5c00b826b00c7 0xcc02d8cb10032 0x9c4031406582da 0x32c403283a114f6) (w 0x5c40d805b101a 0x5b400c87d70066 0xce0b688c48033 0x220a02dc0f31349))) (q (q (w 0x1dd4044884d006e 0x9642a8403782da 0x2f32031c7d719de 0xac2032c39f1552) (w 0x643ba826f0752 0x2e7441e40b78156 0x206c3d181430ffa 0x1dd40a68295002e)) (q (w 0x128451940c18032 0xdc0b3802716ae 0x1dd40a680171036 0xc0442487d70032) (w 0x20bc67282b7016e 0x2ac137880d0e96 0x1340608088806f 0x21243eb80370e96))))) (q (q (q (q (w 0x2dc18080ab04de 0x2dfc5b5403782da 0xadc672807f0fb2 0x1c7c4be826d0552) (w 0x211405b8301006e 0x227a01bc16d0156 0x1cdc4068cb1012e 0x108423f409782da)) (q (w 0x8415386770812 0x17e43178125091a 0x227c4bc86990d22 0x2e43bb845d01c2) (w 0x239404b843f083a 0x5c40d878f0eae 0x1cdc00c8775029a 0x11fa04bc16d006e))) (q (q (w 0x9bc20e80b90a0a 0xe0c22a40b7806e 0xb34510868d0b42 0x17cc43d8829108a) (w 0x24e4431869109b2 0x2b040b6814d101a 0x218c322805b0fae 0x2dc4068cb11272)) (q (w 0x53401b8737012e 0x643ba80171036 0x5340b68290806f 0x643ba80370f82) (w 0x9ec1c38454812f 0x1a442cf85a109b2 0x15442f9886310f6 0x1f5a05bc16d0246)))) (q (q (q (w 0x944138828505d2 0x16141c3857f08aa 0x241443d859f0b42 0x107441485f10be6) (w 0x5c40d8845012e 0x19c40dd831c8183 0x128c3ac864f0a5a 0x263a070c00302da)) (q (w 0x20a43c780e1070e 0x4940b683bb1036 0x24422b84130182 0x2dc04a8737083a) (w 0x20a400b881b108a 0xdc3e080190eea 0x324625816d012e 0x643ba814d006e))) (q (q (w 0x11744358872806f 0xde04b841d006e 0x86a04bc16d0439 0x5b410c40b782da) (w 0x3860b6821e8183 0xcf2075c16d067d 0x5b4091410182da 0x4560b68126821b)) (q (w 0x4a2091c16d0249 0x5b4150412582da 0x4a60b682a2824f 0xa7a09dc16d0675) (w 0x5b4152414782da 0x54e00188f0829f 0x2a8a0acc16d1541 0x5b42db418382da)))))) (q (q (q (q (q (w 0x6960b68906832b 0x2a420d3c16d1141 0xc2df41e782da 0x160018004840b) (w 0x171a10cc0030b89 0xc345421b8006 0x87e0018656843b 0x1962115c003126d)) (q (w 0xc1a5423f8006 0x9d600185b884e7 0x2992143c0030b79 0x5b429d428982da) (w 0xa460b686f2851f 0x2aba044c16d0111 0xc54c42938006 0x77e00181de853f))) (q (q (w 0x190a08ec0030239 0xc34d42a18006 0xa960b688888547 0x1aea153c16d160d) (w 0xc45e42ad82da 0x5b437442c182da 0xb5e00188dc858b 0x149217ac0030a59)) (q (w 0xc12942fd8006 0xc260b68b7284a7 0x310a185c16d1329 0x5b45f443118006) (w 0xcb60b683bc863b 0x97a198c003097d 0x5b4267425f8006 0xc63a433b8006)))) (q (q (q (w 0xc0b68592867b 0xd260b68c08867f 0x263a1a5c16d15f1 0x5b42ee435182da) (w 0x5a6001816886af 0x2c821aec16d12e1 0xc193438982da 0xe660b68c50864f)) (q (w 0x300a1d4c16d1871 0xc64243ab82da 0xf660b68712877b 0x308a1efc0030ca1) (w 0x90a1fac16d0006 0x5b4619424382da 0xc0b6879c8803 0x102e0b68cf88813))) (q (q (w 0x334a20ac00310b1 0x5b4665443382da 0x108e00184228877 0x22421cec16d0739) (w 0xc541445582da 0x11be0b68bec88d7 0x41a23fc16d14d9 0x5b45da41078006)) (q (w 0xcae0b6832a890b 0x2452245c16d0edd 0x5b4164449182da 0x12560b68d408593) (w 0x267224fc16d1a75 0x3492254c00302da 0x5b461844ab82da 0x12be0b68a88895b))))) (q (q (q (q (w 0x269a25fc16d1321 0x5b432044c182da 0x5b41bd44cd8006 0xb960b682e486f7) (w 0xfc2267c0030eb1 0x5b42d243f182da 0x14960b689248a03 0x124a1b0c16d06c1)) (q (w 0x5b4364449382da 0x8960b682248a5b 0x2b6a297c16d1a99 0x5b4130453b82da) (w 0x153e0b68a7a84c3 0x65a049c16d0125 0x5b4502419782da 0x158e0b689a28ac3))) (q (q (w 0x1ed22b7c16d1449 0x5b456c457582da 0xc0b68a948b27 0x4fe0b6813e8b4b) (w 0x28d20c2c16d0309 0x1422001c00302da 0x5b42c7450982da 0x6ee0b681ba8b1f)) (q (w 0x13b218fc16d063d 0x5b42f744ed82da 0x7360b681cc8b5f 0x7b2023c16d008d) (w 0x5b413c41ed82da 0x5b60b6834c84f3 0x2d1c0ca86350251 0x8b21a6c7c10112)))) (q (q (q (w 0x1dd22d8c0890462 0x24b4643814d156e 0x16bc4a087568b6f 0x179c22e85b7002e) (w 0x16f620e8a5a8b73 0x1dd401b894115c5 0x16f40f680891336 0x5c2dc83d50556)) (q (w 0x1da427341ed8b6e 0x16e60f68077129e 0x2442dc8c4b0699 0x16e61ea82ab03da) (w 0x2c43ba85b704f1 0x16fe1ea82ab03da 0x15fc2c284851089 0x2a1422e815904a2))) (q (q (w 0x2242df8737057a 0x1f040f6807b0122 0x1ee2dc83d50556 0x1f0439b859110f9) (w 0x1ec4cd80ad0eea 0x7b400b83d50556 0x1216436847e80f7 0x174412885b7021a)) (q (w 0x24462581a702b2 0x266c3ba87c103da 0x1cdc05887748b23 0x20a42db84ed09a2) (w 0x24400b881b0f1e 0x164404487c103da 0x229a2c8c07b0ffa 0x1cdc3ba8c7d028a))))))) (q (q (q (q (q (q (w 0xaa405980bb0112 0x7b4048807b0b22 0x51608d896c80f7 0xd0a0f6c0b911b5) (w 0x50421142a981f2 0x108e4cd820a8283 0x404170c2e1016d 0x193430f81230b23)) (q (w 0x16de68281950ba2 0x6a22dcc0dd0b75 0x91c620417b82f6 0x19340d4c2c50276) (w 0x187c0ca45bf832a 0x17162b988ae8b87 0x2222e3c4190935 0xc9c0ca45cb9352))) (q (q (w 0x167c2b381268bb7 0x136c47445dd857e 0x2d2a2f5c83f04de 0x9d42e043a38746) (w 0x20a43eb83030bdf 0x8c17445f18f1e 0xa6414445f585ce 0x1b343c242998c72)) (q (w 0xeac26e83051192 0x93c16281e7034a 0x183e3c78829107a 0x1f5c12c8a77025d) (w 0x102c1fa461799de 0xcac322863503ba 0x102e454819519e2 0x1e3c41488370c1e)))) (q (q (q (w 0x102c2044625907a 0x20a4312843d0ffa 0x102e275883d0f1e 0x206c205830508fd) (w 0x29dc05280630136 0x102e3eb825919de 0x1d8a1a9c0a906a5 0xcd41734625829a)) (q (w 0x6542e685d30c52 0x65a317c259034a 0x5ec4d444cd899a 0x34ac0d3417b83e2) (w 0x121c13041f186c6 0x18c666287c0890f 0x154616180950aa1 0x15422e7c5cf13d1))) (q (q (w 0x23cc112455184b2 0x17b408346418ca6 0x2d0c0648405058a 0xa6c24281228c87) (w 0x69c2e8858f063a 0x121660d8088863b 0x1782325cab911fd 0x11a411545e1850e)) (q (w 0x17440dd82f50822 0x6bc124464f834e 0x93c43b8303060a 0x2341ac4249844a) (w 0x7440eb82fc811b 0x6542e982e90b76 0xbf616b817885d3 0xd622ddc2870cb9))))) (q (q (q (q (w 0x70c101465186e6 0x18520e1c22d045e 0x106e053841b01ea 0x106e20d813d1479) (w 0x1a7410c819110ed 0x31241bc8c1f09fe 0x15c36b845d14f2 0x69436681950c6a)) (q (w 0x5c40e881d70112 0x2c467882591492 0x1856044807f01b2 0x65430f8c5b012d) (w 0x68406581870056 0x28ac5de8a2d0312 0x4f430a8a5f04c6 0x2c45338089154e))) (q (q (w 0x1445588413005e 0xae5708c6500fe 0x19b41ee839f16cd 0x255422d835b034e) (w 0x144638802b0ce6 0x2b840588c65005e 0x4e420d890f00fe 0x4d457080b1027a)) (q (w 0xae57080b1027a 0xaa058c45d1509 0x28641ac402b95ba 0x4d620784528197) (w 0xd22131c0530111 0x134609836509ae 0xac4018b87029a 0x103e2e4823e87bb)))) (q (q (q (w 0x3162229c0ad0ce5 0x1bbc22b835900fe 0x2e2230ac0ad010a 0x109432a447788ee) (w 0x1ad4246848f0a66 0x15240d385e50d12 0x22041dc839f07a6 0x21c406c84ff12aa)) (q (w 0x17403543b98b56 0x83c6028a5f125e 0x1c5a02ec301027a 0xf4c1cb81a70d12) (w 0x189443883b900ba 0x46406c807d16a2 0xd6422880290222 0x106c09e843f08ee))) (q (q (w 0xf7437780ad0056 0x29c0158b9f010a 0xae0158c890056 0x1760458313021d) (w 0x4f4013831704b5 0x2e7c0538c890056 0x540378c78804f 0x4f4079805d030e)) (q (w 0x2e7c0538c890056 0x99c1aa405d804e 0x2e2400a8359030e 0x13f407980ad010a) (w 0x9c02e80290826 0x4f464480a7173e 0x4f422740278056 0x27f2013c02b004e)))))) (q (q (q (q (q (w 0x8ec2ed402982c6 0x1164226845a8057 0x55c4e8875480bb 0x1ae09e8881115a) (w 0x193a037cd170111 0xe7203ec9f907d2 0x157441e408b81b2 0xd7c41e41118b3a)) (q (w 0x11a424581110b12 0x191414a88250f1a 0xa92088c0570dae 0x10ca08cc00b001a) (w 0x53a011c023004a 0x6c4060420f84b2 0x79404440c18366 0x7964f580888367))) (q (q (w 0xe6212dccfd0111 0xd0c0444313860a 0x247c2ee8446862f 0x32aa1a1c87b0b9a) (w 0xdc21aacb430b4a 0xdfc006801d0786 0xa2445380c90d02 0x1e1c40981a708aa)) (q (w 0x180c267400d8a9e 0x1a04263837f0716 0x7c21b8c1a70192 0x290401f8123004a) (w 0x247c1e183eb1966 0x694064809d0bf2 0x48a012c401032a 0x17441968cbf1652)))) (q (q (q (w 0x12d20f8c1a70d12 0x219421d43b98666 0xf76249881a87a7 0x83a1e9c3d30a35) (w 0xd5c3ba420f813e 0x11aa200c7791826 0x27410d441b87f6 0xdc40b6832d082a)) (q (w 0x5c40b780e0882b 0x1054543832a884b 0x69c34487af1662 0x101c0a486cb03fa) (w 0x111c04f816c888f 0x524365880503fa 0x337a223c0a5080e 0x8c4080444d8cc2))) (q (q (w 0x113e0e189e88203 0x1f1222ac463067d 0x116e3de87b9067e 0x1efa23bc4931075) (w 0xe4e21983ab0726 0xa2225ac3fb1881 0xfb463744fd813e 0x2ac07a8af48a37)) (q (w 0x200220fc41f04de 0x164a299c3ed051a 0x86c34f455d8c1a 0x155404b45a589c6) (w 0x3124418455581c2 0x68c2e7844e8bb7 0x1d0c0a087b6889f 0x5063dc877d0f5e))))) (q (q (q (q (w 0x48c048802f089d 0x173e0d385d10512 0x1f6c3d783eb0c9d 0x10422eec3e90f9e) (w 0x134e41887c509a6 0x1ae427780651049 0xfbe1f7824880cb 0x161c181852d0335)) (q (w 0x8fc54d86090a46 0x86c13a82870d62 0x8aa291c235001e 0x17440dd87b904ea) (w 0xbd4032452d834e 0x128c1f5852d00fa 0x1cf41f482d109a6 0x48c02282890376))) (q (q (w 0x2022032c1a70ba2 0x50c05240b38166 0xefa0ddc091013e 0x101c01a8cbf03fa) (w 0xf40218957014a 0xcac34486cb005e 0x3a408d81a70bca 0x6bc0ee83f483fb)) (q (w 0x33c44db809b060a 0x27e41958641049e 0x20043fd87b318de 0x1fd43c187c917a2) (w 0xb460ca86350236 0xcaa058c0b10149 0x2cc64843bf9656 0xbc09740b39002)))) (q (q (q (w 0x14b6048892e89a7 0x173a05cc0b9089d 0xdec044458781d2 0x1782301c0e90b0e) (w 0xf402182cd082a 0x224015849513f2 0x1fd43c188010b0e 0xa5427f86030ffa)) (q (w 0x173c044458781d2 0x161c47f460d86f6 0xbd42e0458798ce 0xc0c00f82450cab) (w 0x102419589f9060a 0x211412c8639152e 0x3a441887930f8a 0x1f423684108caf))) (q (q (w 0x59c57e861480fb 0x312c03e80628823 0x195c3e0878f1052 0x10444e1406387da) (w 0x29422e8afd08a2 0x124c1ab8729136a 0x1ecc63785510c82 0x3a403187fd1002)) (q (w 0x18e47f858718ce 0x13fc453816d09a5 0x113a208c77f07aa 0x484015808900a6) (w 0x1dfc3e784110122 0x292208c3fb0e06 0xbc01e8957082a 0x173c09184d38112)))))))) (q (q (q (q (q (q (w 0x13fc0d385d10822 0x10463bf87cf07aa 0x154622e8a8518bd 0x18c3e684110fad) (w 0xcac2e784d28823 0x134e07483d509fe 0x134a2c3c8310f26 0xe62269c78f1052)) (q (w 0x201464b81d902e6 0x8ec0fe82c7060a 0x22432f89af12ae 0x193430f86cb005e) (w 0x6542f2832b0b9e 0xa541ea84ff0236 0x2a14052417381d2 0xd5c0fec45d08c6))) (q (q (w 0x161c0b984d28c2b 0x320b9c41100c6 0x24405283ab0b2e 0x113c05c84af0ada) (w 0x173c02984db05be 0x30a006c1a3025a 0x31cc40c80b98842 0xfdc0ec83e507c6)) (q (w 0xbc165839907e6 0x22401584950476 0x1c2c1828303001a 0x187c1fd86cb0752) (w 0x46c0ca85e50c9a 0x104414a806309fe 0x206c40f88130f0e 0xbc195400d82e6)))) (q (q (q (w 0x1f043eb8c4b0c2e 0xd5a061c00d00c6 0xefc0b9c7db188a 0x13fc2238a8508ba) (w 0x30c006806307aa 0x10462a881728187 0x124c15f80b106ad 0x30c40f881b0f6e)) (q (w 0x360a6800d00c6 0x27e4017809f025d 0x1f44fc40638656 0x1ff430687c10187) (w 0x206c414878f0fae 0x222097ccef108a 0x128c10f4447889e 0x24a411f44d382f2))) (q (q (w 0x200430187da8b0f 0xb2c18282fc8b2f 0x1254301cbf9058e 0x2f4419585cf0112) (w 0xfb43fa87830f92 0x165e47f811b0b2e 0x11aa30bc3ed025d 0x280c34487fb0996)) (q (w 0x69c18f80090376 0x1fd419589f9065a 0x11b423487c90f06 0x734637849306ae) (w 0x185c5e888010f66 0x3409785970236 0x113c62e412f91fe 0xbae175802f0122))))) (q (q (q (q (w 0x133a227ccef006d 0x10c01e83f704ea 0x12ec044802b0192 0x132e3e7877f0aa2) (w 0x9d419686b91095 0x20c43c98bc30732 0xc1424a827d0476 0x1b0c0ca861f17f2)) (q (w 0x5c417644cf80ae 0x176c31086231246 0x174c196846307ee 0xbb602b86d7032a) (w 0x50c05284cf0596 0xbc021803d0122 0xcac4fc827d060a 0x12ec044849517f2))) (q (q (w 0xa5427f84cb01d2 0x13840fb85348997 0xea430085c90aae 0x1ad4115823f023a) (w 0xfdc251864d0dae 0x179416382cb07e6 0xd5c064819500ae 0x1dfc3ed85510faa)) (q (w 0x188a08ec4ff0f9e 0x29fc06083050606 0x22462e83a90cbe 0x173c326861f0ba6) (w 0xa544188841032a 0xbb405240c181d2 0xb2c182802f12ae 0x16dc021803d058e)))) (q (q (q (w 0x22424a8bf90476 0x47407480c10b9e 0x3408d844f0996 0x157a060c12f052a) (w 0x31ca08ec4f109e6 0xfdc1f283e30172 0xb2c182802f07e6 0x2fe411d85b7058e)) (q (w 0x207c25d8089092a 0x7641cc40b99036 0x257c04484950476 0x25cc38583050606) (w 0x193430f83fb0752 0x13fc05c8819032a 0x1e1c0978295001a 0x30440d87cd1026))) (q (q (w 0x30620887d68173 0xda176c0b9025e 0xe6617680e9001a 0x2e43e281bb13f1) (w 0x13ea208c2ed001a 0x2446208ba502ce 0xadc4fc814107f6 0x2e44aa89b1057e)) (q (w 0x34208839905da 0x113e49983568283 0x944466887b0b31 0x2d1453b81890be6) (w 0x139422781bb1176 0x10f40a080a501d2 0x139417683990822 0x3605c812f001a)))))) (q (q (q (w 0xf7a031c0630f89 0x128c1fb823f0502 0x1df43df8a33065a 0xafc16382cb0f72) (w 0x27c4fc414181d2 0xefc0528141089e 0x2e4097839900c6 0x292006c2ed001a)) (q (w 0x33d438540638926 0xfc418f8089189e 0x206c3db82bf17de 0x2e400687cd103e) (w 0x35a006c14d025e 0x13944668aef011a 0x154c37d408d89f2 0x6844f18187039e))) (q (q (w 0x23405cc81d0312 0x35e12787da811b 0x32097c3470965 0x2920a0c3ed002e) (w 0x2ce40084630166 0x68c0598c1106ad 0xaa059c8010ffa 0x4ba0ddc4950c06)) (w 0x1d242c184b701ea 0x18a407781890122 0x96448b8637136e 0x1eb))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1035928527730253856),(1,279804675381690078478268121120),(2,220454363152390),(3,986406528108871734),(6,127008224264223),(11,1794160),(12,1302640),(13,1058466321506164911),(17,58830448975883),(18,2332732150294427396269865938714655),(19,1761313),(20,118208171581585),(21,34155843964615892427595790),(25,66528238829624),(26,517964540790104090),(27,7651328026),(28,1040432130981879922),(29,1058472920454783090),(32,10201292833),(35,1035941176207073312),(38,1884343),(43,413),(45,12550856861),(46,968387732626915470),(48,1058466323385409650),(49,963836848294518816),(50,492786361158871083988540891288117910429722),(51,15168135282),(53,15704342561),(55,113810192195630),(58,119309226369078),(61,118210050277488),(62,20106601902536183356552592840787746839),(65,7637668203529170501777),(67,64382089098023535004270728),(68,1425454),(69,8080070268882895724566),(70,411100149998611599061347290816079211667503),(71,1053905542240329827),(73,52895744001403356337938458),(75,1360113478899384334),(82,1753174),(83,10604478497),(88,127007485272150),(89,8523323604194109800480),(91,1360113478899417102),(92,747786816643492058105578922031),(94,134704066871402),(96,8523328109443474210848),(97,2454419177555686444891673930760223),(98,465522895143708307142464802077541291606022),(99,10200817688),(100,6174736416),(101,968390482211733654),(103,7969808679346279465096),(104,824246153520562329),(105,932347938948333688),(107,837701420219498528),(109,102816082419832),(112,1360112928808026126),(117,175925618933792),(119,1414162721943052317),(122,4605423787307380119251907756879267599334432799),(128,175933739204640),(130,113812742332561),(131,386577386038335460941741772061737450971162),(132,1277980),(133,1666456670857748530),(134,1288047087694594070),(136,579392512634829878631049125920),(138,1288047087694561294),(140,517972787932028935),(142,202317723639856),(145,1288047087694594062),(146,1288046537603203086),(147,1396146674501828630),(148,1396146674501730326),(149,16375799922),(150,127008761110703),(152,1040449725315539103),(154,972895731307823218),(157,175925887434784),(159,409870999954382877),(160,127006075904031),(161,1058472920454709362),(162,981886983817388059),(163,1396146674501828646),(164,416),(165,819742003263963166),(167,1396146124410372118),(168,8117414171977224265882),(169,32342455257719094366240774),(170,102814941667361),(172,30790016974870),(173,102264782659642),(180,4169414570652834480157),(182,2332729671694228797331117286088726),(185,6863008512680447655968),(187,111234457600773039487164461),(188,14905419600110310195234),(189,70730646787499311108546702),(190,129208120205519),(191,124259512541298),(193,544983387359035417),(194,837701420286599200),(195,12081004712),(202,432),(203,517973337956999210),(204,10847144907794660253702),(205,10847144912192706764806),(206,8486344543255389225080),(210,420),(211,428),(212,11806735941478715457568),(213,120410684514446),(214,2170465433432160323809056613744671),(217,102815948431406),(218,1441184320109928477),(221,299615645351080692760503910431),(224,1040455770481934478),(225,833264898855452814),(228,8080642294766793973914),(229,100059585044512),(230,927841584031326240),(239,2140029502325308604422),(240,10994736874783114616842),(241,10994736881380184383498),(242,842268248410013742),(243,424),(246,127008022913138),(248,19109802600157536914418208596644020230),(254,127007485534297),(257,98967926169768),(258,218255339896838),(260,130307833036987),(261,69823362131476081516896302),(262,56220806500664650986938394),(263,93695994163116321102151711),(268,222653386407942),(269,224852409663494),(270,30226576990133590396829724),(271,1824012830304206920),(272,8523413693780991590574),(274,1441218405239021600),(276,792729752825872427),(277,1747451636638908488),(283,71032915284523648158122098),(286,11142342353119804121105),(287,1837523629186318408),(289,1441218403963764753),(292,3568541202006726980068712615176941253043683344),(293,6899870500373311791134),(295,66524144861216),(297,14351832620417824284678),(299,8486488680432690905202),(301,1058448728111824942),(302,932353976664580118),(303,4206118886174890213382),(304,47834259308566),(305,113809185431598),(306,100617462112370),(308,12148170866),(310,842273745968218226),(311,12282388594),(312,12550824050),(313,1769969634775760968),(314,213857293385734),(316,7637771763223741333535),(319,120410080534685),(321,12282355879),(323,216056316641286),(324,17594266632214),(325,8707854111269780349043),(326,1585333595462623264),(327,10551893412126692425745),(328,4243215057748501389391),(329,14942272545964605792262),(332,18136064266755552825303066),(335,15089702383366206349318),(336,31133529438104465258635274),(337,299613227610234533879222730786),(338,517972787932479526),(339,63779392733266),(340,1058448728514617486),(341,102816619053134),(342,747805852612901954708832616486),(343,69823841746828046554751146),(345,121510732693532),(352,50180385232885341968731617219062284294),(354,4026925088),(356,25841274978329),(360,38884340952089903297910337349481660447),(361,12416630957),(362,579425762190501391540126408879),(363,1823983689890258959),(364,102815075917981),(368,91276150149420264703877134),(370,71952335094390630085134960507564015639),(371,1414163272303001642),(372,247606143921333798935885725702),(373,427433537457272606350214708880281610412047),(378,14351814606019314769930),(382,247603725626923168463912689679),(388,517972787932512298),(389,26391433527334),(392,1837523629790265373),(393,3367551376800415157656411500290138221190660130),(395,1058448727105191982),(398,56523849355593576647745559),(399,62126165319697),(400,1058472920119418994),(401,61484056442545548688442607980019204146),(402,282276625233717865230715060255),(403,1072086298937728802744458010638),(404,747786512751789650465547075598),(405,409860003831472142),(406,6107537434),(407,846816880043695580120248672326),(408,3689758668148806246429),(412,8154447287109207810198),(413,1012721393541430119660534341646),(414,14942272559708702466054),(415,36574212409954727765934112),(416,569514684466311547505743290383),(417,127243907144467899847467030),(418,1017931726977564786),(420,544997684231733304),(421,411078048925814595148352666896638757109794),(422,8486322024703603441686),(423,120410953392282),(424,66527433523256),(425,716158662683533454),(426,284756435538831614969550995487),(427,544997683224838176),(428,14228750536),(430,1441251946517626912),(431,4169414566804074143778),(432,819741996754403358),(434,10604118049),(437,12027664488512367419398),(438,12027736546106405347334),(440,284757040333796326963105349664),(442,113652235457531251960594505),(443,87421509443607),(444,1035946125889749142),(445,355810211233259546),(446,8523413693229088161951),(448,124252666609715),(450,684594975807381527),(452,1441254696504721440),(453,6937391256114866212516770131591240),(454,1049459124130234482),(455,85222218473561),(456,3948067134974747598862),(457,70728875503692085631205408),(458,1908873),(462,8080367507011749019670),(464,819738702582046743),(465,13355924648407215857675),(467,12175256455500821782538),(468,11806956639300933353504),(469,3758489632),(473,8670987648019868377263),(474,1053962723422486682),(475,1053962173465305230),(476,6368961373795883984928796530057262),(478,1072086299343593208860675162126),(483,3959816221),(484,1630361895557636173),(489,581888342202947982872447025183),(491,86871620321313),(492,91282533294879697443012622),(494,8043325401176138506272),(503,3568541202006726980074757391871487186559057952),(504,2176968032515577339926),(506,136122750940485778154724214206602305159174),(508,15167873138),(510,10201727009),(512,819741999505866782),(514,4026990623),(516,247611886318976968973818789919),(517,4746623645330913172654670922121247),(519,247613398103517349159771635746),(521,119311441690777),(522,156546838469044242619863246397053558013962),(523,1058472916629209118),(524,120410953375858),(525,34155032303373048438931462),(526,14430134386),(527,986388934245425266),(529,69822365953252905672663086),(530,166029410197518),(532,113652751966364216383176756),(533,14832853192),(535,109412029908202684592807978),(536,1103500118286581875),(537,58830449360938),(538,100065222721584),(539,8634112154473641828406),(540,299615645351215808447584280610),(541,11806974655902626807840),(542,127008761372879),(544,121510733349021),(546,1540279456911474758),(547,1040432129304018990),(548,1540279456911376406),(549,1540278906820018198),(550,470998320466051795553780915749505871372314),(551,64684246509223172200906784),(552,14832697501),(553,1035946125620879474),(554,36574212409954727765925920),(557,69519949756156493655621664),(562,8523328116583991533599),(563,12618117929805699014681),(565,23575750736071234615853062),(567,113259898961952),(569,103366643867802),(570,968391028141899890),(571,8486011236745218547744),(572,14564376781),(573,788217356501598353),(574,120410617741466),(575,4026990624),(577,129206509478058),(578,127005942538286),(579,3357699275819103510550),(580,101167352111254),(581,11806970149549589790752),(582,1558296054712582170),(583,1558295504352788506),(584,7870322672225898957079418149060642),(585,544997683157721120),(586,62126165450784),(587,788217906391629969),(591,95667175751712),(596,15052993574142812094489),(597,1441235451695824951),(598,93468018745393),(599,91268995489841),(600,986406526230118514),(602,100065222729785),(604,968391028410359922),(605,1058472918307430514),(606,103916399558813),(607,62565896143685233074757654),(608,2213875027614258954266),(609,8670987648569691291822),(610,1058466322848276639),(611,12618090910408166268998),(612,1040451924875927735),(614,284758551601661215156275036194),(616,355810211233259542),(617,2028471244718340748745637368234018),(620,193520221224992),(623,194620672491619),(624,194621209362531),(625,194621209395299),(626,129208120270962),(627,15705358563),(628,15436898419),(629,15705333875),(630,247615513834305575259969101846),(635,1040451924674601102),(636,1058472920589369458),(637,5903665253401217867913),(638,391843406298734618),(640,86743637538542289527496718),(642,118211795632242),(644,11437526309087280939033),(645,1058456975590146147),(646,8671010167668145250461),(653,113261912399929),(654,13208413748962376736809),(657,741813905227145186456285178124637415035387698108864585738),(658,1441214007192518703),(659,13282196226605859799080),(660,128658296356969),(662,1040432131183337495),(663,544997684231725112),(664,32947139744630824428175394),(665,12987435631543344357408),(669,65893320177534707198853134),(670,130305953980587),(671,792729752825061391),(672,2069053383298060412922936460328966),(674,11585037196439035723823),(678,269902968788123804504984715298),(679,517963990832963606),(682,11142887365091109683214),(686,421967084667289578646179748031015021772834),(688,69521277926230652866912298),(689,11142315338119445266446),(690,123617129618055172626784290),(693,1053945129424240794),(695,70730646787462470421659686),(697,10551929453568162258958),(698,4026990640),(699,16443400371),(700,124808731189362),(701,1099007517198532722),(702,134155586650226),(703,134154512908402),(704,106393515609144219029667872),(707,2292159898610742275260147975987234),(709,1675403390463148084),(710,112443752355270242096021554),(711,247724370401951767),(712,792372901218956279758641651726),(713,767611684168065468537604784168),(717,837755300114530336),(721,1687696),(722,4206335084794386399238),(723,120407261962382),(725,113260301500449),(727,981897974370271261),(728,91268994965550),(730,120410617364555),(731,2176931999320511864846),(732,270248416054075421),(733,179772432924678),(734,1040449725315334258),(735,819734304602423328),(736,14315123789751604543522),(737,303),(738,86444911365854993513177102),(739,990912328974418034),(740,15089887040847405711394),(741,1053944578527313966),(742,3449143),(743,8523220016995036815386),(744,3514655),(745,3547451),(746,120960977199218),(747,3186959),(749,25233760344),(750,3772978823959487820298184087035927),(751,120410617389210),(752,25993897523210070901473286),(754,3408030),(755,118761685434482),(756,13825916982),(757,108206941353654798751948870),(758,3514653),(759,30225064149929771279663110),(760,56219182957496536773246982),(762,1414163272303001611),(763,6369256027704488171994453201109019),(764,3547423),(765,14499591230488700059682),(766,2211005499581924213504224828604426),(767,14794739135668052885538),(768,3187043),(770,12617998506),(771,3186983),(774,8523219964218478682138),(775,579390699135406464953406062624),(776,8560329705972183711912),(778,8523328073704715780128),(781,463901001343385614),(783,3547439),(786,102265185058849),(788,11437499272096421175318),(789,2892087),(791,4243016879570600337430),(792,837769593967476787),(793,102815746965618),(794,3547447),(795,3383611),(796,32989308665882),(797,4169216388078565064718),(798,1666447868322136114),(799,247606446115881701997610811420),(801,247615815364689620277586534426),(805,100953939995946005924724750),(806,3547457),(807,164713282785576419195440857789105092943895),(808,1040449725651321031),(809,11585073225236054728730),(810,2028377149487147582856308617043978),(811,450646446317627866892478971935),(815,1441214006924009504),(816,10551929453568162258970),(821,3481935),(822,3514703),(823,33853797224860848480419874),(826,1657386792527921199),(830,573055446647536724749984978595671617896482),(832,3514711),(836,3514715),(839,396364600662482975),(841,6494015110253986848910),(842,3514721),(843,1441184320109936669),(848,289712427268387664956875931682),(849,129207314800655),(851,127008761110697),(854,277330306866150144393750085666),(857,102816485359770),(858,3416427),(859,3481963),(867,3481969),(869,3416435),(870,3449203),(874,15436726374),(876,1053945129088696474),(878,103366643630194),(882,963870386419859479),(885,86441553801710807428620317),(890,11437373169657520111647),(892,108207347195519275251580986),(903,968370137823649937),(912,842273746773524594),(917,945869733147590762),(918,124259244089458),(922,986407080079966322),(927,842273747042017394),(928,16376414322),(948,1058448728514576498),(957,8080646800015688802418),(968,120410080764018),(971,1040432130981847154),(973,1540347076943732806),(975,7600896314770914394139),(976,824246703410585742),(978,932333094467453073),(979,481918149437308975),(981,120960977182834),(982,118761685508210),(993,124259512311922),(997,963872582959571002),(1014,124256962101362),(1016,120409074057373),(1023,986407080079573106),(1025,126454441230369),(1026,1666451723256750181),(1029,503637843795665278203456558679590902759458),(1032,1058466321506164850),(1046,120960977428594),(1052,819741997626818590),(1055,124259512279154),(1057,103366643654770),(1059,990912328974811250),(1061,13429720619805338624043),(1063,13825409137),(1064,1687672),(1065,13825720353),(1066,196819561537571),(1067,79172891189297),(1069,1058466873409683663),(1071,10551893420373096783894),(1072,3383655),(1073,3383583),(1076,127243907139973097386860582),(1079,126454038577241),(1080,119857371365409),(1082,11142315338119512449038),(1083,1396182408629731366),(1084,10552519497145815859222),(1085,3449209),(1086,12617998487),(1087,113813010899089),(1090,2941215),(1091,36574175471422334782791712),(1094,3383599),(1097,127008023109834),(1099,3088737),(1100,3088695),(1102,13893189647),(1105,6973711533054328791094),(1107,17594266599438),(1108,3383355),(1109,129206509478030),(1113,113261912399926),(1115,36573843430029008950460454),(1119,13892116495),(1120,103366643802285),(1121,33853022344527157685223464),(1123,8043712770668483002454),(1124,3481959),(1125,14362542169),(1126,1058473471284396146),(1127,13892698183),(1128,10738720910),(1129,846779546565034098),(1131,11142297321521979711530),(1132,121508585685146),(1135,87971601817742),(1137,199018853261347),(1139,13825720350),(1141,14206428078128464511811598),(1142,7018293144695921463842028973703194),(1143,8486434619096563007647),(1147,2213825479221526577166),(1148,102816283861146),(1149,113812742193227),(1150,932341340871843994),(1152,9664659489),(1154,3416379),(1156,120410416455834),(1158,3481903),(1159,119857237147681),(1163,3383607),(1164,100615985537169),(1165,3209985700644386029599),(1166,195611453197918226425913270294),(1167,3449175),(1173,463901001410535438),(1177,117659958714422),(1182,102815075917977),(1183,10551803340134145040398),(1184,12550643826),(1187,8671010163818981802098),(1190,932341340804694166),(1191,124259243876466),(1192,11031603344631304355874),(1195,127008023109774),(1196,118211393167502),(1198,8486430115490425069607),(1203,2066251526631850164238),(1205,8633787858466026315806),(1209,747786514412194790885234630746),(1211,14508844000472858901004302),(1213,87421577461793),(1214,102816686727321),(1215,120407261962393),(1219,8486484158686758821927),(1220,85772108242972),(1225,102816753819802),(1227,981886983817895994),(1229,118210050777247),(1231,13872496542212319518776),(1232,6862832853051513225232),(1237,10201014327),(1238,113262180835386),(1239,1441214007192444960),(1240,12215058489),(1242,927827290380279867),(1243,11437499272096421175334),(1245,13208332681418425950255),(1246,129207314800782),(1247,70730683775565250262589585),(1248,8634004010904221769771),(1250,481918149437284378),(1251,1053962723153674399),(1252,13824892983),(1253,103366643630231),(1254,846779544954421390),(1255,968387181327671449),(1256,87971601817753),(1265,1360149213027319846),(1267,120960977617083),(1268,1040432681274695830),(1270,96218677321870),(1276,409860003831472150),(1278,118208238706845),(1280,70730646877534465519370282),(1283,120410080772283),(1285,972895730905194646),(1286,9664077871),(1287,119852807954519),(1288,3449191),(1289,70730646931632093517963423),(1290,571994192503022884788084400151),(1291,113813010899103),(1294,1040455773099507878),(1299,8486322008206566809616),(1301,100616455323807),(1303,108203325485551235583762470),(1304,7261682063565781206096727329161263),(1308,129207314784410),(1311,120410617782426),(1314,1040427732532715665),(1316,4243233054552609906714),(1317,12215115830),(1320,1058448728716075162),(1321,856725236208822013031818412063),(1322,10551803340134145040406),(1325,1040449725517127830),(1326,12214255646),(1327,12214255649),(1328,129207784661197),(1329,129207784562893),(1331,788217356233130129),(1332,932332544308986001),(1333,129207382008015),(1337,129207314800733),(1340,10469965857),(1342,846849518089030855946956030024),(1344,10552501410720838311962),(1346,127008090284239),(1349,87971601694743),(1350,14497276083),(1353,87421510402081),(1355,32438948806682),(1357,14315123789751940145186),(1358,2454441465010640245104871706296354),(1363,102265050841121),(1365,8633913996085943459883),(1366,13577839586018541125680),(1370,13208413754460270772294),(1374,747785303825726813419417763887),(1375,12765561280205473407007),(1377,14905419600110645796898),(1378,767579045237236939775961128998),(1379,102816485294234),(1380,1058466322848276625),(1383,33853944681719847509622818),(1385,118761685827735),(1386,14497276102),(1387,824258249557745814),(1392,1245217),(1394,1378133375638200343),(1395,7564079388915934544008),(1396,13318999609771288756258),(1399,127008761258150),(1401,126454307012641),(1405,124807254859944),(1407,120960977158219),(1408,819742001720664094),(1409,120960977617053),(1413,120409073991837),(1418,13097638680886774136866),(1420,932332544577454225),(1422,3652689537967054733318),(1425,127007486197961),(1426,1058449279075868826),(1427,1062970472500002995),(1429,127008023109647),(1430,7637744776267170939016),(1431,1044962122311000233),(1432,8043618185727237677083),(1434,1044962121573064870),(1435,13208765035231608365154),(1438,127006881923177),(1443,1035927977369919527),(1444,1053962174002225353),(1447,1040455773166624918),(1448,127008023109787),(1451,990895282853224588),(1453,1040428282691272873),(1463,100615985512590),(1466,101716571013289),(1467,12550774954),(1469,10470162460),(1470,13577348635934797389872),(1472,13577348635934797389871),(1473,102264782405689),(1474,129207784300717),(1475,10604183585),(1477,12064621012759039246370),(1479,13355929156955920621615),(1484,10603847710),(1487,10604380193),(1488,7600878300365559554063),(1489,59485062437019639940397353020015870024),(1494,96768767614991),(1495,100616052662429),(1497,8634112174271495790734),(1499,127008760987814),(1503,113812742463633),(1505,61146921975065661993044060364001869858),(1506,1035927977906790439),(1509,1040455770481967273),(1510,13355924648408021327914),(1513,968375087236792473),(1516,8043708259925787664411),(1517,13872987473606244515896),(1518,129205234262191),(1520,120410080764061),(1527,544997681010171936),(1529,23878056036510077672480790),(1532,62126433886240),(1535,100066027577372),(1538,517946946456313882),(1539,846779545021571226),(1545,100066161795102),(1546,1441182120080048145),(1547,247606446115877198397983440924),(1550,15705161834),(1551,11437526291494759424041),(1552,108202661326189092844003375),(1556,14362214489),(1557,1058442131310518414),(1563,824254950418817166),(1566,123616354679158742280585245),(1570,102266795671609),(1571,8043708243427744768027),(1573,12214730809),(1574,13825916985),(1578,8117346603139205382289),(1579,819721108717821975),(1582,1053944579064004651),(1583,117660227149882),(1584,16949685320931284633034605010952142854),(1586,10470162465),(1587,13825949754),(1588,1693419987324821559),(1590,725166959234351120),(1591,113261912113209),(1592,113260167282721),(1598,927828392173494287),(1599,108203104088588605979025455),(1600,1053944575439527979),(1601,1053944574902657067),(1604,10604445729),(1607,1035941171509780551),(1611,481917599077490714),(1615,126457662546022),(1620,1040455772025577647),(1622,1040455771018895529),(1627,10671595673),(1629,102264782405665),(1631,12765664862997775466522),(1632,1035946124346056878),(1651,644071375254183978),(1652,8486322015906839584791),(1655,981886980864598043),(1656,517946396431958042),(1661,3357573164031870754841),(1664,12322780866295170981919),(1666,3506223),(1668,113254932553775),(1671,1062978719843836079),(1676,13577839579421807050800),(1678,86871619608606),(1679,3800385095994014294027),(1683,8634112156672665083962),(1684,91277847448039477437923375),(1687,14905446625006609326090),(1688,886401642377635721902182293551),(1700,127008761127078),(1701,15436406921)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568065 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4be2b883ff1605 0x137c2c9862d0d96 0x170425b86010c0e 0x9041228303136a) (w 0x3d432280eb044a 0x31bc12c8493014a 0x6ec04480b30f66 0x1ff43fa87831002)) (q (w 0x3429584ff0282 0x4b404440f598ce 0xc0c122855c8503 0x1141fa42ed860a) (w 0x229c1208245007e 0x12401540458812 0xe6606c84c0868f 0x298439481670119))) (q (q (w 0x65416689b50c3e 0x13942d183ab058a 0x12ec044823b1002 0x5043e4800d0ffa) (w 0x5fc031408d81ea 0x20043fe808d0f66 0x3407a84e50282 0x3d62208a6a811b)) (q (w 0x236046817d0019 0xfc20a0c09f0685 0x12dc05343bf857e 0x2360a6808c87bf) (w 0x3d61d88b2301e9 0x1f6a208c3df0f55 0x14cc4224441851a 0x96407744b3851a)))) (q (q (q (w 0x3be3ed87c50eb6 0x18dc49f82eb14a9 0xc1c1d4864510c6 0x158a175c7db01ba) (w 0x8ec414883d0a46 0x16dc21283e901ca 0x12430684d107d6 0x12ee0ca861f09fe)) (q (w 0x1fd43c181bb0ff9 0x2244288c670976 0x12ee04684eb025a 0x181c129837b0b25) (w 0xc0c04d81af0b82 0x8941f889b7060a 0x1f046258631049e 0x19143fe878f1052))) (q (q (w 0x132e0d285cd00ae 0xbb2267c4ff07da 0x73420280eb04b2 0x1fd43c18c6f0f66) (w 0x173402b8645099e 0x132e27f84cb034a 0x319a176c2ed0449 0x53425d88510996)) (q (w 0xc9c18782fc8977 0x182c0cd42fd858a 0xb1402182d70582 0x1e6c24c419b8b6e) (w 0x173c16a835b01b2 0xb560d386811952 0xb1c0cd8c610359 0xc4a24cc1d90596))))) (q (q (q (q (w 0x20c43c987db18ba 0x872265c27d0112 0xbc17e84f70842 0x110401583f307ee) (w 0x29424087cf0efe 0xb2c13e80570d22 0xa5411d8bf90996 0x125427f81950c3e)) (q (w 0x12ec21e800d002e 0x234275812d0112 0xd6c20184448883 0xfdc2ed83e5043a) (w 0x1a44146846307e6 0x69c34080570dae 0x16dc183802f0807 0x8ec5fc84cb0882))) (q (q (w 0x4b400b8089092a 0x3424084ff052a 0x10f40ca861f014a 0x110604684eb0976) (w 0xffc230836d0895 0xa7c2ef839d0cc6 0x19842b9800b01b2 0x1f14077809f041e)) (q (w 0x69c34085d10f26 0x6542e981a50b9a 0xd7c1e384028017 0x176c24084f70842) (w 0x83e02b86d708c6 0xbc029802b0111 0xfec1638701041e 0x5043be87c1089e)))) (q (q (q (w 0x1b5c0d284630bb6 0x1104060800b00ae 0x3427f843d014a 0x12ec1ea808d09d6) (w 0x12dc3d5400b829a 0xbac107c75b0283 0x2e1c005800d108a 0x6d214fc08d0236)) (q (w 0x191406e83070532 0x3642e341b580ae 0x24406482890942 0x2a1420c845d14b6) (w 0x83c0da87c48533 0x46c5c387db053e 0x14b214fc00d0016 0x36424d839d0af2))) (q (q (w 0xbae06485cf0942 0x4b40f680a508c6 0x7b61f68016825b 0x1ff40ec823b0981) (w 0x7b43fd879f136a 0x4b404481410236 0xa7c005808d001a 0x1044053412d98ce)) (q (w 0x2c08d812d03db 0x1ab41a8412d801a 0xefe04f83be86db 0x3641ab81410419) (w 0x2443ff84b108ba 0x50600382bf07e2 0x50405283bf0bd1 0xa7c005800d18ce)))))) (q (q (q (q (q (w 0xa22096c14d025a 0x1eac3a2408b8116 0xccc4f4808905fa 0xea415b82cb058e) (w 0x6543bf87d706ae 0x32425080570c8a 0x294231808b0122 0xbac16a41418992)) (q (w 0x66a106c0c90942 0xd5c11d82cb058e 0x65430f883d0f1a 0xd441ab866e8337) (w 0x65430f84990756 0x1e3a16ac303060a 0x1012175c16f13c6 0x764175849905aa))) (q (q (w 0x50410680890336 0x1b5c30f809d0bb6 0x118c02b81950116 0x23427f84c9014a) (w 0x2c0968295001a 0x107c0534141853e 0x2c08d81411912 0x18ac0944141801a)) (q (w 0x2cd4250818909b2 0x2445a8838d0b8e 0x106422e82bf14b6 0xf1a0cdca85000e) (w 0x13dc3a1842106be 0x126404480530f56 0x187c250809d0e02 0x32404583fb058e)))) (q (q (q (w 0x1efc3e0844f032a 0x13fc3d787b90efa 0x66c0528463011a 0x34005812d0282) (w 0x118c045420d853e 0x294106809f0117 0xa7c0a0812d0336 0x2c0f6800d0016)) (q (w 0x2a6a005c11b001a 0x48c2c8842504a6 0x4b611d8096801b 0x5063e68a530f91) (w 0x16e20cdc5611401 0x1d3c06141ed860e 0x6d44da81710e9a 0x504077865319e2))) (q (q (w 0x69c3448295028a 0x305a061c1950ba6 0x10bc28e815903ea 0x349c2ee824f044a) (w 0x1f6c3ea8c450fa6 0x1f343e7877f0f92 0x284402b8645052a 0x46c2f286b5034a)) (q (w 0x30e06181030016 0x69c34480e900c9 0x204c1f7881e80cb 0x191414a80650f0e) (w 0x9640d285cd00ae 0x51616887f28283 0x205c40c80490721 0x51414a80650282))))) (q (q (q (q (w 0x179435a82950186 0x222032c00b0236 0xacc24e40c38452 0xd7a0a0c0d901ba) (w 0x93c5ed84690b12 0x8363d78c4502e6 0x1f5c02b86d70002 0x2c3e7877f0fb6)) (q (w 0x8a608d8bd88003 0xa7e005804d0bd1 0xace40f86571001 0x8a4091853f19e1) (w 0x93c43b82310312 0x96402380890566 0x69c2e8829f052a 0x8a600581a50b9a))) (q (q (w 0x184c172865f03c1 0x7c182821904ea 0x1343e28cf1180a 0x21e4074832b0012) (w 0x20c43c9881f108a 0x15c32281950236 0x2e8a0f0c1a70ba2 0x128c2b4856706ea)) (q (w 0x7c55f848f152e 0x1a2402b86d70042 0xa7e0d28a11034e 0x2e0418183051539) (w 0xa7c23581cb092a 0xcb41fd800903e2 0x1f0428a832b13f2 0x1ee43be87b71662)))) (q (q (q (w 0x2c02b86c30f7a 0x94c40985c083e3 0x854061425381d2 0x94c0918cf1005e) (w 0x6240b7800f035e 0x8c41f88303060a 0x93c15f822510ee 0x78402681f104b2)) (q (w 0x69c2e880570c8a 0xf5400581a50b9a 0x6000852b0452 0xec40a086a30245) (w 0x1f6c0d385d110a2 0xfec5648702801f 0x13a43eb8c670986 0x17c2061c00b0002))) (q (q (w 0x26c0c7828f01ca 0xfc44db8249060a 0x1f046258631044a 0x20a441b804d008e) (w 0x22a432287fd0f1e 0x6942e681a70ba2 0x1e0c0dd40e58016 0x15020a0c3ed0fea)) (q (w 0x904122809b0606 0x93c022822510ee 0x20843c587bd04b2 0x173445486450ff2) (w 0x10e41ab4045834a 0x1ecc637824f044a 0x145442a83ed0fea 0x3940a0804d008a))))))) (q (q (q (q (q (q (w 0x22a43228001001e 0x2c06181a51422 0x14c25b8b7a801f 0x73c0f689bd14d6) (w 0x3c26183b10a8e 0x2c00084e90186 0x3e005804c8003 0xfb400080650f81)) (q (w 0x196000800f028a 0x1dfc3ed820d0fad 0x30e02b86d70f9e 0x7742358c1507e9) (w 0x26c5248cf103aa 0x21e43e280e90656 0x20c43c9881f1082 0x174402b86450236))) (q (q (w 0x102c3e040e5834e 0x22fc55a41419896 0x1ef421b853b028b 0x5040d28a110236) (w 0xf5400780c301ca 0x6ee005800100ca 0x33c409181dd08d5 0x5bc04d811104a6)) (q (w 0x90412283570606 0x2fbc1128877024e 0x6ec12c824f057e 0x30c072814107f6) (w 0x191403283d5001e 0x17340d385d100ae 0x1960058001034a 0xe8c04d83050be1)))) (q (q (q (w 0x13741f8847f0a3a 0x20dc41e8c4b0f82 0x1ad40d28a110ffa 0x396005811b0bca) (w 0x117408884dd0645 0x4461ab80a50122 0x96415f8493024e 0x39402285151166)) (q (w 0x3c0238c6710a2 0x6943668a110b9a 0xdaa022c00b0002 0x4c12082851716) (w 0x8942498bdb08da 0x1be4517851d049e 0x349c3d78c4502e6 0x1f6c3ea87d70fa6))) (q (q (w 0x1b5c32287cf0efe 0x4e0d28a1100ae 0x137412c84b7025d 0x20ec42087c501de) (w 0x6542e981a50d9a 0xafc5f782ec81cb 0x1e2c3de8259049e 0x15c32288371042)) (q (w 0x17f2077c1a50b9a 0x6342198303007a 0x2aac0e5802b1702 0x2ad41ad8bbf0112) (w 0x1ee43808437145e 0xfec1ea86c30f7e 0x3bc28a885500ae 0x4be00581a51422))))) (q (q (q (q (w 0xafc249811107e1 0x5c28a812f04b2 0x3c00980e501de 0x1b34508804507aa) (w 0x12040058001034a 0xa840d6400180ca 0x7540ff85348027 0x2df41008530808b)) (q (w 0x19616382cb0666 0x8945ed828506bd 0x1343d78c45049e 0x1f3c677833f08d2) (w 0x19143e987db0efe 0x2c00080570dae 0x94c0c7887681cb 0x7ec18182df0136))) (q (q (w 0x93c15f822507e2 0x15c32280e90f0e 0x2cc2088c1a50b9a 0x207c40b8111009a) (w 0x39600580e501d2 0x1cd41a781c91359 0x1f3c19f845d18be 0x2c3e987d70fb6)) (q (w 0x37410740e98002 0x11743bd87488223 0x12843ab80c907da 0x10642e385df08fa) (w 0x122422d8c4a825f 0xadc163800d0112 0xdfc10e842d0066 0x27424d83ff088a)))) (q (q (q (w 0xf0c0488121013e 0xa342ed839d0942 0x120409780a508c6 0x1b5c348864501ba) (w 0x69c34085d100ae 0x3a408881950c3e 0x2c00080e501b2 0x90414286a0801b)) (q (w 0x11fc1a48bdb048a 0x1343d78c45049e 0x402b86d70fae 0x1f4c3ed877f0f9e) (w 0x25641ac409d8016 0x396434864681bb 0x1b4c21440e98cbe 0x9041fa41118b92))) (q (q (w 0xfe204803f048a 0x1741b788ab06b1 0xbd4172412f8122 0xa240ca831f0062) (w 0x2b9c1fc84fa8063 0x12e401780dd07c6 0xc438c81671002 0xfc400812f09ce)) (q (w 0x1cec05284b9108a 0x27c04d802f0eb6 0xa2419581b519f6 0x1e4c40f804d0f8a) (w 0x34000800b1062 0xc140094031813a 0x7644e2803d0606 0x1fec3fa87830246)))))) (q (q (q (q (q (w 0x69c1bd85d10ff2 0x1fd43c180648027 0xdec4d7865f0ff2 0x1b0c322811b18fa) (w 0xa0c0e1403f80ae 0x99415a412f8912 0x4be0448283025e 0xa24048852b007e)) (q (w 0x69c2e88123005e 0xfc009812e807f 0x17440488123005e 0x400581a70512) (w 0x4e006809d0062 0x20a440d807d0f81 0x161a03ec3ed0f1e 0x11fc1d5846908da))) (q (q (w 0x1fd43c1833f065a 0x1ff43fc87f318de 0x2c009828900fa 0x3404e80310002) (w 0x1f61328ad68027 0x4be6158c37030d 0x22ac399847501b9 0x50604887bd012a)) (q (w 0x2ad426d8a630689 0xd6c1b780370282 0xbc0d28a1100ba 0x2440d385d10246) (w 0x59c5ab41418512 0x1ccc18083cf0796 0x25411283e30ea6 0x19143de8711036a)))) (q (q (q (w 0x11742f3416780ae 0x59c55a84ef067e 0x2d2402e835906b6 0x24401781a51422) (w 0x139c396803707f6 0x27401880010282 0x174409182890026 0x34005800f034e)) (q (w 0x118c22d87c08027 0x400980a50cc2 0x69c2e8800d0062 0x12c2007c00b001e) (w 0xa24048801384ae 0x69c2e88123005e 0x20041b185ea8063 0x694508803f1076))) (q (q (w 0x20fa01fc2890122 0x29401f805d89ce 0x1a8c02e40318062 0x69c2e881230062) (w 0x3c00680010016 0x1f5c22e83488063 0x311404f80a50ffe 0x2c3ed87d30f5e)) (q (w 0x139a01fc0910002 0x5fc42380cb075e 0x1cec25b84b90832 0x27c04a875b014a) (w 0x17604887c5036a 0x33a43dc84550f81 0x17400980a50cc2 0x4007811b007e))))) (q (q (q (q (w 0x1744091802f0122 0x2c0188289034e 0x29cc1464001801a 0x104c5058358801b) (w 0x2ad4029850a801f 0x4e1f083e306b6 0xc9a000c14d0001 0x3aa018c61f084a)) (q (w 0x340201fc2bb048a 0x10ac57f405386ce 0x1761ad83731a02 0x115c22c840d0ca1) (w 0x32e232825c813b 0x5060c48b3d06a1 0x13e204ec4130139 0x21d4035416788f2))) (q (q (w 0x47e08f82e0831b 0x25720bac1750b49 0x2184009418f87da 0x4e1d8800d0d22) (w 0x53a036cd4b00d9 0x6942e688a7175a 0x26c2dd836a835b 0x9dc12f41b5813e)) (q (w 0x13341b481528377 0x53c2b7851904aa 0x1dfc3e781931462 0x17343ea87af0fa6) (w 0x4a20e1c1a51422 0x64c021814f0376 0x86469741bb803a 0x104c569800e83ab)))) (q (q (q (w 0x1cb4007c35906de 0x6ec08a41dd94c6 0x4362fc8635021a 0x176208ac2c30b41) (w 0x240f0c04b050e 0x2c20f8c01d03db 0x69c34a80c9051a 0x7fe25085d48163)) (q (w 0x2e8a100c9cf08dd 0x145425284a307ee 0x1fcc3fe880109ba 0x69450887f90fea) (w 0xec450b84c2841b 0x1174542886e841f 0x1c9408a87da843b 0xffc2da8432822b))) (q (q (w 0x8a60d286cd0ae2 0xc8a10ec21d1195 0x25ac12c86290122 0x1b3450881950c6a) (w 0x2840ba4249834a 0x7ae0f5808882eb 0x222113c2270111 0x8440f7422d845a)) (q (w 0x8be117808883df 0x2220d1c1a30111 0x154044404f809e 0x88e111808880ab) (w 0x2220cfc19f0111 0x21fc044424d849a 0x95e4f6808884a7 0x88212ec2110c21)))))))) (q (q (q (q (q (q (q (w 0x2d6c04442218422 0x9965ba808884bf 0x222141c3b30111 0x2cb4044428f929a) (w 0xa865098088853f 0xca2159c8c10111 0x84466042d18422 0xb7e10884c285ab)) (q (w 0x222170c2110db1 0x2f7404442e5892e 0xbf6592808885db 0x22218fca510111) (w 0x8442b54323970a 0xca647e8088864f 0x222195cd0f0111 0x1c3c044432d8876))) (q (q (w 0xd665978088868b 0x2221afca670111 0xaa4044424b8496 0xd9e5e580888553) (w 0x2221b4c211093d 0x1da4044436b91de 0xdce3cb808886df 0x222157c2af0111)) (q (w 0x36c044419d833a 0x34e069808881b7 0x2221bac37d0111 0x24c044437d942a) (w 0x7060e080888127 0x222098c1310111 0x266c044437f948a 0xe462118088871b)))) (q (q (q (w 0x22200dc01b0111 0x11ec04440398072 0xd36108834c8747 0x2220bdc17b0111) (w 0x131404443a987a6 0x8461088236875f 0x222100c2010111 0x4bc04441ad835a)) (q (w 0x2ce0598088825f 0x292044c9bf0111 0x347c0ba4237804e 0x42c42d41759842) (w 0x7b2085c50d05be 0xd6c0a042df8042 0x90414281788283 0x167411283f3043e))) (q (q (w 0x11a423680eb007e 0xd2432286d7046e 0x1d743b188a90a5e 0x304c3ba85150eda) (w 0x43bc8771052a 0x3600680a48767 0x8b2107c4e9041d 0x21dc0c4819300aa)) (q (w 0x93c07786350462 0x30c12c8295032a 0x1f5a061c3b3052a 0x2ab21dfc7d30a5e) (w 0x151c2a48397197e 0x194c0e783370a86 0x24454980d919e2 0x56436186890ba6))))) (q (q (q (q (w 0x13a445481a7032a 0xf2e12c8237057e 0xafc0618237077e 0x16c2061c3b3041e) (w 0x18d44db83ab0312 0x58403743d3832a 0x1541e989ab07c3 0x175c1fd804a87df)) (q (w 0x53c2488009003e 0x64c49588d707e3 0xf541f7823b0cbe 0x187c454864504b2) (w 0x7b21fac1950c6a 0x24ac46b814f003e 0x1041f0823b0326 0x187c31a83f502be))) (q (q (w 0x9640b481950eb6 0x20c440f88451076 0x83c06187db0f26 0x1061d9800107aa) (w 0x11c1e9804f0b45 0x25fa061c2bf052a 0x30c11b8385027a 0x7b612c82bf02b2)) (q (w 0x319c0f683cb0185 0x10442880410766 0x30e1a287028083 0x2941fd815b17de) (w 0x1f4c1df8349046e 0xa5462287db0fae 0x18400980a483db 0x45444b84d88027)))) (q (q (q (w 0xa41a2899702b6 0x8b40b1806c822b 0x3ac26c8231132e 0x1b8436f864d0d2a) (w 0x45405287cb18d2 0x1041fd87030026 0x1f6c28a8295188a 0x4e1d980550fa6)) (q (w 0x4c036c13d00dd 0x311407440138766 0x64c3ed8515052a 0x268446788b681d3) (w 0x3a4013815f0f96 0x311428a80130326 0xa543e987d70fb6 0x4e1ea80410002))) (q (q (w 0x124c22e87ad0149 0x10400c82bf06ae 0xc0c08840e98766 0x11fc36b82450482) (w 0x44615f8057049e 0x4561d9806d01d1 0xd3402881631515 0xa545f783690b36)) (q (w 0x109c53e4163857e 0x17ec367865d0b16 0xc14181820f8bfe 0x1484292878b048b) (w 0x13c4231852f0a3e 0x1a0432280190693 0x341402b83510066 0xafc11b846307aa)))))) (q (q (q (q (q (w 0x1041d9811501d2 0x31b403741158026 0x19141d58697048e 0xebc40f436980ae) (w 0x26ac1f0875b02d2 0x1b4418879306d2 0x45442280130766 0x18d416e83f080db)) (q (w 0x72c495830b0c3e 0x8ec14a8495032a 0x20c43c983d50002 0xd4c0634369908a) (w 0x240453c815d00a2 0x20ec0368bc506d2 0xecc14a8013022a 0x1b618381088027))) (q (q (w 0x31c054835f0b45 0xd7c4bd411582ba 0x4c08a80e886a7 0x3a600988510766) (w 0x3a40098295008d 0xd261f68348822b 0x20dc3fe81750699 0x1a043228a110692)) (q (w 0x15c0d283510066 0xafc14a81ed1a0a 0x45411b83b308c6 0x14ac020801301d2) (w 0x3a009c01310a2 0x339c099404188ea 0x28417480d905c6 0x64c43b81290122)))) (q (q (q (w 0x15d411a81950c6a 0x274463240e9857e 0x4ce0c4822e822b 0x1c920bac381028d) (w 0x4a4048809906be 0x91c11687030312 0x65431a83ab0462 0x13d4277856c8133)) (q (w 0x5c40fb81d483db 0x26dc094801f0012 0x7560c9892b11ae 0x26dc181818b1015) (w 0x1f4c3c58259060a 0x8d611d852503aa 0x75611d81d50a49 0x264123804f0e05))) (q (q (w 0x2413a40998756 0x17040c9892b029e 0xb9c0b881d11016 0xcd415d82b90bea) (w 0x9640f6823b046a 0x1c0c07683a2846b 0x24a13acaa702be 0x4473409381b2)) (q (w 0xba60c9814e85c7 0xda63bc84630801 0xec444980a5075e 0x117409884008703) (w 0xf1c5ff4131950a 0x20141f783d30772 0x6540d285d30d9a 0xe1602a82950a56))))) (q (q (q (q (w 0xda21d1c3dd103d 0x3041c080a5070a 0x4c414a8013011a 0x306009808d052a) (w 0x4c6009808d11cd 0xf4a1c0c16113f9 0x168c02783451362 0x30414a8c670262)) (q (w 0xe1606085a28263 0xe1402789c907a5 0x30414a8c6706d2 0x4c40528013011a) (w 0x6bc0b7855c8183 0xeac4db83050606 0x7b40ca863508fe 0x4c612c81a50d9a))) (q (q (w 0xa1c2fd83050be9 0x162456281990c12 0x241431a80a10a42 0x6540ac83510066) (w 0x66623182590bca 0x2c04060823709fe 0x1d8c3ba82950ef2 0x4c046876d0eba)) (q (w 0x2441a98376835f 0xafc0c18159018e 0xb920c1c259046e 0x60c480804f0126) (w 0x60e13a8093827a 0x33c2060c0c1035e 0x5e410b8219003a 0xc0c4db8c1f077a)))) (q (q (q (w 0x15d431a80a1060a 0x9640ca8159046e 0x1d743b684950476 0x1de458087750ec6) (w 0x2fbc3eb41af852a 0xb9606082878fb6 0x621a9ca0d0869 0x23406081af17de)) (q (w 0xc1433e43858026 0x2fe40d282bb0572 0x1e4c4188845092a 0x4c27f852b070a) (w 0xb9617282590182 0x7c408580350f99 0xfb405b87c909aa 0x18fc16081f7053a))) (q (q (w 0xd0c14285210142 0xcc1a8861f0d9a 0x55c0ca81a50aea 0x317c553823b02be) (w 0x2343bf87cf0fae 0x8dc01380c10026 0xef201ac2bf05ca 0x18e46788337042e)) (q (w 0x7b40b78a9301b2 0x18d43668091136e 0x9640ca81a502b2 0x3040d780350217) (w 0xafc1728013011a 0x53c0c88218806b 0x3640e8837702f2 0x174c31c82e70bea))))))) (q (q (q (q (q (q (w 0xcd415d82b90c6a 0x20c412c810b032a 0xb9401a87db0f26 0x304009808d035e) (w 0x2840c8814e806b 0x23401d84168183 0x1fb2085c013006a 0x67c0c383210102)) (q (w 0xec272832306ea 0xd4009808d082e 0x15ec040857c82df 0x317c43d859f0b0a) (w 0x1f5c32f810b0c8e 0x13940b78295188a 0xdb2085c013006a 0x1e3c61482330606))) (q (q (w 0xafc24a824f08fe 0x30a41c38350835f 0x6be15f8495035e 0x105c0b7803b09fe) (w 0x42c0098035011a 0x5bc24a88448077 0xc142a68bc28217 0x15c0e586c307e6)) (q (w 0x211411d88310f26 0x1f6c08582bb0572 0x5bc27f852b0076 0x5d201dc2950026) (w 0x42e0ca80330c6a 0xe5446681bf04b9 0x6f40c3417589ca 0x35406782d3037b)))) (q (q (q (w 0x4f404684170152 0xd40b781750076 0x352067c2950026 0x105c0678d490152) (w 0x5d401d813d011a 0x4c01a816f09ca 0x59c0ae80c7052a 0x4c01a803b004e)) (q (w 0xd61f687f48027 0x92201dc2750c49 0x1dd4052845d0a2a 0x1d8c60983690802) (w 0xa5400087790ee2 0x14bc3ba408d8026 0x200c0008b871826 0x23614a808d046e))) (q (q (w 0x73c1f28b37032d 0xa54633805506d6 0x349c3e981a51422 0x4c3eb808d0faa) (w 0x3c40368c048153 0x5ec1b5406d81b2 0x31e009829500aa 0x292036c06d0935)) (q (w 0x1b2067c2010966 0x694366857107fe 0x3bc41d406d84b2 0x1b425080ce81ab) (w 0xa5460e80d509ba 0x2a406380570d22 0x832036c013011a 0x124c42840ef87da))))) (q (q (q (q (w 0x230a077c0ef01e3 0x14742c483eb008a 0x3bc422860f0ffa 0x15c34880cf0792) (w 0x109c0a486b51422 0x35426e856d0ae2 0x9640d286cd052a 0x4c063806d183a)) (q (w 0x2340c180a9011a 0x1b60478836808b 0x3012046c2470589 0x15c32282250bee) (w 0x96400981950ba6 0x278c08c8152811f 0x64c28c82b90aaa 0x28c43ea87d7030a))) (q (q (w 0x187c14a87cf0fa6 0x4c0d28a11032a 0x2fbc42040a9808a 0x33e0098045107a) (w 0x64c6948333136d 0x354077c2590f4e 0x187c14a80a9019e 0x2a602281950c6a)) (q (w 0x54c2b8827b054d 0x146405089e30886 0x1f5c0e181931376 0x1f4c6938a310faa) (w 0x65430f82950f9e 0x4c0d286cd1422 0xafc0ea40cf808a 0x191441e8835046a)))) (q (q (q (w 0x174c31a861f00ae 0x4c0d286cd032a 0x2a411b80cf008a 0x3641bb8ce881ab) (w 0x76452480ef0c5e 0x2a411b80cf01aa 0x65431a861f052a 0x10f46334045808a)) (q (w 0x31143b18099014a 0x4c27582950016 0x1d6a04cc7d7008a 0x26ac6098307196e) (w 0xafc14a800b011e 0x11404c84ff0262 0x1d740cc8774811f 0xa540058b871826))) (q (q (w 0x7b411b804509fe 0x1b34047803b04b2 0x4541fe4099834a 0x262054c04f027a) (w 0xee047803b0126 0x11401d800b06c1 0x5c4175400b852a 0x24e143803a811f)) (q (w 0x26641e823b0915 0x2ffc0178161026d 0x8ec32f887506ba 0x65430f80570c8a) (w 0x33e14a81cb060e 0x93c0d780291419 0x3640678757108a 0x72c18380991492)))))) (q (q (q (q (q (w 0x15c32284ff052a 0x2c009803b008a 0x214089400b8126 0xfb416f4045896e) (w 0x54c2a580b70a6e 0x14842c480a10c7e 0x31a4292859f0686 0xa543ed8c4518be)) (q (w 0x15c36b8645034a 0x52435a81950c3e 0x8ec00987d50f9e 0x189408d815702be) (w 0x2c3eb8237004e 0xec0ca861f011e 0xc140c585ee810b 0x1e9c00e89e30606))) (q (q (w 0x1ac0c681d91492 0x69436681ed0c3e 0x65431a82590182 0x7611d82370026) (w 0xcdc08f83770ee9 0x29243d3862f01b2 0x96400e883d1906 0x65430f808f010a)) (q (w 0x2e00580130076 0xfec62f80c302b5 0x1f5c00081730ec6 0x8ec06b401d852a) (w 0x20a00ec7d7003a 0xd6c07684490122 0x1a0463384d7020a 0x2a9c0af8703034e)))) (q (q (q (w 0x7411b86251976 0xee28a8110803b 0x1dc43bc875d0eda 0x14a408888408107) (w 0xea042c8250f1a 0x91c388870d0dfa 0x1d3c19f403b849e 0xd1401487531312)) (q (w 0x191415f86970076 0x294063885100ae 0x2c00e80010106 0x31b4123835c8077) (w 0x12aa049c10307c2 0x1d6c18385bf02ca 0xa5403784930126 0x404180570c8a))) (q (q (w 0xec078800b003a 0xfac12188c28077 0x1ff425284a30e2a 0x31c10080291036) (w 0x1dd4273800b02fe 0x7ec14a8c4b0b36 0x21141128303049e 0x400980570c8a)) (q (w 0xa8a037c03b003a 0x31a401983c3085a 0x1bc0528c29051a 0x93c11281fb0606) (w 0x1e3c41b88451896 0x191400e82950076 0xee02b86d70d22 0x2fbc042823b1579))))) (q (q (q (q (w 0x65430f801d0016 0x11a037c03b0026 0xd84037884502c6 0xee00082950076) (w 0x1dc45c38c130a5d 0x2a4468406f846e 0x4037813d0107 0x1dd2042c03b052a)) (q (w 0x404280c18032 0x30e0378774810b 0x118c15f83490065 0x2c11d8abd18d2) (w 0x187c02b86d70c8a 0x8dc0d38681032a 0xec035801d010a 0xcdc69440c78026))) (q (q (w 0x20a441b884501d2 0x1ac04280c3018e 0x187c01d813d046e 0x400e8295032a) (w 0x7f4473403b8026 0xec00084010ef2 0x11c41ab4085852a 0x18c1c080290dee)) (q (w 0x93c34b82470212 0x18e02b8645057e 0xe04014885706b9 0x16fc1a284aa8053) (w 0xa54014875b060e 0x237a014c0570c8a 0x24e42880550126 0xe8c02781650b4d)))) (q (q (q (w 0xc1c0b485bf0956 0xa405280930eb6 0x191403188310f26 0x21400e829500ae) (w 0x8c19e85fc8053 0xa5c2708c970726 0x2f0c0bc869f0322 0xc142e483ed13c6)) (q (w 0xfc4188c810572 0x2fbc24a8bf90132 0x1b0c30f808f0476 0xa402b81950c8a) (w 0x740058013052a 0x302011c03b09fe 0x8e01180298002 0x62429a84db0215))) (q (q (w 0x156425684af039e 0x15d2027c1490d6a 0xf54131804f048a 0x147c0d3868109fe) (w 0x118c47380330a42 0x304c3ae876d18d2 0x8dc14a8b9f170e 0x20c03580570dae)) (q (w 0x4f4005803b003a 0x13e00080130046 0x18042708557171d 0x148418183050b82) (w 0x1d743b68c690a4a 0x8dc14a8b871826 0x1ad402b86d70c8a 0x147c10740638292))))))))) (q (q (q (q (q (q (q (q (w 0x118c63485db0066 0x69c34080570dae 0x7644f1818b057e 0xc1418181950c3e) (w 0x15c32282bf0a4a 0x8dc27f808f07da 0xce03581950c3e 0x9fc0258bcd103d)) (q (w 0x138429c83970042 0x17242e0869f0bae 0x1e4c4188303060a 0x149414b85448097) (w 0x21d40c581910096 0x29e411d89e302be 0x13c0ec80630066 0x191430f85d30d6a))) (q (q (w 0x7402b81950292 0x2c01d84ff0002 0x304009802300d6 0x504233400b8002) (w 0x7657485268027 0x8e0e9823311ad 0xce1f183970865 0x18d416180130a11)) (q (w 0x4e0d38681032a 0x4005804d0ec1 0xec0268a4a8077 0x2c525403b8016) (w 0x185415b84848097 0x2c3b087750ef2 0x111a027c03b0002 0x13c02a804b016a)))) (q (q (q (w 0x13452f404b8076 0x4e2027c04b0016 0x1212031c0a9016a 0x3224131812f059e) (w 0x18e09e8063173e 0x297c0318089173d 0x2a42e540838016 0x13c0d180630106)) (q (w 0x12e005804b14be 0x125402b86c300c9 0x2c52e404f8396 0x41c26c40638002) (w 0xf1c34b84a701c6 0x69c34a85ed060e 0x2da041c0570c8a 0x21664087190472))) (q (q (w 0x165433a83c51095 0x1a7c35f84df0ada 0x1b341a585c905ba 0xc1416586c30c3e) (w 0x15c0ca81a50606 0x22611d8bf9092a 0x1db429584170eea 0x2c02584ff0eba)) (q (w 0x401d87790ec6 0x187c18183128127 0x8ec0ca8bf9092a 0x1d7427f87750153) (w 0x24c3b981d90eda 0x1d8c005803b0096 0x75c00240938002 0x28c01785e3016e))))) (q (q (q (q (w 0x131c1ad801107ca 0x7f407a876b0a9e 0x1de464480a7017e 0x105c11b875d0ec6) (w 0x69c340823b0076 0x24c02581950c3e 0x43ba80010016 0x2edc6568692800b)) (q (w 0x28c26d80328147 0x62409e8c89173e 0x7643ba89e3005e 0x8ec16881950c3e) (w 0x187c3b1803b0eea 0x12c0028773032a 0x400587610126 0x1df404487ae800b))) (q (q (w 0x134a019c00b0f72 0x74418182cb0786 0x2fe424a83f70162 0xcc10887b70152) (w 0x1df43d7852b09fe 0x1f14025800b0f72 0xce01d800b0f82 0xfec0578a690e05)) (q (w 0x12c3eb84951706 0x22400c4093800a 0x1b5c30f85db011e 0x7f42958057032a) (w 0xec27f804b0016 0x28e0198093000a 0x14ac27280bd0e81 0x1cea05ec03b016b)))) (q (q (q (w 0x3b440580d10592 0xc143ad86cd05ba 0xf1c0d280a90606 0x21143c9823b17f2) (w 0x2c04980a31062 0x2f429584ff0096 0xce01980050076 0x28e0058a4b0009)) (q (w 0x187c017805107b1 0x6540c480fb16de 0x13ac353804b176e 0x28c019803b000a) (w 0x25cc2ed837080a3 0x15c052861f0dae 0xf5421e8bb7032a 0xcc27586a709fe))) (q (q (w 0xec0fe80510146 0x2140178b6e817b 0x1d6c30f80ed1632 0x1e4c40f8083032a) (w 0x14405e87db1062 0x28c00280330096 0x1440ff80b080a3 0x2112028c03b000a)) (q (w 0x20c43c98c810152 0x2c04980510107 0xcc01d84ff0096 0x159411f40518146) (w 0xfdc0018bf90946 0x23c1e1883d1032 0x62001c1950c3e 0x23c00181d90152)))))) (q (q (q (q (q (w 0x2c436b861f0bb6 0x2c0498057032a 0x28c01984ff0096 0xec0fe8051000a) (w 0xc04187da8007 0xec27f804b0016 0x2bc3d240038066 0x2ebc09e8c6515c2)) (q (w 0x140018a5f027a 0x4840b640038016 0xc1714005882a 0xc059804c8067) (w 0xcc00c83ed00c6 0x146057835e8097 0x20e00189c10f91 0x311c04189b50981))) (q (q (w 0x222042c0030f92 0x1e0c3fa80a903b2 0xc00587c91002 0x12c01d84ff07da) (w 0xe6425840298052 0x168c48c8085136a 0x8ec00187c90106 0x12c03180bb0286)) (q (w 0xfb401d80290066 0x2c04180a8810b 0xc3fa87830f92 0x251c2e180b88107) (w 0x13fc01480830006 0x21401d806307da 0xe01980190096 0x4b2014c05115c1)))) (q (q (q (w 0x1e840178a2b0312 0x24340058a5f027a 0xa4570800303ce 0x2c0018a5f0066) (w 0x4f45d78c648053 0xcc005800314be 0x600080c10052 0x3134196400385b6)) (q (w 0x29c00080570c8a 0x13a42a38b0b0762 0x34a005c00103d6 0x40f58061001a) (w 0x29c1968c4b0a36 0x1a4432281eb1616 0x2e005800100ae 0x1dd462583a91019))) (q (q (w 0x3600087c100f6 0x2e000801b0015 0x2b3a00dc36f0001 0xc3c21983c1061a) (w 0x1b428e8197044a 0x20dc4228757107a 0x15c32287c10f1e 0x16ca014c1e71192)) (q (w 0x177c48485770412 0x3dc18d87f1096e 0x117456a40338002 0xbe414584a10192) (w 0x3c4d8847f0602 0x4484834f0392 0x26c400a829e8077 0x11fc2df81870462))))) (q (q (q (q (w 0x6cc1808315058a 0xa34420404b8002 0x279c1cb84a10612 0x1460008a070102) (w 0x18600082f9014a 0x12c03084770f79 0x824016803b014a 0x73c02b86911212)) (q (w 0xb600080330366 0xa4000800b01fe 0xee0e7800b0066 0x12dc2ef853d164d) (w 0x3dc18d8be10fe2 0x236424e404b8002 0x10cc114839704a2 0x137464f40618002))) (q (q (w 0xc74144406180c2 0xfb400087b30ece 0x18e0f388c9145e 0xa241ed831d0549) (w 0x20043bc87c50246 0x18c00081950bf2 0xbcc64f84dd0866 0x40e7806101b2)) (q (w 0xec60e804b0052 0x12a01dc1cf0016 0x2c01d80a70066 0x28bc13181328067) (w 0xfec3de87bf0e02 0x34c1c48c4b057e 0x79c46480570c8a 0xe2201dc001014e)))) (q (q (q (w 0x2c2c053803b189a 0x2c02b86450066 0x98c2e240338002 0x99c0004061805e) (w 0x20e18a800080c7 0x2042c1e90001 0x9c4000408983d6 0x28e07f80008127)) (q (w 0x2054c0f70001 0xbcc00040b181fa 0x2e607c80008167 0x205dc0f30001) (w 0xbec00040bd85ee 0x30617c8000817f 0x2063c31b0001 0xc0f140cf85fe))) (q (q (w 0x3560d9800081a3 0x206bc2ef0001 0xbc400040e38632 0x3b649e800081d3) (w 0x2077c97d0001 0x1e4400040f18e42 0x3d6451800081e7 0x207bc9e70001)) (q (w 0x181400040f98c66 0x3f600181de81f7 0x207fcc070001 0xc57241038506) (w 0x41e0f28000820b 0x2085cb0b0001 0x272c00041119326 0x45643e80008227))))))) (q (q (q (q (q (q (w 0xab208dca070001 0x1acc000411f8006 0x4be1598000825b 0x2098c8110001) (w 0x20b400041338f86 0x4e6001863e826f 0x20a0c2d50001 0x554000414388e6)) (q (w 0x55e421800082ab 0x20adc2e10001 0xbf4000415d85da 0x58618f800082bf) (w 0x20b1c3270001 0xcac0004167897a 0x5b6469800082d3 0x20b7c25b0001))) (q (q (w 0x8240004171865a 0x5d6155800082e7 0x20bdc7f10001 0x2734000418395f6) (w 0x6361368000830b 0x20c8cb770001 0x253c00041978496 0x6be15480008333)) (q (w 0x2033c0670001 0x67400041b3855e 0x70e5638000833b 0x206dc0db0001) (w 0xb6400040d381a6 0x7464a080008393 0x20a8c1510001 0xe3400041d78dba)))) (q (q (q (w 0x77e1c8800083b3 0x20f1c20b0001 0x1cfc00041e584d6 0x7ae18b800083d3) (w 0x20f8c0030649 0x1ec000405b80b6 0x7ee47c800080f7 0x6ea000c31d0001)) (q (w 0xc08641bb8006 0x43612b81868007 0x2363e0808d0e01 0x41e0e181070219) (w 0x4ca07ec01f01f9 0x134019800b09ce 0xce0bd80a68017 0x1a4423180511075))) (q (q (w 0x3dc25080570192 0x6b2028c0a50102 0x16b40b4417b813e 0x6b6274816982be) (w 0xf8c06e83cf00d1 0x98c0568015010e 0x4ec0d482b71362 0x4b41808029030e)) (q (w 0x65432680c103f6 0xa200ac0d5039e 0xf4412981170b02 0x12842d98173079a) (w 0x117402b86910192 0x1e40398a8d0862 0x73c00a80d700c6 0xda200ac00b035a))))) (q (q (q (q (w 0x540528bb300c2 0x2c0d681950bf2 0x2e7c1318bb2802b 0x2c0d68015004e) (w 0x80c12684b4802b 0x312c18080c100c6 0x65432680eb058a 0x542030c0150462)) (q (w 0x4f405380c708a2 0x5411183b700c2 0xea00ac00b035a 0x6b400a80bf018e) (w 0x4ec28d8028802b 0x6543268301018e 0x17a40bd83688077 0x44c0408379014a))) (q (q (w 0x73c01d80c104a2 0x2c00a84e90206 0x8c462680ea8077 0x540ca864d0076) (w 0x200c21788708077 0x73c01d806b0b56 0x5408181e70d6e 0x4ea01dc00b09d2)) (q (w 0xc0406380a7189a 0x654326803b017e 0x37c3214015802a 0x1edc3a180f50077) (w 0x89441c877d0f72 0x6543268301018e 0xea034c1d700c3 0xc04063875b094e)))) (q (q (q (w 0x207c0eb87931062 0x29a01dc0690ef2 0x2c01d406983a2 0xe3a00ac01500d2) (w 0xee15f835700ee 0x1ef421b81450245 0x23240ca85f90ec2 0x22406c803b03ce)) (q (w 0xec05d80288077 0xa92014c089039e 0xa241f2800106b6 0x36c41d87c51082) (w 0x2cc06c80290ef2 0x116a000c089002a 0x6640528463013e 0xa604484e70512))) (q (q (w 0xee1b481990149 0x1ae3e0807b1501 0x6640148c570149 0x36401d828900d6) (w 0x540ca85f909ce 0x1dd2000c0010112 0x22fc092402980d6 0x30c231809f0d1e)) (q (w 0x411b8a5f170e 0x5406c81950bf2 0xee03080fa8003 0x6000800b01a6) (w 0x2030c0930179 0x1eca000c01502aa 0x1ae3de87b7085e 0x20dc40d842f0ff9)))))) (q (q (q (q (q (w 0x2f62ad824e810f 0x20ec400842f103d 0x66c0358087017a 0x1adc0e78089183a) (w 0x1ae000800b03ce 0x4035803b10a1 0x146c0b8400b8016 0x400681950c9a)) (q (w 0xe6c115400d8016 0x8423482f508d6 0xafc471853706ae 0xfdc0f386b7017a) (w 0x3f2010c00907f6 0x2412780210482 0x17e414481230bd2 0x30744738035032a))) (q (q (w 0x21440ca85f90052 0x364006800b0002 0x60008853002a 0x2e453809f0119) (w 0x2006c4e90205 0x118c1aa4001809a 0x61c071812e802b 0xa605881688043)) (q (w 0x30a4231802d0339 0x2941478091073a 0x13a40ec80290162 0x124c06d402d8002) (w 0xed42f480170356 0xa405880a5005a 0xb600084e903b2 0xb409e8329138d)))) (q (q (q (w 0x427480b10052 0x3402a81ae8053 0x76401482a1001b 0xa443fe402d8002) (w 0x118c24983a30daa 0x76405288510bd2 0xb60008029005a 0xa4201ac1d90541)) (q (w 0x2bcc638890f08c6 0x4f400081c910a2 0x340168035014a 0x36000802903b2) (w 0x6a014c4a1026d 0x600680010172 0x4273800d00cd 0x2c0a54001809a))) (q (q (w 0x3618080be8017 0x2a00dc2690259 0x89a005c02f04c6 0xa22016c1c5037e) (w 0x69c2e881230012 0xd6080822c8013 0x4b40c3403b833e 0x654326800b0076)) (q (w 0x421e80a501aa 0x304180816109d6 0x1bac49940338066 0x59c1978bff141e) (w 0x11fc1f2835b0076 0x17441b483010016 0x65432681a70d02 0xee275843d014a))))) (q (q (q (q (w 0x24cc203809f04c1 0x1a04052832f141e 0xec0604055834e 0x233c02a403b82c2) (w 0xec5cf819704c6 0x13ac000843d0066 0x193401a403382c2 0x107405281950016)) (q (w 0x60c2d4819f0afe 0x1a403380c10602 0x11fa019c0330002 0x3040198301189a) (w 0xcc0fd80a68067 0xd603d80a48067 0x152019c033019d 0x2bbc1b4835b08fa))) (q (q (w 0x13ac21e80a50a22 0x61c0cf80810112 0x406a803300c6 0xd443258c6e8077) (w 0xbc06d835b08ba 0x7042888a8d0a26 0x61c0cf8a1d06b2 0x40408063076a)) (q (w 0x69c33684eb01aa 0xcc01d80558112 0x67c13181c08077 0x1540318187173e) (w 0x13ac01980d50002 0xf5a01dc03b0112 0xec0494055819a 0x1b9447b403b8066)))) (q (q (q (w 0x2941b4816b019a 0x93402c8a5b00c7 0x97c132802d0462 0xbc00080c70042) (w 0x2040af830103d6 0xec03c80730386 0xc0400540218066 0x10f405280bf020e)) (q (w 0x84275803b0002 0x6440e181868017 0x93402c40218076 0x840cf825f045e) (w 0x2e01d80010016 0x934039807900a9 0x8412f8265005a 0xcc000800b027a))) (q (q (w 0x2e01d80f90076 0x1ee43db893306e1 0xf5427f80a509fa 0x3641b484eb087a) (w 0x13ac051843d014a 0x86000800b0112 0x16ba019c0a30015 0x1fc084845708ba)) (q (w 0x2c03b80bb0077 0x23b202ac0330042 0xcc02a80a5089a 0x840d385d10d12) (w 0x554044800b01b2 0x1df420d40218016 0x27c1be83a50246 0x2414484330ba2)))))))) (q (q (q (q (q (w 0xf543958369034e 0x1fc01b84db014a 0x3640518b5107f2 0x8400580b3039e) (w 0x1dc01d40378002 0xdc00580e902ae 0xda201dc0330042 0xec05285e909fa)) (q (w 0xde01b800b01b2 0x8401b8157014d 0x18a010c00b01d2 0x994016823100e2) (w 0x61c017826304be 0x2ec1808083021a 0x400580770322 0x97c0e38b350042))) (q (q (w 0x6440418187033e 0xb6010800102ba 0x97c126805902dd 0x40c0c180fa806f) (w 0x8401680370066 0x20c07d402d8002 0x42758367030e 0xb601680210322)) (q (w 0xb601681550015 0x18403f85a90afd 0x2c01680210126 0x2240f281b28017) (w 0x2c010c28109d6 0x16a4095402d8002 0xdcc0d180f102da 0x2e000800b005a)))) (q (q (q (w 0x2c06a81df03a1 0x31942df402d8002 0x75c00c8301005a 0x3540ef818706fe) (w 0x78a016c00b0002 0x2c01681d90322 0xb601680f90002 0xb40c081df0035)) (q (w 0x2c05c800b0002 0xe400080210037 0x6000800b0036 0xc0406380a70396) (w 0xafc02787bc8017 0x23c24a811d178a 0x15c361823b13c6 0x14ac0e781e7121a))) (q (q (w 0x9e4023401b8002 0x41b0801b0043 0x94404f82e88037 0x1734060806f1006) (w 0x8dc000800b034a 0x1bd2016c01b14be 0xce3ba8b471896 0x6c11b8a5f005a)) (q (w 0x6e00081a50b9a 0x142016c3010395 0x46c07b8a3f0672 0xb4060808100f2) (w 0x3154053402d839e 0xb409e83df03de 0x9f41988138805b 0x23c24a81b1130e))))) (q (q (q (q (w 0x24341b08bf913c6 0x43c053403783ce 0xdc0104039827a 0x7cc103803906c2) (w 0x94403981ed03de 0x1b2c016800b0182 0x73c000801b0bca 0x8f45cf83608017)) (q (w 0xc2c4868b47144e 0x2c0008a0d03ce 0x235c1a0400b839e 0x6e11d89e3016e) (w 0x2c000800d0395 0x1de458081d48017 0x24342e6814d0ee2 0x15c0f381a50c8a))) (q (q (w 0x1de2006ca5f0002 0x340a687711a62 0x69446485cd0066 0x2c11b8a5f03ce) (w 0x254408f400b8002 0xae40a3400d83ee 0x31c022402184aa 0x2a6c17a8128805b)) (q (w 0x1fd43c18021049e 0x1240d285cd18de 0x74c00e4033807a 0x76495861b036e) (w 0xde04788310581 0x197c15d800d13c5 0x1f12006c23b17f2 0xe0c0da403980ca)))) (q (q (q (w 0x11615f883a8077 0x85c1ad88fb0865 0x79c4648a2f156a 0x243405b4047805e) (w 0xa6c160404f83ce 0x8ec028c03f0572 0x208441b865f135e 0xfc01b40558f16)) (q (w 0x72c0108bef0476 0x2402a819304f2 0x79c48680570c8a 0x414481a50b9a) (w 0x342004c00b01b2 0x184c4f189af03ee 0x257463e878305ae 0x2434091803d0012))) (w 0x15c0f385d10c8a 0x364000837b034e 0x4c52b0016 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,46),(1,1072090532207275337998464704534),(2,156546838469044242619863246397053557923850),(3,986406528108871734),(4,581901338414083045177145163807),(5,1035927980457803891),(6,435611610307816872533463741180366018592800),(7,968390482010407065),(9,8522940745993075220505),(10,299616249814134637253399674911),(11,1794160),(12,1302640),(13,6125857214987270779585623482556458),(14,1338197176192772320601281808523540557876969486),(16,1396179110094872614),(17,11142315362309238022189),(18,2332732150294427396269865938714655),(19,1761313),(20,14697775197),(21,34155843964615892427595790),(22,986376289861714073),(24,130869909538296972857040910),(25,34231312589625696485019675499719548943),(26,7651328086),(28,61148179484460483970787685658796671010),(29,259990984923097718137762799626),(31,1441214006856851488),(32,7933032308978427805810),(34,126450682765367),(35,4198758404206189599806645290262543),(37,120410349068445),(38,1884343),(39,26391433527310),(40,29233400312967282923747693093372998475343219318790),(41,100949106322925775902466055),(43,413),(45,1499293),(46,6774896802114429387439021291331615),(50,7464226349789387355821755966365730),(51,1851506),(52,10604134433),(54,1053968764360327267),(58,119309226369078),(61,14429339760),(62,824258247879999602),(66,15772000427),(69,8080218887670598983702),(71,20267261987),(75,1360113478899384334),(76,11806970149549589782560),(78,8523382168583398432918),(81,1794203),(82,1753174),(83,10604478497),(84,14698127515),(88,14698143899),(90,129208120107122),(91,1360113478899417102),(92,1302683),(93,1286299),(95,12617859226),(98,465522895143708307142464802077541291606022),(100,6174736416),(101,69823103431138356519755798),(103,11946770586),(104,1342130966025822218),(112,1360112928808026126),(114,97020761649607368019206182),(118,10738720921),(119,12349530265),(120,100616455241842),(121,14698496114),(127,103364831731866),(130,168229104672791),(132,1277980),(133,14698234013),(136,12416622746),(138,1540247),(140,517972787932028935),(142,202317723639856),(145,1288047087694594062),(147,1396146674501828630),(148,1396146674501730326),(152,129207314604146),(153,15168397426),(154,972895731307823218),(159,409870999954382877),(160,126458267099183),(161,12617965722),(164,416),(167,1396146124410372118),(169,32342455257719094366240774),(170,10604470305),(172,30790016974870),(173,128654807089199),(177,128655142633519),(186,12281856078),(187,111234457600773039487164461),(188,14905419600110310195234),(190,129208120205519),(191,124259512541298),(194,103364764582030),(195,12081004712),(198,100615649935474),(199,8486430115492773879847),(202,432),(204,15168364658),(210,420),(211,428),(218,193140409412957761349448032266),(221,6287829258592844106737360927113231),(222,101716906573991),(229,100059585044512),(230,927841584031326240),(238,8670987646370667765874),(240,23575307996199067077132294),(242,1499315),(243,424),(244,100616723734642),(246,203417369485362),(248,34457595844717575797997599),(253,11946664090),(258,218255339896838),(268,222653386407942),(269,224852409663494),(270,113809654857817),(271,1824012830304206920),(272,8523413693780991590447),(283,704545),(295,66524144861216),(311,12282388594),(313,1769969634775760968),(316,7637771763223741333535),(324,17594266632214),(326,1585333595462623264),(329,14942272545964605792262),(332,69823546725036846611693599),(338,517972787932479526),(352,50180385232885341968731617219062284294),(363,1823983689890258959),(392,1837523629790265373),(408,3689758668148806246429),(413,1012721393541430119660534341646),(415,36574212409954727765934112),(419,34155844108738227463258143),(422,8486321990614984810518),(424,66527433523256),(425,100065222721583),(427,544997683224838176),(432,819741996754403358),(434,10604118049),(445,355810211233259546),(453,6937391256114866212516770131591240),(462,8080367507011749019670),(464,819738702582046743),(467,12175256455500821782538),(469,3758489632),(513,4198810399501302129190879854067740),(519,247613398103517349159771635746),(521,119311441690777),(523,1058472916629209118),(530,166029410197518),(537,58830449360938),(539,8634112154473641828406),(542,127008761372879),(553,1035946125620879474),(557,69519949756156493655621664),(577,129206509478058),(579,3357699275819103510550),(582,1558296054712582170),(586,62126165450784),(596,15052993574142812094489),(601,1585380324706803744),(602,100065222729785),(607,62565896143685233074757654),(614,284758551601661215156275036194),(616,355810211233259542),(625,194621209395299),(626,129208120270962),(627,15705358563),(629,15705333875),(630,247615513834305575259969101846),(640,86743637538542289527496718),(642,118211795632242),(697,10551929453568162258958),(710,112443752355270242096021554),(711,247724370401951767),(734,1040449725315334258),(742,3449143),(744,3514655),(752,25993897523210070901473286),(756,13825916982),(764,3547423),(774,8523219964218478682138),(783,3547439),(794,3547447),(797,4169216388078565064718),(798,1666447868322136114),(805,100953939995946005924724750),(807,164713282785576419195440857789105092943895),(810,2028377149487147582856308617043978),(815,1441214006924009504),(816,10551929453568162258970),(821,3481935),(822,3514703),(826,1657386792527921199),(832,3514711),(836,3514715),(842,3514721),(858,3416427),(867,3481969),(870,3449203),(882,963870386419859479),(918,124259244089458),(1026,1666451723256750181),(1063,13825409137),(1064,1687672),(1071,10551893420373096783894),(1073,3383583),(1080,119857371365409),(1090,2941215),(1091,36574175471422334782791712),(1094,3383599),(1100,3088695),(1102,13893189647),(1107,17594266599438),(1109,129206509478030),(1115,36573843430029008950460454),(1123,8043712770668483002454),(1124,3481959),(1125,14362542169),(1127,13892698183),(1131,11142297321521979711530),(1139,13825720350),(1141,14206428078128464511811598),(1158,3481903),(1163,3383607),(1165,3209985700644386029599),(1166,195611453197918226425913270294),(1167,3449175),(1177,117659958714422),(1195,127008023109774),(1198,8486430115490425069607),(1203,2066251526631850164238),(1211,14508844000472858901004302),(1231,13872496542212319518776),(1240,12215058489),(1245,13208332681418425950255),(1288,3449191),(1308,129207314784410),(1317,12215115830),(1325,1040449725517127830),(1327,12214255649),(1346,127008090284239),(1377,14905419600110645796898),(1392,1245217),(1418,13097638680886774136866),(1422,3652689537967054733318),(1429,127008023109647),(1443,1035927977369919527),(1447,1040455773166624918),(1472,13577348635934797389871),(1475,10604183585),(1484,10603847710),(1487,10604380193),(1488,7600878300365559554063),(1506,1035927977906790439),(1513,968375087236792473),(1527,544997681010171936),(1529,23878056036510077672480790),(1532,62126433886240),(1545,100066161795102),(1556,14362214489),(1566,123616354679158742280585245),(1573,12214730809),(1588,1693419987324821559),(1591,113261912113209),(1598,927828392173494287),(1599,108203104088588605979025455),(1604,10604445729),(1607,1035941171509780551),(1666,3506223),(1668,113254932553775),(1676,13577839579421807050800),(1678,86871619608606)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568065 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x1734010800d0ee9 0x79c0d28645121a 0x1db43ae852b00ae 0x400487710326) (w 0x125401c8bf88013 0x14ac01bc0570d86 0x43de87b90efa 0x6d2004c0090f82)) (q (w 0xe663f82a50a2e 0x1b44dd803b0a05 0x64c0f388c90f1e 0x129c05d87528077) (w 0x28c1cb88c7091a 0x3643fc83e307ca 0x16626682a480ab 0x3201cc1930071))) (q (q (w 0x23c01c88250042 0xf402a81930076 0xa241bd8123005e 0x15c32280d90cc2) (w 0x65431a85f90c3e 0x69450881a70d12 0x6e40a940398002 0x31fc08c82130756)) (q (w 0x8402c81a51422 0xee0ca86350326 0xafc09480110431 0x25c11d8ac3003a) (w 0x18d430f80210076 0xe0c02c81db032a 0xa940d28a1118fe 0x1d743b687730326)))) (q (q (q (w 0x400580390ee2 0x11c2c640118012 0x197c5fc810504fa 0x69436680570c8a) (w 0x1efc3de84370f82 0x1b44313837b0f66 0x364091828905ae 0x40ca85f90016)) (q (w 0x443b0877d0012 0x197c0288bf88013 0x255c3fa87fd1a12 0xbc1448661014a) (w 0x15c32280490086 0x65430f808f0bf2 0x8ec08e82c08023 0x1b0c3228bf9007e))) (q (q (w 0x9dc0ca861f00ae 0x18d4021814f0252 0x760ca861f011e 0xf9c1d3835b090d) (w 0x10cc29a83970782 0x56201cc1490d6a 0xe458e82550572 0xf401782050cce)) (q (w 0x85c09080490086 0x12fc2a580010316 0x187c047801d042e 0x9e40908001032a) (w 0x440178957014a 0x5e200ec0010012 0x73201cc6af02ee 0xa4c01c403b8092))))) (q (q (q (q (w 0xec00e8098808f 0x7602b86450002 0x20040198215049d 0x88400040338092) (w 0x844148ac28077 0x25c0ed82190476 0x229c04d863501c2 0x40ca861f084a)) (q (w 0xd6c02e864a8043 0xd4442840518002 0x143c22c851308ba 0x7b40188d0900a2) (w 0x840c4829d0536 0x69436681a70cda 0x17e409180d90122 0x27c052803b032a))) (q (q (w 0x862758001114e 0x8441e88250055 0x40ca861f084a 0xc62c780968043) (w 0xd84004801d0041 0x1df4015401d8002 0x1d843e080010f72 0x30f41884021803a)) (q (w 0xa341fb80150806 0x1ee43be87c50596 0x424a8bf904fa 0xee02b86910f82) (w 0xbc5d08a85014a 0x7403a87610042 0x200ec0090002 0x28e404e402186c2)))) (q (q (q (w 0xfa41f5864f1036 0x36441488450e6e 0xdec21280a50476 0x24404a809f0062) (w 0x65445381cd0c3e 0x84004801d0002 0x7600080210066 0x23c08e82d70071)) (q (w 0xaec15c861f0d86 0x12545fc819500ae 0x187c01840338476 0x9e411d88a7032a) (w 0x8400480011656 0x27c4534031803a 0xc60108031014a 0xc413c8bef0065))) (q (q (w 0x8400484ff0002 0x862f4801d803a 0x1df43b0802b0001 0x743e0801d0f72) (w 0xc4017803a8063 0x1d840108a85014a 0x26004801d00ea 0x42a00ec61301a1)) (q (w 0x28c0a140218096 0xb345e987288063 0xfb44008495056e 0x79400b80a50002) (w 0x2fe41808030802f 0xfac18840318002 0x31f43fe833b0966 0x23c00b80311052)))))) (q (q (q (q (q (w 0x6542e886950c3e 0x840848001034e 0x2ec0a140178012 0x2fe419883010e92) (w 0xfb43fa87830fe6 0x8600b80090002 0x1d5c06c81e503f5 0x1ff440d813f0c1a)) (q (w 0x5c00480010042 0x211400a881a802f 0x6840428186802b 0xac415a80cf0222) (w 0xadc0778d1c8063 0x5c4734033892a 0x1fe40328800802f 0x86c25485e08077))) (q (q (w 0x504004404b81ce 0xea028c0170002 0x2fe411d811d068e 0xee02b86c3092a) (w 0x20346148025106d 0x23c01d88290ffa 0x14ac00081950c3e 0x5e473801700a2)) (q (w 0x1ff41bd80d902c5 0x5c00480210002 0x1dd40198008802f 0x206a00bc001002e) (w 0x19d44144005800a 0x18f2010c4f109e6 0xc452d84db04a2 0xac00a4025969e)))) (q (q (q (w 0x20140ca861f011e 0x36401280a502fa 0x174436680910246 0x40d381a5114e) (w 0xac200ac0170012 0xadc18081e5022a 0x4012c49517f2 0x201404780050063)) (q (w 0x6940be861f0d9a 0xf44ab80a5032a 0xf540008015005e 0x5600b800909fe) (w 0x364019c1630001 0xee0d385d10246 0x12019c0a30065 0x23c1ea80a5004a))) (q (q (w 0x201401e81950c3e 0x401981a50d9a 0x13fc275843d0076 0x1340048017002a) (w 0xc43ba40058012 0xb2002c009000a 0x4f40538c890152 0x5340024009800a)) (q (w 0x5e02d80a6802b 0x9ca012c01511cd 0x21c41c5865d07e6 0x31a44cf851f0012) (w 0x1a043b68a5f1826 0xf5402b86d7034e 0x1411b877908c6 0x13fc0128017002a))))) (q (q (q (q (w 0x2600a8775000a 0x2400281550015 0x13a002c009009a 0x2fc0c281cf005e) (w 0x4f40768ae08013 0x73200ac0050017 0x8ec004401787da 0x40e583010032)) (q (w 0xc400280b9000a 0x1600a80050032 0x2600284e500cd 0x48c04880d90319) (w 0x140ba800110be 0x140ba80010092 0x1ca415e87b2802b 0x9626880008033))) (q (q (w 0x1420b8001039a 0xc60018194805b 0x1ea019c4950001 0xee0028001002e) (w 0x9400c84950ff9 0x3224000803b0dca 0x9624a87748033 0x6438e8761057a)) (q (w 0x5d200cc0011912 0x174400a80051732 0x646448015834e 0xee276881a8033) (w 0x411d80270755 0x9e002807b1362 0xe8401d80b10739 0x1f0439b88290f1e)))) (q (q (q (w 0x2b8446584950ffa 0x44d88027014a 0xe841a640278032 0x125403d403b892a) (w 0x14624a87c0809f 0x9c004c0090099 0x405c815a809b 0x14013826f0032)) (q (w 0x1405a4019809a 0x5d44d88032804f 0x1ec002801907aa 0x1440004033800a) (w 0x1340f88024809b 0xcc4d88001014a 0x1400c83d502ea 0x140bf40259912))) (q (q (w 0x1402780008067 0x12540098844809b 0x29427f821d0002 0x9452589b1009a) (w 0x1400c83d502ea 0x1cec1ab87368027 0x26c427f821d0026 0x6400283d502ea)) (q (w 0x125401d80348027 0x5d400989b10002 0x2b84002801907aa 0x1401880008027) (w 0x259c024895c8033 0x22144dd40259236 0x31f464788370ae6 0xae458a40318eea))))))) (q (q (q (q (q (q (w 0x2fcc48e84e303ea 0x27c2b9850111d6 0x1ff45a388290062 0x143ba8c7d0f1e) (w 0x2f145f940318002 0x8ec0128c6f057e 0x960528001013e 0x3632282b90019)) (q (w 0x1dd43bc8463110d 0x198201acc130ee2 0x218c48b803b8376 0x13604f80050002) (w 0x13e00284e50265 0x156009800508a5 0xd405280250061 0x13c02a80a50bd2))) (q (q (w 0x3ca012c52b0002 0x4c400280250762 0x87c01c4025800a 0x118422f8021011e) (w 0xae436183f3121a 0x15c0f380cb0576 0x27c27f849517f2 0x17342e8803a8063)) (q (w 0x1400086190c3a 0x13940cc4035813e 0x27c0164039800a 0x2940138005082e) (w 0x9e01385e90072 0xb65e28bf31001 0x12448b895d0251 0xafc32f89670c8a)))) (q (q (q (w 0x3a016c23b005a 0x22ac1ad8413026a 0x25dc355802f0a0e 0x441d8bc50006) (w 0x3a01cc0050026 0x49c12888ab0a0a 0x259c322802f122e 0x136c01c82bf0cbe)) (q (w 0x8ec009802d03ba 0x18ea016c0050002 0xb5c00e4039831e 0x34640fc8039007a) (w 0x2234363808f0036 0xafc32f86450c92 0x6e000823b109e 0x6d401780e70245))) (q (q (w 0x140c1ad851707ca 0x187450885d10a0e 0x2f1440f88d70c32 0x761ea883b0f26) (w 0x1914446889d016d 0x73c00e82bf0cbe 0x10426d8483075a 0xb4048801b03ba)) (q (w 0x942958013000a 0x6e000823b004e 0x246c02680350019 0x20ec3c98bc512ee) (w 0x27c000823b1062 0x14ac00d80a517de 0x1ef2006c001004e 0x343be87b9006e))))) (q (q (q (q (w 0x3601380010a56 0x197c0c9851501c9 0x1d8460987710ef2 0x40138005001a) (w 0x6e0f880a4801b 0x1dd403d87c11896 0x240068001000a 0x168444c81288013)) (q (w 0x760a68008801b 0x25c46b801f03c1 0x1b8405083630c3e 0x1454634800d116e) (w 0x304c11d84630326 0x743ae84170ee2 0x140008b8706ca 0x8dc52f8b9f00be))) (q (q (w 0x2ac009400d8012 0xac403e81bc803b 0x7a4042801d01e2 0x34009800504de) (w 0x5a004c009014e 0x14000807b0532 0x312c01881cc801b 0x27c0f8808b09a2)) (q (w 0x14000800d014a 0x10c0238010801b 0xac01f881f0572 0x72c27f8bef092a) (w 0x15c36180210c8a 0x460f3890d011e 0x44625807b0035 0x3600680050002)))) (q (q (q (w 0x1c49980290191 0x16f2008c00d000a 0x5e0098005015a 0x10c01e88cf0189) (w 0x694015891f005e 0xfcc00b80a51266 0x443db85e907ee 0x343be87b90f82)) (q (w 0x139c019400d8002 0x20ea008c009001a 0x29404f808b0032 0x1f02008c00d0022) (w 0x1ef400bc933067e 0x443dc87c5000e 0x1952003c00d000a 0xae401e80190046))) (q (q (w 0x1254015803f1076 0x264010808f17de 0x1b0c322800500f6 0x40f3890d00ae) (w 0x7c400180448023 0x65400880a5013e 0x340048001000a 0xe7c029804a8007)) (q (w 0x2e843d98123114e 0x79c33587b90efa 0x11a42a5840e8023 0xb1c1fb845b1702) (w 0x14403d83bb0596 0x10fc3968011001e 0x1df42738013000a 0x1edc3e287bf0f72)))))) (q (q (w 0x402b86c30f7a 0x1ef468285d1002e 0x1400187b90f8a 0x1c00680090002) (w 0x1a400a800106c2 0x2e407f4003800a 0x1e001801302ca 0x1c1a984b50929)) (q (w 0x2c00081cb0602 0x2e40c640018006 0x140018001015e 0x26) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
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
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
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
  intro h32 h40 h48 h55 h59 h61 h67 h69 h73 h95 h96 h126 h128
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u9 := (R u73 Z406 73)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u112 := (R u48 Z2435 48)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u124 := (R u128 (R u127 (R u126 Z3291 126) 127) 128)
  have u120 := (R u128 (R u127 (R u126 Z3292 126) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4112 u124 124),(R u1 Z8 1),(R u1 Z8 1)⟩,(R u18 Z1094 18),Z2065,Z3493⟩,⟨(R u73 (R u65 Z452 65) 73),(R u18 Z1303 18),Z2276,Z3722⟩,⟨(R Z668 u69 69),Z1500,(R (R Z2615 u55 55) u59 59),Z3901⟩,⟨(R u82 Z910 82),(R u34 Z1801 34),(R Z2962 u123 123),Z3989⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4141,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1156,Z2117,Z3546⟩,⟨Z532,(R Z1364 u59 59),Z2329,Z3784⟩,⟨Z735,(R u63 (R u32 Z1557 32) 63),Z2665,Z3922⟩,⟨Z952,Z1867,(R (R Z3096 u59 59) u64 64),Z4026⟩⟩,⟨⟨⟨Z316,(R Z4160 u124 124),Z316,Z316⟩,(R u32 Z1197 32),Z2174,Z3603⟩,⟨Z571,Z1403,(R u63 (R u48 Z2388 48) 63),Z3823⟩,⟨(R u48 Z781 48),(R u34 (R u1 Z1663 1) 34),(R (R Z2747 u119 119) u125 125),Z3943⟩,⟨(R u82 Z1000 82),(R u34 Z1911 34),Z3323,(R Z4046 u120 120)⟩⟩,⟨⟨(R u40 Z362 40),Z1262,(R u48 Z2228 48),Z3649⟩,⟨Z626,Z1455,Z2512,Z3864⟩,⟨Z804,Z1754,Z2912,Z3964⟩,⟨Z1046,(R (R (R Z2005 u104 104) u111 111) u119 119),Z3424,Z4083⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4118,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1109 82),(R Z2088 u9 9),Z3500⟩,⟨(R u73 Z492 73),(R u82 Z1319 82),(R Z2297 u61 61),Z3739⟩,⟨Z695,Z1506,Z2636,Z3907⟩,⟨Z917,(R u34 Z1813 34),Z2969,Z4002⟩⟩,⟨⟨⟨Z288,(R Z4145 u120 120),Z288,Z288⟩,(R Z1178 u119 119),(R u34 Z2131 34),Z3561⟩,⟨(R u73 Z539 73),Z1370,(R u48 Z2342 48),Z3791⟩,⟨Z750,(R u63 Z1568 63),(R (R Z2699 u120 120) u124 124),Z3928⟩,⟨(R (R Z967 u67 67) u81 81),Z1875,(R u128 (R u126 Z3216 126) 128),(R Z4030 u120 120)⟩⟩,⟨⟨Z320,Z1205,(R Z2195 u59 59),Z3617⟩,⟨Z610,(R u32 Z1411 32),(R u63 Z2396 63),Z3830⟩,⟨(R u32 Z785 32),(R u34 Z1720 34),Z2753,Z3949⟩,⟨(R u82 Z1010 82),(R u34 Z1922 34),Z3328,Z4053⟩⟩,⟨⟨(R Z402 u104 104),(R u73 Z1271 73),(R u48 Z2235 48),Z3670⟩,⟨Z634,(R Z1470 u61 61),(R (R Z2538 u81 81) u97 97),Z3880⟩,⟨(R (R Z826 u96 96) u112 112),Z1766,Z2932,Z3970⟩,⟨Z1058,(R u48 (R u40 Z2013 40) 48),Z3451,Z4093⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R Z4122 u124 124),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1129,(R u73 Z2094 73),Z3521⟩,⟨Z512,(R u82 Z1329 82),Z2307,Z3758⟩,⟨Z719,(R Z1525 u62 62),(R (R Z2646 u119 119) u123 123),Z3912⟩,⟨Z934,(R u98 Z1839 98),(R u126 Z2998 126),Z4011⟩⟩,⟨⟨⟨Z302,(R Z4149 u124 124),Z302,Z302⟩,Z1182,(R u98 Z2151 98),Z3577⟩,⟨Z545,(R (R Z1390 u95 95) u123 123),Z2362,Z3800⟩,⟨Z761,(R u63 Z1573 63),Z2710,Z3933⟩,⟨(R u18 Z972 18),Z1892,(R u126 Z3223 126),Z4036⟩⟩,⟨⟨Z335,Z1235,Z2211,Z3632⟩,⟨Z614,Z1428,(R u63 Z2402 63),Z3848⟩,⟨(R u48 Z790 48),(R u98 Z1737 98),(R u126 Z2787 126),Z3954⟩,⟨Z1025,(R u98 Z1950 98),Z3337,Z4058⟩⟩,⟨⟨(R u73 (R u65 Z437 65) 73),(R u73 Z1280 73),(R u48 Z2242 48),Z3691⟩,⟨Z648,Z1481,(R u34 (R u18 Z2557 18) 34),Z3884⟩,⟨(R u18 (R u1 Z836 1) 18),Z1778,(R (R Z2938 u59 59) u61 61),Z3975⟩,⟨(R (R Z1074 u69 69) u81 81),(R u40 Z2021 40),Z3462,Z4103⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4128,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,(R Z1151 u55 55),Z2102,Z3539⟩,⟨Z522,Z1344,(R Z2324 u111 111),Z3764⟩,⟨Z723,(R u126 Z1535 126),Z2654,(R Z3916 u124 124)⟩,⟨Z940,Z1854,Z3091,Z4020⟩⟩,⟨⟨⟨Z309,Z4155,Z309,Z309⟩,(R u32 Z1190 32),(R u98 Z2160 98),Z3591⟩,⟨(R u73 Z554 73),(R u32 Z1395 32),(R u126 Z2374 126),Z3810⟩,⟨(R (R Z775 u95 95) u111 111),(R (R u32 Z1628 32) u64 64),(R (R Z2726 u55 55) u61 61),Z3937⟩,⟨(R u18 Z985 18),(R (R Z1904 u69 69) u97 97),Z3317,Z4042⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z1248,(R (R Z2221 u111 111) u123 123),Z3641⟩,⟨Z618,(R (R Z1446 u96 96) u124 124),(R (R u48 Z2458 48) u64 64),Z3860⟩,⟨(R u32 Z794 32),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2872,Z3958⟩,⟨Z1038,(R u40 Z1965 40),Z3384,Z4062⟩⟩,⟨⟨(R u73 (R u65 Z446 65) 73),(R u18 Z1293 18),(R (R Z2270 u112 112) u124 124),Z3716⟩,⟨(R u73 Z656 73),(R (R Z1496 u95 95) u125 125),(R u98 (R u82 Z2583 82) 98),Z3896⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z1795 u67 67) u97 97),Z2958,(R Z3979 u124 124)⟩,⟨(R u18 Z1083 18),(R u48 (R u40 Z2029 40) 48),Z3467,Z4108⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4114,(R u1 Z14 1),(R u1 Z14 1)⟩,(R u82 Z1103 82),Z2067,Z3495⟩,⟨(R u73 Z455 73),(R u18 Z1305 18),Z2281,Z3733⟩,⟨Z671,(R u32 Z1501 32),(R (R Z2616 u55 55) u59 59),Z3902⟩,⟨(R u82 Z912 82),(R u34 Z1802 34),(R (R Z2964 u123 123) u125 125),Z3993⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4142,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1158,(R u34 Z2119 34),Z3553⟩,⟨(R Z533 u9 9),(R Z1366 u59 59),(R u48 Z2330 48),Z3786⟩,⟨Z747,(R u63 (R u32 Z1560 32) 63),Z2670,Z3923⟩,⟨Z961,Z1868,(R Z3097 u64 64),Z4027⟩⟩,⟨⟨⟨Z317,(R Z4162 u120 120),Z317,Z317⟩,(R u32 Z1199 32),Z2185,Z3613⟩,⟨Z572,Z1404,(R u63 (R u48 Z2390 48) 63),Z3826⟩,⟨Z782,(R u34 (R u1 Z1666 1) 34),(R (R Z2748 u119 119) u125 125),Z3944⟩,⟨(R u82 Z1007 82),(R u40 (R u34 Z1916 34) 40),Z3324,Z4047⟩⟩,⟨⟨(R u40 Z363 40),(R u73 Z1264 73),(R u48 Z2229 48),Z3651⟩,⟨Z628,Z1464,Z2513,Z3866⟩,⟨Z805,Z1763,Z2920,Z3965⟩,⟨Z1048,(R (R (R Z2008 u104 104) u111 111) u119 119),Z3427,Z4087⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4119,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1113 82),(R Z2089 u9 9),Z3505⟩,⟨Z497,(R u82 Z1323 82),(R Z2299 u61 61),Z3745⟩,⟨Z715,Z1508,(R (R Z2641 u119 119) u123 123),Z3908⟩,⟨Z922,(R u98 Z1827 98),(R Z2990 u62 62),Z4005⟩⟩,⟨⟨⟨Z289,(R Z4146 u120 120),Z289,Z289⟩,(R (R Z1179 u95 95) u119 119),(R u34 Z2132 34),Z3572⟩,⟨(R u73 Z541 73),Z1375,(R u48 Z2344 48),Z3792⟩,⟨Z751,(R u63 Z1569 63),Z2700,Z3929⟩,⟨(R (R Z969 u67 67) u81 81),Z1880,(R u128 (R u126 Z3217 126) 128),Z4031⟩⟩,⟨⟨Z322,Z1211,(R Z2196 u59 59),Z3618⟩,⟨Z611,(R u32 Z1412 32),(R u63 Z2398 63),Z3835⟩,⟨(R u48 Z786 48),(R u34 (R Z1729 u2 2) 34),Z2757,Z3950⟩,⟨(R u82 Z1011 82),(R u98 Z1936 98),Z3331,Z4054⟩⟩,⟨⟨(R Z403 u104 104),(R u73 Z1273 73),(R u48 Z2236 48),Z3684⟩,⟨Z638,(R Z1471 u61 61),(R (R Z2539 u81 81) u97 97),Z3881⟩,⟨(R (R Z827 u96 96) u112 112),Z1768,(R (R Z2933 u59 59) u61 61),Z3971⟩,⟨Z1064,(R u48 (R u40 Z2016 40) 48),Z3452,(R Z4095 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4125,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1132,Z2096,Z3524⟩,⟨Z517,(R u82 Z1331 82),Z2311,Z3760⟩,⟨Z720,Z1532,Z2647,Z3913⟩,⟨Z935,(R u98 Z1840 98),(R Z3015 u124 124),(R Z4013 u124 124)⟩⟩,⟨⟨⟨Z303,(R Z4150 u124 124),Z303,Z303⟩,(R u32 Z1184 32),(R u98 Z2154 98),Z3578⟩,⟨Z548,(R (R Z1392 u95 95) u123 123),(R u126 Z2363 126),Z3801⟩,⟨(R Z772 u111 111),(R u32 Z1617 32),(R (R Z2721 u55 55) u61 61),Z3934⟩,⟨(R u18 Z981 18),(R (R Z1900 u69 69) u97 97),(R u126 (R Z3228 u125 125) 126),Z4038⟩⟩,⟨⟨Z336,Z1236,(R (R Z2217 u111 111) u123 123),Z3633⟩,⟨Z615,(R (R Z1442 u96 96) u124 124),(R u48 (R u40 Z2446 40) 48),Z3849⟩,⟨(R u32 Z791 32),(R u98 Z1739 98),(R u126 Z2788 126),Z3955⟩,⟨Z1027,(R Z1955 u104 104),Z3339,Z4059⟩⟩,⟨⟨(R u73 (R u65 Z440 65) 73),(R Z1283 u81 81),Z2243,Z3697⟩,⟨(R u73 Z650 73),Z1490,(R u34 (R u18 Z2560 18) 34),Z3885⟩,⟨(R u18 (R u1 Z838 1) 18),Z1780,Z2946,Z3976⟩,⟨Z1076,(R u48 (R u40 Z2025 40) 48),Z3463,Z4104⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),(R Z4129 u120 120),(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,(R Z1153 u55 55),(R u73 Z2103 73),Z3540⟩,⟨Z529,Z1349,(R (R Z2325 u111 111) u125 125),Z3765⟩,⟨Z724,(R u126 Z1536 126),Z2655,Z3918⟩,⟨Z941,Z1855,(R (R Z3092 u59 59) u64 64),Z4022⟩⟩,⟨⟨⟨Z310,(R Z4156 u124 124),Z310,Z310⟩,(R u32 Z1191 32),(R u98 Z2161 98),Z3595⟩,⟨Z557,(R u32 Z1399 32),(R u126 Z2375 126),Z3813⟩,⟨(R (R Z776 u95 95) u111 111),(R (R u32 Z1629 32) u64 64),Z2732,(R Z3938 u124 124)⟩,⟨(R u82 Z997 82),Z1905,Z3318,Z4043⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),(R Z1256 u9 9),(R (R Z2222 u111 111) u123 123),Z3642⟩,⟨Z620,Z1447,Z2488,Z3861⟩,⟨(R u48 Z795 48),Z1746,(R u40 Z2875 40),(R Z3959 u124 124)⟩,⟨Z1039,Z1971,Z3385,(R Z4063 u124 124)⟩⟩,⟨⟨(R u73 (R u65 Z447 65) 73),(R u18 Z1297 18),(R (R Z2272 u112 112) u124 124),Z3718⟩,⟨(R u73 Z657 73),(R (R Z1497 u95 95) u125 125),(R u98 (R u82 Z2586 82) 98),Z3897⟩,⟨(R u82 Z906 82),(R (R Z1796 u67 67) u97 97),(R (R Z2959 u123 123) u125 125),Z3981⟩,⟨(R u18 Z1087 18),(R u48 (R u40 Z2031 40) 48),Z3488,Z4109⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u9 9),Z4116,(R (R (R u1 Z18 1) u2 2) u9 9),(R (R (R u1 Z18 1) u2 2) u9 9)⟩,(R u82 Z1107 82),Z2070,Z3496⟩,⟨(R u73 Z486 73),(R u18 Z1306 18),Z2283,Z3735⟩,⟨Z681,(R u32 Z1502 32),(R (R Z2619 u55 55) u59 59),Z3904⟩,⟨(R u82 Z914 82),(R u40 (R u34 Z1810 34) 40),Z2965,Z3995⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4143,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1167,(R u34 Z2122 34),Z3559⟩,⟨(R Z534 u9 9),(R Z1367 u59 59),(R u48 Z2331 48),Z3787⟩,⟨Z748,(R u63 (R u32 Z1562 32) 63),Z2671,Z3924⟩,⟨(R (R Z964 u67 67) u81 81),Z1872,(R u128 (R u126 Z3214 126) 128),Z4028⟩⟩,⟨⟨⟨Z318,(R (R Z4163 u120 120) u124 124),Z318,Z318⟩,(R u32 Z1200 32),(R Z2191 u59 59),Z3614⟩,⟨Z588,(R u32 Z1406 32),(R u63 (R u48 Z2392 48) 63),Z3828⟩,⟨(R u32 Z783 32),(R u34 (R u1 Z1668 1) 34),(R (R Z2750 u119 119) u125 125),Z3945⟩,⟨(R u82 Z1008 82),(R u40 (R u34 Z1917 34) 40),Z3325,(R Z4048 u124 124)⟩⟩,⟨⟨Z400,Z1265,(R u48 Z2230 48),Z3661⟩,⟨Z632,Z1468,Z2525,Z3868⟩,⟨Z808,Z1764,Z2921,Z3967⟩,⟨Z1051,(R (R (R Z2009 u104 104) u111 111) u119 119),Z3437,Z4088⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z4120 u120 120),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1115 82),Z2091,Z3506⟩,⟨Z498,(R u82 Z1325 82),(R Z2300 u61 61),Z3747⟩,⟨Z716,(R u32 Z1512 32),(R (R Z2642 u119 119) u123 123),Z3910⟩,⟨Z924,(R u98 Z1828 98),(R Z2991 u62 62),Z4007⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4147,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R (R Z1180 u95 95) u119 119),(R u34 Z2134 34),Z3574⟩,⟨(R u73 Z542 73),(R Z1388 u95 95),(R Z2354 u62 62),Z3794⟩,⟨Z752,(R u63 Z1571 63),Z2706,Z3930⟩,⟨Z970,Z1881,(R u128 (R u126 Z3218 126) 128),(R Z4032 u124 124)⟩⟩,⟨⟨Z323,Z1214,Z2198,Z3619⟩,⟨Z612,(R u32 Z1413 32),(R u63 Z2399 63),Z3837⟩,⟨(R u48 (R u32 Z787 32) 48),(R u98 Z1735 98),(R Z2778 u62 62),Z3951⟩,⟨(R u82 Z1012 82),(R u98 Z1937 98),Z3333,Z4055⟩⟩,⟨⟨(R Z404 u104 104),Z1274,(R u48 Z2240 48),Z3686⟩,⟨(R u73 Z645 73),(R Z1473 u61 61),Z2541,Z3882⟩,⟨(R (R Z829 u96 96) u112 112),Z1769,(R (R Z2934 u59 59) u61 61),Z3973⟩,⟨(R (R Z1070 u69 69) u81 81),(R u48 (R u40 Z2019 40) 48),Z3456,Z4097⟩⟩⟩,⟨⟨⟨⟨Z184,Z4126,Z184,Z184⟩,Z1135,(R u73 Z2097 73),Z3536⟩,⟨Z518,Z1341,Z2320,Z3762⟩,⟨Z721,(R u126 Z1533 126),Z2652,(R Z3914 u120 120)⟩,⟨Z936,(R u98 Z1841 98),Z3086,Z4017⟩⟩,⟨⟨⟨Z306,Z4153,Z306,Z306⟩,(R u32 Z1187 32),(R u98 Z2157 98),Z3579⟩,⟨(R u73 Z550 73),(R (R Z1393 u95 95) u123 123),Z2364,Z3803⟩,⟨(R (R Z773 u95 95) u111 111),(R u32 Z1618 32),(R (R Z2722 u55 55) u61 61),Z3935⟩,⟨(R u18 Z982 18),(R (R Z1901 u69 69) u97 97),(R u63 Z3246 63),Z4039⟩⟩,⟨⟨Z346,Z1239,(R Z2218 u111 111),Z3635⟩,⟨Z616,(R (R Z1443 u96 96) u124 124),(R u48 (R u40 Z2450 40) 48),Z3854⟩,⟨(R u48 Z792 48),(R u98 Z1740 98),(R Z2802 u120 120),Z3956⟩,⟨Z1032,Z1958,Z3341,Z4060⟩⟩,⟨⟨(R u73 (R u65 Z441 65) 73),Z1288,Z2253,Z3704⟩,⟨(R u73 Z651 73),(R Z1494 u95 95),(R u34 (R u18 Z2561 18) 34),Z3886⟩,⟨(R u18 (R u1 Z840 1) 18),Z1789,Z2947,(R Z3977 u120 120)⟩,⟨(R u18 Z1077 18),(R u48 (R u40 Z2026 40) 48),Z3464,Z4106⟩⟩⟩,⟨⟨⟨⟨(R u1 Z205 1),Z4130,(R u1 Z205 1),(R u1 Z205 1)⟩,(R Z1154 u55 55),(R u73 Z2106 73),Z3542⟩,⟨Z530,Z1355,(R (R Z2326 u111 111) u125 125),Z3773⟩,⟨Z725,(R u126 Z1545 126),Z2656,Z3919⟩,⟨Z948,Z1860,(R (R Z3093 u59 59) u64 64),Z4023⟩⟩,⟨⟨⟨Z314,(R Z4158 u120 120),Z314,Z314⟩,Z1192,Z2166,Z3596⟩,⟨(R Z563 u67 67),(R u32 Z1400 32),(R Z2377 u112 112),Z3816⟩,⟨Z777,(R (R u32 Z1630 32) u64 64),Z2736,Z3940⟩,⟨(R u82 Z998 82),(R u40 (R u34 Z1906 34) 40),Z3319,Z4044⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),(R Z1259 u9 9),Z2223,Z3644⟩,⟨Z621,Z1452,Z2499,Z3862⟩,⟨(R u48 (R u32 Z796 32) 48),Z1751,(R u40 Z2878 40),Z3961⟩,⟨Z1043,(R Z1984 u55 55),Z3390,Z4079⟩⟩,⟨⟨(R u73 (R u65 Z449 65) 73),(R u18 Z1299 18),(R (R Z2274 u112 112) u124 124),Z3719⟩,⟨Z660,(R Z1498 u125 125),(R u98 (R u82 Z2587 82) 98),Z3898⟩,⟨(R u82 Z907 82),Z1799,(R (R Z2960 u123 123) u125 125),Z3983⟩,⟨(R u18 Z1088 18),(R u40 Z2034 40),Z3489,(R Z4110 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z89 1),Z4117,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 Z1108 82),Z2076,Z3498⟩,⟨(R u73 Z489 73),(R u82 Z1316 82),Z2294,Z3738⟩,⟨Z694,(R u32 Z1503 32),(R (R Z2620 u55 55) u59 59),Z3906⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u40 (R u34 Z1811 34) 40),Z2968,Z3997⟩⟩,⟨⟨⟨Z287,Z4144,Z287,Z287⟩,(R (R Z1177 u95 95) u119 119),(R u34 Z2125 34),Z3560⟩,⟨(R Z536 u9 9),Z1369,(R u48 Z2333 48),Z3789⟩,⟨Z749,(R u63 (R u32 Z1563 32) 63),Z2673,Z3926⟩,⟨(R (R Z966 u67 67) u81 81),Z1874,(R u128 (R u126 Z3215 126) 128),Z4029⟩⟩,⟨⟨⟨Z319,(R Z4165 u124 124),Z319,Z319⟩,(R u32 Z1202 32),(R Z2193 u59 59),Z3616⟩,⟨Z590,(R u32 Z1407 32),(R u63 Z2394 63),Z3829⟩,⟨(R u48 Z784 48),(R u34 (R u1 Z1669 1) 34),(R (R Z2752 u119 119) u125 125),Z3947⟩,⟨(R u82 Z1009 82),(R u40 (R u34 Z1918 34) 40),Z3327,Z4051⟩⟩,⟨⟨(R Z401 u104 104),(R u73 Z1267 73),Z2233,Z3665⟩,⟨Z633,(R Z1469 u61 61),(R (R Z2537 u81 81) u97 97),Z3875⟩,⟨Z814,Z1765,Z2922,Z3969⟩,⟨Z1053,(R (R Z2010 u111 111) u119 119),Z3439,Z4091⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4121,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1120 82),Z2093,Z3517⟩,⟨(R Z511 u66 66),(R u82 Z1328 82),(R Z2302 u61 61),Z3756⟩,⟨Z718,(R u32 Z1514 32),(R (R Z2645 u119 119) u123 123),Z3911⟩,⟨Z926,(R u98 Z1829 98),(R u126 Z2997 126),(R Z4009 u120 120)⟩⟩,⟨⟨⟨Z300,Z4148,Z300,Z300⟩,(R (R Z1181 u95 95) u119 119),(R u98 Z2145 98),Z3575⟩,⟨Z544,(R (R Z1389 u95 95) u123 123),(R u126 Z2361 126),Z3799⟩,⟨Z755,(R u63 Z1572 63),Z2707,Z3932⟩,⟨(R u18 Z971 18),Z1886,(R u128 (R u126 Z3219 126) 128),Z4034⟩⟩,⟨⟨Z334,(R (R Z1230 u96 96) u120 120),Z2205,Z3620⟩,⟨Z613,Z1423,(R u63 Z2401 63),Z3847⟩,⟨(R u32 Z789 32),(R u98 Z1736 98),(R Z2779 u62 62),Z3953⟩,⟨Z1023,(R u98 Z1938 98),Z3335,Z4057⟩⟩,⟨⟨(R Z405 u104 104),(R u73 Z1277 73),(R u48 Z2241 48),Z3689⟩,⟨Z647,Z1478,(R u34 (R u18 Z2551 18) 34),Z3883⟩,⟨(R u18 (R u1 Z833 1) 18),Z1777,(R (R Z2935 u59 59) u61 61),Z3974⟩,⟨(R (R Z1072 u69 69) u81 81),(R u48 (R u40 Z2020 40) 48),Z3460,(R Z4099 u124 124)⟩⟩⟩,⟨⟨⟨⟨Z185,Z4127,Z185,Z185⟩,Z1141,(R u73 Z2100 73),Z3538⟩,⟨Z519,Z1343,(R (R Z2323 u111 111) u125 125),Z3763⟩,⟨Z722,Z1534,Z2653,Z3915⟩,⟨Z938,Z1852,Z3087,Z4018⟩⟩,⟨⟨⟨Z308,(R Z4154 u120 120),Z308,Z308⟩,Z1189,(R u98 Z2158 98),Z3589⟩,⟨(R u73 Z551 73),Z1394,(R u126 Z2365 126),Z3806⟩,⟨(R (R Z774 u95 95) u111 111),(R u32 Z1620 32),(R (R Z2724 u55 55) u61 61),(R Z3936 u120 120)⟩,⟨(R u18 Z983 18),(R (R Z1903 u69 69) u97 97),(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64),Z4040⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z1242,(R (R Z2219 u111 111) u123 123),Z3639⟩,⟨Z617,(R (R Z1445 u96 96) u124 124),(R u48 (R u40 Z2453 40) 48),Z3858⟩,⟨(R u48 (R u32 Z793 32) 48),(R u98 Z1742 98),(R u40 Z2871 40),(R Z3957 u120 120)⟩,⟨Z1037,(R u40 Z1962 40),Z3382,(R Z4061 u120 120)⟩⟩,⟨⟨(R u73 (R u65 Z443 65) 73),(R u18 Z1290 18),Z2258,Z3706⟩,⟨Z654,(R (R Z1495 u95 95) u125 125),(R u98 (R u82 Z2577 82) 98),Z3895⟩,⟨(R u18 Z890 18),(R (R Z1794 u67 67) u97 97),Z2948,Z3978⟩,⟨(R u18 Z1081 18),(R u48 (R u40 Z2028 40) 48),Z3465,Z4107⟩⟩⟩,⟨⟨⟨⟨(R u1 Z206 1),(R Z4131 u124 124),(R u1 Z206 1),(R u1 Z206 1)⟩,(R Z1155 u55 55),(R u73 Z2109 73),Z3543⟩,⟨Z531,(R Z1363 u59 59),(R (R Z2328 u111 111) u125 125),Z3774⟩,⟨Z726,(R u126 Z1546 126),Z2664,Z3920⟩,⟨Z950,Z1866,(R (R Z3094 u59 59) u64 64),Z4024⟩⟩,⟨⟨⟨Z315,Z4159,Z315,Z315⟩,(R u32 Z1196 32),Z2170,Z3602⟩,⟨Z565,(R u32 Z1401 32),(R u63 (R u48 Z2385 48) 63),Z3817⟩,⟨(R u32 Z780 32),(R (R u32 Z1631 32) u64 64),Z2745,Z3941⟩,⟨(R u82 Z999 82),(R u34 Z1910 34),Z3321,Z4045⟩⟩,⟨⟨Z353,(R Z1260 u9 9),(R u48 Z2224 48),Z3647⟩,⟨Z622,Z1453,Z2511,Z3863⟩,⟨(R u48 (R u32 Z797 32) 48),Z1752,(R (R Z2881 u55 55) u64 64),Z3963⟩,⟨Z1044,Z1997,Z3422,Z4081⟩⟩,⟨⟨(R u73 (R u65 Z450 65) 73),(R u18 Z1302 18),(R (R Z2275 u112 112) u124 124),Z3721⟩,⟨(R u73 Z663 73),(R (R Z1499 u95 95) u125 125),Z2594,Z3900⟩,⟨(R u82 Z909 82),(R u40 (R u34 Z1800 34) 40),(R (R Z2961 u123 123) u125 125),Z3985⟩,⟨(R u18 Z1089 18),Z2064,Z3491,Z4111⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
