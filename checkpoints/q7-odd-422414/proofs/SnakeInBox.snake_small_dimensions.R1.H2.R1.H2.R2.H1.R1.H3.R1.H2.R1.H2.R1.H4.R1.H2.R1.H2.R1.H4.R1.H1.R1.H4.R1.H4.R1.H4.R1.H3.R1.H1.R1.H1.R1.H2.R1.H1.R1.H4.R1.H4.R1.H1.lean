import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1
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
private def s2568061 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 10469269532) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 100616656707719) (lf 129207314784459) (lf 1657386792259289136)) (node (node (lf 5301739535) (lf 119859250413626) (lf 5301739535) (lf 5301739535)) (lf 401453) (lf 14027399313) (lf 3285391)) (node (lf 47832446984199) (lf 101717107957927) (lf 12691900403601361141784) (lf 3522881)) (node (lf 51129237020685) (lf 1532063) (lf 127558852591782) (lf 3539313))) (node (node (node (lf 9597689991) (lf 100066161770526) (lf 9597689991) (lf 9597689991)) (lf 11879653543) (lf 6241787981) (lf 134706483716275)) (node (node (lf 1187857) (lf 119860592590926) (lf 1187857) (lf 1187857)) (lf 131953274978448) (lf 120410819158163) (lf 3522845)) (node (lf 7896026205551489900690) (lf 66524279136281) (lf 120410617757850) (lf 3408207)) (node (lf 10551960965571011592206) (lf 1679561) (lf 132506789404873) (lf 3187075))) (node (node (node (lf 900812294652502150) (lf 1335363) (lf 900812294652502150) (lf 900812294652502150)) (lf 129205167038635) (lf 52232104501263) (lf 136905641320661)) (node (node (lf 5570453523) (lf 128657491050586) (lf 5570453523) (lf 5570453523)) (lf 133602945163411) (lf 14832804051) (lf 3162411)) (node (lf 17044376608787) (lf 1531963) (lf 6376087639) (lf 3391835)) (node (lf 1286297) (lf 118210990497927) (lf 1630362445917274154) (lf 86871082516496))) (node (node (node (lf 7453250302387237781643) (lf 16643981347) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 15906218155) (lf 62127843418129) (lf 16712106168)) (node (node (lf 1237015) (lf 136355548954736) (lf 1237015) (lf 1237015)) (lf 12148170901) (lf 12617969311018801217558) (lf 3473719)) (node (lf 120407194837147) (lf 4094124085) (lf 133056612294818) (lf 3178857)) (node (lf 1384611) (lf 7047028745) (lf 7315742765) (lf 86871619387416)))) (node (node (node (node (lf 1204363) (lf 10469531676) (lf 1204363) (lf 1204363)) (lf 819747502366670982) (lf 120410416439435) (lf 132506990543024)) (node (node (lf 2080497671) (lf 131953878499386) (lf 2080497671) (lf 2080497671)) (lf 925745) (lf 1728595) (lf 3416479)) (node (lf 100615985504407) (lf 12282388647) (lf 12765570287955625001034) (lf 3227973)) (node (lf 14832345243) (lf 175925887434800) (lf 62129454243913) (lf 3473779))) (node (node (node (lf 11208351879) (lf 117658348077086) (lf 11208351879) (lf 11208351879)) (lf 15637815465) (lf 14027432139) (lf 134156727894194)) (node (node (lf 10035389090457605750792) (lf 131955220676686) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 63225878454323) (lf 133605092909203) (lf 3473695)) (node (lf 48929945346057) (lf 8120639529) (lf 6241869853) (lf 3211601)) (node (lf 10671546511) (lf 1630279) (lf 136905372803273) (lf 3416479))) (node (node (node (lf 5033287691) (lf 14362632278) (lf 5033287691) (lf 5033287691)) (lf 1417261) (lf 12322848423038629232654) (lf 134706416484532)) (node (node (lf 12013723795) (lf 15435874405) (lf 12013723795) (lf 12013723795)) (lf 8929043885775664726162) (lf 14832803989) (lf 3359023)) (node (lf 32437539397651) (lf 1414163272303001642) (lf 6376054815) (lf 3244381)) (node (lf 1335331) (lf 127007486173319) (lf 130307900137643) (lf 102264245534736))) (node (node (node (lf 918820095555379338) (lf 113261912113206) (lf 918820095555379338) (lf 918820095555379338)) (lf 15906349229) (lf 132505178595533) (lf 7852630109)) (node (lf 17044108140551) (lf 16443220149) (lf 14430126278) (lf 3359035)) (node (lf 120407060603019) (lf 4094124085) (lf 958565) (lf 3359083)) (node (lf 1482921) (lf 15638077641) (lf 110016382146554406048989228) (lf 102264782405656)))) (node (node (node (node (lf 1105927) (lf 10469810204) (lf 1105927) (lf 1105927)) (lf 3825541159) (lf 981897982156300426) (lf 64329148555315)) (node (node (lf 113809185431691) (lf 14362001475) (lf 113809185431691) (lf 113809185431691)) (lf 3288670225) (lf 63227757748243) (lf 3547567)) (node (lf 118209782161559) (lf 828762948696850582) (lf 12765570287405265141786) (lf 3293511)) (node (lf 8117414155484147122316) (lf 21475295280) (lf 57731273269289) (lf 3342709))) (node (node (node (lf 13356032135) (lf 128653464518686) (lf 13356032135) (lf 13356032135)) (lf 1400875) (lf 15906513101) (lf 2007157)) (node (node (lf 7674638247921714299016) (lf 14362124374) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 63225878437907) (lf 1089990970819895442) (lf 3195173)) (node (lf 10330573028832560988180) (lf 136901614297269) (lf 14832853205) (lf 3342675)) (node (lf 10671579287) (lf 56630687883271) (lf 1080992019110232232) (lf 3383707))) (node (node (node (lf 11476770955) (lf 15435874339) (lf 11476770955) (lf 11476770955)) (lf 4094042157) (lf 936862535504150670) (lf 66528305946681)) (node (node (lf 14161436819) (lf 128658296356966) (lf 14161436819) (lf 14161436819)) (lf 4094074931) (lf 52232775721043) (lf 3522863)) (node (lf 32437673615379) (lf 12685107379) (lf 1859683) (lf 3260771)) (node (lf 811043) (lf 1035941177416278150) (lf 1062978719843958954) (lf 119856431841296))) (node (node (node (lf 17043571204107) (lf 126456051843126) (lf 17043571204107) (lf 17043571204107)) (lf 3288686607) (lf 114912858284177) (lf 208914994659388)) (node (lf 47830433718279) (lf 31339772796951) (lf 118211594469526) (lf 3506491)) (node (lf 102815008776331) (lf 4094009373) (lf 1612345848116297798) (lf 3244397)) (node (lf 3691323431) (lf 58829979639883) (lf 132507057627309) (lf 119856968712216)))) (node (node (node (node (lf 4764852231) (lf 133051376877596) (lf 4764852231) (lf 4764852231)) (lf 7046832169) (lf 5436448843) (lf 1666395641519816754)) (node (node (lf 113810124955783) (lf 16107044931) (lf 113810124955783) (lf 113810124955783)) (lf 132503030800529) (lf 120410953392339) (lf 3375385)) (node (lf 118209782210711) (lf 3825655849) (lf 120960977617098) (lf 3260747)) (node (lf 10551960965571011592206) (lf 680003) (lf 108807456308923179341512744) (lf 3424633))) (node (node (node (lf 22541666230281) (lf 12214255651) (lf 22541666230281) (lf 22541666230281)) (lf 3959775243) (lf 8707854109071898132620) (lf 7852679221)) (node (node (lf 3422740499) (lf 133055269191766) (lf 3422740499) (lf 3422740499)) (lf 133602945179827) (lf 6241820755) (lf 3326245)) (node (lf 12416393365) (lf 136901614182553) (lf 121510733389981) (lf 3424599)) (node (lf 10671562897) (lf 118211393167559) (lf 59930565173291) (lf 3506559))) (node (node (node (lf 13624270987) (lf 16107044899) (lf 13624270987) (lf 13624270987)) (lf 90673421238059478307651596) (lf 1712209) (lf 1693419988130136120)) (node (node (lf 29139004497941) (lf 131957099724906) (lf 29139004497941) (lf 29139004497941)) (lf 4094074901) (lf 52232641470535) (lf 3391797)) (node (lf 50031738740763) (lf 12550758555) (lf 106994141370980030466244642) (lf 3408231)) (node (lf 1859747) (lf 7047028807) (lf 7584194667) (lf 131951059927056))) (node (node (node (lf 1140973575) (lf 136351656640566) (lf 1140973575) (lf 1140973575)) (lf 166029477363726) (lf 16174948557) (lf 3187075)) (node (lf 47832446984211) (lf 1396146674501828630) (lf 48934106505241) (lf 3408193)) (node (lf 120409073868939) (lf 103916399599773) (lf 128108608643271) (lf 3408241)) (node (lf 6912663591) (lf 99740291233316286277107722) (lf 1974385) (lf 131951596797976))))) (node (node (node (node (node (lf 1138823) (lf 10940022812) (lf 1138823) (lf 1138823)) (lf 127005875314855) (lf 120410282221707) (lf 132507057856721)) (node (node (lf 2080497675) (lf 12483076154) (lf 2080497675) (lf 2080497675)) (lf 401449) (lf 132505178546321) (lf 3293443)) (node (lf 84023517546404981246148614) (lf 101717107957911) (lf 1794139) (lf 3547567)) (node (lf 10478164998020038606868) (lf 1499295) (lf 127008761233574) (lf 3359091))) (node (node (node (lf 11208302727) (lf 102265185058846) (lf 11208302727) (lf 11208302727)) (lf 12416524455) (lf 7315529805) (lf 134706483585203)) (node (node (lf 44531361898509) (lf 13825253454) (lf 44531361898509) (lf 44531361898509)) (lf 1466419) (lf 133604958691475) (lf 3359007)) (node (lf 7896026205551489900678) (lf 3825639449) (lf 1810525) (lf 3457359)) (node (lf 10671579287) (lf 1745097) (lf 132506789404841) (lf 3219847))) (node (node (node (lf 1138699) (lf 13825064995) (lf 1138699) (lf 1138699)) (lf 129204227498123) (lf 12322848423588720623686) (lf 136905641320629)) (node (node (lf 12013707411) (lf 131956025983066) (lf 12013707411) (lf 12013707411)) (lf 133603213598867) (lf 16443416787) (lf 3244331)) (node (lf 17044376608779) (lf 33539064487979) (lf 6376087631) (lf 3473755)) (node (lf 1286289) (lf 127007083520135) (lf 1630361895557480490) (lf 9663963152))) (node (node (node (lf 15944059559947) (lf 16644333688) (lf 15944059559947) (lf 15944059559947)) (lf 12685025453) (lf 62127843385361) (lf 136905574121656)) (node (node (lf 17044108140563) (lf 136355683172466) (lf 17044108140563) (lf 17044108140563)) (lf 16443154611) (lf 12617996333166656798742) (lf 3506487)) (node (lf 102814874558611) (lf 4094124077) (lf 827491) (lf 3211625)) (node (lf 1417379) (lf 14027399367) (lf 7584194637) (lf 10200834072)))) (node (node (node (node (lf 1335435) (lf 113260167282716) (lf 1335435) (lf 1335435)) (lf 1035927981128999074) (lf 129206509461643) (lf 132506722107568)) (node (node (lf 43432789794823) (lf 133053390143546) (lf 43432789794823) (lf 43432789794823)) (lf 7583703057) (lf 63227757764691) (lf 3449251)) (node (lf 118208171548823) (lf 12282388631) (lf 12765570287955625000986) (lf 3293509)) (node (lf 14832345229) (lf 175925887434800) (lf 62129454243881) (lf 3539315))) (node (node (node (lf 13355835527) (lf 119857371365406) (lf 13355835527) (lf 13355835527)) (lf 12416524425) (lf 14832738507) (lf 134156727763122)) (node (node (lf 10035389090457605734408) (lf 133054732320846) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 32439284424723) (lf 133605361344659) (lf 3490079)) (node (lf 48932092846103) (lf 8120639513) (lf 6241820701) (lf 3162451)) (node (lf 1302679) (lf 56630151028807) (lf 136905372803241) (lf 3441021))) (node (node (node (lf 2885902347) (lf 14630469667) (lf 2885902347) (lf 2885902347)) (lf 3288703019) (lf 114912858300615) (lf 136355885252788)) (node (node (lf 14161207443) (lf 16107044965) (lf 14161207443) (lf 14161207443)) (lf 8929061900174174208146) (lf 16443416725) (lf 3408175)) (node (lf 50029725442067) (lf 1414163272303001626) (lf 6375989279) (lf 3318163)) (node (lf 319523) (lf 127008023044231) (lf 129207851638955) (lf 9664225296))) (node (node (node (lf 918828892453707914) (lf 117659958689846) (lf 918828892453707914) (lf 918828892453707914)) (lf 15906218125) (lf 114912858316945) (lf 7852630077)) (node (lf 30238650343447) (lf 9002857885867424759956) (lf 118211594469526) (lf 3391803)) (node (lf 120409073885339) (lf 4094124061) (lf 1892455) (lf 3391851)) (node (lf 1482925) (lf 15638012041) (lf 132507057873101) (lf 10201096216)))) (node (node (node (node (lf 1006706695) (lf 126454307012636) (lf 1006706695) (lf 1006706695)) (lf 7046766631) (lf 1053955576194228362) (lf 64329148424243)) (node (node (lf 113809185431687) (lf 14630469699) (lf 113809185431687) (lf 113809185431687)) (lf 7583703081) (lf 102157552558725185994768402) (lf 3383707)) (node (lf 118208171532435) (lf 1515577) (lf 121510733439179) (lf 3342663)) (node (lf 1302559) (lf 175925887434800) (lf 66528037642313) (lf 3252619))) (node (node (node (lf 7305658333200028598407) (lf 131951999451166) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3959791659) (lf 14027432077) (lf 8121131123)) (node (node (lf 1204243) (lf 126458199326806) (lf 1204243) (lf 1204243)) (lf 92484965266054652776169490) (lf 1089990970954113170) (lf 3227941)) (node (lf 10330573028832560988168) (lf 136901614297257) (lf 14832853197) (lf 3391829)) (node (lf 10671595673) (lf 98530627489893313900199942) (lf 1117020816129196200) (lf 3408255))) (node (node (node (lf 13624254603) (lf 15436374118) (lf 13624254603) (lf 13624254603)) (lf 7315267629) (lf 114363102478478) (lf 66527500640313)) (node (node (lf 7748434236364146507923) (lf 131956831289446) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3557187605) (lf 52232775721031) (lf 3162419)) (node (lf 50029859659795) (lf 12685107355) (lf 63229100089443) (lf 3309923)) (node (lf 1368227) (lf 1035945575462789254) (lf 129758144315562) (lf 9664503824))) (node (node (node (lf 1140973579) (lf 128655075131446) (lf 1140973579) (lf 1140973579)) (lf 3288653839) (lf 16174948559) (lf 208914457788476)) (node (lf 47832447000599) (lf 31339772698647) (lf 66526426882133) (lf 3522875)) (node (lf 120407194820747) (lf 499757) (lf 1612345848116297766) (lf 3309933)) (node (lf 6912548903) (lf 58829174300683) (lf 131957302051020) (lf 10201374744)))) (node (node (node (node (lf 2617434119) (lf 136349911810076) (lf 2617434119) (lf 2617434119)) (lf 7046897705) (lf 6241755211) (lf 1666395641519685682)) (node (node (lf 711647915559436422) (lf 16241279043) (lf 711647915559436422) (lf 711647915559436422)) (lf 97318323159184) (lf 133605092925651) (lf 3424537)) (node (lf 118209782145159) (lf 3825655833) (lf 990912328639266970) (lf 3293515)) (node (lf 1288081172555055126) (lf 811075) (lf 108807751456828358694338600) (lf 3449251))) (node (node (node (lf 40133852274697) (lf 12215148598) (lf 40133852274697) (lf 40133852274697)) (lf 7181131819) (lf 1695823) (lf 8121131093)) (node (node (lf 5570224147) (lf 136353804124246) (lf 5570224147) (lf 5570224147)) (lf 133603213615283) (lf 7852433491) (lf 3162407)) (node (lf 12416393353) (lf 833265998702641304) (lf 14832803997) (lf 3490135)) (node (lf 1302681) (lf 127007486189767) (lf 59930564976683) (lf 3539327))) (node (node (node (lf 11476885643) (lf 16107462768) (lf 11476885643) (lf 11476885643)) (lf 11879686315) (lf 62127843434573) (lf 1693419987324829752)) (node (node (lf 46731190542357) (lf 133056611369066) (lf 46731190542357) (lf 46731190542357)) (lf 7852236853) (lf 52232641470487) (lf 3359031)) (node (lf 50031738707987) (lf 102816351084699) (lf 133606435250403) (lf 3424615)) (node (lf 368681) (lf 5973352521) (lf 62129722712141) (lf 133050571571216))) (node (node (node (lf 43431850270727) (lf 12482797626) (lf 43431850270727) (lf 43431850270727)) (lf 166029477330958) (lf 14027432081) (lf 3195139)) (node (lf 30238650327047) (lf 1396146674501730326) (lf 66526426882073) (lf 3440961)) (node (lf 6862900449933387776138) (lf 103916332548252) (lf 127558852821190) (lf 3441009)) (node (lf 6912532487) (lf 120410416455883) (lf 1657386792527921232) (lf 133051108442136))))) (node (node (node (node (node (lf 1204359) (lf 100066027552796) (lf 1204359) (lf 1204359)) (lf 127004935774343) (lf 129206375243915) (lf 132506990739664)) (node (node (lf 43432789794827) (lf 126456320278586) (lf 43432789794827) (lf 43432789794827)) (lf 7583703081) (lf 16174948497) (lf 3326211)) (node (lf 100615582834835) (lf 12416639143) (lf 52233044189267) (lf 3178821)) (node (lf 10478164998020038606860) (lf 12483739806) (lf 1908841) (lf 3391859))) (node (node (node (lf 13355786375) (lf 10603749406) (lf 13355786375) (lf 13355786375)) (lf 15637749927) (lf 7315628109) (lf 133605898215603)) (node (node (lf 44531361882121) (lf 126457662455886) (lf 44531361882121) (lf 44531361882121)) (lf 32439284441139) (lf 133605361377491) (lf 3408159)) (node (lf 7896026205551422750854) (lf 8120639541) (lf 6241869909) (lf 3490127)) (node (lf 10671579279) (lf 1745101) (lf 136904835915977) (lf 3375485))) (node (node (node (lf 1812062219) (lf 13825761358) (lf 1812062219) (lf 1812062219)) (lf 129205167022219) (lf 12322848423588720623630) (lf 134706483601589)) (node (node (lf 14161191059) (lf 133055537627226) (lf 14161191059) (lf 14161191059)) (lf 6863008549520194945170) (lf 14295916693) (lf 3309867)) (node (lf 32437673631771) (lf 33539064487963) (lf 6376087583) (lf 3490139)) (node (lf 1253521) (lf 127008023109831) (lf 130307900334283) (lf 10939924496))) (node (node (node (lf 24740957921293) (lf 102266795671606) (lf 24740957921293) (lf 24740957921293)) (lf 11879686285) (lf 12396716465226540220488) (lf 16712007864)) (node (lf 30238247673875) (lf 16443187381) (lf 12617996332616565440534) (lf 3522871)) (node (lf 120407060603027) (lf 4094124061) (lf 860261) (lf 3309929)) (node (lf 1482915) (lf 15638012103) (lf 7584194605) (lf 10939990040)))) (node (node (node (node (lf 1335443) (lf 117658213859356) (lf 1335443) (lf 1335443)) (lf 1035920284480454790) (lf 129207314768011) (lf 1085497268139327664)) (node (node (lf 5301723143) (lf 136351925076026) (lf 5301723143) (lf 5301723143)) (lf 3288702993) (lf 63228026200147) (lf 3482023)) (node (lf 100615582834823) (lf 100617327796375) (lf 12765570287955624935450) (lf 3342661)) (node (lf 14832607389) (lf 21475328056) (lf 66527500755017) (lf 3277173))) (node (node (node (lf 11208417415) (lf 10604027934) (lf 11208417415) (lf 11208417415)) (lf 15637881001) (lf 15906480331) (lf 1099011914909499570)) (node (node (lf 9731956873) (lf 136353267253326) (lf 9731956873) (lf 9731956873)) (lf 63225878470707) (lf 981902380739747986) (lf 3522847)) (node (lf 48929945329673) (lf 66524279021593) (lf 6241755165) (lf 3277139)) (node (lf 1302671) (lf 56630687948871) (lf 132506789159081) (lf 3539325))) (node (node (node (lf 5033385995) (lf 14631067738) (lf 5033385995) (lf 5033385995)) (lf 4094009387) (lf 113813078204559) (lf 2039929)) (node (node (lf 12013756563) (lf 16241279077) (lf 12013756563) (lf 12013756563)) (lf 1482805) (lf 1098999269653364884) (lf 3440943)) (node (lf 32437539397643) (lf 1414163272302936090) (lf 1810641) (lf 3514795)) (node (lf 352291) (lf 1035945575865450695) (lf 129758144512202) (lf 113259361976336))) (node (node (node (lf 918828892453732493) (lf 119858981978166) (lf 918828892453732493) (lf 918828892453732493)) (lf 8707709976289488486540) (lf 14027448521) (lf 208914994790492)) (node (lf 47830836387863) (lf 1499191) (lf 14430126230) (lf 3440955)) (node (lf 102815008776339) (lf 4094074909) (lf 57731273482279) (lf 3457387)) (node (lf 98967590600866) (lf 1044949476249747592) (lf 132507057873069) (lf 113259898847256)))) (node (node (node (node (lf 1543626759) (lf 128653330300956) (lf 1543626759) (lf 1543626759)) (lf 3825606697) (lf 1053962173263995018) (lf 63228563054643)) (node (node (lf 113810124972175) (lf 15435874371) (lf 113810124972175) (lf 113810124972175)) (lf 7583703057) (lf 102158438002440724053245970) (lf 3457297)) (node (lf 118209782145171) (lf 3825655861) (lf 121510733439131) (lf 3162443)) (node (lf 17044242358287) (lf 581699) (lf 66528037642281) (lf 3375481))) (node (node (node (lf 1122313) (lf 133051511095326) (lf 1122313) (lf 1122313)) (lf 7181017131) (lf 15906611405) (lf 66528306159669)) (node (node (lf 1812111379) (lf 128657222615126) (lf 1812111379) (lf 1812111379)) (lf 92487031301390908245950482) (lf 1744981) (lf 3260709)) (node (lf 10330573028832560971784) (lf 136901614297241) (lf 14832853149) (lf 3359063)) (node (lf 10671595665) (lf 98531217785703672605851654) (lf 1117024664621220008) (lf 3441023))) (node (node (node (lf 10403045515) (lf 15704342563) (lf 10403045515) (lf 10403045515)) (lf 7315365933) (lf 114363102445710) (lf 1693419988130267224)) (node (node (lf 1220629) (lf 133056342933606) (lf 1220629) (lf 1220629)) (lf 4094107701) (lf 52232775720983) (lf 3277107)) (node (lf 32437673615371) (lf 12550824107) (lf 106993846205060452603936802) (lf 3342691)) (node (lf 1400995) (lf 1646665) (lf 129207784521898) (lf 126453501706256))) (node (node (node (lf 43431850270731) (lf 131953610063926) (lf 43431850270731) (lf 43431850270731)) (lf 2886000655) (lf 14027448465) (lf 3129438)) (node (lf 30238650327059) (lf 30239992635415) (lf 48934106603545) (lf 3350935)) (node (lf 120409073901723) (lf 499741) (lf 1612345848116068390) (lf 3285391)) (node (lf 56628540153895) (lf 99739700883462732043010058) (lf 130307833036972) (lf 126454038577176)))) (node (node (node (node (lf 4764917767) (lf 10603487262) (lf 4764917767) (lf 4764917767)) (lf 7046766601) (lf 7315497035) (lf 1666395090623021106)) (node (node (lf 927828394321764490) (lf 16643981379) (lf 927828394321764490) (lf 927828394321764490)) (lf 131953275011240) (lf 118211795902611) (lf 3244315)) (node (lf 6715326495144419672198) (lf 8120639543) (lf 120960977617050) (lf 3342667)) (node (lf 1288081172555055118) (lf 630857) (lf 108807751488355205353373736) (lf 3473785))) (node (node (node (lf 84122371432583) (lf 12482723875) (lf 84122371432583) (lf 84122371432583)) (lf 7181000715) (lf 44535523139655) (lf 8121131061)) (node (node (lf 3422773267) (lf 14630559834) (lf 3422773267) (lf 3422773267)) (lf 133602810945683) (lf 7852499029) (lf 3309863)) (node (lf 828746454143238280) (lf 1116994424628740248) (lf 14832738461) (lf 3211609)) (node (lf 1302673) (lf 113812943986823) (lf 1630362445917470794) (lf 83572547584016))) (node (node (node (lf 13624369291) (lf 16241279011) (lf 13624369291) (lf 13624369291)) (lf 12684992683) (lf 62127843434569) (lf 16712106216)) (node (node (lf 86321931657363) (lf 136355146301546) (lf 86321931657363) (lf 86321931657363)) (lf 93091568025198314593337364) (lf 12617996333166656897094) (lf 3408183)) (node (lf 50031738707979) (lf 846779546229620890) (lf 128658297348258) (lf 3457383)) (node (lf 434217) (lf 7047094345) (lf 62129722712109) (lf 136349106503696))) (node (node (node (lf 2080514063) (lf 113262180548666) (lf 2080514063) (lf 2080514063)) (lf 166029074677774) (lf 132505178579089) (lf 3227907)) (node (lf 47830836371463) (lf 1396146124410372118) (lf 66526426865689) (lf 3473729)) (node (lf 8043618171440365453450) (lf 103916332482716) (lf 127558852821158) (lf 3457393)) (node (lf 56628540137479) (lf 129206509478091) (lf 1657386792527921200) (lf 136349643374616))))) (node (node (node (node (node (lf 1335431) (lf 102265050841116) (lf 1335431) (lf 1335431)) (lf 127005875298439) (lf 129207314800843) (lf 132506990739632)) (node (node (lf 5301723147) (lf 128655343566906) (lf 5301723147) (lf 5301723147)) (lf 401425) (lf 8855378520966094717072) (lf 3350935)) (node (lf 118207768879251) (lf 12416639127) (lf 51133398212635) (lf 3195205)) (node (lf 10478164998020038557708) (lf 4094107697) (lf 66528037642343) (lf 3424627))) (node (node (node (lf 10134610055) (lf 113260301500446) (lf 10134610055) (lf 10134610055)) (lf 12416589993) (lf 7315496973) (lf 134156727894226)) (node (node (lf 10035389090457605750796) (lf 128656685744206) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 63225610018867) (lf 120410953375891) (lf 3440927)) (node (lf 1253401) (lf 3825541145) (lf 6241869901) (lf 3539279)) (node (lf 1302683) (lf 14228750536) (lf 136904835915945) (lf 3391869))) (node (node (node (lf 2885804043) (lf 14362001443) (lf 2885804043) (lf 2885804043)) (lf 837764100167843978) (lf 12322848423588720590862) (lf 136905641074869)) (node (node (lf 10403111059) (lf 136354072559706) (lf 10403111059) (lf 10403111059)) (lf 8929061901273753084066) (lf 16443482325) (lf 3391789)) (node (lf 50029859676187) (lf 33539064422427) (lf 6376054863) (lf 3539291)) (node (lf 86871888822416) (lf 118211393151111) (lf 130307900334251) (lf 100065222246416))) (node (node (node (lf 42333143965709) (lf 12214362166) (lf 42333143965709) (lf 42333143965709)) (lf 15906250925) (lf 14027448525) (lf 136905574121656)) (node (lf 47830433718291) (lf 12685058197) (lf 118211661586583) (lf 3211577)) (node (lf 102814874558603) (lf 499771) (lf 893029) (lf 3342697)) (node (lf 1417385) (lf 13490512009) (lf 62129722466349) (lf 100065759117336)))) (node (node (node (node (lf 89070240874630) (lf 119857237147676) (lf 89070240874630) (lf 89070240874630)) (lf 1384489) (lf 1053962173398221003) (lf 1990771)) (node (node (lf 5301854223) (lf 13825065027) (lf 5301854223) (lf 5301854223)) (lf 7583703085) (lf 63228026216531) (lf 3514795)) (node (lf 118207768879239) (lf 12282290327) (lf 12765561280206010400794) (lf 3211591)) (node (lf 121508719730837) (lf 21475328048) (lf 66527500754985) (lf 3309941))) (node (node (node (lf 13355901063) (lf 126454441230366) (lf 13355901063) (lf 13355901063)) (lf 15637749897) (lf 14832771277) (lf 133605831098546)) (node (node (lf 11879456911) (lf 119861129461846) (lf 11879456911) (lf 11879456911)) (lf 63225610002451) (lf 1089988771796639890) (lf 3178789)) (node (lf 10330428896601853558792) (lf 94300641405253634983526424) (lf 12839352759550854397980) (lf 3293523)) (node (lf 87421577519247) (lf 56630151012359) (lf 136904835670185) (lf 3359103))) (node (node (node (lf 5033517067) (lf 1335397) (lf 5033517067) (lf 5033517067)) (lf 7315234859) (lf 114363102478534) (lf 66528306077785)) (node (node (lf 14161240211) (lf 16643981413) (lf 14161240211) (lf 14161240211)) (lf 3825639475) (lf 1761367) (lf 3457327)) (node (lf 50031738724379) (lf 1414162721943142426) (lf 1802448) (lf 3162467)) (node (lf 417827) (lf 963883583378350214) (lf 129758144512170) (lf 117657408552976))) (node (node (node (lf 1171471) (lf 12214640694) (lf 1171471) (lf 1171471)) (lf 3288686631) (lf 132505178595529) (lf 208914994790460)) (node (lf 30238247673863) (lf 31339772796967) (lf 14430027926) (lf 3473723)) (node (lf 120407194820755) (lf 499765) (lf 56631493189671) (lf 3539307)) (node (lf 1368103) (lf 1663051) (lf 130307900154029) (lf 117657945423896)))) (node (node (node (node (lf 2617368583) (lf 131951865233436) (lf 2617368583) (lf 2617368583)) (lf 3288670217) (lf 1679437) (lf 1666395641519816786)) (node (node (lf 113810124955787) (lf 15704342595) (lf 113810124955787) (lf 113810124955787)) (lf 132503030833297) (lf 102158438020455122562727954) (lf 3211543)) (node (lf 118208171532423) (lf 66524279136309) (lf 121510733373595) (lf 3244363)) (node (lf 52228882915343) (lf 614467) (lf 62129453998121) (lf 3408249))) (node (node (node (lf 13745036271623) (lf 136350046027806) (lf 13745036271623) (lf 13745036271623)) (lf 58827831877675) (lf 15906480269) (lf 7852679253)) (node (node (lf 1812127763) (lf 131955757547606) (lf 1812127763) (lf 1812127763)) (lf 92487031319405306755432466) (lf 5973385299) (lf 3309861)) (node (lf 12416393367) (lf 136901614280857) (lf 121510733455517) (lf 3408215)) (node (lf 1302685) (lf 98531217821732469624815622) (lf 1925227) (lf 3473791))) (node (node (node (lf 11476787339) (lf 15704809578) (lf 11476787339) (lf 11476787339)) (lf 7315234829) (lf 113813011087502) (lf 1693419988130267192)) (node (node (lf 15944596496403) (lf 136354877866086) (lf 15944596496403) (lf 15944596496403)) (lf 7852204085) (lf 48934106488855) (lf 3309875)) (node (lf 50029859659787) (lf 12550824091) (lf 106994141352965631956762658) (lf 3359079)) (node (lf 1466531) (lf 5973286983) (lf 1941613) (lf 128652524994576))) (node (node (node (lf 17043571204103) (lf 133053121708086) (lf 17043571204103) (lf 17043571204103)) (lf 166029477363750) (lf 132505178595473) (lf 3162371)) (node (lf 47830836371475) (lf 1396146674501828646) (lf 66526426882121) (lf 3375425)) (node (lf 120409073868947) (lf 103916399665309) (lf 1612345298024710182) (lf 3375473)) (node (lf 3691307015) (lf 99740291179273090748661770) (lf 131957301805228) (lf 128653061865496)))) (node (node (node (node (lf 4765048839) (lf 10940039198) (lf 4765048839) (lf 4765048839)) (lf 89464347826477860678582280) (lf 5167996941) (lf 134706483716307)) (node (node (lf 927828394321764486) (lf 117661569302606) (lf 927828394321764486) (lf 927828394321764486)) (lf 131953275011216) (lf 133605361361107) (lf 3391773)) (node (lf 7895918115861830975622) (lf 66524279136297) (lf 120960977551514) (lf 3359055)) (node (lf 1288081172555022350) (lf 11953940565911115726914) (lf 136905372803303) (lf 3539321))) (node (node (node (lf 756688309946753158) (lf 12483584058) (lf 756688309946753158) (lf 756688309946753158)) (lf 90068884532266470469812234) (lf 43435743043599) (lf 112434528969722038816768052)) (node (node (lf 5570256915) (lf 126458467762266) (lf 5570256915) (lf 5570256915)) (lf 133603213631667) (lf 102762974726248130400632852) (lf 3424553)) (node (lf 1269787) (lf 1116994424628641944) (lf 995415378645057692) (lf 3359067)) (node (lf 10537345169) (lf 127008023060679) (lf 1630362445917470762) (lf 85771570872336))) (node (node (node (lf 13624500363) (lf 16241680498) (lf 13624500363) (lf 13624500363)) (lf 11611234445) (lf 62127843434513) (lf 136905574121656)) (node (node (lf 954862087519248530) (lf 133057014022256) (lf 954862087519248530) (lf 954862087519248530)) (lf 12416622771) (lf 12617996333166656897046) (lf 3424567)) (node (lf 85232590957988797898440714) (lf 1548349) (lf 133056343859362) (lf 3539303)) (node (lf 10773348927599370633250) (lf 7047159881) (lf 7315742797) (lf 85772107743256))) (node (node (node (lf 43432789811215) (lf 117660227125306) (lf 43432789811215) (lf 43432789811215)) (lf 1450033) (lf 16174948553) (lf 3260675)) (node (lf 47832447049751) (lf 12416639155) (lf 66526426767385) (lf 3506497)) (node (lf 8043618172539877081226) (lf 1532087) (lf 1044962122311188646) (lf 3482023)) (node (lf 88859811120682653817520134) (lf 113813212455051) (lf 1657386792527724592) (lf 86871887822876))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x15c2472c4a509d1 0x15ca473c3950736 0x114a474c1cb03a2 0x15c2475c45707c6) (w 0x1ec43ab48ed8752 0x23c63d886a291df 0x23d60cd88f38dee 0x1b363ad879b0d99)) (q (w 0xe3a47bc7b10ded 0x5640cd48f991e6 0x23f602b809a91f7 0x1c0247fc46b08a5) (w 0x240e1c889018d22 0x1aac1c8868f0dfd 0x24163cd87988dff 0x242632b89078df6))) (q (q (w 0x1e6c3bd490b8722 0xa541c8477b8f32 0x24362ad857a8f33 0x1952487c7b10d91) (w 0x1ee433a49118b0e 0x1aac48ac68f1227 0x19d248cc19f122f 0x1e5448dc6930f5e)) (q (w 0x247e3d88794923b 0x24442b888ef0f29 0x1ec437449218b0e 0x1c2c3a586b69247) (w 0x1962492c39f03be 0x1a343ae4927923a 0x2442495c5771253 0x1e5432b491d923a)))) (q (q (q (w 0x1b2647b86c8925b 0x20a248fc91f0db5 0x101c28c492f8366 0x24ce11285b49263) (w 0x115249ac4a50a31 0x1ec43bb4937804e 0x19d430087af1273 0x11c41d347af8b0e)) (q (w 0x1a44356493b88d6 0x1eec0ac819d0d5b 0x7e413b493d8cea 0x250630f85cc927f) (w 0xe424a1c90f0eed 0x1dfc35449458512 0xd9440b49478d9e 0x252e1d484549293))) (q (q (w 0x6724a6c10f09dd 0x8ec13c494f82b2 0x18024a9c82312a3 0xb0c00749558ca6) (w 0xf1445f495783ae 0x11d422a4959915e 0x1b4e3d086d292b7 0x25760ef82b50d5e)) (q (w 0xe2a4afc31d05ed 0xb94325496186ce 0x25961f184ee92c7 0x1d5e2fd89390ead) (w 0x1dee32d877b0bf9 0xf8c1e88469074d 0x25a64a3819c92cf 0x1bda4b5c2df0589))))) (q (q (q (q (w 0x1b3c13d496d9246 0x67c354896f8d1a 0x1d243c9870892e3 0x67a297c52f073e) (w 0x3a3a4c38f11e6 0x1a4c3d249739092 0x1c8e3bf872292eb 0x1b7a392c74d0e49)) (q (w 0x25d4351468b8d16 0x1e9c3d486f88d47 0x20aa4bbc38f0dbf 0x1ec439f49798a82) (w 0x1bc634786f092f7 0x1a944bec7a90dd5 0x1bc6378874492ff 0x1e92426c84d001d))) (q (q (w 0x20fc007498192f6 0x260e23683a6907f 0x260a4c2c3c5089d 0x1ed433a49838a66) (w 0x150c2a388ae8f6b 0x262634686ce930f 0x1e924b7c96f0df9 0x119c1d3498b921e)) (q (w 0x209c2a4889e931b 0x152c2a38828931f 0x1504436498f931e 0x1ec436d499190d6) (w 0x265648386589327 0xbec4cbc9930ded 0x1cf43d187069333 0xa8c1a5473d873e)))) (q (q (q (w 0xbec34786e29337 0x1e6c39c499d8d56 0x1cd24cfc6a70e73 0x26863ca87358f62) (w 0x1e024d1c68b0d4d 0x1c0638086010d22 0xe3c4d2c91b0ded 0x20ee41d800e934f)) (q (w 0x19d4367877f0f6d 0x1b424d4c27b0d9f 0x26ae13d86d18d22 0x26b6435831d1175) (w 0x1aaa4d7c7a90f4d 0x1ba41a5468f8d1e 0x1ac2374c6f70d26 0x1b9e0ef86e70f46))) (q (q (w 0x1ad415b86810da9 0x212642481ec8d03 0x1ae24d8c705073d 0x111a343c1df0d0e) (w 0x102428f46b98e3e 0x26d6065851c9367 0x1ae24dbc4a709d9 0x156c2e746b98d26)) (q (w 0x26ee4b7838e9373 0x1d024dec7b10e3d 0x1cde39b89bf8f52 0x1aa24e0c3b908a9) (w 0x167c45949c38e46 0x63c06f49c5916e 0x26a0c7c2e70992 0xb9e22a844f00b2)))))) (q (q (q (q (q (w 0x22ba264c9791051 0x132626485490a8a 0x22fa4bcc4090a31 0xdd44d349c7891e) (w 0x22141b288129393 0x20641b2888a9397 0x273e1ba8814939b 0x274641b8545118d)) (q (w 0x22b24e9c5870ae9 0x22ea4eac8370a96 0x67a4ebc8370a92 0x1b9c19749d98dfe) (w 0x1b9e422800e865f 0x20d4422c5531061 0x37e17080de93b7 0x13b2170c9670c15))) (q (q (w 0x74c1064967893a 0x884112860a841b 0x20bc0a2881293bb 0x1d343dc49df910a) (w 0x1a343be46ab8d56 0x1742e985608f73 0x97413485d293c3 0x279621885f693c7)) (q (w 0x11524f3c7b10ed1 0x8ec1a649e98792 0x7a419e49eb86d6 0xa1c1c8433d867e) (w 0xa1c4b78390867f 0x27be4a185fc93db 0x1bb43c3c79b0f0d 0x1da649c87688ddb)))) (q (q (q (w 0x1ec43c149f18bfa 0x27ce113829a8f63 0x19c44fac6df0719 0x22fa4fcc37513ef) (w 0x27b24fdc86d03f2 0x279c3d249ed83f2 0x1dda4ffc5bd13fb 0x25d43c14a018f62)) (q (w 0x19b44d7879692eb 0x1bdc1c647978cae 0x1ba6374838c9407 0x1abc502c7a10ced) (w 0x8f4503c1df0002 0x161432b4a09846a 0x283631988369417 0xbe2507c7a90f09))) (q (q (w 0x1e5436e865909aa 0x1e0c3c286930d12 0xbe448f86588d13 0x1a2430d84db09a2) (w 0x1b7613f86088d13 0x1d623c1c23b04f9 0x23723c2c7850f52 0xdd41c7491f863a)) (q (w 0x9e4364838e9423 0xa1c50ac3671427 0x19e433b8000942f 0x19e61f183d28cef) (w 0x115250cc9af0ef1 0x18c43374a1b805e 0x287e319861a943b 0x19e622b867908a5))))) (q (q (q (q (w 0xbec36d86931405 0x28863d486ca8db7 0xc743fe4a238dd6 0x25b41a64a258636) (w 0x289e1b3838d12db 0x2232105c1d30415 0x5d428e4a298476 0x28b623783a69457)) (q (w 0x19ca348c6910de5 0x18cc33846f38bae 0x28c60fc8576945f 0x1b822afc1d90abd) (w 0x1742ea4a338d1a 0x101c22b4a3580b6 0x15c02c85d4946f 0xab431986889473))) (q (q (w 0x28ee18e83908d13 0x1bf238fc9390e3d 0xd94374468d8d1a 0x1a36346877c8dd3) (w 0xab437449398722 0x5dc2538520947b 0xe344cb82f8947f 0x13ae08384ea9483)) (q (w 0x1db2521c1770a39 0x28cc3ae476d8efe 0x28ce2bb82f70ebb 0x1daa522c2ad0695) (w 0x130c2574a478f52 0x292e23784549493 0x9e2526c6910691 0x7bc2bf49439286)))) (q (q (q (w 0x1dae510876a8aff 0x1caa510c5d70c09 0x293e382872b8f42 0x1c52528c39f0926) (w 0x14c44c147158f42 0x294e239854e9307 0x1f6252ac4070a41 0x13ec32d4a57850e)) (q (w 0x295e1448a5694b3 0x17fa52dc5d90ce5 0x297e3bb8a5d8bb2 0x13ba530c3b909dd) (w 0xe9c260854f0896 0x1482531ca6109da 0x1e6c3ad4a65894a 0x27be4f7827a8eb7))) (q (q (w 0x147a533c3c508ad 0x1542294a698a66 0x29b61dc83a694d7 0x1462537c533074d) (w 0xee42274a718a66 0x29d6298854e94e7 0x16ca53bc42b0a39 0x29e630286090452)) (q (w 0xe9a53dc3c709e1 0xb943244a7d8982 0x29ba53fc65d0cca 0x6b42294a6f8a62) (w 0x26ae4d5879e9503 0xa7e15081e7053d 0xbea150c44b09d1 0x1972541c5750eba))))))) (q (q (q (q (q (q (w 0x2a1e2c28a858c62 0xc4c544c5850cc9 0x198411685b09517 0x27fc3394a8d8cba) (w 0x2636236898c93ff 0x176413c898b0ce5 0x9844f2498b8476 0x9e2547c5cd0baa)) (q (w 0x11cc2274a919312 0x1f963f2800e9527 0x1a4e34987a50ce5 0xe7c0008a050e09) (w 0x35c01d80370e0b 0x2816098813301b6 0x2a5615282ab140d 0x2a5e4568543118d))) (q (q (w 0xe9a0f0c1e1001d 0x150c4344a9988fe 0x150c3f84a9b90da 0x150444f4a9d8fda) (w 0x22d254fc9871142 0x1f32550c8a70a8e 0x22a2551c7cf0a8e 0x2202552c8b70a8e)) (q (w 0x2032553c87f0a82 0x22fa554c8af029e 0x1fc2555c8b30a82 0x1fd2556c7ef0a82) (w 0x14a43394aaf83f2 0x15044614ab18bb2 0x12942764ab3916e 0x2ade2638626956b)))) (q (q (q (w 0x113a55cc49f0a3a 0x8b43304abb880e 0x265c1c84abd8cba 0x1f43e3499785f2) (w 0x1a0634081de957f 0x66a53bca770a41 0x18ba560c54901da 0x1ea43524ac3857e)) (q (w 0x249e3198926958b 0x1424563c9bf0f65 0xcb40994ac98cea 0xf8c2c0432d8072) (w 0x156c3134acb87d2 0x146402e8412959b 0x268c0cf4acf8a3a 0xdd41c64ad185f2))) (q (q (w 0x26564ca838c95a7 0xe8c2a781c3090d 0x10d42fa4ad5874a 0x1424349873e95af) (w 0x2b662ec85bc8d27 0x1d0256dc59f0c15 0x1edc33a4741958a 0x182a562c77f0f6f)) (q (w 0xe4432d827f0b0a 0x11e454c4add8656 0xfc40a3850c9533 0x18141338ad695bf) (w 0x24543a24ad78c16 0x2b860a2819a922b 0x2b8e1d384990821 0x29aa572c3c509e1))))) (q (q (q (q (w 0x1aac0ce4a6b80ba 0x1c72355c08f0cea 0x41fb86850dea 0x2ba614985fc95cf) (w 0x2ba2575c2bf0c51 0xa8c3154ae98b2a 0x245c0cd4aed8c62 0x2bc603f891895df)) (q (w 0x15f2579c9a305f1 0x2bde1018af58b46 0x19d257cc15915dd 0x1ea43d94afb8f66) (w 0x1ece33a87a78f4e 0x1c341cf4afd8cda 0x17dc1028af48e1b 0x4dc19d420583da))) (q (q (w 0x2bfe22c854e95eb 0x15c2580c6df0ce5 0x180c32e47578eae 0x2c1607f819e9607) (w 0x1cea3becac50ef9 0x1e9c339473b8e9a 0x9144ab47a78cea 0xd3c34887ba958b)) (q (w 0x1ea457d4b078cea 0x2c2e4808ad29613 0x1eec372c7030dc9 0xc84586c67505f2) (w 0x11642fd4b0f81e6 0x2c4e0e2809a9623 0x2c56274802f09d9 0x2c5e229802b089d)))) (q (q (q (w 0x29ec1e3802708ad 0x2c6e1b5834a9633 0xbf258ec473162d 0xf442744b1f8dca) (w 0x2c5c1e94b21962a 0x3fc0cd4b23889e 0x10d4218854e964b 0x15c2594c3a7164f)) (q (w 0xfbc2ea4b2b8b0e 0x15f41118664965b 0xbfc3144b2f8b4e 0x169c101857c9663) (w 0x190c15c86289667 0x1c26384839e966b 0xf3a59bca190cd9 0x15ec59cc57d0062))) (q (q (w 0x2cf61e485829677 0x24ce2bd89330b05 0xd34375cb090dd5 0x2cfe24d8b289613) (w 0x11525a0c59f0cb9 0xff45914b438052 0x2d1e1d3898d168b 0x19c2538c40114e1)) (q (w 0x5642864b498c62 0x1c2e385839e9697 0x192a5a6c5510c4d 0x2d3e313862f05c6) (w 0x15c42bb82130b39 0x293e527839e96a3 0x14823a2c74d0e89 0x23dc39f474d82f2)))))) (q (q (q (q (q (w 0x6c60d8851c8e7f 0x1042375c6eb0695 0x23de2e785cd00be 0x2b1e33a8ac70a15) (w 0x13a25a9c5311261 0x167c3024b55878a 0x2d66195899496af 0xe425adc07f0339)) (q (w 0x30c06f4b5d8636 0x37e0ec855c8187 0x822165c1d70595 0x7642b0420983a6) (w 0xb260eb82c88abb 0xb1a123c1d5048d 0x75c16242c783ae 0x15860eb896a858b))) (q (q (w 0xeda2ccc5650b31 0xe5c1fc43b7872a 0xfde1cb83f687f3 0x8fa1fac39707e9) (w 0x15942cd423f839a 0x16762b2859c8b37 0xada31fc5690c7d 0x73c15a42b7839e)) (q (w 0xace0e782b2856b 0x125a2f4c5670bd1 0xe6424944978732 0x12561cc84948927) (w 0xed20ffc1cb03fd 0xe541d943b5872a 0x155e0e885568767 0x15622aac1d10aa9)))) (q (q (q (w 0x151447d455983a2 0x25760e7895c91f7 0x2b9a4b5c53b15a9 0x7644f04ad5872e) (w 0x28260e68a0893c3 0x2102c0070409 0x1a1400046838d06 0x19ee33d80008d0b)) (q (w 0x233ec67d0001 0x1abc0ef40018cfe 0x1abe35881de8cff 0x77a358c6b303bd) (w 0x1adc0ef46b38d6a 0x87e35f821e83bf 0xb7212cc6c704b1 0x1c1c1cf42dd8db2))) (q (q (w 0x12fe39984be873f 0x1a7a33ac7bb0ce9 0x1ea412c469f8f52 0xb763d482dc84b3) (w 0x1a6a25fc7a9097d 0x1e6c10f469b8f36 0x1a563bf8694843f 0x1d3a350c7030d41)) (q (w 0x1e8435d46b58f42 0x1aee3d086c08d6f 0x1aba33dc7a30cf5 0x1e8c1cf46af8f46) (w 0x19f63c9867c873f 0x1c22358c7930d61 0x1dd43a846bf8f26 0x1b1e3ba87188d83))))) (q (q (q (q (w 0x1aca000c7750001 0x1d2c38846b38eea 0x1c0e3a5871a8db3 0x1a0a383c74b0e5d) (w 0x1d2c38546838e96 0x1a1637a86848e13 0x3a0e9c1d3001d 0x76400741e583ca)) (q (w 0x7260e4800e83b3 0x3a0eac1d5001d 0x78c00741d783ae 0x1bd6420800e83c7) (w 0x3a385c84f001d 0x214c0074711903e 0x1c6e42f800e8e33 0x3a397c85b001d))) (q (q (w 0x218c00747339006 0x1d3e42b800e8e97 0x7b2007c7c5001d 0x2c0f64007800e) (w 0x3600681ec8017 0x15520f6c39b0aad 0xe6c2ac45558736 0x7b62b181ec8aaf)) (q (w 0x155a2aac5630aa9 0x152459245578ac6 0x1d4602d89e08ab3 0x1dd627b84f30e11) (w 0x113a3bfc42b0a9d 0x81c16247938752 0x75c1e584ac8f37 0x26fc39047a181a2)))) (q (q (q (w 0x79c2d9860a8e43 0x29e42d9c5f504ce 0x1ea60a78b1a8f47 0x195a181c3030ac1) (w 0x1e542fe866f070e 0x2bec48d87b9135e 0x1c0eb47bb8f6e 0xd941c647c58016)) (q (w 0x2b2240fc32b1007 0x344314484187e2 0x10d4304484f895a 0x215e1ed892490a7) (w 0x216e2c6858f1249 0x67242fc68d0bfd 0x1a0c36b48638e82 0x2b9e1b3834a93c3))) (q (q (w 0x2c6e32c89a109bd 0x2c961b281450695 0xbe25afc3fb1645 0x130455b4b618dca) (w 0x18a4261862e956f 0x2d9602c841496c7 0x17fa5b3c455089e 0x99c2fa4b69852a)) (q (w 0x14725b5c6050c16 0xa242ff4b6d834e 0xdcc3434b6f88b2 0x19cc4c0850c96e3) (w 0x2dce1b58529029e 0x19ca5bac6411681 0x1a341c746a38d46 0x14a456f4b7786ce)))))))) (q (q (q (q (q (q (q (w 0x2d362448b4c96f3 0x19ca5bdc7b90bfd 0x26941c84b7d86ea 0x2e06580838e96ff) (w 0x1d525c1c26713e5 0x217c1c74b858d0a 0xe44483865a90bf 0x181413f8585120f)) (q (w 0x1a143984b878c12 0x2e2e244862a9713 0x2e362c281ef0b01 0x1e9a5c7c2371249) (w 0x167c56b47a78bb2 0x297e48d8a5e9723 0x13e2df804f07e9 0x14625c9c4890a39))) (q (q (w 0x153c2528b958852 0x245c5604b978a66 0x2e664d78670922f 0x1ee03d83af088d) (w 0x137a5cdc7b30ce1 0x13ec076850b0e6e 0x1b7c5694737891e 0x3cc58d4b9d8cda)) (q (w 0x17641f886929637 0x2e7e4d2838c8d27 0xe4a5d0c7230891 0x11521c9c7ad1202) (w 0x1640018ba387a6 0x142a5d3c415174b 0x2ea633887a90c26 0xdd45d5c9770ce1)))) (q (q (q (w 0x2ebe3198529175b 0x17545d8c2610bed 0x13ba5dac5cd1767 0xc8458d4bb781c2) (w 0x166434287669637 0x17a438487729773 0x1abc3b185989777 0x2efe203851e977b)) (q (w 0x252a0bac1750a3d 0x6ac2774bc180de 0x2f1631989949787 0x2f1e2f285e31249) (w 0x26525e4c9af0cdd 0x2d625e5c32b06ce 0x2e0c3024b5986ea 0x2f3618386609707))) (q (q (w 0x2f3e1f7813f0a3d 0x2f4624483ef0a31 0x13b25e9c4071769 0x18c43304bd58912) (w 0x269a5ecc31317af 0x53c5d44bdb86ce 0x1c041c84ba98a52 0xdd44bb8ab097bb)) (q (w 0x1c06380838e92ef 0x2ac60a385290a15 0x12525efc27f175d 0x641db4be1949e) (w 0x2f8e08584ec876f 0x13a25f2c5d90cd9 0x14245f3c3a90912 0x13a406584b097d3))))) (q (q (q (q (w 0x1dc42f44beb89de 0x2fb60d584ec8ee3 0x18125f7c3bf0af5 0x181a5f8c3e507c6) (w 0x110a5f9c60907d2 0xe421dbc445076e 0xf2c4a64bf584fe 0x2fe62ad8b4e97ef)) (q (w 0x13ba5fdc55b0b99 0xca40ef4bfd8222 0x300617882b297ff 0x186430b80c10925) (w 0x17ac20085cc9807 0x110c02483f8980b 0x106c2de4c07888e 0x1d43424c09884a))) (q (q (w 0x302e343876680eb 0x300a606c3bf09d1 0x18cc5f24a4f949e 0x30460b48a64981f) (w 0x304e0bc840d0a3d 0x30562c183e50af9 0x156c5fd842b11ed 0x30661e584ee982f)) (q (w 0xe4260dc3c1074d 0x33c2574c1d8dee 0x10045388c1f8a3e 0x266a610c3a50a66) (w 0x308e28e862b027e 0x3096149832912c1 0x309e20880090959 0x2f1c19482930715)))) (q (q (q (w 0x19cc338863d0c76 0xe8c1df8bea9853 0xe842d08b6a9857 0x30be0708bd4985b) (w 0xd22618c4890c35 0x14dc1d34c338462 0x10d45d845398a72 0x30625d8c5cd0baa)) (q (w 0x45c2774c35822e 0x2a162d28a84986f 0x82261cc3c109dd 0x30ee2be857b0062) (w 0xe4261ec1370cc1 0xc1461d4c3f8626 0x31062be8b2f0cca 0x310e24880f709c9))) (q (q (w 0xe9a622c5eb0b99 0x16c1234c478b52 0x31262e685d50bde 0x30625f7c5a517dd) (w 0x131c53f4c4b8236 0x313e2cf8b41189b 0x29fa61fc27f187d 0x2c82628c3a30b52)) (q (w 0x17ac3024c5394fa 0x19c45ec838c98ab 0x307c28c4bd986ce 0x315e1b3838c983f) (w 0xc4262cc367071d 0xfa453f4c5b8546 0x1e1c30b4c5d8746 0x16142ba4c5f8f6a)))))) (q (q (q (q (q (w 0x1982631c65d18c3 0xccc3324c658662 0x31a612d829a98cf 0x18023bfc4290efd) (w 0x7a43244b7796ee 0x15442e74c6b8b62 0x315654c8c5498db 0x30ea632c64318c9)) (q (w 0x12ac3174c6f965e 0x31ce14b860c98e3 0x33417f83570589 0x10bc1d34c7585be) (w 0x31e61b7838c98ef 0x3102427c84f0c4d 0x1ad433f4c418ab6 0xdac5d44c7b8aae))) (q (q (w 0x2ec41d28c1e9753 0x17ac1d34c7d97a6 0x32061e2857a98ff 0xe9a641c3fb183d) (w 0x9841234c8587fa 0x32263238660990f 0x24de1e3893709dd 0xfda645c4c3074d)) (q (w 0x24c238ac9b10e2a 0x31ba646c4c70986 0x1a1a647c665066a 0x13438a4c918526) (w 0x31f62038c7c8e2b 0x1862649c5390a3d 0x2faa64ac639054e 0x114a64bc3a30772)))) (q (q (q (w 0x102c2ea8c9980ae 0x32761dd844e9937 0x1952622c3fd1889 0xa3c6484c9f8c66) (w 0x163c0fa85729923 0x328e167895c9943 0x18fa652c4a3074d 0x114a3c7c7090f1e)) (q (w 0x13c56c4ca780de 0x32a62058452809f 0x32ae254811509d9 0x126c656c6410c4d) (w 0x12ac0bb8520995f 0x23fe1fe88fe9963 0x113a659c42d0c09 0x11a45164cb587fa))) (q (q (w 0x32de2d48b6a945b 0x29ca65cc3a708de 0x12a42764cbb88de 0x31062cf8c40997b) (w 0x182a5a2c3a11689 0x37c55b4227844e 0x26145b28454997f 0x3fc47d4b65878a)) (q (w 0x16ce21685b29983 0x29e2659ccb316d5 0x10ac53e45b38b66 0x331636a82b29987) (w 0x2daa663c2a30c51 0xab45204cc98b0a 0x2cf61038b3c9997 0x333610383c90b01))))) (q (q (q (q (w 0xf1427780cb16a9 0x169c19c8664999f 0x334e21883a699a3 0x13a266ac3bd08a9) (w 0xd3266bc3b90952 0x14cc64146f18de2 0x33661dc84e89907 0x131c1d34cdb894a)) (q (w 0x218e4318b7899bb 0x2f1a66fc6e505f5 0x142a670c63d0c76 0x156c4994ce3829e) (w 0x192c0f585f699cb 0xb406581d299cf 0x33ae1e384ee99d3 0x21e2676c365134d))) (q (q (w 0xd941c74cef8656 0x33ce2ad85d499e3 0x105267ac9a512c1 0x19ca235c45708d6) (w 0x16545e34cf786d6 0x2c0462c4cf98b26 0x33f62f185fe99f7 0x31e267fc68d14b9)) (q (w 0xb5c3384c79864a 0x19fa16bc36f071a 0x3162680c2810506 0x1a0a4b6c36712da) (w 0xe9a681c15302ae 0x153c682c53d0a76 0xd84191838c9a0f 0xa0414181de9a13)))) (q (q (q (w 0x34005883a9a17 0x14f41ba88049a1b 0x240e48187ac9a1f 0x3432688c0cd0c55) (w 0x33c28c4d0d800e 0x161c4834d138a3e 0x2eca68ac289120f 0x31c25d9cbfb0ab6)) (q (w 0x18a268bc83b12ae 0x2b6268cc2bb0c86 0x53c4f54b4d969a 0x51c2a2819c9a37) (w 0x347e1dd83a69a3b 0x27aa5b0c0e116c1 0x348652d87a51246 0x3482691c36b0ffd))) (q (q (w 0x24c22a4d2186d6 0xdd43ff4d25878e 0x3136626865c9a4f 0x2a32694c2ad0c31) (w 0x17ea635ca7f18d6 0x11bc2274a019402 0x1e163c286169a57 0x326a331c6310cc5)) (q (w 0x33a42774d2d8862 0x7e417d4d2f89d2 0xbec3ae85769a63 0x34ce13785be8ebb) (w 0x24a43b685fd0ae6 0x8ec4a14d358f72 0xc6c4f6494394ba 0x34e611d8a169a6f))))))) (q (q (q (q (q (q (w 0xd94520c31b1481 0x265e18d89969a77 0x75a4ccc9990721 0x130463b4d3d8192) (w 0xf8c63bc5210a3e 0x350617182c49a7f 0x1b6a6a1c62f0c4e 0x18ba6a2c3650636)) (q (w 0xb8c3174d47894a 0x281a6a4c4a50c4e 0xb143174d4b849a 0x31626a6c4a51a92) (w 0x1b6a6a7c29519fe 0xc6c4cc46db944a 0x160c11282089aa3 0x2e142ab4d538af6))) (q (q (w 0x8e400a80b9055a 0xbec17b85770476 0x264c477827704f6 0x7e41c886f7121e) (w 0x288e511834c970b 0x2e1618d82871709 0x29026aac5510b85 0x10d42fb4d57855a)) (q (w 0x175464385cc9ab3 0x1dae3b585c0990f 0x114a6adc3c50b05 0xe9a69fc4571a7e) (w 0xf146a94d5d877e 0x358620385d49abf 0x358e0fd81f3140d 0x186a6b2c5530c2d)))) (q (q (q (w 0x1aec33f46ed8dda 0x35a61448d509acf 0x9da30dca0f0c35 0xab417b4d6b8da2) (w 0x2d761448b5c9adb 0x9da6b7c3c509dd 0x158c5034d718d92 0xd9c41f4d738736)) (q (w 0x35de1f284ee9aeb 0x35e637b899305ed 0x15526bdc26f0691 0x1826bec61d03f2) (w 0x160a6bfc26104d6 0x195a6c0c0290056 0xa1c62c4d838c66 0x1f6469c88d89b0b))) (q (q (w 0x130428f4d879112 0x4d26c4c74d095e 0x13042574d8b81b2 0xef61de8a4a9b1b) (w 0x11bc5b583e508a9 0x363e2cf857c9497 0xd226c8c1ef04ed 0x35421b4c2a506d2)) (q (w 0x2ab41438d9381e6 0x13240de81bb0fa2 0x2644f44d958a82 0x177c36383f49b2f) (w 0x16fc2e1872d00e6 0x138450484971426 0x156c1d485511182 0x161446285810afa))))) (q (q (q (q (w 0x196c5e2863d0c76 0x224c45e84fb0cb2 0x1bdc4f387350a82 0xa1c1c886fb120a) (w 0xe7c394846489c3 0xec03980a7178e 0x4c40998a050302 0x2aca039c52d0a56)) (q (w 0x1cc27c8a53178e 0x212c45e8a9f130e 0x14ac29185411126 0x29e1c08aa680e7) (w 0x19c20c0c4c9054a 0x2aca039cbd700e6 0x11962c2859f0bfa 0x1cc33786310cbe))) (q (q (w 0xdd427088c70302 0x3cc4cb8541130e 0x1bec34d86f9135e 0xe4437e86950f72) (w 0x29a039c2870636 0x3cc4cb80730556 0x203c3e88aad050e 0x2aac0db81bd0376)) (q (w 0x7bc0fc81f703e2 0x1ce2a084c91b2a 0x1cc053c38310d9 0x2312039c5410992) (w 0xab469d41818c66 0x190407988c509c3 0xe0432e8991154e 0x15040db880f0706)))) (q (q (q (w 0x161426481bb155a 0x1ee42398ab30c02 0x1cc18983910dfa 0x6f43e8828708b2) (w 0x2a7c2a0898d0992 0xe9c2ad8ab68d8f 0x10ac1dd88c5082a 0x2a9c2298455055a)) (q (w 0xbe45558381035a 0x2a7c6ca80f303f2 0x1bdc4c981bb155a 0x6f43e882870722) (w 0x132403983130a82 0x150405386c70a9e 0x3cc05346c78992 0x11cc5c1860a814f))) (q (q (w 0x1cb61c1833c8e53 0x132403981bb0d8e 0x19dc2f3867e80e7 0xdc06c80d70bfe) (w 0x2814099813108c2 0x13240dd872c8d8f 0xf846c581de8e5b 0x1d9c005859b0492)) (q (w 0x1a1434183310666 0x3cc07380f110da 0x224c42588bd0d8e 0x193418980430a82) (w 0x19c23080aa81cf 0x3c41f0c6850e1a 0x4d409980db01ae 0x22f4073821d0b2e)))))) (q (q (q (q (q (w 0x10c2a088931096 0x1e41f040e78626 0x84c097827b01ae 0xdb40c34079843a) (w 0x10942f3812d0d5e 0x19c23085ff0156 0x1e42cd8763073e 0x39c27a84f909aa)) (q (w 0x22f42b5872d0c9a 0x1cc02188931096 0x6ec55681b7101e 0x1be434f86f7121e) (w 0x1a543dc86fb0d36 0xa1c18983910dfa 0x13242a081bd0fa2 0xc205867880cf))) (q (q (w 0x1942ee825880f3 0x39e1438371046a 0x1a1413d801b025d 0x60c05e80a3014a) (w 0x3641b682dd030e 0x1a7c37b890f0d0e 0xe4437d869b0df2 0x136c36340a3850e)) (q (w 0x1c3406d84f5097e 0x153c31885230146 0x17fc5b784610cba 0x10c449884b117a) (w 0x1bec34d81bb155a 0x230407386fd0f72 0x2a7c039809700f2 0x1f4414383910df2)))) (q (q (q (w 0x13240db880f037a 0x1e446085d90a82 0x161c2c58589118e 0x1cc04b80671556) (w 0x1ca455985410626 0x19e54f84c9037a 0x114c20585d91181 0x116454f84c9012e)) (q (w 0x19c2fe80a38c02 0x2a7c03987291566 0xc4c1c886fd0f72 0x15040de87d1050e) (w 0x17642fe40678992 0xe4437e87b9014b 0x6f43e882870626 0x150446080670b0a))) (q (q (w 0x1cc264809700f2 0x2e9206dc56b153e 0x11cc33c845507ca 0xc2b580db1566) (w 0x2a7c2648073012e 0x28c55940db80ce 0x231c051c59f08ca 0x161406d8aab14b2)) (q (w 0x1bf448287b900ce 0x1cc18983910df6 0x1f4414381bb155a 0x19e2648541037a) (w 0x2e8a051c5850145 0x2acc06dc4730b52 0x28c03c88c1014a 0x24143dc8a59118e))))) (q (q (q (q (w 0xc1c886fb0dfa 0x2ab454f8073012e 0x6f43e882870376 0x28e2c284c90a82) (w 0x14fa052c3e507a5 0x1984263845107fe 0x2a7c26480970a9e 0x19ba073c003014a)) (q (w 0x18c44d783750bb2 0x11b43008a8d0ef2 0x36c55980e708b2 0x25c00180791182) (w 0x13240db880f153e 0x240450840db8b0a 0x39e22c86010f02 0xe9c33084c70a9d))) (q (q (w 0x2acc073845307fe 0x231c06d859f0b4a 0x25c2c280a30656 0x6dc4078a9f00e6) (w 0x1f4414381bb155a 0x19c2648541037a 0x28c03386648147 0x35c01b8bb880cf)) (q (w 0x4c409986c7073a 0x15ac053832d140a 0x1504449884b117a 0x35ca06dc4fb0086) (w 0x28842e085bd046a 0x4cc06c80d7006e 0x19e41f780a70262 0x161c2c788c11566)))) (q (q (q (w 0x212c06d8aab00f2 0x1cc04b80430006 0x28c0db880f153e 0x1a6c37b89e709f6) (w 0x241452c86fd0f72 0x1f4414383910df6 0x19c463832b037a 0x13240dd8aad0a82)) (q (w 0x164c6708b6e806f 0xdc2398ab30b2a 0x24143dc8a590cb2 0xcac1c886fb0dfa) (w 0xa1c03388c709f6 0x6f40dd87d1155a 0x1504449884b117a 0x241a01bca9f0992))) (q (q (w 0x281a033c32b09f6 0x60a031c06300ca 0x1862032c14b01ae 0x16a430240738aa6) (w 0x173c21685d48147 0x20404787c0814f 0x209c03e87cc81b7 0x3ac48c40e781b6)) (q (w 0x4b61d6844681e3 0x9f2097c45f0c01 0x23c48c41358d9e 0x9660fc89a88297) (w 0x137a196c28913b1 0x1004534437181fe 0x209c0a2880a873f 0x51440b43e190fa))))))))) (q (q (q (q (q (q (q (q (w 0x173a232c8891066 0x156441944bf8bda 0xbda26ac875138a 0x135643a84d51346) (w 0xbdc37087b90bf5 0x20142948ac889b7 0x132426dc4db10da 0x160c22c81ef09aa)) (q (w 0x75c6c083c908aa 0xfbc2c282a30816 0xf3c6a944d58ad6 0x205a27ac4110006) (w 0x136c4618833028e 0xfbc2c282a309aa 0x360422a84590992 0x75c1e4858303de))) (q (q (w 0xd5c0c884f50816 0x2adc24f84c50702 0x122454683a7195e 0x175405384bf0626) (w 0x173c13582690bae 0xb7c3e285610482 0x34432e8abd0cc2 0x276226ac6290c4e)) (q (w 0x144c2a744db81c2 0x165e313884f09f3 0xfa42cb8af51aed 0x9042ea84d50746) (w 0x198416f87c50ac2 0x189c068865d157a 0x62429f44d58c52 0xa242fe45978a9e)))) (q (q (q (w 0x179e56987fe8bbb 0xd9c357ca4d0ce9 0x2c003871a8d8f 0x2c003883e8dc3) (w 0x13042584729801a 0x1c00587108e5b 0x1c7e38f84448ec7 0x296a3b1c00d0ec5)) (q (w 0xe4e1ba85290726 0x181c30584310be9 0x241e60a83ce8ef3 0x15f24c3c55b0b05) (w 0x130425649918ab6 0x26a654c860a9347 0x2816343875503d9 0x104a510c3f10885))) (q (q (w 0x1d0a209c52114ee 0x293628483a91742 0x22aa24ec49d074d 0x18cc46d4aa78c66) (w 0x2b2631987da9557 0x2e2a57ac55310e1 0xe8c29f4b6f8c62 0x17644184b838742)) (q (w 0x13b458a811c9717 0x2e8e6bc838a9743 0x11ee23d8481074d 0x215a5d2c2610ec5) (w 0x94410a82d50842 0x17f4337866d0bf6 0x10340b4851e90af 0x2eae1448baa9773))))) (q (q (q (q (w 0x338604880930e21 0x17f26bccab70a9d 0x36561448d8b8b0e 0x15f42bd83e313b9) (w 0xa643b145ad8b5a 0x18842af4d99852e 0xb3c05c8c008c43 0xe8c54c8c2c9803)) (q (w 0x366e2cf8606985b 0x89a6cec05d02f5 0x2a642a742278b56 0x2bec52385be9b3f) (w 0xfc42864da18476 0x369624183a69b47 0xf423c2c7850ae1 0x369e2588beb000a))) (q (q (w 0x18a417fc2ff0cc1 0x13526d4c5c509aa 0xad2598c55b1662 0x1af436b81ff03ba) (w 0xd3400b80bd0d06 0x248c13b82790692 0x8ec1c586f7121e 0x9e4022834c83bb)) (q (w 0x1bdc6d5c90f1246 0x77611d838b03ba 0x16fa6d5c23b1b55 0x156c5464dad8476) (w 0x148c5d54daf8c52 0x36c61bf882306ce 0x10e46d9c45916ed 0x16c40f3824700a2)))) (q (q (q (w 0xdfc4118bfb0ba6 0x10e62c288330512 0x10e42d8c4290a9d 0x18c432083a71b62) (w 0x321a21cc8331b5e 0x36be10182c50012 0x18bc3218ac50ec6 0x1d8a6d8c55b0c4e)) (q (w 0x156c3218db5965e 0x2fec2ad8d2c9b6f 0x1c442058bb30816 0x36dc3148b4101a2) (w 0x3292696c3c90ab6 0x90c5fd871107fa 0xeec1e48d2d04c2 0xe9c2518710994b))) (q (q (w 0x32942ea80a70816 0x32961dd83c90ab6 0x36c43b185a70af9 0x29c1fe8bfb0bde) (w 0x189c3208643074e 0xeec1e4855b194a 0x13cc27b8714994b 0x25ec26e85090a16)) (q (w 0x14a433687a50e6a 0x20ac26481910ffe 0x20b441284ab019e 0x1c4238ac4891052) (w 0xba438a4d2d9936 0x31442786310c96 0x10c45a78d2d0956 0x2fec2eb8435086e)))))) (q (q (q (q (q (w 0x16dc1d2841707fa 0x1c5641b843b0ab6 0x642696ca531765 0x34b26dbc7ff06be) (w 0x2adc25187110816 0x36bc2be4d2d8ab6 0x98456287630b46 0x156c5fd85d51766)) (q (w 0x9a40c887fe9b5f 0x175c2fb8b7304d6 0x79c2da8c3a96e7 0x294c5b989b9048e) (w 0x255c16080cd1046 0x36bc1f7840b0e22 0x1914265882b0992 0x2d8c69686271262))) (q (q (w 0x329438a83a7156e 0x156c1e283c90776 0x17c12340cd8752 0x329627683ce8e2b) (w 0x1c540f38c3b07ca 0x1406882c10192 0x91a696c0cd0ab6 0x1e845a74db983ce)) (q (w 0x17c3d0c411074a 0x348a6ddc55b019a 0x25f409f83490322 0x97c12e8afb160e) (w 0x19142658db90ec6 0xe9c55b849f0c4e 0xf0c4c78dbb0802 0x208c69687110796)))) (q (q (q (w 0x17c11880cd0ab6 0x2ae41d341918546 0xf0c3d0855b0802 0x156c0c8895706b6) (w 0x12b20c8c05f019a 0x1c4212ec3cf000a 0x97212fc3cb0952 0x1c421adc3a70802)) (q (w 0xe841e188f70956 0x18bc5b1825f06b6 0x156c2e4805f0322 0x10343884191819a) (w 0x2d3c3d0cc270956 0x3341d183bf0786 0x309e2ad8191014e 0x329600280c91949))) (q (q (w 0x2cec0f384bf0b69 0x329438883cb040a 0x103424f86270c8a 0xe9c5b185cf019a) (w 0x156c0c880a7184e 0x19bc2948db6994b 0x132c48d87a50cda 0xf3c24d86270c62)) (q (w 0x150c001805300ba 0x2adc652882b0822 0x29c2eb8c27074e 0x209c2ad81910b9e) (w 0x19146d74191819a 0xe945b1849b0c4e 0xf3c5948c278ab6 0x6445fd80cd0006))))) (q (q (q (q (w 0x97c6138b4e994b 0x309e0c8855b0796 0x9762ad825d169d 0x2fec5d986031af1) (w 0x2cec12e855b074a 0x3342ad8ca5184e 0x1914102425d8322 0x32961d2849f0c4e)) (q (w 0x1c5c27984f70d7d 0x26f439a8c0709ba 0x1f0422f85fb0eee 0x2d3c11484890162) (w 0x10dc21888330b6a 0x32941d38417180a 0xf3c2c28d81004a 0x2094414898f1676))) (q (q (w 0x209c1d485b7105a 0x9842eb8837019a 0x156c0c885d517f6 0x309a012c25d0a06) (w 0x9740128a6500b6 0x962ad81910baa 0x9dc073827f0161 0x28e402886cf04fa)) (q (w 0xf8c0c885d50462 0xefc066898f07ce 0x156c0128c1503de 0x9762558b4e80a3) (w 0x321a20bc4fb1635 0x2c6c410843786fe 0x31409e87e109f6 0x2d3c4b1848919d2)))) (q (q (q (w 0x1c4412e884f0c62 0x3054414898f00a2 0xe8c1df83c307ce 0x156c41b8191004a) (w 0x9846da4025819a 0xf0c3d08bfb0baa 0x1904066855b0742 0x2e92028c0250c86)) (q (w 0x2cec0538bfb0b4e 0x97c02883a706b6 0x190c32080cd0ab6 0xc46d84051804a) (w 0x9843b185a70afa 0x316012855b17f6 0x30ec01882c10e21 0x1dfc06241918afa))) (q (q (w 0x190c32083a7014e 0x642062c55b004a 0x16946da855b03ce 0x190c028862f018a) (w 0x1352028c0250ab6 0x156c062c6290572 0x34417f82c48323 0x9762ad86270c52)) (q (w 0x64412e82bf09a9 0x942ad80510c52 0x173c6d485d480a3 0x156c01280510486) (w 0x305418086648323 0x64432083a70b4a 0x2ccc3b18243014e 0x156c01280510572))))))) (q (q (q (q (q (q (w 0xe9c2d28c6e8323 0x190c1628ac5014e 0x24001855b0c82 0x13540c8802500a2) (w 0x646012855b0322 0x29c1d383bf0f41 0x14400180cd0baa 0x156c0c88b630c5e)) (q (w 0x3341218db4819b 0x1440c886290c86 0xe9a012c55b004a 0x2eca028c5eb0b42) (w 0x33602885b50742 0xae43148b630c86 0x90c5fd8d530ec6 0x160c112800300be))) (q (q (w 0x646012890d0ab6 0x91a12ecd19048d 0x33212fc6290576 0x1d8c12e825f0c8a) (w 0x160c11282610b92 0x644012890d0ab6 0xb161bf8246819b 0xadc3698d0104ed)) (q (w 0x1b9417d82f70172 0xc7432b879f0da2 0x91c1a0882d103a 0x7bc48685850c1e) (w 0x20dc31882cd0462 0x97412f82c51042 0x942c1819103d6 0x10e46a9425d8ab6)))) (q (q (q (w 0x192c00285a50b3e 0x3342618623095a 0x156c012890d04ba 0xb163cd871084bf) (w 0x34bc12f435b81a2 0x192c2d283a70802 0x6441ad862916c6 0x1d8c12080cd17f6)) (q (w 0x156c2c1822504ba 0x354a066c025121a 0x160c16280050582 0x97c066862e84bf) (w 0x64412e87630482 0x24342ad8583044a 0xa2c4f740cd804a 0x102c05887c101ce))) (q (q (w 0x24342c2825f1472 0x1754012858303de 0x156c06685cf0bae 0xc5c18f8d668323) (w 0x9ec17b8047047e 0x1e0436886e504ee 0x2c43e0828b0bfa 0xafc4108d531b02)) (q (w 0x18a415181910682 0xe8c1f483eb0c96 0x20b440e88370b6a 0x8940f785850b6e) (w 0x175c012890d0b06 0x99c12481eb1066 0x173c05385f704d6 0x13520c8c55b019a))))) (q (q (q (q (w 0x24342d283a70c82 0x156c06680a7004a 0x97c02e8b7284bb 0x20ac12e82bf1046) (w 0x20a424f84c5006e 0x2adc5b18caf0c4e 0x6442d283a70c82 0x9448685f703d6)) (q (w 0x17541f780a70b9e 0x13d20c8c55b019a 0x189c24d849f14a6 0x2adc5b186450572) (w 0x168425f80510ec6 0x24342c182250322 0x173c2ea80a7004a 0xe9a012c55b019a))) (q (q (w 0xc3c27740cd8b4a 0xec01c89248323 0x97620384528077 0x97e1bd81eb06f9) (w 0x1eda162c31b16fd 0x1fa21adc5531256 0x1f9a1bdc88d09f6 0x16d21bec87909f6)) (q (w 0x34416543c387d2 0x2c8221cc2e30c46 0x18ba262c4e907ca 0x121407344f581be) (w 0xc2c6a044f788e6 0x126c27686270192 0x9441a46cf96c6 0x1e6e1d08a4a8e6b)))) (q (q (q (w 0x19923cfc5ab0ef1 0x208a3d0c4e907ca 0x21a2495c37f0706 0x18c417549bd811e) (w 0xd2c33880d50546 0x1a7c4be89af0306 0x133c01b40d586d6 0xbae04a8ce0806f)) (q (w 0x1f124f7c5451695 0x11bc05147c5801a 0xdc62a483709497 0x2ac2562c54315bd) (w 0x152c5ad4ab18a8a 0x2c6e2a18b7895bf 0x310a599c545129d 0x15245824b4b8a92))) (q (q (w 0x2d6e0e88d72960b 0x2f822a0c5410e6d 0x15a43c747378732 0x1e7e0f3879e8f1f) (w 0x2f1a5afc3a116bd 0x159467c4b738ace 0x2e960e58d6296f3 0x245a42dc56510b5)) (q (w 0xc04f49178a92 0x14091409d813a 0x150c420409f8242 0x48e14a83928243) (w 0xe4e5b1864b0c51 0x5ea355c6ab1045 0x1aaa420c003000a 0x21f409f88230a96)))))) (q (q (q (q (q (w 0x4fc48b887f0772 0x6f441181c50fd2 0x24342ad8b388d57 0x2ce62a98572922f) (w 0x15d25e3c4071a7d 0x30542da4be1875a 0x1c542e64c278afa 0x302c2cd47158b9e)) (q (w 0x329604c83bc9887 0x17da59bcb370bf9 0x238a670c5cf014e 0x237267cc8d50b0e) (w 0x1d2a691c8d10b0e 0x34b6003800b001a 0x22e2483c9070b05 0xfc42e14d418c66))) (q (q (w 0x35ce318862c9ac7 0x19c2221cbe90885 0x1025f4cab11302 0x123c30b404187d6) (w 0x36be28984e89b53 0x15060a385290a81 0x1c005800d03b1 0x36d600681d29b63)) (q (w 0x22aa6dbc4c30c91 0x237a6dcc7db08be 0x18cc43c4dbb8c66 0xdf61be886a9b7b) (w 0x195a6dfc4c718d5 0x3640314dc18b0e 0x18e0c2818301ae 0x2c5206bc4a50c4d)))) (q (q (q (w 0x5043424183894a 0x10343a641418286 0x296c50c8a5c8e9b 0x370e02a87109433) (w 0x19926e2c585025d 0x9c6e14dc787d2 0x372608887e09b87 0x28ba6e5c28b0f81)) (q (w 0x2dbc3384dcd8f66 0x1d143d28b6f8a16 0x209a6e7c9131236 0x944184dd1875a) (w 0xbe26eac8351ba7 0xccc6d84dd7855a 0x16b410443338662 0x241e6a983cf120e))) (q (q (w 0x376602d805f14c9 0x11526edc1bd0f79 0x377e1dd8ddd835a 0x1fbc2a481ad0fc1) (w 0xdd414a8b809bc3 0x6f43fc87bd0bb2 0x101c3fb8de10f36 0xe9c29a87df0a46)) (q (w 0x15243f085330a62 0x17643fb4b818fde 0x175c30285d30ff2 0x8c437c89af0ce6) (w 0xdd41438a13071e 0xf9403780950f7a 0x148c5c0844f08a6 0x14c41d385350fbe))))) (q (q (q (q (w 0x1fbc2a487e10a66 0x13a4289844e9703 0xe9c5c08de18772 0x35925c0c5330a62) (w 0xa544bb4de38c62 0x114c2158a6292ef 0x1f8455681ad0356 0x2ab65c087f10a8a)) (q (w 0x6a622a81a909dd 0x1c061ba82950e01 0x1fda556c54d1559 0x8c411d855f0baa) (w 0x285c1df84a50a26 0x1ef427784ed0102 0xe043f481bd0356 0x14c41d3854b0fc2))) (q (q (w 0x1fb42a387ef0a66 0x28ba556caad153a 0xe2a5c0c38f0dbe 0x1bb41a7496f92de) (w 0x147c28c813f0912 0x9e4364838a869f 0x3400381d48d93 0x2c00386e68ddb)) (q (w 0x7e44344de5801a 0x1b3413d4de7914a 0x37a60a2880e8d9b 0x25426f5c19d1666) (w 0x30ea3b5c23b0ed6 0x5646f44ded8b3e 0x29f653e8b149bd3 0x1fba6f7c2ad110d)))) (q (q (q (w 0x2a0a6f8c0ff01d6 0x8ec4394a8383f2 0x5643ff4df390ca 0x15144134df5829e) (w 0x51c4034df78a86 0x208c076887e9bf3 0x3b44354dfb8fd2 0x1fd26fecdf10fce)) (q (w 0x2cca6ffc1f901d6 0x1c62700c279128e 0x380e005800d000e 0x3802370c00d0dc1) (w 0x35ac33a4e0180fa 0x21e40fc88d69ad7 0x380611d8e009c0b 0x2392703c4770c15))) (q (q (w 0xf8c4724e0987ca 0x75c20484c49c17 0x239431585790192 0xe9c2638ab70306) (w 0x29dc55a8a651c12 0xbea706c4a50a3a 0x11c6a54e0f81fe 0x174a708c27b04ee)) (q (w 0x24e46ca4e1380b6 0xa241c749398512 0x385e18d838c9c2b 0x67a70cc2ab05f9) (w 0x1f44ec4e1b811e 0x2c044b04e1d850e 0x387e2ec8dac9603 0x2fa25bfc31d16fd)))))))) (q (q (q (q (q (q (q (w 0x18aa5f4c3750a52 0x32427642bf857e 0x1bc6378850c9c43 0x388e0ac807d0339) (w 0xf94305827f18b1 0x23c44a74e259526 0x22bc37b88290992 0x1bc29a8e25036e)) (q (w 0xdac67d494f88a6 0x175c4a7880d19f7 0x367c291827f17e2 0x2a4c1d383e50c16) (w 0x1f4414494f9532 0x17a63b985e89c4b 0x1dce319863d18f5 0x2dc263dcbdb10fd))) (q (q (w 0x31f44c74b7186de 0x70c4064e278992 0xcac0e287ee9c53 0x9ec023823e9c57) (w 0x18f45024e2d84ee 0x38be3378a058c66 0x9dc13c801703fd 0x38ce0e187ce9c63)) (q (w 0x17f25dfc16b177d 0x38c271ac6570cd6 0x185a718c67f0d6e 0x35046944e378912) (w 0x12e45284d299172 0x1bc22a45058a0a 0x38e62558a4294a3 0x15c271dc09313d1)))) (q (q (q (w 0x27d433747938f26 0x38f63b685be93eb 0x148271fc4071a25 0x2f2437c4e418956) (w 0x390e22c8b169793 0x2c5a722c40919d1 0x1ec45274e47880e 0xd345e785c2949f)) (q (w 0x114a5e7c92313ce 0x392e0488e498812 0x2c72726c1550ced 0x167c32f4e4f880e) (w 0x1ac635887708cbf 0x18223b8c1451019 0x175c728c7cf090a 0x39562898a529ca7))) (q (q (w 0x11cc59183a3129d 0x182c13f89609caf 0x24343d683e31202 0x18c41d380510cde) (w 0x175c2f5862916c6 0x1461b389b90ab6 0x39662f583fd0ba5 0x174a72dc4930c39)) (q (w 0x132272ec5eb0802 0x1f3a72fc98f080e 0x398622c84751a9e 0x2d7c731c5311971) (w 0x294a732c47314a6 0x35044fb8e678a46 0x39ae14a812e9cd3 0x12b2736c1bd0f9d))))) (q (q (q (q (w 0x153a737c62f16c6 0x2dd454c4e718a46 0x26bc4df8b6e9ce7 0x39d62338b5e96df) (w 0x19da641c3a51905 0x1d045624e7781f6 0x147c4574e7995be 0x153a73dc13f02b2)) (q (w 0x18c46184e7d931a 0x39fe2d489a89863 0x2d02740c2ad0dd5 0x27143324e838c62) (w 0x3a1e1448bda9d0b 0x22dc4e28b751351 0x175c50e4e899166 0x318250ec9b909aa))) (q (q (w 0xf642ce4c618752 0x3a12745c5730aee 0x3a361c682890626 0x31146a98d791a3d) (w 0x39a2747c4730ab6 0x3282734c8bb135a 0x1a0c33f87530aae 0x8e411980150cee)) (q (w 0x264c477827705f6 0xab415282ab121e 0x25845d1896f0dee 0x39b2748c1f906ce) (w 0x11cc6cb4e93850e 0x367a6cbce691d1e 0x350c2898e69893e 0x241c0018005190e)))) (q (q (q (w 0x8e434249078ab6 0xd240fb80b70eaa 0x35b46eb8a450aaa 0x224445c8d29055a) (w 0x241c54f4d29908e 0x34a44598cf51b2e 0x1bdc4c989230f62 0xe147498e9112c2)) (q (w 0x16dc44888b1108e 0x21ac1b388bb135a 0x7a41c9490790fe 0xd240f782a3184e) (w 0x161461d4d9784ee 0x33842eb81e70bfa 0x22dc6cb82311372 0x1ee4694855b120e))) (q (q (w 0x243c4c989230f62 0x3a4437b86fd1166 0x22442db8e9312c2 0xe1443588471162) (w 0x26b445d887f06ce 0x34a66b88960920f 0x22d411d81f91d26 0x17840f68dac9b2f)) (q (w 0x19dc341867f0ea6 0xd241b482ad0556 0x7c449189e71b56 0x258469486f703ee) (w 0x3a4c6d5c23b06ce 0x26b448388b51b2e 0x21ac42388b11122 0xeca483c87f070a)))))) (q (q (q (q (q (w 0x15cc2bb85910882 0x19fc3a987130aae 0x5433b86830d0a 0xaac4c988ef05f6) (w 0x8e411982ad054a 0x34a45d1896f0dee 0x7e41b38cf512c2 0xc6c0dd87ee8883)) (q (w 0x22c444884410b23 0x110674985b7108e 0x92432185a71091 0x156c0ef84d50afa) (w 0xab415588b90d06 0x1140f781f703e2 0x34a41a48369069a 0x211c45888910d92))) (q (q (w 0x1bdc491836710d6 0x156c50e45a792c2 0x155431c86188d93 0x1a14341875503be) (w 0x375c0fb81f1016e 0x22e452282ad1ada 0x8c411c82330d92 0x248c3d889af0b4e)) (q (w 0x258437b86f91326 0x21ac42388b11122 0x164445985b706ce 0x11064358e930882) (w 0x36aa2d3c5911a51 0x3a4c2d381f90b22 0x241c22088b50476 0x211c4588891070a)))) (q (q (q (w 0x282a220c87f10d6 0x27147034591920a 0x54472645a7916e 0x39da483c67f0d93) (w 0x8ec357496f81ea 0x282e2ab85768d5f 0x2876070831305f1 0x77c2aa86350c31)) (q (w 0x16c64346358ea6 0x227c2038cf31a7e 0x29162ad806f011e 0x2e8e04480830d05) (w 0x166a119c23304ed 0x9542ff85fd07ba 0xa1c719425584a2 0x33d60db84c88b37))) (q (q (w 0x182a694cdfd1051 0x38a43e74d9788e6 0x28e402d8d3e9b57 0x1fba714c5d51baf) (w 0x99c2e94e33837e 0x3a1c45b4e4d84b6 0x182c2f88c469cef 0x11f46d245f18c12)) (q (w 0xd22747c5f11b4b 0xa5c4244e918476 0x2f46514e958532 0x251274bc34d0692) (w 0x3a5c1c64e99934a 0xca44918e969d37 0x8ec1c781dd0dee 0x1684241860a83bb))))) (q (q (q (q (w 0x3a7e14489a69d3b 0x20a2750c3ef08a1 0x21fc0a28ea38706 0x170a752c80d0882) (w 0x3a9e2a98afb148e 0x1a1c754c7671d15 0x38ae71587ce9d57 0x2ebe5d78cf51019)) (q (w 0xf5c32a4cf58a06 0x216c2828ead8ae2 0x3041548c090bc2 0x1cc517866f0972) (w 0x1ec44d789051aca 0x1be437d88ef13ce 0x15ca757c5530dee 0x3a5c11d826f0ee6))) (q (q (w 0x175c2c2866f0c66 0x1f3c24286090c16 0xa043ad838d116e 0x9fc14482870506) (w 0x1ed437b87a50d22 0x22cc48d867517b6 0x110417688471162 0x1dce45d887f06ce)) (q (w 0x1b5c02883250569 0x2e45d182310546 0x23ec599834d0696 0x23c4307836702b2) (w 0x14d42a740519246 0x51455c880d1532 0x22bc522819d027e 0x211c44888f100a2)))) (q (q (q (w 0x20a42ad82ed10fe 0x1822028c4410706 0x121474e8d7918fe 0x31646c2827f0f9e) (w 0x156c43f80510dee 0x1dcc45d887f1cee 0x9fc1438e5080a3 0x22442eb85e103ba)) (q (w 0x110417688471162 0x36b20eec87f06ce 0xa043b687a51c5e 0x25b437789230506) (w 0x1bbe11d8367069a 0x203429c8e690a39 0x20a40ac8145115e 0x774377813f0706))) (q (q (w 0x22d474f88b7185a 0x211c458860f00a2 0x22ec43f83670882 0xe32028c7730ad6) (w 0x19ba3b9cd851c56 0x1e9413f82871ca6 0x3a1c45b891b17b6 0x21fc1b380511a82)) (q (w 0x23bc3c940519176 0x31645bb86f708b2 0x2f4c14485870aa2 0x22cc73a8e57116e) (w 0x33cc6eb8c868f27 0x263c26487930ab6 0x110443f83831cbe 0x2d3a3c9c0511176))))))) (q (q (q (q (q (q (w 0x11cc72b8d791caa 0xe0c4c784c91cea 0x291606f844110fe 0x1a3662c868d1b29) (w 0x291445b82890bb2 0x14445d887f1166 0x36aa522c793116a 0x20a40cb8145142e)) (q (w 0x22c40ee86ef0706 0x8ec3078441108e 0x65c75141dd90fe 0x22dc1448a1312da) (w 0x8ec522856b03ba 0xd9c2208793116a 0x77602888bb10fe 0x33d2377c3830991))) (q (q (w 0x1e4e45784c91d26 0x263c4a7847314e9 0x1e4c61083831cbe 0x1e4e45c887f0882) (w 0x253e45d8baf115d 0x397c2a88e370a31 0x1ec44a783831c4e 0x31645c086f70a46)) (q (w 0x11043c988b70512 0x22e4028887f06ce 0x1e4e45d81dd1a82 0x22c44488eaf0ee5) (w 0xe9a3b9c367108e 0x320c239894f94ea 0x30b41c1898f0992 0x22d43b988b30882)))) (q (q (q (w 0x77445c8d410f26 0x14643f88bb00a2 0xa242ec8bc918b1 0x1e4c45a8051116e) (w 0xd9c45d81dd1a82 0x23c599405190fe 0x3164138819c83bb 0x1bc43a389010d5a)) (q (w 0x148c457815913de 0x395c52983ef080e 0x1dce1b38473168a 0x1dcc44f808f1279) (w 0x16a42f5894e8ee7 0x1f3c242860b0c12 0x22bc63d827f050e 0x20a4028887f0ee6))) (q (q (w 0x1ae23b9c4410706 0xea444f845909ee 0x1604529854f0dee 0xc4c1828c4f071a) (w 0x1dcc2cf86651882 0xe0c028887f06ce 0xc1643f8e770882 0x21fc75285351cf5)) (q (w 0x1dce543866e8d73 0x1ee42e985d70bfa 0x1be437e8231135e 0x22dc1448c5912da) (w 0x1e4e1b38e751cae 0x153c2c28b111389 0x19cc31885230cba 0x8c42e985d70cde))))) (q (q (q (q (w 0x248c4d787b9069a 0x24f637b86f90dfa 0x15ac49e8e8d18b1 0x263c26486b90f26) (w 0xc141c188291cbe 0x1104028887f06ce 0x166c03e8950860b 0x51440681c30f9e)) (q (w 0x8ec4878923069a 0x35e474788488b37 0x15ac3cf80df166a 0x1f3c74488b7090a) (w 0x31646c2827f0512 0xd9c220859b0dee 0xc1445a805110fe 0x154c2eb8da08b37))) (q (q (w 0x22dc2428e850c12 0x9fc14487cf0626 0x269462c8d85071a 0x14443f83671172) (w 0x3a8a35cc305116a 0x166e22086b90b36 0x22dc52d8e611ce1 0x1ae645a83671cca)) (q (w 0x25b23c9ca750be1 0x132474981b71552 0xa242d387ce927b 0x15ac4a88a1704fe) (w 0x26bc1a686b9032e 0x1bdc37c890f1246 0x22d411d893d06ce 0x17d20cbc98f1052)))) (q (q (q (w 0x18243c9856b1cea 0x1f3c45b84850b4e 0x31646c2827f0512 0x8ec49e898f032e) (w 0xc142cd8383116a 0x146220887f00a2 0x65e40681b30fdd 0x31c2182cba31a15)) (q (w 0xe0c4c7459b8582 0x8ec51189508b4f 0x1e4e31988188d73 0x201249ec08104f1) (w 0x278415b49a5863a 0x27be1438a3a93c3 0x57a50bc5a31c0d 0x9f20afc67d0d3a))) (q (q (w 0x2ac234ec19f128e 0x16ac43a4915922a 0xe6427249479a1a 0x2f44f04a23872a) (w 0xa1c50949e1839e 0x29d61d48450948b 0x2a1e18c82910721 0x2aa607f8af30ab1)) (q (w 0x174a579c07d0e91 0x187c33045ef8bde 0x2d161ba880a9623 0x2e625c0c3ad1461) (w 0x189426a4b998c62 0x98c6cd4baf8c46 0x9042f74bc984d2 0x2bce1438af28bdf)))))) (q (q (q (q (q (w 0x2c12505c6b51415 0x123c5584c2180de 0x140639e85009883 0xcfa39ec0891a05) (w 0x182a638c91b0dee 0x31ee23b85ab0532 0x1f9a4dec9bd1041 0x57a641ca2519de)) (q (w 0x3cc3f04cef9096 0x12fa67ac4cf1bfa 0x3b470d4da18482 0x1bb600586ec9b57) (w 0x17326ebc3370cc1 0x106c56a4e27990a 0xa1c0408a1295ab 0x1f7418e87c69c57))) (q (q (w 0xe3c1c682871c5f 0x394618e8b9e9c6f 0x394e419808f1609 0x230a72ac375102d) (w 0x8fa72bc817028e 0x27cc3324e618096 0x224c09088969cd3 0x394441b4e718732)) (q (w 0xa1c5ed4e519042 0x7e436685749cef 0x39ee4798ad28d9b 0x3a160a583e115dd) (w 0x202a744c2a30dd5 0x2cca746c8a1029e 0x2f6c584868f04e2 0x3a4e0ac83671226)))) (q (q (q (w 0x199274ec34704f1 0x3fc4364ea38b3e 0x1a3c68e4ea5915e 0xed61eb83b49d5f) (w 0x3ac61c689451ca9 0x206a759c2e30f89 0x140bf4eb586ea 0xd7c136417f8006)) (q (w 0x3ae60ac88649d6f 0x1f1a700c2871c01 0x28a446e4ebb850e 0x3af605e8ba29453) (w 0x1efa081c6970205 0xf743c7469786ca 0x3afe1448b7e8f1f 0x7fa50bc299142d))) (q (q (w 0x15da35bcd010d6e 0x4143884ec18aa2 0xcdc3218660820b 0x2f860fc8be09d87) (w 0x1a0a762c3ad0aed 0x17644544ec7808e 0xddc4244ec9914e 0x26964d2881a9d97)) (q (w 0x3b36434831d1159 0x22f442588931249 0x232c44c89249d9f 0x1bc228492590b2) (w 0x3b4e0fc8b389da3 0x388e4138e230f99 0x234446c8dc111b9 0x22246e0888c9dab))))) (q (q (q (q (w 0x372c4194ed7910a 0x3b663e28e6e9b97 0x237440d8d1b118d 0x5144f54edb911a) (w 0x3b76446881b106e 0x3b7e444823b11b1 0x1f243eb89430fb1 0x21f404788229dc3)) (q (w 0x208c4a188329dc7 0x3b9604087ce9287 0x3b9e3e481450f7d 0x7823b8c77110fd) (w 0x36c476c4ee9881a 0x3b43fe400d801a 0x33cc1308bfa9db3 0x1fb41f08ac09dd7))) (q (q (w 0x3bbe0768ae09ddb 0x321a778cec90ce5 0x28e403c4ef3880e 0x258e64689629deb) (w 0x1f2277bcc8d0c95 0x66c03e87d102b2 0x3b7446e4ef9833e 0x3bee0b4851a9dbb)) (q (w 0x2d546158e451309 0xf1464089330786 0x130c5f54c2b984e 0x36d2722c3c516aa) (w 0xb2a005c00b000e 0x312c3a54db585c6 0x201c0a388809dfb 0xa2c3be812e9dff)))) (q (q (q (w 0x3c06018820c8efb 0x203a555c5d91555 0x2bf2781cae111f6 0x8a42be4f058bb2) (w 0x7542ea42038406 0x25a64b482788453 0x102783ca5b1185 0x6bc6e14041845e)) (q (w 0x8be1768cf4835f 0x2882096c5470259 0x15946214a218a86 0x2eee2b38bba9887) (w 0x1ac2502c1d11409 0xe8c73f46b18ace 0x14161cc850499eb 0x33ba6d5c5471b55))) (q (q (w 0x76c12a4cef9126 0x9560e78a9483b7 0x6ba0a5c54b0295 0x150c6d141af818e) (w 0x28162b48a04952b 0x3a3a580c3671601 0x9843764da3852e 0x39fe1d483ec9b87)) (q (w 0x1ef26e8cdd1105d 0x1ae2747c7dd09f6 0x201a784c07d0516 0x3472785c8810a52) (w 0x288c4484f0d80fa 0x3c3e0a78d209447 0x205a662c0011989 0x22243fc88331dde)))))))))) (q (q (q (q (q (w 0x118c3844eef916e 0x2ede1d48bb69e23 0x1d3a789c7130765 0x176476484591c92) (w 0x161c6c5812f0c02 0x362e2308f10825f 0x2c82724cf0b145d 0x2dcc42b4f11894a)) (q (w 0x3c561f7806090af 0x356c6b782251855 0x117c4a14c2b9902 0x20c46e587c1104e) (w 0x14a4787494381ce 0x208c41887ff1056 0x20ca787c8331903 0x30341d349439286))) (q (q (w 0x3c5e29488a0981b 0x22044038f0d0f91 0x254e4a988309e1b 0x20aa776ceed104d) (w 0x338278ccdf51bd2 0x4544db4f1b83aa 0x3c7e14482769e3b 0x3c8620481730a3d)) (q (w 0x3bdc18881e90419 0x116453a496392c6 0x3c8e263862a9def 0x1e2792c3671115) (w 0x5a46494f278122 0x41608481049e53 0x32a2084cd71071d 0x295406f4d718122)))) (q (q (q (w 0x3cb60df87f49e57 0x1fe2797c32b067d 0x547634f31837e 0x101c33c4ec783be) (w 0x1c863908a209e67 0x3cd60e781d10c39 0x1fea02fc05f1931 0x75c1c94c998366)) (q (w 0x29e279bc1d903ca 0x2d9c22783a1085a 0x3cee4ee820c9e73 0x25721f3c3e70279) (w 0x15433c4f3d8496 0x11dc6b84f3f80ba 0x3d0e0708e1a9e83 0x2ad2725c4771c95))) (q (q (w 0x312c3774f45822a 0x15241bf80509e8f 0x36cc55d4f499896 0x8ec4b64db38aba) (w 0xa246d980251062 0xf2409f88331046 0x160c2c2859f0706 0x3d2410383c90b02)) (q (w 0x312c2d38f4706fe 0x32346a7883092db 0x26342368833151a 0x1f042a78a5308b2) (w 0x26326d9c5350386 0x36cc4204f47893e 0x15240284db39046 0x169c4b683831b66))))) (q (q (q (q (w 0x26bc3b98d349b67 0x17641c786f90dfa 0x276c3b9c28906ea 0x20bc3ff88311066) (w 0x22e42a987729e93 0x22cc40688b7116a 0x36ca7a4cf490a92 0x367c6354db386fe)) (q (w 0x145424c83c11e97 0x46c276818309de 0x5fa28ac96d1b66 0x14001817d036e) (w 0x22d20bec51506fe 0x20320bfc8310a92 0x1dc443f88b71a42 0x107c0c345158a92))) (q (q (w 0x170415a83f505a6 0x279c36b87171d22 0x1a0c33e86a10d22 0x5240a687ad0f4a) (w 0x348411d85d914b6 0x1ffc411883306d6 0x14d428a8825103a 0x2ae44c6854f0a46)) (q (w 0x10ec28180110c1e 0x153458b4149931e 0x276c70f41878a3e 0x316437b89e70292) (w 0x37c41788330512 0x398c529414982fe 0x24ac0c38e5f0292 0xbb473a80510a92)))) (q (q (q (w 0x5261c1898f02fa 0x61e2038c771575 0xb4e70f85d913e1 0x24ac144818702fe) (w 0x167c2a885491066 0x160c02885850b4a 0x52410383c90b02 0xdfc1c1898f02fa)) (q (w 0xe9c3bf8a688293 0x13b427784990782 0x5260be81490236 0x152c450417d8dde) (w 0xe0c20fcdf71056 0x46c27783c70d43 0x1bda0a4c14902fa 0x19c3f0417d979e))) (q (w 0xe9a3b8c5490382 0x21024b6c98d19aa 0xb4a4f8cab90ee2 0x161c4b689f113b6) (w 0x263c06f8e75105e 0x20cc144817f13ae 0x96d8a92 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,98967590600839),(5,98967590600871),(6,8966099522201434030248),(7,657604719695413264),(18,1094503917570736158),(27,14630510679),(29,16617053857904990317674203731435069449),(32,128103306305670),(39,7343049351103972427222576074965068),(40,14362820694),(47,114363102224523),(49,3166841946425577600608726120151796729356886022),(50,85837127803408787347546131),(51,4464621029226292051993),(57,13651113095330943262770),(58,1012658830855501803807421095942),(60,8671005660219421343883),(61,100949106390483070995275783),(78,113260302041231),(79,963870386419859607),(81,1121528814205796553),(82,1049465171377447046),(83,129207784546474),(97,116560246309013),(98,9187577560622870315189),(102,1121524415823773900),(106,1032498819066746058076244385818),(107,1099011914909573335),(109,86871082917903),(111,15705358563),(115,113260302041103),(120,423368603623170062),(129,118477903405421912725274630),(130,6752197464743073595422),(132,32988570402854),(144,481935743771099215),(145,4169446095850024706065),(150,12322888959833724805134),(151,4103663826486239844900899282249403020452691985),(154,51679865389070),(160,123615100178952994481725446),(164,136901479686239),(165,5301854230),(175,1825580289944514897476308764278790),(186,990912328102273183),(190,794824004221448784414855618602),(191,1053959971152937055),(192,1089990964712218714),(193,133605361377415),(195,8670956116774760267930),(199,121508719665298),(200,118210789040295),(203,963857737203286040),(212,968388282987102367),(215,85222285762590),(216,990912328638914711),(228,80273610948643),(233,91819019944070),(234,94018043199622),(235,98416089710726),(236,124804368777350),(237,111234457600773039487164461),(238,1288079526509109279),(239,14905419600110310195234),(240,92918531571846),(241,95117554827398),(242,99515601338502),(246,194621209362531),(255,10847144912192706764806),(257,1040455771018895529),(258,71637378225854510466957447),(260,100066833784966),(261,126456052383911),(262,126455112851590),(271,127243279689435022388150280),(275,1121528812326559913),(276,8670987639219748421766),(279,711652309847171095),(281,1360119526280503334),(287,10994736881380184383498),(291,102266125508746),(298,2028404386284037923462673126735878),(300,463922442357047310),(302,1058466322915647630),(303,12685099164),(335,16107577488),(336,968389382633021643),(345,11289668611578937106450),(346,11289920813158069854226),(347,11289920815357093109778),(351,1099011913835569335),(354,51680737886233),(355,1089973376620331187),(356,1089971177462849682),(357,1089973376486105234),(361,4169446102999669104688),(363,208928684867637),(366,126034796609696959604080660),(368,72846340956976084891861126),(371,7674777888648294695046),(373,932325396946477086),(383,136905573720243),(385,837771247530205330),(386,247607957051781775102520213519),(406,4169387529811737624590),(407,2434136757675242939008448914014232),(409,1121521114201645228),(414,136351858475160),(415,21475295249),(423,544759813427198308464242081834),(429,4243233078744483151910),(436,1414162722278776874),(440,12617969311018801094687),(445,9150422813659485626426),(446,9150548930945954291766),(457,1117026313418735794),(463,129207314784410),(473,12027664488512367419398),(474,12027736552154121953286),(475,6775131975356348764950071230414920),(478,1085481323139809415),(481,1117024664621293736),(496,7600896314770914394139),(499,7416487435122425118868),(506,12175256455500821782538),(507,12175328513094859710474),(508,12175328519691929477130),(521,8634062630277010899082),(523,36574286111353832382849049),(527,119860593147999),(539,1058470170803495050),(540,134704335896755),(544,117660227911766),(545,7018540731792951807262755962609738),(562,8855274911783164182555),(565,579421832554398342737652990090),(573,14228791441),(585,12470404365078758055954),(586,12470512451469814947858),(587,12470512453668838203410),(590,968389932053233811),(607,1085496717980573866),(610,1049465171444646094),(612,119861130018911),(618,9187577560622870315190),(621,5571340079414804471822),(624,4243016879569727856662),(629,968389381894381715),(634,1094503367748239538),(635,132505178193935),(636,120410684915915),(640,297135835857880420980431011864),(642,247616723276773655335487995922),(650,594275903251223330404497588255),(663,247616118703174372530829410332),(668,121510733349021),(672,36574249204354882658869273),(682,194620672491619),(683,194621209395299),(684,1288077325875011610),(686,16242262243),(687,16242229475),(688,837771247731761298),(703,1044962122311188519),(712,1896143544348737592),(715,981901280959627419),(716,13282160193960348811304),(717,1094498968963309715),(718,13282196226605859799080),(723,117661570097247),(726,1085494518957547689),(728,14765629643),(729,74962293200719307437859016),(750,202317723697256),(755,1441238752646594590),(756,14905473674646081077292),(759,1058458625931436205),(760,9187564032779745624237),(781,1878064824006098994),(784,134705611301043),(794,549957784193497929607120731413282958934050),(799,13724918087124272185396),(815,1121530463808970936),(817,136904768422005),(826,3539038),(827,14351864145614343323654),(828,8486466158039661658246),(829,14499438098204019736582),(830,14647012050793696149510),(831,14315123789751604543522),(832,2312442300355490579888528234397714),(833,14942159955973048975366),(834,15089733908562725388294),(835,15089887040847405711394),(836,36574249222369283047620663),(837,3449143),(838,4464621031976144953392),(839,3514655),(840,3547451),(841,279806791112572900514021892156),(842,3481873),(843,702640710801121296),(845,3449113),(846,3468177057934546747406),(847,3416349),(848,119860593352799),(849,157787167096892),(853,7416487436222070923322),(854,3547423),(855,481936841202163762),(856,277331515939561726010775109666),(857,14794739135668052885538),(858,3187043),(859,2069053383902744706177133699153926),(860,3947873480190300733454),(861,3186987),(863,14647165200672710262850),(864,3285347),(867,51681006338090),(868,117570471193471488694116358),(870,3837386676579804250126),(871,1094498968695120058),(872,3547439),(873,3186995),(876,3318087),(877,9150269640692338049046),(878,132506990542897),(879,3121473),(880,1089970077414260850),(882,3547447),(883,927821796849270862),(884,265743167696117786),(885,423371354281492506),(886,98967590625448),(887,119861130223711),(888,232760536037143348928926007322),(889,208923114831932),(890,80273610948675),(895,19260702768),(896,508963937866457105),(897,3318091),(898,2028448957264014187361744988487686),(899,3318099),(900,14942313105852063088706),(901,80273610948709),(902,15052993570294320398402),(904,711649014735487006),(906,1062978719843827884),(908,1035908187906162790),(909,1089951383434608754),(911,13614120508748389236750),(912,12802522322347705884742),(913,3481935),(914,3514703),(916,837768498281513018),(917,3187027),(918,1089992620489990290),(919,1080944184179867760),(921,702641815480746012),(922,1058472916629209118),(923,282280555275775397087943393298),(924,3449175),(925,3514711),(926,122407096840658888262115343),(927,2842945),(928,2842911),(930,3514715),(932,3468258128225397555214),(933,1116972981198831736),(934,1058466323049701515),(935,1053922586415644778),(936,1090000867430719627),(939,34156139369264188121284678),(941,3449191),(942,31133455732197912253612054),(945,810742502202261534),(948,3023211),(949,3984978645767281836046),(950,3481963),(952,391236507217221070290059714608),(953,9186987514296034672669),(954,122408203798455938494070850),(956,1085496168627437740),(957,36574175493949131160223792),(958,508963938806390801),(959,1679563),(961,1360145915297710094),(962,35063091988392191936053318),(963,3449203),(967,2434178864865653283477311055216692),(969,1089956879851757596),(971,4464634542775094444088),(972,175929444204561),(973,1085496166949920910),(975,1121528814071316649),(976,1121514518809747640),(977,74962293200719307437867208),(979,508965588073939004),(980,1414180314733232157),(983,4464621029226762076208),(984,3383667),(985,3121246),(986,3440734),(987,3473502),(988,3481969),(989,4464634545524142047326),(994,98968060395688),(1010,684627416971264024),(1025,175925820325917),(1039,1441218405171699737),(1053,819735405792378934),(1055,837749804301860922),(1056,837756402579759239),(1058,8633787858466026315806),(1060,963869287847886934),(1062,981864992377716826),(1063,9003105606939157643476),(1065,1085489020191482032),(1067,284383374390356128959444418741978210379772631227629602),(1069,2454431560583041301546289728946210),(1071,508966136889966640),(1073,264947581521495545444095442958),(1138,133605361377478),(1139,196819561537603),(1140,196819561537571),(1141,113813011112078),(1142,1612398074985767010),(1143,3383655),(1144,3383583),(1145,2629919),(1146,1445707159513022486),(1147,8707921672962785788108),(1148,19260735536),(1149,1288079525166702614),(1150,770202407363797126),(1151,1058459725644046478),(1152,3547457),(1153,25568935984),(1154,3449209),(1155,16616688732437931716369072554770653190),(1156,1445722008624889912),(1157,544999333566021680),(1158,1094503917638443206),(1159,3383599),(1160,13872496542763753201752),(1161,3506270),(1162,423388398255071261),(1163,73450914556265487358607560),(1164,51679127060494),(1165,3383390),(1166,4464634545523806421080),(1167,1117021357562339383),(1168,36574286196931022469922886),(1169,3383611),(1170,594245071879327059109264850984),(1171,544998783139381304),(1172,3481959),(1173,12281397278),(1174,1855549574715605048),(1175,963856642188427294),(1176,1058466873409683663),(1177,9150666051479267770566),(1178,1094495670428688586),(1179,118211460325511),(1180,544997684567400504),(1181,116562259992721),(1182,1360130521396756497),(1183,1360143716006101034),(1184,9039999100585275711690),(1185,72544183180948034976612382),(1186,21475762232),(1187,75264229273503114548084790),(1188,1080949679992578107),(1189,114363101986887),(1190,118210788794503),(1191,120410483556552),(1192,1360145915297792014),(1193,91282533294887394091450382),(1194,111225640025567413313937456),(1195,1094477525801844870),(1196,8043712770668483002454),(1197,113812742217870),(1198,282280554095039643588122443794),(1199,1396182408629731366),(1200,175925820325936),(1201,41211037641586626498634706350299594886),(1202,118211527385238),(1203,118211795402899),(1204,3468204081731334258702),(1205,131955691208861),(1206,22655951786595334092188915083770110012189974388795),(1207,117570471175457090184601610),(1208,3468204079532310970382),(1209,963850593868234838),(1210,3121523),(1211,508965587872096273),(1212,990912328639307915),(1213,3383643),(1214,3416379),(1215,2580767),(1216,3121499),(1217,121510733422799),(1218,1040449725382910154),(1219,1094503917571063974),(1220,3481903),(1221,34156102421709203056230414),(1222,14228791503),(1223,117661569892447),(1224,1094503917638443174),(1225,3383607),(1226,544999332492312632),(1227,247725470517501974),(1228,252231818924048406),(1229,1414228693312036890),(1230,1292563883072208918),(1231,2810143),(1232,3088727),(1233,995415378779332754),(1234,1116992773615460380),(1235,6308724784),(1236,132506722140336),(1237,207261163372558),(1238,1117010367546572857),(1239,3416445),(1240,14315123807345938333762),(1241,990912328437547147),(1242,990912324880752787),(1243,120410952876179),(1244,1094504467595583658),(1245,32988570370062),(1246,927841589400092687),(1247,3416411),(1248,968388282987126926),(1249,2744607),(1250,9187528005075795230806),(1251,8486484121853924925523),(1252,6308626461),(1253,1035930179346415677),(1254,1089973374874959933),(1255,128653330300989),(1256,1117012564959494239),(1257,13208413754460270542886),(1258,1117005967889727583),(1259,1117010365936238687),(1260,3468240113826888073230),(1261,8929278060856559296542),(1262,132505111175335),(1263,8486340030308973068315),(1264,282270278373146871828672757766),(1265,129206173802669),(1266,131957301846188),(1267,3383659),(1268,1040445877024571527),(1269,1414189110826082330),(1270,463901551635865614),(1271,175929981067281),(1273,101716705247376),(1274,63778922659896),(1275,63777848918072),(1276,63777848885277),(1277,1035947773277192231),(1278,3121515),(1279,3984978658963636174908),(1280,1670897591410032720),(1281,27649343544),(1282,4464639043075850993704),(1283,2028404384168011861222355525255174),(1284,264949393987766173110248816646),(1285,117581244339748101828427814),(1286,1116979576859156510),(1287,3416435),(1288,21475229725),(1289,32988570402830),(1290,32438814588942),(1291,1085494517682217105),(1292,4169446096401391386672),(1293,936862532081139847),(1294,1396217599444312114),(1295,1666398390298755122),(1296,12322906976431257542726),(1297,1540348726613663766),(1298,136349642858551),(1299,32439351459866),(1300,1117021362931564587),(1301,990912328639144095),(1302,132505379938511),(1303,1711434386572542012),(1304,1612345298024710199),(1305,31133455732197912253710374),(1306,129207784136843),(1307,1058466322848465038),(1308,129207784038539),(1309,175929981067312),(1310,4243016880121228533786),(1311,986406529451647123),(1312,270246217567641622),(1313,990912328639144083),(1314,32988167544846),(1315,3416427),(1316,1103514963975757970),(1317,1121528814205788361),(1318,492728548786953075409384194062),(1319,562165746292053944971454513336003915743298),(1320,114363102445583),(1321,16175038671),(1322,1058466323049865370),(1323,16107307057),(1324,13872496536164938219545),(1325,1711429987989159996),(1326,1657386792460615728),(1327,508965588073840688),(1328,118211393167510),(1329,968387733030002838),(1330,1094495120404332698),(1331,1040449725315760270),(1333,114363102093451),(1334,968390482010407111),(1335,14832853192),(1336,129207314825421),(1337,968388282987135177),(1338,936862535503691847),(1339,120410617782426),(1340,9150670557827942711496),(1341,968389382498336903),(1342,995413728840712327),(1343,136905439903956),(1344,114363102478495),(1345,3837386676579871416342),(1346,136904701452405),(1347,175925551767569),(1348,16711614569),(1349,16710967353),(1350,1121530463741853896),(1351,1080993118353498314),(1352,233649442471950),(1353,132505044336838),(1354,12765628834750780792858),(1355,1117012568180719711),(1356,16174973137),(1357,981897980679020598),(1358,981897978665754648),(1359,119861130412127),(1360,1053959974374162527),(1361,963883579619401744),(1362,1080981572138434655),(1363,1089984367642452046),(1364,3209985700644520189978),(1365,8929278040516533821549),(1366,121506236194840),(1367,1035911480870232088),(1368,1558295504352436253),(1369,1080983771698561119),(1370,133605361377430),(1371,133605831188693),(1372,1094498968963555482),(1373,1058466322915647686),(1374,16712106153),(1375,819734300642762767),(1376,1288077324264357913),(1377,1094498968359362743),(1378,104576031414278396255133725),(1379,423388948615282714),(1380,1089950282781990928),(1381,127007620407462),(1382,1099011915513651410),(1383,8634067138824709456076),(1384,28411823044005510452002830),(1385,21475295261),(1386,262471398731836522570574807046),(1387,1085496168627806416),(1388,1630365194696540234),(1389,1121528813870252208),(1390,113650834045464184061886489),(1391,1288072926217846801),(1392,10551960980964509982742),(1393,64987548258139110620332170),(1394,1040449725517127830),(1395,172627285393434),(1396,1657391190910009385),(1397,1099011914909311159),(1398,133604756594739),(1399,51679127093270),(1400,423381797762678801),(1401,423371352402214929),(1402,8486321992267675230262),(1403,1085494518957400233),(1404,423388396711567382),(1405,3407966),(1406,63778922938460),(1407,1802321),(1408,486439341250773040),(1409,1121530463809020113),(1410,1288077325875011598),(1411,423370803921633306),(1412,423371354281426970),(1413,29058596893),(1414,423369154989801494),(1415,4464535452035131523097),(1416,1121529913113469112),(1417,711652863361761414),(1418,14430126215),(1419,114363102478471),(1420,968389382498762887),(1421,12765628834200219279389),(1422,132505044336775),(1423,1950088878576943126),(1424,1035946125889749192),(1425,8486466158589753508040),(1426,1414162721943052317),(1427,1941709),(1428,15906537672),(1429,13208413754460270772294),(1430,129207784259659),(1431,136904701657257),(1432,9187577560622870356153),(1433,1288079525166702606),(1434,1121529913046130869),(1435,4280153591239116816432),(1436,13208386729564038815782),(1437,8560329705974331457736),(1438,1040455772629557383),(1439,1094505016009056456),(1440,136905574195431),(1441,936862535235461255),(1442,113260167282749),(1443,8671005660219757420744),(1444,208923651702844),(1445,12618090908207934595091),(1446,109416789780668749611425866),(1447,1117026313418997970),(1448,7302553858654636807934968194465862),(1449,1058466323251216591),(1450,127008023134415),(1451,1121528814205984976),(1452,544999332492058649),(1453,29922832695026112912244742),(1454,175929444196377),(1455,8486488679886492393677),(1456,1950141655537868850),(1457,133605831123122),(1458,70730683825120790760251596),(1459,8634058125577939419334),(1460,1657386792527724561),(1461,1085496168627699916),(1462,120960977617055),(1463,1032515441575013017177448480794),(1464,1842027227269890082),(1465,279807395206457740615961870370),(1466,1121529914053157077),(1467,508963937866702896),(1468,299615645683329272013247643682),(1469,1914091971287842864),(1470,208914457788445),(1471,66526762164272),(1472,13208332681419566997559),(1473,121510666248348),(1474,255036806729867552986304290833),(1475,8892393607397393498168),(1476,12507189738243388162054),(1477,1053929181807484958),(1478,127006881423399),(1479,145657470096019569166547312004427082432546),(1480,9187564044875917402320),(1481,120960977158227),(1482,990912328639324365),(1483,133605361377485),(1484,229264616816700),(1485,63777983397948),(1486,522476936577351709),(1487,6308724792),(1488,7933045807683017572498),(1489,14942159955973921456143),(1490,255045873673483131460744527882),(1491,4746653365566915466453483746058440),(1492,940939013525358918276846411805),(1493,63779258466364),(1494,63777848819741),(1495,9187573052623585460403),(1496,1080993118353596618),(1497,8966198612941531087050),(1498,1080993118353457354),(1499,14428987415),(1500,1058466873409249419),(1501,277331515939597768003812868140),(1502,2271889873848535090615370251567138),(1503,8670960626971927077021),(1504,114363101405199),(1505,14430027935),(1506,544998782736498744),(1507,1058466322848104590),(1508,1121528813870096557),(1509,544999332492304409),(1510,136905573720215),(1512,120960976576587),(1513,8855495625552529318092),(1514,14429634643),(1515,16711614581),(1516,1711543796972093499),(1517,6308716592),(1518,508963937866678320),(1519,797203662216323101),(1520,13208337187767973437495),(1521,118211594150041),(1522,1711431637659377756),(1523,14429085767),(1524,522467590057222173),(1525,1089990971021230278),(1526,14430126239),(1527,1121523315976626377),(1528,132506990485703),(1529,132506990485680),(1530,21476286520),(1531,127008022667399),(1532,9150679564477508780242),(1533,1094504467595583690),(1534,118210789040281),(1535,122105972343534686665277474),(1536,1378133375638200343),(1537,916177787583101432530488442964),(1538,1085496717980950733),(1539,6775141880085588885621298107613254),(1540,1630361895557636173),(1541,13318999609771288756258),(1542,1040449725651370188),(1543,14020070494803673833564),(1544,8966104026352293486731),(1545,1058466873409495179),(1546,127008761258150),(1547,73450951463264434129682638),(1548,127008022642823),(1549,968390481809039495),(1550,27649310768),(1551,8929215044004330766538),(1552,1288108114348269599),(1553,777500098112323837167787278395),(1554,1441218408795824169),(1555,9150666051479267508390),(1556,63144820470472317848695823777978089506),(1557,74962330121229603585056975),(1558,132506856513737),(1559,14429085719),(1560,1666466566462398514),(1561,1414224295265525810),(1562,127008022716551),(1563,118210788843655),(1564,118210990096519),(1565,1044962122311057576),(1566,136905573474455),(1567,21476352177),(1568,12765664862997775114269),(1569,297137347494716228791800496162),(1570,1085496717980852429),(1571,1121528814004502732),(1572,8670987640872774353051),(1573,127008022913159),(1574,136905439903965),(1575,1121529364297343197),(1576,136905439977673),(1577,8486497687635368706248),(1578,1085496718383546573),(1579,21475319864),(1580,21475319856),(1581,828762947891413043),(1582,136905439715529),(1583,522480785271013458),(1584,1612416773058781222),(1585,13208990287230585585702),(1586,136905506611381),(1587,136904768413865),(1588,97318256050320),(1589,9187568551774012473544),(1590,129758144053347),(1591,1121523866068074678),(1592,6308691985),(1593,8892393620597372199057),(1594,12416606363),(1595,986403230916870298),(1596,21475827765),(1597,1121528812259319953),(1598,73148867582310617599099087),(1599,1085497818096500936),(1600,70730204065628346664230942),(1601,136351656902713),(1602,1058462474557808840),(1603,1058470170803519626),(1604,136903493353653),(1605,134704336044232),(1606,1103511116020621519),(1607,1121523866068074649),(1608,15089945614031377539106),(1609,986399382491603098),(1610,1666395090622799925),(1611,1089990971021189321),(1612,1089958531535093784),(1613,1058470171206344843),(1614,1040445877025063113),(1615,1693419988063158360),(1616,13208413748962376736809),(1617,282280554205729115229634494482),(1618,1085481323139948679),(1619,114363102478351),(1620,1058460275534053515),(1621,133605092679827),(1622,1121529913046376658),(1623,1121529913046393045),(1624,1094495119531794579),(1625,1085496168627699915),(1626,1058460275534569670),(1627,9187564044874373759177),(1628,9187564044874642219212),(1629,1085485721589465289),(1630,133605092409491),(1631,1094503367748329685),(1632,10551947485560669921311),(1633,121510196502728),(1634,1338782651207984607975840436797446),(1635,134156727894067),(1636,1085496167017054313),(1637,4243021385370190667798),(1638,1044962121035997319),(1639,127008023109779),(1640,136904701190297),(1641,130306356682952),(1642,936862535436583047),(1643,1094492920844198035),(1644,118211594543305),(1645,1094495120404373705),(1646,134705007132872),(1647,1950089428668301334),(1648,1080993118353195178),(1649,104575551798932480008347677),(1650,74962367014719950362837190),(1651,9150688574425945243852),(1652,116009685147786),(1653,118211392749703),(1654,51681006321693),(1655,539769060099315557196938428422),(1656,175925820260381),(1657,1094503917571096746),(1658,136905372541104),(1659,1711427238203187229),(1660,9150675058121249792105),(1661,486439341250707485),(1662,1657386790648651824),(1663,1445717609974202416),(1664,1747451634491203618),(1665,122407096840658888262115334),(1666,14832697501),(1667,13960282269),(1668,175925820301337),(1669,1819509228529131554),(1670,819754099772031030),(1671,995408229805039670),(1672,1099011913835307155),(1673,120960977551507),(1674,544997684231733304),(1675,601707171482019217629267410998),(1676,1121529913046163637),(1677,1414189112973811741),(1678,1288079523287638030),(1679,1040448076048335047),(1681,9150639029324163661929),(1682,968388282986668167),(1683,86871888076830),(1684,7896026205551489368087),(1685,1085481323207401670),(1686,1116991675178483832),(1687,118210788909194),(1688,1396172513092231190),(1689,13355929156955920539687),(1690,128452537784662598779461730),(1691,463900999866785806),(1692,58827831648270),(1693,2176963526166969524246),(1694,98416425255046),(1695,986402131404865678),(1696,1089988765688963158),(1697,8966135548799832473746),(1698,2176963519569899757590),(1699,1094498968963571890),(1700,1094498968963571893),(1701,16616688737389691836617105506075492358),(1702,73450582456316567458594962),(1703,508965587134144529),(1704,247724370334785558),(1705,1040455772025569414),(1706,1630427866859126826),(1707,4243021385370123313174),(1708,131957301944492),(1709,1040455773166624934),(1710,1040449725651321031),(1711,8523413693780991590534),(1712,1058470171944542378),(1713,13355924648408021327914),(1714,13651113095330943262802),(1715,11031603344631304355874),(1716,508936997012971542),(1717,51680268075046),(1718,11437499272096421175334),(1719,127008023109782),(1720,1058460275534078091),(1721,1094498968359288949),(1722,837749804301860925),(1723,128107534688406),(1724,133605831123152),(1725,11584825526706189508647),(1726,916182623249445861704679702567),(1727,8744666513181148037259),(1728,127008760782983),(1729,1693419988063158328),(1730,21475319825),(1731,8855491099957635448846),(1732,599229175598864247485581377675),(1733,122407908650548009959440401),(1734,1089992620221554834),(1735,1121528813870399654),(1736,166037463367722),(1737,391843407372533785),(1738,1657391190910009447),(1739,132506722099376),(1740,8892141388778314014750),(1741,1121528814205984944),(1742,7490215850328657715346),(1743,16175038676),(1744,1085496717980688557),(1745,1121528812594897041),(1746,132505379938449),(1747,599232500292500700848365093064),(1748,13651113095330339184727),(1749,1288077327485624345),(1750,1630362445917470779),(1751,995415928602190022),(1752,124806650757288),(1754,1103514962096447634),(1755,134706416476340),(1756,8929151952371149840465),(1757,1090003059340124272),(1758,1116992770998689846),(1759,75264672265609850461593800),(1760,13872496542763753201720),(1761,130304208887976),(1762,13577853039091116277777),(1763,136903225057464),(1764,7932924197298468274200),(1765,1080950781651591198),(1766,544998783139414076),(1767,73448811005867911578877978),(1768,8486430102296889712670),(1769,1094501713648107550),(1770,1040418382992457758),(1771,136905573703833),(1772,1094495120404078731),(1773,87421375152144),(1774,114363102445727),(1775,1040445877025054879),(1776,8154447287109476278473),(1777,13651694059682874056786),(1778,927840490828922958),(1779,1035941176207327271),(1780,981870484633411611),(1781,86446239585475346231975950),(1782,9187564043226314096808),(1783,8633913959255793655859),(1784,963853886832238615),(1785,1053944579600334891),(1786,711654509138894875),(1788,6862891406993494630427),(1789,7896044219949998620695),(1790,963870386016215063),(1791,8486186851288941322263),(1792,481935191867383825),(1793,1035926881885814886),(1794,1117019163639873575),(1795,1085495067438088337),(1796,1094502817254269129),(1797,1094495120404390089),(1798,1094502817254269082),(1799,11437373169657520111647),(1800,411077715929231053555777610326019267510278),(1801,1062978718232961163),(1802,21475762236),(1803,175925887426585),(1804,11437247068317056942099),(1805,1288081175776321558),(1806,423369153378959377),(1808,118211594313875),(1809,708163967980767367966510137403),(1810,963857187447382031),(1811,8707921672962383143112),(1812,8670987648569691422859),(1813,43434736173073),(1814,91284894117785883143143462),(1815,1116992772810154000),(1816,50180425894264476946820392258879422498),(1817,963856641651556376),(1818,931042135182631542382517485616),(1819,1441288232415395900),(1820,1094495670428459155),(1821,1040445877024596103),(1822,1914089222441812010),(1823,1058466873409659027),(1824,1094495119531524243),(1825,113813010571345),(1826,9039994594235728453839),(1827,1058466322915647623),(1828,940900323176949429703350386746),(1829,1085487920612253835),(1830,129206173704365),(1831,1085496717511090311),(1832,9150404802559846350878),(1833,86447051251231686191079479),(1834,131951865233469),(1835,8855419025868774957083),(1836,1085496716705767594),(1837,7505328435577908255056601729613842),(1838,1085496717511073962),(1839,1058463573800632415),(1840,10994736881380184383515),(1842,75264524655622965469823183),(1843,16174932061),(1844,1121523862443753616),(1845,1657386792259280913),(1846,117658415185936),(1847,8966135553199758000274),(1848,1053962165746786371),(1849,1121529914053157073),(1850,1035948325181448397),(1851,6308716561),(1852,264946977058585738129508089873),(1853,19260702749),(1854,14765686991),(1855,1044949476249239623),(1856,4243174508307478405146),(1857,136905372786805),(1858,62266542610603331790561302),(1859,7584071739),(1860,806196014372839450),(1861,891425031574052344718489354278),(1862,8043708243427744768027),(1863,9150269686874108518416),(1864,1414189110893436978),(1865,51683153895455),(1866,8892294512816187121750),(1867,52174511276858908223245567086349860904),(1868,7584071736),(1869,53175488790292735857097501167413706792),(1870,11142108172536653242382),(1871,7584071740),(1872,936862535235256395),(1873,136905372786872),(1874,8043744286519219970071),(1875,4243233078744483184682),(1876,1010267275345448851108805279782),(1877,487304290122605574901487157182466651111458),(1878,931039112868096016611281748041),(1879,1932094270001618958),(1880,175937967849528),(1881,134702188298408),(1882,136349911810109),(1883,8707655931444491026493),(1884,6863008500583537827867),(1885,100065222246449),(1886,122406174435901208373977103),(1887,66528037552183),(1888,1612413468081176614),(1889,136905506594969),(1890,13208332681419566997542),(1891,16616688715104353277841031299877453839),(1892,1080992567254687822),(1893,64684505060910222651138134),(1894,1117005969499996217),(1895,539769061058762446553242501160),(1896,936862535504150543),(1897,13208386729564038815799),(1898,931005871798913197877985361976),(1899,931005871798895159290219675704),(1900,9150269673679834308631),(1901,94909827478771122207686776),(1902,94909827478753528142594168),(1903,1080992565912535083),(1904,594281947880267345508280958990),(1905,927843788423381007),(1906,963849490866495503),(1907,6862891436128740794384),(1908,8670956114573656211590),(1909,1094503917571096749),(1910,708163969013848120577982390350),(1911,5801363422547628973613459480379486),(1912,114856808354500720858873916),(1913,8670987648569691291786),(1914,8671005666816961405067),(1915,932356183070220359),(1916,86446239720610825192595478),(1917,8117553796212875042955),(1918,74961924180243597642252408),(1919,8043618171433854951451),(1920,126457193234599),(1921,86446239585475346231975958),(1922,522479686363365468),(1923,114856808282388700995469372),(1924,34156102277593463345332241),(1925,981886983817895994),(1926,86446239720617425618026527),(1927,72544183234991230505156638),(1928,8966153568148090634440),(1929,15052930516600733884422),(1930,6272586617478584557643),(1931,981897974706192413),(1932,981871590654828571),(1933,72544220164500477556375686),(1934,120410953146515),(1935,166033839439910),(1936,990912328437588107),(1937,1094496219781808306),(1938,133053390143549),(1939,8671005660219421368459),(1940,986399382491603083),(1941,8486524711432424644762),(1942,1035914235689615384),(1943,175929980821521),(1944,1080950231963402264),(1945,71032878391039350438740102),(1946,203417369329699),(1947,1117026308049682566),(1948,614091105900292572028834799814),(1949,1085493967993495686),(1950,2312442299146564760276648040136722),(1951,8486466158036507517062),(1952,1085496716705276043),(1953,1288112512864739359),(1954,1094495120404177043),(1955,1094495120135954639),(1956,5050919226832463348665735942733919),(1957,9187568546275783246024)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568061,get4 s2568061 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568061 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16042a8858505a5 0x25b410383c90b06 0x263c0a488330512 0x5fc02885491256) (w 0x27a43d1496d8706 0x2c7423983bd07f6 0xe0c0a4898f12da 0x18041f78e4292db)) (q (w 0x16042a885850b86 0x15243b8882f1b02 0x20ca015c02b0052 0x1ffc29a802b14a6) (w 0x291c37b877719e2 0xa1c4a986cb121e 0x25b403780930f82 0x275c4c7817f0476))) (q (q (w 0x152449583830292 0x16145bb402b80a2 0x81c1e481498b02 0xa24498849f0abe) (w 0x20cc22c8983131a 0x101c7798b1d162e 0x1442a4892b0056 0xae1c1898f0006)) (q (w 0x134626884d30f09 0xaa269c31313ed 0xfec58b402b86fe 0x46c67546cb88ce) (w 0x306a3c2c02b0ee3 0x25b658a84ef0932 0x27c6417854b1149 0x3b844538d4f10f9)))) (q (q (q (w 0x39c52b854b1b0e 0x153c22c847b1286 0x1e144b68533074a 0x22a23c2c02b0236) (w 0x1e124a1c8330a96 0x1fb23c2c38306fe 0x367a534c7e10a96 0x46c4b68533074a)) (q (w 0x25b23c2c7850056 0x312258ec4a514e2 0x157c4b6839f0802 0xac08d8785163a) (w 0x2c764c68b168f0b 0xac625837f0f09 0x20ba3c2c6ef0057 0x107a5bbc8bf0a8a))) (q (q (w 0x1e1408d802b19d6 0x22fc2a188a48057 0xae1c1802a8f0b 0x2f3e46185431151) (w 0x60260dc5430fa1 0x262a0c0caa70a86 0xd9c748498b86ce 0x34864fc88069893)) (q (w 0x361e4bc849f1cf9 0x19e4291806f1315 0x1c4414484091b0e 0x1442a4892b1066) (w 0x166c015817f06fe 0x19e62d3838301be 0x7640d784ab14a9 0xdfc0288ef30a92))))) (q (q (q (q (w 0x1a3441741af8056 0x275c2a4892b1066 0x29432e805114ae 0x25c01589831576) (w 0x147c2e9861f0bae 0x3bd479380570a42 0x3ccc0d78f3f06fe 0x6be33c84070056)) (q (w 0x1aac332836709a5 0x258c55d809b014a 0x260c1c18b470c62 0x2d4c290862b0a46) (w 0x76416084ab1a26 0xac799837f1de6 0x134e0d78679080e 0x15241898b011255))) (q (q (w 0x8340288a570622 0x148c2eb85f703ce 0x148428f85d30c4a 0xdfc77a8f2700ae) (w 0x39d40d784d31e7e 0x19e40158f33080e 0xc2c31741af8b4e 0x129427684a509a7)) (q (w 0x1c442a586e68cf3 0x2ae43328b4e8d1b 0x27da355c4a51c1a 0x339a4c5cd2106ce) (w 0xc1c2e9862b0f42 0x146429883a70616 0x13b40ec840d1bb2 0x19e406f8a711956)))) (q (q (q (w 0x6be01581af094a 0x19e638885451099 0x339e46185451065 0x22043e88de91e11) (w 0x113a6c3c5451182 0x16422a4db3931a 0x387e24d8e7c9bef 0x390e3f885450fc1)) (q (w 0x46420f8e1f09a5 0x36ca70fc1af0dde 0x2f726d9c49b09ce 0x2744731c5870656) (w 0x11644c682890c82 0x36cc185854f0c56 0x2ddc70f80df0816 0xac08a8679083e))) (q (q (w 0x4640888e4319ce 0x36ca70fc1af0dde 0x3b864c684e71bee 0x19e420f8e1f156e) (w 0x1bbc08c802b022a 0x71a269c4d3035e 0x131c4c68d711a0e 0x13a41dc830b0c56)) (q (w 0x134c06f840b1b66 0x45433c841f1c3e 0x1bbc08c81110056 0x126c77044d3835e) (w 0x387e3208a8c9b67 0x208c6e58df50d71 0x339c6c3882b1062 0x361e2a288808d73)))))) (q (q (q (q (q (w 0x24435c8c8106ce 0x341c229837f00de 0x19e424d83a707fe 0x29840158ce71956) (w 0x13b40d786ef09a6 0x134c65586791936 0x1ae601581af0dde 0x2634640c49b09d9)) (q (w 0x174c59f84ec9dc3 0x1ae406f840b00be 0x29840158cab0cf2 0x6bc37784d31dc2) (w 0x1a5c3e444d38706 0x1a8234bc38d0f32 0x1c420d7c1af09a6 0x20ba269c9730a92))) (q (q (w 0x24e235cc8b30a92 0x152441946ef8bb2 0xcac3774b3f916e 0x13643d88d649deb) (w 0x134448889210f2a 0x161c41a89db141a 0xb4a268c9d70a92 0xb4e14489d70b0e)) (q (w 0xd9c62c853502f9 0x276c11d82d31e92 0x14414485491256 0x1ae426481af06fe) (w 0x157c63e817f167e 0x5f64c784c9035e 0xb4e00481791b11 0x13b2268c4d102fd)))) (q (q (q (w 0x359224eca61093a 0x23bc3d88b2b17ce 0x35d226cc5530f4a 0x18cc26c866f06fe) (w 0xac3a7872f0bb2 0xa8615085189223 0x24862a7898d0932 0x248429a87730e65)) (q (w 0x1a342a989110e96 0x1c6c38c872f0e9e 0x3c740be81af0056 0x3bd45bb473382fa) (w 0x1274233854e8e9f 0x1dce0be841f022a 0x244646085451061 0x1d3c490c1c51559))) (q (q (w 0x119c67384530136 0x127448887730856 0x107c0158679022a 0x27423a7c17d0e66) (w 0x12741d2874f18d6 0x107c33c811514c2 0x5f40d7802b0e66 0x1a3420382288e67)) (q (w 0x6bc2af802b1e3a 0x1f423a7c73302fa 0xff421b47738a8a 0x107c33c8115093a) (w 0x157c01587330e9e 0x29aa21bc17d035e 0x25e428f8499131a 0x1cce21b840902fa))))) (q (q (q (q (w 0x5f44c68a73074d 0x136626c8c0e8e9f 0x14cc21b84090e9d 0x1462399c7330a62) (w 0x152c455474f8806 0x2b644ed855317cf 0x17642fd877713ce 0x20c42a588a693b7)) (q (w 0x2f9e5f388349aeb 0x14643d884891ac9 0x276c2fd83ef0eee 0x35d42ec85870c66) (w 0x126459049db97ce 0x275462e8c6b1b13 0x27c42a7845913b6 0x6bc0be89db9286))) (q (q (w 0x18cc26c4ef58e66 0x1e246f1866089b3 0x154c4a18d35060e 0x27c46ba81af17ce) (w 0x19b44ba8d648f13 0x35dc244878892eb 0x17646268585098a 0x27542988533074e)) (q (w 0x2f9c77a852309b2 0x27c44a18d75035e 0x147a399c73302fa 0x10342af8789946a) (w 0x34d621b8733035e 0x34d24c5c32b1315 0x157c399840d1762 0x1ffa399c437035e)))) (q (q (q (w 0xdd40e0880f0a8a 0xa24731838f1c86 0x11642fd87811202 0x34d62ec85870a9e) (w 0x398c32b82951591 0x27426f1c5870656 0x24446738b771a6a 0x151441a4d358e66)) (q (w 0x148c26c4ef5918a 0x2ddc0be89d11a6a 0x24440d78ef519ce 0xc1c3324d358e66) (w 0x11641d487570b0a 0x130c2a784ed09d2 0x2a3463585d9098e 0x2ddc48885531a6a))) (q (q (w 0x5f420f8c9719ce 0x5f60d787331dea 0x17342338d7f0bed 0x102c64d8a39146a) (w 0x10dc399841f02fa 0x17ea0bec1af0abe 0x35920d7c5bd0ed2 0x372a21bc5d91402)) (q (w 0x1cce673828b0ee6 0x1da61d2842d183d 0x1fb23b9c0670fd9 0x151c4564a018a8e) (w 0x22b264dc8bb183f 0x1dce2a388a50ee6 0x5f269acc5d090d 0x33ec3ff417d8706))))))) (q (q (q (q (q (q (w 0xdfc02885491256 0x148c29a85d704fe 0x294c1d18bf11352 0x10245498b23014a) (w 0x5f4239802b09a6 0x12ac79540a58992 0x248404d4cfb8b36 0x3bcc506879b1316)) (q (w 0x14d4291855f106a 0x18ac06389629243 0xb042558cfb01be 0xac4eb89210b36) (w 0x1442a480a50012 0x294c29883a706fe 0x13240be847316be 0x17b46cc8e68814b))) (q (q (w 0x319467a8cb90b52 0xe9c0528a4b18a2 0x11cc5af8a530a62 0xdfc02885490992) (w 0xee46d740a582fa 0x14cc29883a71976 0x2486052817d14a6 0x19e62748db30cf1)) (q (w 0x258e1bf8d871255 0xee453c84350f45 0x2f342764cfb9e72 0x284a5e6c4c1098e) (w 0x114c304806f04fe 0x2f3465c877f164e 0x11cc488823b19f6 0x24844b1836714a6)))) (q (q (q (w 0x3cda6bfc17d014a 0x32ec64b81150816 0xcac7214d8794c2 0x2404276838d0222) (w 0x19cc1d387ad0982 0x361c53c85d70bd6 0x294c291847313a2 0x2484015896306ce)) (q (w 0x361e6bf817d014a 0x2e0c6d7c1c305cd 0x2bc47e4db38772 0x39642298e438c12) (w 0xe9c3bf8b271e13 0x35fc6c38bcd1b66 0x11cc015892114a6 0x2961c180a502fa))) (q (q (w 0x2d62490c3751329 0x22b43f6880b0c66 0x6dc02885471156 0x307a5acc98f0376) (w 0x2d665ac805109f6 0x263c0dd80511402 0x169e05285a69403 0x100e20181790a3d)) (q (w 0x1e84318898b13a9 0xc2c1838a690c56 0xdfc25284ed0222 0x2f36052841f0b4e) (w 0x27cc1f380c30621 0x2fc41708b6b0bda 0x4440e284ef1aee 0x18cc79d898b155a))))) (q (q (q (q (w 0x2f345f38c5113aa 0x14c429983a702fa 0x148c29a802b0b4e 0xdfc052841f0a9e) (w 0x21f42a188808187 0x30e1c180c2979b 0x107c60fcd891531 0x30c23f85a7014a)) (q (w 0x4642774d7f82fa 0x30c23f83d11afe 0xac0be80a50b4e 0x1024535851e814b) (w 0x14543b5892a8187 0x2cfc2ec837f0512 0x1456144827a82fb 0x5fc1f7806f02f9))) (q (q (w 0xeec55d844f08aa 0x14cc2988535074e 0x263c264854f0a46 0x397c695417d814a) (w 0x14c41d38c2d0776 0x13240be854f0a66 0x32a20bec0a5131e 0x7b402745a7812e)) (q (w 0x362c35f87530e2e 0x1ee47788a5d0a5a 0x164c31d89e7135e 0x265437b86f90dfa) (w 0xa543cc8bc50ef6 0x2a8c19584fb06ea 0x6dc0de87ed1016 0x2a9454f85030376)))) (q (q (q (w 0x3b24550888f1146 0xe0c0be404f8a8e 0x34bc0ec8d5a82fb 0x1640f6c3c5199e) (w 0x26141e2805988aa 0x1afe0be80a50056 0x100c34684a71485 0x21f42a588228807)) (q (w 0x1d3e3a78ace8ed7 0x29a4319837f1315 0x13bc472811117ce 0x14c429a83a7077e) (w 0x27542a785230a66 0xe0c35f817d014a 0x16944728c4c8ef7 0x14cc29883a7077e))) (q (q (w 0x5f4052877b0a9e 0x150c22f87d082fb 0x29ae60d87cc8ef7 0x5f635f817d0d41) (w 0x1a864058543101d 0xefc35fc1910b01 0x152c3e04c1b8b42 0x103428c4ca98f9a)) (q (w 0x3c743468d2f959e 0x107c1d385310932 0x11cc23f8479131e 0x147a6bfc17d0056) (w 0x35d42eb840d1c26 0x1a343dc8a5d0bfe 0xac62c8f1d0dfa 0x107c4c7817d08b2)))))) (q (q (q (q (q (w 0x250c144837f0ed6 0xfa435f4d879afe 0x14cc29883a7077e 0x2944c7841f1b0e) (w 0x15243e746bf82fa 0x361e59f828b1b96 0x31646d9c5491045 0x36cc43f4e1380a2)) (q (w 0x263424c8b5490ff 0x5226d9c0a502fa 0x13bc4b1830f0512 0x11641e28db319ce) (w 0x5f435f80a51afe 0x7642eb87508293 0x2f4c2ff8d130a3e 0x1bf40bf87b91cbe))) (q (q (w 0x15243e08e131a9e 0xdfc144887f00a2 0xac0a484c9167e 0x119c23a8d7f08b2) (w 0x1cb2187c17d0d7e 0x2946678b551306 0x260c26440a582fa 0xc3c35f817d014a)) (q (w 0xc3e24d8b54814b 0x361c52e472d931a 0x15442de89e70eee 0x134c1f785d90b36) (w 0x2d4c4bc851902fe 0x2cfc4c68983093e 0x11d405281490992 0x11640158d7f0d7e)))) (q (q (q (w 0x21a2015c38302fa 0x29601588210a96 0x24ca0a4c5850afd 0x263c1d084030796) (w 0x152e5ca8ace82fb 0x250c6ba84591a9d 0x126423d8ca91532 0x1afe2a7898f0a96)) (q (w 0xe9c1df83e90af5 0x5f654c898f02fa 0x30641e5802d0b05 0x276c0be8d350806) (w 0x126423d8a990aba 0x1dac2a7898f0a96 0x31c346417d8d7e 0x13b4201c51d1a5e))) (q (q (w 0x11e454c8499162a 0x29c420146bf931e 0x100e4c78b1509da 0xd3c3a8c2310ba5) (w 0x2921a7c429164e 0x38417c4963863a 0x1e2c5b0896493b7 0xab41a78a1f074e)) (q (w 0xd642e9434f8c66 0x2d862148b27073e 0x161c0fc89ab0cad 0x16044f880e70516) (w 0x25b41f483e319d2 0x304c3468b61074e 0x18cc4b1834f0ed6 0x250c0528be713aa))))) (q (q (q (q (w 0x32a425384890d7e 0x5f4201849908f6 0x265a1f4c54f131e 0x3841568a69052a) (w 0x5ec60c876b0382 0x174c02d81d506b2 0x10a4593839f18d6 0x32a41f48d3518ba)) (q (w 0x100c253849908f6 0x2f9c4c786bf1286 0x5f60be854f014a 0x1524410831d0d11) (w 0x7e44cc43e98056 0x15244354689863a 0x20d235fc02b1042 0xfa441a49998a92))) (q (q (w 0xac220887f0a92 0x17642a981ae87d3 0x5f4150854e835f 0x26ac24c898c9357) (w 0x26624d5c17d0a9e 0x24ca4cccd410c66 0x157423685190896 0x29a60be854f08e6)) (q (w 0xf2422582d309a5 0xb4e20482d296c3 0x29a42508b611265 0x11cc2ae898d08da) (w 0x24ce0be89ab0a9e 0x22e40d78bd1086d 0x2cfc22c84d10b0e 0x26640be854f08e6)))) (q (q (q (w 0x6be4d5817f13ae 0x6bc35c893307d1 0x2f720d7c9ab13ae 0x361c2c08585063a) (w 0x2d840ec8a370052 0x11d422c83e91826 0x153c2398b3f0d7e 0x5f44d58e5f1a26)) (q (w 0x275c0d78c7d0abe 0x26ac0be854f08e6 0x15246a787c0835f 0xfa6015844110fe) (w 0x9b41898c89000d 0x1a46a9829f128a 0x8c41f4816b06a6 0x1ddc48089e70b82))) (q (q (w 0x15ec2c285fb0f02 0x147428c83ef0896 0x11d422c802b12f2 0x2cfc2ec898d08ce) (w 0x1f02003cb2f08e6 0x2f72034c7cf0a92 0xc4c2c2829f852a 0x29241a9c6610cba)) (q (w 0x2cfc22c80070942 0x6bc23a8069131a 0x17cc4d5817f0aba 0x5f42a7847308ce) (w 0x5fc6a7887e800f 0x10dc0b58f48886f 0x11cc59f84590a3a 0x5f42a7847500d2)))))))) (q (q (q (q (q (q (q (w 0x10de4d58007035e 0x10dc2508a491519 0x2634239846d000e 0x6bc4d5817d0a9e) (w 0x1c6468352800f 0x11cc59f8459035e 0x11d44d58069131a 0x21b2003c17d0a9e)) (q (w 0x5f601588210a8a 0x2614205893703d9 0x5f41448a3a835f 0x122430b878b1202) (w 0x13246158b550aa2 0x339c20f89d11dea 0xc740be4353800e 0x1ee43998600886f))) (q (q (w 0x161c21b86570f3a 0x116423a835316ee 0x339c4e88ef50c66 0x1c20f854f08e6) (w 0x1f442a287c086a7 0xb409b811c89a3 0x333c6ad84ef0cc2 0x107c01583c51c8a)) (q (w 0x7e43ae45458992 0x1614332857b8626 0x13a407083a90eae 0x2a342a984c309da) (w 0x15742ec854516ee 0x31740be8ef51222 0x13244c68ce708b2 0x295c5ee4545883e)))) (q (q (q (w 0x198432e83130b0a 0x107c67384c91c8a 0x13a42258a8e8be7 0x17cc2af8a8d0986) (w 0x116423a898d0a8a 0xd4c2a78c5d14a6 0x1e003841f0992 0x12942a782a10a95)) (q (w 0x1afa1a9c0070543 0x2cfc49c8545863a 0x344c58b84d28be7 0x1e62061c98f0186) (w 0x2cfc3b787339202 0xd5c5b1475780d2 0x1d5c56c855107d2 0x147428c83ef167e))) (q (q (w 0x11d44c68545093e 0x275c003854f08b2 0xd4c0bf898f14a6 0xfa60e187fe86a7) (w 0xa5452e87330f01 0x1a64f680688e67 0xcea3abc22f1a51 0x133431582df0272)) (q (w 0x127c3208661157a 0xa844c7854f131a 0x4e6003802b06a6 0x1c25289310805) (w 0x3d1c06143538272 0xd4c4c78e5f1262 0x7b2061c0070272 0x4e64c28b6507fe))))) (q (q (q (q (w 0xbe432b82a31ae5 0x387c21b89d086a7 0x13244c6849b16aa 0x107c2a7847308da) (w 0x13421ffc0c3000e 0x30c20f854f08ea 0x27442c383ff053e 0x126c5aa8b771c3e)) (q (w 0x11cc236898d19ce 0x132420f854f08b2 0x27c2003c0070186 0x18c42d285d912ea) (w 0x198433289430912 0x258c4ea8c510f42 0xc4c5f380070a46 0xbec0a486568187))) (q (q (w 0x1eb43d586e5120a 0x250c2778c0f01c2 0x1c2918c2d077e 0x5263198d75014a) (w 0x1c29984c516d5 0x1e54664865687ff 0xffc2448d650f62 0x14cc29184d91286)) (q (w 0x35d44f880070c66 0x14cc29883a70292 0xa740584149800e 0x71c19d81eb00d6) (w 0x1c29a85330056 0x4dc08e8003004e 0x129c4ba86310cc2 0x16bc2ec89f10912)))) (q (q (q (w 0x16942628d7707d6 0x27546288a7f1286 0x2f9c291802b0292 0xe9c6ba80c30aba) (w 0x1ae00385330a62 0x144c2d2855f1761 0x275462887a10cca 0x14c429983a712c6)) (q (w 0x30e189806b000e 0xfb44ee80230411 0x195a0a4c5a10b02 0x1b943ca82fb171a) (w 0x154430b878b0f62 0x144c07081491762 0xefc27484ef0912 0x240c33642098056))) (q (q (w 0x2fc417085d704fe 0xa762748b15098a 0x195c2c28bf50c15 0x1eb43d58901120a) (w 0x144c2e685d70cda 0x18cc1048523053a 0x2942998531074e 0xea4541429d800e)) (q (w 0xfae27684e901c2 0x1c0528bb10a26 0x157c14e89430b0e 0xe9c052820913e2) (w 0x30c03585310a66 0x30e5f380070c66 0x13142af85131761 0x27546288a7f0b4a)))))) (q (q (q (q (q (w 0x14c429983a70186 0xe9a035c06b000e 0x1ac29885331bc2 0x4dc5d0406b800e) (w 0x351c5a780c90f42 0x14cc1d384ed0056 0x30e00384a50a62 0x27543b589631601)) (q (w 0x1a3409b86650e9a 0x9fc53280c71742 0x2fc430585d70b8a 0x60c27685230056) (w 0xefc06180df1c12 0x14c429983a711ca 0x82603584a5000e 0x1e5417c8aed0cad))) (q (q (w 0x2cac3af88ef0dca 0xa7605289630b0e 0xa744ea857b0f41 0x30c2a882091286) (w 0xea405284ed01c2 0xe9c47283bf13e2 0x129400385310a66 0x336c1d340a580d6)) (q (w 0x14c4299806b014a 0x1ae003854d000e 0x14d440685490ffd 0x27e2052c06b000e) (w 0x266405285230a8a 0x1512061c06b000e 0x14d47a4420980d6 0xf9455d85a518a2)))) (q (q (q (w 0xe9c06189d714fe 0x1c4c185310a66 0x2a4a061c06b131e 0x37c1f28b4f0a26) (w 0x14c42998c2d16d6 0x1ae40578068853b 0xeec1f2806f05c2 0x101c55d825d163a)) (q (w 0x263c4c186bf053a 0x1c2988533074e 0x1ac4eb82090186 0x15441ba89fe80d3) (w 0x113c1f78513169e 0x263c4c185230776 0x2942988533074e 0x1a459f85d90186))) (q (q (w 0x1ae21ffc00700d6 0xffc201c06b0be6 0x2cfc4eb817f0bb2 0x14821ffc06b00d2) (w 0x17c26984ab1a22 0x18c420185d70ba6 0x161c47787950cae 0x15441d486b91656)) (q (w 0x2f4c55d8b1d1766 0x1a459f83ff080e 0x1c4c185310a66 0x275c10480c3131e) (w 0x8ac19d406980d6 0x199432e82e50276 0xac1dd85a507da 0xc4c3188b9c8413))))) (q (q (q (q (w 0x29429186650cba 0x2cda115c00700d2 0x144c31386310512 0x82406f8523089e) (w 0xf942c289830186 0x32e459f85d90456 0xe9c034817f131e 0x1ac00385310a66)) (q (w 0xc4c31889f88187 0xf94332865d02ff 0x29403480c31576 0x1ac4c78983074e) (w 0x1c29185330a62 0x26142158b6480d3 0x1c239806b99f6 0x296034841f0992))) (q (q (w 0x339c61584d916ed 0x148c488855d014a 0x132420f8ef513a2 0x29e2061c069000e) (w 0x8ae2158435130a 0x19b43d686e51a61 0x2ddc53c80e10bae 0x13040d784ed086e)) (q (w 0x148c239822b074e 0x1c319817d0992 0xffe034841f13a2 0x1c1d284351c4d) (w 0x2a0a201c069083e 0xea4034817d086e 0x130427684e901c2 0x157c2c38403074e)))) (q (q (q (w 0x274400381af16ee 0x325c06183ff19ce 0x1a477a84c9083e 0x2442061c0070a9a) (w 0x2ddc03484370dde 0x132420f89370272 0x1a44e880a519ce 0x28ca052c0070a9a)) (q (w 0x15441d482a303f2 0x131c55b84e90c56 0x5f411583a70936 0x6bc5bb89d1086e) (w 0x107c06180a5000e 0x2ec21ffc0690992 0x2adc5a784039986 0x1d7c4808944899b))) (q (q (w 0x10dc0be81f90ae6 0x15440348ce70b0e 0x6bc5bb83ff099a 0x29426480c313a2) (w 0x2960348007083e 0x335c53089370cf1 0x132406180a50772 0x1c2a68069083e)) (q (w 0x1cc177827a814b 0x1bc13f86d1141e 0x114c304875f0eb2 0xea421584350ae2) (w 0x18c42638beb074e 0x107c0be83130cc2 0x31342c28ef50aa6 0x1c03484c9014a))))))) (q (q (q (q (q (q (w 0x10d436e827a80e7 0x130422983a700de 0xbec07084ed1986 0x15cc3af86d10dca) (w 0x5f420f800703f2 0x154c03980690992 0x16144888b771dea 0x24dc09c8007189a)) (q (w 0x1a4264841f014a 0x1cc6df8a8c80e7 0x29449b8139000e 0x1ce03484c9083e) (w 0xea4037827f0d99 0x10d454984530c12 0x16145bb817d0856 0x24dc09c800715ae))) (q (q (w 0x30e03484c9083e 0x14521ffcab7000d 0x1a4673817d03f2 0x18c433687ad0da2) (w 0x339c546806f0bb2 0xe9c21580c308a6 0x2ddc06f807307fe 0x107c29189370272)) (q (w 0x244400384c9014a 0x10d42e6407380d2 0x30e26383a70856 0x10d42298e430ba1) (w 0x13041f543ff8856 0x198418983ff074e 0x2ddc49b817d0186 0x107c03981af0abe)))) (q (q (q (w 0x13240528c4d0b0a 0x3c22061c00700d2 0x28ca1f5c42b086a 0x15441d483130546) (w 0x2adc27486610c56 0xfac1d3849b098e 0x24dc0be800703f2 0x107c05281af16ee)) (q (w 0x1cc06180690992 0x2ab40708d688187 0x187c0e284ed03f2 0x114c2e985cd11fa) (w 0xe9c635842b086a 0x30c6738a8d098e 0x1cc0d7893716ee 0x13240be841f000e))) (q (q (w 0x2e0a039c0a500d2 0x24dc08e40c38382 0x325c66b8a610186 0x107c003802b00e6) (w 0x2a32039c0690992 0x263426084c716aa 0x294039847308da 0x1c03484c9083e)) (q (w 0x2192034c1a7000f 0xac43987c71a72 0x1bc039c007037a 0x5f6034851e814b) (w 0x21a43e3808100e5 0x1ce00381bd0056 0x353a1f5c1a30a35 0x1f1c43283ff88be))))) (q (q (q (q (w 0x107e43a886910e6 0x6dc6dd8e551329 0xffc4704437800e 0x22b446e87dd111a) (w 0xa5422f8e6287ff 0x21e443887c70fce 0x6f4015887510d2 0x60449044c9800e)) (q (w 0x134e0fc895e89a3 0x17fc339877b1e2d 0x117c14a8b7a89b3 0xe345538ac90dfa) (w 0x150c4604545932a 0x2f3c76485d90a93 0x16be738888e8af7 0x320a2a4c549114d))) (q (q (w 0x1c01585d18376 0x265455585448be7 0x19e600381bd06ea 0x300c46d4437886e) (w 0x1ad439585d90aaa 0x193c2c389b113ea 0x36e42fd468d8aca 0x1ae632b8aab0c66)) (q (w 0x33fa346c8970d19 0x205414a879908be 0x1afe40b880b0f7e 0x2b22366ca6f0a9d) (w 0x27d43278aa71cd6 0x151600381bd0a8a 0x6c600381b109d9 0xb7436ec55b198d)))) (q (q (q (w 0xb3406c87850c96 0x212c32b8b790b0e 0x14a429586691126 0x26443c246ef952e) (w 0x16d410f8ca103de 0x1d4c10780390aae 0x1c0427f8d8b16e6 0x223c4218b790cb6)) (q (w 0xa540158a9b063a 0x2f3c2ec8567120a 0x18f431d860f0af6 0x212c5bc4759952e) (w 0x1d642a18e6b1126 0x2f3c54b863b0c7a 0x1cdc2dd850e8eb3 0x21f40328e8d144e))) (q (q (w 0x27dc2b488a1114e 0x19cc34f86f712f6 0xdd456986f9135e 0x7c410f40658d42) (w 0x23042f081df0072 0x1c2403285431096 0x1bec2d7802b1536 0x26bc33989f70ad2)) (q (w 0x1a841ba8ad30df2 0x133c304838104fe 0x18ec31981bd14d6 0x177c2bd85d70c7a) (w 0x1be44d786730a92 0x6ec55684ff15a6 0xdd44fb864f000e 0x153c2918d070d42)))))) (q (q (q (q (q (w 0x2a5c0158a9b063a 0x175c2bd8b870d9a 0x2b4c37c89af0ce6 0xc7468386a106ea) (w 0x1b3454b802b1536 0x27da01cc54f0a46 0x29e43ac40658302 0x1ee433985d7182e)) (q (w 0x1bec37e88ef135e 0x2ab453586f70df2 0x6ec0de8ad313ee 0xac54d831d000e) (w 0x1a841ba8523152e 0xe4366854f1a0a 0x3414350837500ca 0x2a5c18e854f0a46))) (q (q (w 0xe601586cd1536 0x1961d2849f159d 0x2a8c033c29500cd 0x6ec0de804f0fda) (w 0x13e2a38aa5000e 0xe601c86cd153d 0x29043b986310db9 0x3cc27d8295132a)) (q (w 0x202c3f68aa306ea 0x1c0db81bb037a 0x1f5210fc31d0a8e 0x256440988d10246) (w 0x3840fc84ef11a6 0x143e26782f912be 0x3b5433685d91ca9 0x6ec64181b70ce2)))) (q (q (q (w 0x21d22d7c02b000e 0x21cc40287c70246 0x18a4151850f10da 0x26bc48285af0c62) (w 0x1bdc37c86fb1326 0x261406f8a570722 0x148c01c842b00d6 0x6ec64181bd036e)) (q (w 0x14fa287c02b000e 0x6dc2878b65197e 0x2b4a287c039000e 0x1c01581bb1906) (w 0x296c3d689010b5f 0x238440d864f86ea 0x143c46e806b1a0a 0x234a287c5230072))) (q (q (w 0x153a269c87509a6 0x48c462450f8a1e 0x18cc5648dbb11b6 0x161c3cb46dd8f26) (w 0x395440a88130bb2 0x1b7636e89f706ea 0x1574291806b1856 0x6ec64181bd036e)) (q (w 0xe42a7802b000e 0x1ac2a7450f8a1e 0x1f74512812311c2 0x6dc0dd81bd1036) (w 0x21e44638039000e 0x1ae28788dd0056 0x1c287c1131979 0x230c29486dc8e6f))))) (q (q (q (q (w 0x1cdc79b475d902e 0xe42d389370ebf 0x2fb4003476b800e 0x2b244fc87be8edf) (w 0xe9c260876e8ee7 0x8ae2a780390456 0x157c2a784030edd 0x1ac3b5822b035e)) (q (w 0x78c78d40398072 0xe6366803880d7 0xdc0d7c3810881 0x29bc003802b0072) (w 0xac0d740398a9e 0x8ae01b81e3800e 0x2f0a201c0690a39 0x21f23b5c007077e))) (q (q (w 0x2044478843170a 0x6ac27789ed0752 0x2a7c0158a9b0702 0x1dee00381bd14d6) (w 0x150e45585431189 0x1dac3c9c77b0f09 0x17cc00381bb153a 0xd322f9c039153e)) (q (w 0xd9411d8e2b1d1a 0x17cc1dc8ddc8f2f 0xdc0f18039000e 0x17ce14a8a1883c7) (w 0x234c46889cb08be 0x19c23cec8a50faa 0x4bc3d5ce551b76 0x1be437e89af0f72)))) (q (q (q (w 0x1dcc3ee412f8722 0x23f60d58d7690ff 0x129c0974903800e 0x1aac276896d0ee6) (w 0x6b43ce83ff14ae 0xe841c081a70356 0x6ec64181bd036e 0x2b5c06f802b000e)) (q (w 0x1c0dd833d1206 0x153c3b585230056 0x2732097c03903c6 0x6dc4c586730c66) (w 0x1c0dd8aad0a46 0x69c580888c834f 0x9fc1c886f9135e 0x17345d885d70c16))) (q (q (w 0x13b455a85130abe 0x320c48183810356 0x148c01580070376 0x4bc01c854f0ed6) (w 0xa54731412f83c6 0x1ae0ec806a834f 0xa1c3448c2d1149 0x1cc2a3804f01e6)) (q (w 0x2a8c01583810882 0x326c01c8007037a 0x1c0dd8aad025e 0x2e1c2eb8b00809f) (w 0x151c27d828710fa 0x1c01583810882 0x320c0de8aa31936 0x2ab4291812f0056))))))))) (q (q (q (q (q (q (q (q (w 0x21a2039c0070376 0xe042208547043e 0x326c0158073154a 0x13e027812f000e) (w 0x1c02783811401 0x151c405404f825e 0x13c2a74073901a 0x22e42a388aa809f)) (q (w 0xee40d48006825f 0x78a0d4c039009e 0xa7601c804f053a 0x148414d84ab03c1) (w 0x2fc417081a50bda 0x9742d383bb07ca 0x6f41d184071576 0x1c0278ca503c6))) (q (q (w 0x1a14ec29d0072 0xb8602780391bbe 0x2d3c0d6851311d5 0xb8406f83a3000e) (w 0xcf60f1804f0072 0x395440680671025 0x1efc00381b706ea 0x1c0de81b706ea)) (q (w 0x69472081d880cf 0x9745e985a7162e 0xe41d08007080e 0xa7419e81e3009e) (w 0xdd452d41a58a9e 0x1c0d6879a853b 0x296201cc04f0072 0x35046dd890519f2)))) (q (q (q (w 0xe344fb86fb0c66 0x1c0dd8c8300ce 0x6b412e40678056 0x237432788e0867b) (w 0xcf401c80671036 0x78c2918aad05c2 0x6ec0db81a9009e 0xe62a781a5000e)) (q (w 0x265a027c37513e9 0x305c2bd406781e6 0x19cc3c985d71682 0x18c41c686f9135e) (w 0x2a7418d852313ee 0xdd40158a9b0376 0x153c00381b70d42 0x2a146f341a58072))) (q (q (w 0x21a418d8d9313ee 0x11041ba8547050e 0xe9c55a80731546 0x148c2998531155a) (w 0x6f40dd81b70056 0x153c00381ab0702 0x23920d2c1a50072 0x18c44fb41a99aba)) (q (w 0x78e332865d0626 0x4c409980d90075 0x21ac2a388688077 0x151c3f742e18056) (w 0x158431643ff8fda 0x18b6320849b0cc2 0x2940078d370e31 0x1dfc229806f012e))))) (q (q (q (q (w 0x6f4015862d0a7e 0x1c0dd8aad036e 0x24dc09c80df0e6e 0x1a052c039034a) (w 0x298c64341398702 0x1ac0ec81ab188a 0x24dc09c80a50b4e 0x29639b81a5000e)) (q (w 0x39544d78be51029 0xe444fb86f906ea 0x30da2d3c007036e 0x6ba316c007078e) (w 0xdc003802b014a 0xc4c2d340a58a9e 0xf9431386650c62 0x295c22a80df0a26))) (q (q (w 0x32e40d6820911d6 0x148c19e81bd14de 0xe400385310a66 0x2192052c1a5014a) (w 0x696439880513d6 0x2faa052c0a50a9d 0x154c2b884c10752 0x15ec62787851642)) (q (w 0x31342c285430a92 0x15e42774209953e 0xe040d587850e2a 0x2a6c18d8a9f0ef6) (w 0x1c0dd8aad0056 0xcec2eb81eb0412 0x26bc3308abd0ce6 0x1bdc37c863111de)))) (q (q (q (w 0x31341ba8ad313ee 0x6dc35085231706 0x2ab40158a9b0636 0x29ba104c0070376) (w 0x1c1048c4d11fa 0x1f1c73588748af7 0x7d46c945a790d2 0x210c452889f16e6)) (q (w 0x26bc22f8673111e 0x18e437c82950e02 0x27dc1c68aa50c6e 0xc6c1ea8c510b4a) (w 0xb840978a6f06ea 0x16142bd80731546 0x148c0de81b7189a 0x82400381bb155a))) (q (q (w 0x21f2104c0a50072 0x11042a380f309c2 0x153a2bdc2e10056 0x330c54042098412) (w 0x1c1048c970ede 0x1c01581af014a 0x7e40844637806e 0x29bc1f28ddc8213)) (q (w 0x18dc00380a5189a 0x222201cc0390412 0x2964038887053a 0x1e7a01cc0390a9d) (w 0x37b42cf857d0442 0x15f62a680388413 0x69e01c8459034d 0x1e5c31bc3811799)))))) (q (q (q (q (q (w 0x27bc327c6f71246 0x121453581b70d42 0xac54d8039000e 0x11643994689952e) (w 0x30d400346ab8072 0x29ac32787988e67 0x2f3c0db81bd0d42 0x1c0158a9b0642)) (q (w 0x193e2a48a970d12 0x1c32781bb1539 0x1a260dd80068c9f 0x1bdc39887b11cb5) (w 0xe34449884b0d0a 0x394077814f029a 0xab42708a3d06ca 0x126c5904737806e))) (q (q (w 0x19923bdcb750ee7 0x2cbc2cf86470676 0x1cdc31b47939682 0x150c3c987850aa6) (w 0x2a6425a877b0aba 0x152401c86ab179e 0x6f453581b70d42 0x1a2454e80070636)) (q (w 0xac54d8a9f0c9e 0x371c18986aa8c6f 0x12045e78a6b0c9e 0xe42a4863708fe) (w 0x15260d388d08903 0x11d4239875d11c1 0x237231bc0390902 0x18dc43f86ab0dba)))) (q (q (q (w 0x11d4239802b1906 0x193e09380390902 0x18a36ec72d0071 0x1be40fe81f50d3e) (w 0x16bc36d8529029e 0x395446188d31112 0x226446588170fb2 0x49c015887510b2)) (q (w 0x2372031c007036e 0x49c64186ab0a92 0x161c1a945498056 0x15243e387dd0faa) (w 0x1bdc37d8993120a 0x6dc09c80630d2e 0x120423a8473000e 0x49c64180df0072))) (q (q (w 0x3b8424d80e10056 0x120436e8039131a 0x320c2c3829e80c7 0x1ff43fa87bd0ff2) (w 0x1c0158ee10216 0xe423a847308b2 0x18e24080630dba 0x15243e885290f7d)) (q (w 0x1c0db86370c9e 0x320c01c848108ea 0x1574615802b024e 0xe4240847300c6) (w 0x1fe4512812280c7 0x1fc43fb87e70f7a 0xac0db81bb0fbe 0x120423a8473000e))))) (q (q (q (q (w 0x18e11580630072 0x48e0b681710e5d 0xac36e855d1abd 0x1f7a0b6c4810c5a) (w 0x1e641c7831b06ea 0x116452e87811202 0x1dba0b8c2950072 0x11b40b68a8d0986)) (q (w 0x1204031898d08e6 0x6dc00340638072 0x22d44bb88ae82db 0x11d43e784731566) (w 0x12040b6880d0072 0x152a031c063006e 0x1534115ca990932 0x1d7a14fc0630072))) (q (q (w 0xe42a684a50e9e 0x3bc03a435380c6 0x87436d80a901ca 0x1d942cc82130522) (w 0x195c29687090e1a 0x36ec3d584ff09fa 0x26bc4828695086e 0x16bc37c86fb0dfa)) (q (w 0x232c40b8e550ff2 0x21d447088591132 0x6dc22c829f1152 0xac00381bb1906) (w 0xe439983530ad6 0x1d411587d880eb 0x18c01c854d037a 0x60c1a94075800e)))) (q (q (q (w 0x11fc60f421d80c6 0x14b4527429f8072 0x13fc27e89f90dee 0x10dc6dd85af0aa6) (w 0x205c3fc88df11a6 0xa7c47088991196 0x133c031850300ea 0x1c0dd8c83036e)) (q (w 0x236203ac21d0056 0xe42a680750456 0x29bc2a5407580c6 0x18c01c8e0b094a) (w 0xa7e1f184e8843b 0x1f6c46d8d4f1115 0x1764295868c86a7 0x151451785930bc6))) (q (q (w 0x18c28186b90cf2 0x6f40db86bf06ea 0x1f721f1c5f9000e 0xd4c1f188dd02e2) (w 0x1ec401c8459083e 0x241437c89af0dee 0x16bc37e87b90df6 0x6dc0158c830d7e)) (q (w 0x17e400381bd0376 0x1d426780070702 0x260c01c4075843a 0x13a422583ea843b) (w 0x1c1d3849909da 0x87401c846d08ce 0x1d603a8063043b 0xe45378e0b18b9))))))) (q (q (q (q (q (q (w 0x121c3c983a687c7 0x13b40d1851b0efe 0x87401c802b1642 0x1c1f181bd0d12) (w 0xc6c1b38cca8347 0xfae3de87c9043b 0x12641d3842902f9 0x157401c8c5d0346)) (q (w 0x1d403183e30542 0x5f61ba85f280eb 0x355a0d1c1710f79 0x222472a88df01e6) (w 0x6dc01588750ff2 0x68c3fb42a1800e 0x5c46f780668347 0x68c07983eb052a))) (q (q (w 0x6dc01580750882 0x353c4324067800e 0xd4c03388730f8e 0xa8401c84590056) (w 0x19e01580750882 0x2a640b8ca6f00c9 0x68e031803908fe 0x2a8c23d853100c9)) (q (w 0xe40d18aa50d56 0xb8418d8aa100c6 0x332c097406580ea 0x3cc18d836700ca) (w 0x151c17083ff10fa 0x19601580750882 0x15344c6849f0805 0x19a031c03900c6)))) (q (q (q (w 0x18c01c847508e6 0x6ec003838100ca 0x15ec0974063800e 0x1d644c5406580e6) (w 0x1e1426c876b0dde 0x2a645e781a7052a 0x2f341b380630072 0x1be44d786f711de)) (q (w 0x1bf43dc86fb120a 0x2a6c54b832115a6 0x29ac54f86a10056 0x2fb2033c007037a) (w 0x2a7c00380670936 0x287a033c007036e 0x159c29687b10a0a 0x262c37b80e509fe))) (q (q (w 0x2b4c27084d1009e 0x60419080370d42 0xac54d8543055a 0x2a5c00381b7179a) (w 0xb72033ca9d00ce 0x2cba03ac0d9054a 0x3b3c2c487850ab6 0x190c19d820f00ea)) (q (w 0x197429486690a56 0x33f42f281e30cca 0x1c0414a84d90b0a 0x1a84031803908b2) (w 0x1c0de8a6b036e 0x1bf43dc86f9135e 0x2a7418d8367071a 0x2a6203ac02b1536))))) (q (q (q (q (w 0x1d45e7847f0ef6 0x35f203aca9f0072 0x13b434284890eaa 0x3bc0a681cb1126) (w 0x35b43d480e101ca 0x150c1568ccb147a 0x264c49187b100ea 0xd9c1c686a10dee)) (q (w 0x2f3403381b70636 0xac54e8a9f1536 0x19e03185b7000e 0x24d420681830ebd) (w 0x2a64552407580c6 0xe4611821f093e 0xd9c64d82e100c6 0x2f2c37b86311246))) (q (q (w 0x13ec170832115a6 0x21f40b680731936 0x19c03a84410a8e 0x1d41ff802b0afa) (w 0x237a03ac0670afa 0x2a640158875069e 0xe9a06cc03900c6 0x18c3b58069073e)) (q (w 0xd3c46a40698932 0x6f422c80d91bc6 0xe3437d8905000e 0x1a424c848906ce) (w 0x36603180390362 0xab46b6856d0c39 0x238c40d88e10e02 0x132406c88d70fba)))) (q (q (q (w 0x122424c8a9900d2 0x15f403384590362 0x6f40db807516b2 0x1ec44c98039000e) (w 0x320c1b3838d0dee 0x4a405540d98056 0x2eec17d828d04ae 0x300c2aa8de30ada)) (q (w 0x26c432b86b50e56 0x1ec44828695084a 0x27d427e84ff1326 0x1bdc37d86fd1a42) (w 0xdd45698633178a 0x21ec3e488071116 0x36444688651106 0x18c2db803908b2))) (q (q (w 0x2d6426780670a06 0x6dc0158c8300ea 0x287a055c007037a 0x1ba43d8813f1726) (w 0x6dc1c687df0dee 0x1ff40038c8306ce 0x1fec01587e7055a 0x19c03a80ab0fd2)) (q (w 0x12940d840758afa 0x1c341ef803a8157 0x17940f186870a56 0x17fc67e85850426) (w 0x1a6c22c82950e02 0x2b4c37e87b90df6 0x127c5b6403b8072 0x2a8c01d8aa51532)))))) (q (q (q (q (q (w 0x5b40398039037a 0x1c05582e10636 0x3cc69d8d45054a 0x210c44788a305c2) (w 0x5b4039836b0a8e 0x151c43e83ff0156 0x15f401580ab0882 0x3d2a01dc07500ce)) (q (w 0x31740d880690932 0x6dc03240698072 0x1a41ff800700d2 0x15f403380750076) (w 0x3b8201dc0070702 0xec01c80070356 0x2d1c24f8b5280cb 0x110401b84071766))) (q (q (w 0x119c031802b00ca 0xe401d846d08e6 0x173412189e480cb 0x112c2af8c870baa) (w 0x1c0d584ef078a 0xec01c847300c6 0xac01b844100ca 0x2641e48a368057)) (q (w 0x29bc7908d1300d6 0xac2038bd30abe 0x119c031800700ca 0xe401d846d08e6) (w 0x1e00381bb0272 0x21ca015c4310b99 0x1c8454a403796fe 0xe6440887d110e)))) (q (q (q (w 0x3b6a01dc42b081d 0x243c4918951006e 0x1c1b383890dee 0x21945bf888c806f) (w 0x230201bc007006e 0xa1c01b40639e0e 0x142c03140379906 0x19600389af137e)) (q (w 0xe2033c0071ca1 0x208c4408807028e 0x209c09088308073 0x1c7c52e40699056) (w 0x1c489407388be 0x2344047825880eb 0x2ae003883110e6 0x19206cc36700cd))) (q (q (w 0x1bc2032c0e117aa 0x396003814f06d6 0x170454a834714b5 0x246c3b687450f4a) (w 0x1c2ec87b71226 0x18e1b3806281df 0x201c05289811635 0x3a246e74129910e)) (q (w 0x2adc29f412f800e 0x4e660b855b086a 0x202c746836b025d 0x53629188a1036e) (w 0x12245238d551a85 0xfc411d812115f6 0x4ba0b6c0070682 0x5b440a814f829e))))) (q (q (q (q (w 0x38ac3df416d8706 0xd9c1f8823b01ca 0xd9c291816c81cb 0x19d418e8b0a82db) (w 0x231c1c1818190da 0x5b6003816d101e 0x1f5c671873f1b09 0x39600380e5102a)) (q (w 0x1f4411d83671c55 0x2c8424480e51182 0x1dec54c8b91037a 0x534287852302da) (w 0x31a2072c1b71706 0x29e42e986090b56 0x6f4593842b18aa 0x2c84260853f0a9a))) (q (q (w 0x6dc0a6cb830272 0x1c74940e581ca 0x68e450882702db 0x148c1b38df5025d) (w 0x25fc6f541a781ca 0x1c6f4808f13d6 0x69c41588c1101e 0xe120d1c0e50346)) (q (w 0x96c3308db10662 0x174c30485ab0c3e 0x10ac62a8a790b9a 0x130429f854d164e) (w 0x2e0c0d181391642 0x23d20d1c0e50682 0x69e0038e1701d6 0x1f3471188f31b09)))) (q (q (q (w 0x6c600388a10386 0x84e0ac8367025d 0x87e0038e770f81 0x1a944be899b16dd) (w 0xd9c10f815903ba 0x1bcc5f8421f800e 0x38437c84ef135e 0x1f441b38af31b0a)) (q (w 0x70c291821f1056 0x3940d880071a0a 0x1c5ed40e58346 0x6c63218b408347) (w 0x4d210fc27f0345 0x1d8a09ac00703f2 0x182c30485ab0bda 0xa861898c5684b7))) (q (q (w 0x29e2152c42f10a5 0xa9216ec42f086a 0x319a170c42b1c9a 0xd9c77843218b56) (w 0x1c52b8bda868f 0x3be1f880ee869f 0xd3e07281bd069d 0xd3c41980ef1061)) (q (w 0x148c57d89af068e 0x1a4a077c00701ca 0x84c0774347800e 0xf5461440ef8a46) (w 0x1ecc03142139a0a 0x1c072852301de 0x3be1b5814e80c7 0x24044d782131015)))))))) (q (q (q (q (w 0x148c33a8afb01de 0xd9c421888f1146 0x53e45488ad000e 0x2eec20e84230885) (w 0x21d418e896104a6 0x56431d88330706 0x4bc339867107aa 0x226440b83671a0a)) (q (w 0x3bc031814f0b6e 0x26fc33a89010a46 0x244c3928afb135e 0x2d6a109c00701ca) (w 0x15c42ba880503fa 0x179431e83ab0706 0x161c0ae815b1bea 0x4bc33986711852))) (q (q (w 0x20241b38c251026 0x53c09c88111002 0x240429180ef00c6 0x1d6c57d89af0cea) (w 0x1c10980e50f6a 0x34141ea8b7282b7 0x2caa0aec89510a2 0x1a1c1d587550aae)) (q (w 0x161c47488e71852 0x159c2918c2502ba 0x6dc0ad415d8bca 0x18ec012815c869f) (w 0x19cc33881590c7a 0x16dc3078523025e 0x2bec4d786751202 0xd9c00387b50eb6)))) (q (q (w 0x53c109815b069e 0x20da012c0e500c6 0xd9c0978159036e 0x148c07780251036) (w 0xc7c0fa82fa804b 0x1c0c1d58c0681df 0x18f460b81df117e 0xe7422e85d70bca)) (q (w 0x309461486730ce2 0x244c48089af0e4a 0x16dc291867515f6 0x228442588bd1126) (w 0x231c461800706ce 0x9601280e500c6 0x14ec29e80cd0cb9 0xc7))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,95),(5,98967590600871),(6,8966099522201434030248),(7,657604719695413264),(18,74962366929142210520268859),(21,1058470171273437386),(27,5030617003537320000641185372839950),(28,38884340952089902412651269946035716154),(29,1053963823470985419),(32,128103306305670),(39,63778922627101),(40,14362820694),(44,69823399119559065517736070),(47,114363102224523),(49,1121530463137800349),(50,8458359086671807745514400896991255),(51,1116992773749702686),(52,70730204155700334916419614),(53,1080993112984207494),(57,279806791112514344370735030286),(58,428),(60,8671005660219421343883),(61,100949106390483070995275783),(78,113260302041231),(79,963870386419859607),(81,1121528814205796553),(82,114856808354489730037678138),(83,129207784546474),(85,70730646769471713828266032),(97,121510666248345),(98,9187577560622870315189),(102,1121524415823773900),(106,1032498819066746058076244385818),(107,1099011914909573335),(108,1116992773749694494),(109,86871082917903),(111,15705358563),(115,113260302041103),(119,11437526317883373985814),(120,423368603623170062),(129,118477903405421912725274630),(130,6752197464743073595422),(132,463903750659375146),(144,481935743771099215),(145,8855279415932480438384),(148,4868357717035592870328445901946911),(150,12322888959833724805134),(154,56628540162062),(156,73450914551756390441533596),(160,123615100178952994481725446),(164,8892371089404626256054),(165,5301854230),(166,4929222291818837811454657168662684),(175,1825580289944514897476308764278790),(182,6107389983),(184,8966171582546465898696),(186,990912328102273183),(190,4169446096401391132689),(191,134702590296093),(192,8043600137796308385821),(193,133605361377415),(195,8670956116774760267930),(199,121508719665298),(200,118210789040295),(203,963857737203286040),(209,483376),(210,94909310753744483003056154),(211,270246216292581401),(212,8966158071747718054092),(215,117659959287894),(216,1121529914053157045),(228,80273610948643),(233,91819019944070),(234,94018043199622),(235,98416089710726),(236,124804368777350),(237,111234457600773039487164461),(238,1288079526509109279),(239,14905419600110310195234),(240,92918531571846),(241,136904767668284),(242,99515601338502),(246,1040449725315235974),(255,10847144912192706764806),(257,1040455771018895529),(258,71637378225854510466957447),(260,9187564044875917443254),(261,126456052383911),(262,126455112851590),(270,517946396431818774),(271,1450043),(275,1121528812326559913),(276,8670987639219748421766),(277,72846414698920232821072078),(279,711652309847171095),(281,1360119526280503334),(287,10994736881380184383498),(291,102266125508746),(298,2028404386284037923462673126735878),(300,463922442357047310),(301,616566986015657720641381187614),(302,1058466322915647630),(303,12685099164),(334,1711429987989159965),(335,118211594559689),(336,21476352059),(338,132505983885488),(345,11289668611578937106450),(346,11289920813158069854226),(347,11289920815357093109778),(351,1099011913835569335),(354,51680737886233),(355,1089973376620331187),(356,1089971177462849682),(357,1089973376486105234),(361,8929210537655454359691),(363,208928684867637),(366,9150670554528803823816),(368,1085496717645291693),(371,7674777888648294695046),(373,932325396946477086),(383,136905573720243),(385,837771247530205330),(386,247607957051781775102520213519),(391,1094501717474189519),(400,136905372393641),(406,4169387529811737624590),(407,2434136757675242939008448914014232),(409,1121521114201645228),(414,1058466322915647647),(415,21475295249),(419,34156102421726247030218812),(429,4243233078744483151910),(436,1414162722278776874),(440,12617969311018801094687),(445,9150422813659485626426),(446,9150548930945954291766),(457,1117026313418735794),(473,12027664488512367419398),(474,12027736552154121953286),(475,6775131975356348764950071230414920),(478,1085481323139809415),(481,1117024664621293736),(496,7600896314770914394139),(499,7416487435122425118868),(500,86871149625372),(506,12175256455500821782538),(507,12175328513094859710474),(508,12175328519691929477130),(521,8634062630277010899082),(523,36574286111353832382849049),(540,134704335896755),(544,117660227911766),(562,8855274911783164182555),(565,579421832554398342737652990090),(573,14228791441),(585,12470404365078758055954),(586,12470512451469814947858),(587,12470512453668838203410),(590,968387733029568659),(607,1085496717980573866),(610,1049465171444646094),(614,74962367014719950027464904),(617,93700606493217119598936114),(618,9187577560622870315190),(621,5571340079414804471822),(629,968389381894381715),(634,1094503367748239538),(635,132505178193935),(636,120410684915915),(640,297135835857880420980431011864),(650,166033839407118),(663,247616118703174372530829410332),(668,121510733349021),(672,36574249204354882658869273),(682,194620672491619),(683,194621209395299),(684,1288077325875011610),(686,16242262243),(687,16242229475),(688,837771247731761298),(703,1044962122311188519),(712,1896143544348737592),(715,981901280959627419),(716,13282160193960348811304),(717,1094498968963309715),(718,13282196226605859799080),(723,111230030769542853118722102),(726,1085494518957547689),(728,14765629643),(729,74962293200719307437859016),(744,136351656960057),(750,202317723697256),(755,1441238752646594590),(756,14905473674646081077292),(759,1058458625931436205),(760,9187564032779745624237),(781,1878064824006098994),(784,134705611301043),(794,549957784193497929607120731413282958934050),(799,13724918087124272185396),(815,1121530463808970936),(817,136904768422005),(826,3539038),(827,14351864145614343323654),(829,14499438098204019736582),(830,14647012050793696149510),(831,14315123789751604543522),(832,2312442300355490579888528234397714),(833,14942159955973048975366),(834,15089733908562725388294),(835,15089887040847405711394),(837,3449143),(839,3514655),(840,3547451),(842,3481873),(846,3468177057934546747406),(847,3416349),(849,157787167096892),(854,3547423),(855,481936841202163762),(856,277331515939561726010775109666),(857,14794739135668052885538),(858,3187043),(859,2069053383902744706177133699153926),(861,3186987),(864,3285347),(867,51681006338090),(868,117570471193471488694116358),(869,120410416455815),(870,14698545352),(871,1094498968695120058),(872,3547439),(873,3186995),(876,3318087),(879,3121473),(880,1089970077414260850),(882,3547447),(883,927821796849270862),(885,423371354281492506),(886,98967590625448),(890,80273610948675),(895,19260702768),(898,2028448957264014187361744988487686),(899,3318099),(900,14942313105852063088706),(901,80273610948709),(902,15052993570294320398402),(904,711649014735487006),(906,1062978719843827884),(908,1035908187906162790),(909,1089951383434608754),(913,3481935),(914,3514703),(916,837768498281513018),(917,3187027),(919,1080944184179867760),(922,1058472916629209118),(924,3449175),(925,3514711),(926,122407096840658888262115343),(928,2842911),(930,3514715),(932,3468258128225397555214),(933,1116972981198831736),(934,1058466323049701515),(935,8634067138824709456011),(936,129758144315435),(939,7896026205551489114135),(941,3449191),(945,810742502202261534),(948,8929291605748087439565),(950,3481963),(952,118211393020039),(953,8966153565948933161160),(954,122408203798455938494070850),(956,1085496168627437740),(957,75264598474116210959696072),(958,508963938806390801),(959,1679563),(961,1360145915297710094),(963,3449203),(964,8670987649120252543115),(967,2434178864865653283477311055216692),(973,1085496166949920910),(975,1121528814071316649),(976,1121514518809747640),(977,74962293200719307437867208),(979,508965588073939004),(983,4464621029226762076208),(984,3383667),(986,3440734),(987,3473502),(988,3481969),(989,4464634545524142047326),(994,98968060395688),(1010,684627416971264024),(1025,175925820325917),(1039,1441218405171699737),(1053,819735405792378934),(1055,837749804301860922),(1056,837756402579759239),(1058,8633787858466026315806),(1060,963869287847886934),(1062,981864992377716826),(1063,9003105606939157643476),(1067,284383374390356128959444418741978210379772631227629602),(1069,2454431560583041301546289728946210),(1071,508966136889966640),(1073,264947581521495545444095442958),(1138,133605361377478),(1139,196819561537603),(1140,196819561537571),(1141,113813011112078),(1142,1612398074985767010),(1144,3383583),(1145,2629919),(1147,8707921672962785788108),(1148,19260735536),(1149,1288079525166702614),(1151,1058459725644046478),(1152,3547457),(1154,3449209),(1155,16616688732437931716369072554770653190),(1156,1445722008624889912),(1157,544999333566021680),(1158,1094503917638443206),(1159,3383599),(1161,3506270),(1162,423388398255071261),(1163,73450914556265487358607560),(1164,51679127060494),(1165,3383390),(1166,4464634545523806421080),(1167,1117021357562339383),(1169,3383611),(1170,594245071879327059109264850984),(1171,544998783139381304),(1172,3481959),(1173,12281397278),(1174,1855549574715605048),(1175,963856642188427294),(1176,1058466873409683663),(1178,1094495670428688586),(1179,118211460325511),(1181,116562259992721),(1182,1360130521396756497),(1183,1360143716006101034),(1184,9039999100585275711690),(1186,21475762232),(1187,75264229273503114548084790),(1188,1080949679992578107),(1189,114363101986887),(1190,118210788794503),(1191,120410483556552),(1192,1360145915297792014),(1193,91282533294887394091450382),(1194,111225640025567413313937456),(1195,1094477525801844870),(1197,113812742217870),(1198,282280554095039643588122443794),(1199,1396182408629731366),(1200,175925820325936),(1202,118211527385238),(1203,118211795402899),(1204,3468204081731334258702),(1205,131955691208861),(1207,117570471175457090184601610),(1208,3468204079532310970382),(1209,963850593868234838),(1212,990912328639307915),(1213,3383643),(1214,3416379),(1215,2580767),(1217,121510733422799),(1218,1040449725382910154),(1219,1094503917571063974),(1220,3481903),(1222,14228791503),(1224,1094503917638443174),(1225,3383607),(1230,1292563883072208918),(1231,2810143),(1232,3088727),(1233,995415378779332754),(1234,1116992773615460380),(1235,6308724784),(1236,132506722140336),(1238,1117010367546572857),(1239,3416445),(1241,990912328437547147),(1242,990912324880752787),(1243,120410952876179),(1244,1094504467595583658),(1245,32988570370062),(1246,927841589400092687),(1247,3416411),(1248,968388282987126926),(1249,2744607),(1250,9187528005075795230806),(1251,8486484121853924925523),(1252,6308626461),(1255,128653330300989),(1257,13208413754460270542886),(1260,3468240113826888073230),(1261,1396198901371297842),(1263,8486340030308973068315),(1264,282270278373146871828672757766),(1265,129206173802669),(1267,3383659),(1268,1040445877024571527),(1271,175929981067281),(1273,101716705247376),(1274,63778922659896),(1276,63777848885277),(1277,1035947773277192231),(1278,3121515),(1281,27649343544),(1282,4464639043075850993704),(1283,2028404384168011861222355525255174),(1284,264949393987766173110248816646),(1285,117581244339748101828427814),(1286,1116979576859156510),(1287,3416435),(1288,21475229725),(1289,32988570402830),(1290,32438814588942),(1291,1085494517682217105),(1293,936862532081139847),(1294,1396217599444312114),(1295,1666398390298755122),(1296,12322906976431257542726),(1297,1540348726613663766),(1298,136349642858551),(1300,1117021362931564587),(1301,990912328639144095),(1302,132505379938511),(1304,1612345298024710199),(1306,129207784136843),(1307,1058466322848465038),(1308,129207784038539),(1309,175929981067312),(1311,986406529451647123),(1313,990912328639144083),(1314,32988167544846),(1315,3416427),(1316,1103514963975757970),(1317,1121528814205788361),(1318,492728548786953075409384194062),(1320,114363102445583),(1321,16175038671),(1322,1058466323049865370),(1323,16107307057),(1325,1711429987989159996),(1326,1657386792460615728),(1327,508965588073840688),(1328,118211393167510),(1329,968387733030002838),(1330,1094495120404332698),(1331,1040449725315760270),(1334,968390482010407111),(1335,14832853192),(1336,129207314825421),(1337,968388282987135177),(1338,936862535503691847),(1339,120410617782426),(1340,9150670557827942711496),(1341,968389382498336903),(1342,995413728840712327),(1347,175925551767569),(1348,16711614569),(1349,16710967353),(1350,1121530463741853896),(1352,233649442471950),(1353,132505044336838),(1354,12765628834750780792858),(1356,16174973137),(1364,3209985700644520189978),(1367,1035911480870232088),(1368,1558295504352436253),(1370,133605361377430),(1371,133605831188693),(1372,1094498968963555482),(1373,1058466322915647686),(1374,16712106153),(1375,819734300642762767),(1376,1288077324264357913),(1377,1094498968359362743),(1378,104576031414278396255133725),(1379,423388948615282714),(1381,127007620407462),(1382,1099011915513651410),(1384,28411823044005510452002830),(1385,21475295261),(1386,262471398731836522570574807046),(1387,1085496168627806416),(1388,1630365194696540234),(1389,1121528813870252208),(1390,113650834045464184061886489),(1391,1288072926217846801),(1392,10551960980964509982742),(1393,64987548258139110620332170),(1394,1040449725517127830),(1395,172627285393434),(1396,1657391190910009385),(1397,1099011914909311159),(1399,51679127093270),(1400,423381797762678801),(1401,423371352402214929),(1402,8486321992267675230262),(1403,1085494518957400233),(1404,423388396711567382),(1405,3407966),(1406,63778922938460),(1407,1802321),(1408,486439341250773040),(1409,1121530463809020113),(1410,1288077325875011598),(1411,423370803921633306),(1412,423371354281426970),(1414,423369154989801494),(1415,4464535452035131523097),(1416,1121529913113469112),(1417,711652863361761414),(1418,14430126215),(1419,114363102478471),(1420,968389382498762887),(1421,12765628834200219279389),(1423,1950088878576943126),(1424,1035946125889749192),(1425,8486466158589753508040),(1426,1414162721943052317),(1427,1941709),(1428,15906537672),(1429,13208413754460270772294),(1430,129207784259659),(1431,136904701657257),(1432,9187577560622870356153),(1433,1288079525166702606),(1434,1121529913046130869),(1436,13208386729564038815782),(1437,8560329705974331457736),(1438,1040455772629557383),(1440,136905574195431),(1441,936862535235461255),(1442,113260167282749),(1443,8671005660219757420744),(1444,208923651702844),(1445,12618090908207934595091),(1446,109416789780668749611425866),(1447,1117026313418997970),(1448,7302553858654636807934968194465862),(1449,1058466323251216591),(1450,127008023134415),(1451,1121528814205984976),(1453,29922832695026112912244742),(1454,175929444196377),(1455,8486488679886492393677),(1457,133605831123122),(1459,8634058125577939419334),(1460,1657386792527724561),(1461,1085496168627699916),(1463,1032515441575013017177448480794),(1464,1842027227269890082),(1466,1121529914053157077),(1468,299615645683329272013247643682),(1470,208914457788445),(1471,66526762164272),(1472,13208332681419566997559),(1473,121510666248348),(1476,12507189738243388162054),(1477,1053929181807484958),(1479,145657470096019569166547312004427082432546),(1480,9187564044875917402320),(1483,133605361377485),(1484,229264616816700),(1485,63777983397948),(1487,6308724792),(1488,7933045807683017572498),(1489,14942159955973921456143),(1490,255045873673483131460744527882),(1491,4746653365566915466453483746058440),(1492,940939013525358918276846411805),(1493,63779258466364),(1494,63777848819741),(1495,9187573052623585460403),(1496,1080993118353596618),(1497,8966198612941531087050),(1498,1080993118353457354),(1499,14428987415),(1500,1058466873409249419),(1502,2271889873848535090615370251567138),(1503,8670960626971927077021),(1504,114363101405199),(1507,1058466322848104590),(1508,1121528813870096557),(1513,8855495625552529318092),(1515,16711614581),(1516,1711543796972093499),(1519,797203662216323101),(1520,13208337187767973437495),(1521,118211594150041),(1524,522467590057222173),(1525,1089990971021230278),(1527,1121523315976626377),(1528,132506990485703),(1529,132506990485680),(1531,127008022667399),(1532,9150679564477508780242),(1533,1094504467595583690),(1534,118210789040281),(1535,122105972343534686665277474),(1536,1378133375638200343),(1538,1085496717980950733),(1540,1630361895557636173),(1541,13318999609771288756258),(1542,1040449725651370188),(1544,8966104026352293486731),(1545,1058466873409495179),(1546,127008761258150),(1547,73450951463264434129682638),(1548,127008022642823),(1549,1085494518219350199),(1550,27649310768),(1552,1288108114348269599),(1555,9150666051479267508390),(1556,63144820470472317848695823777978089506),(1558,132506856513737),(1559,14429085719),(1560,1666466566462398514),(1561,1414224295265525810),(1564,118210990096519),(1565,1044962122311057576),(1566,136905573474455),(1567,21476352177),(1568,12765664862997775114269),(1569,297137347494716228791800496162),(1570,1085496717980852429),(1571,1121528814004502732),(1572,172630506692658),(1573,127008022913159),(1574,136905439903965),(1575,1121529364297343197),(1576,136905439977673),(1577,8486497687635368706248),(1578,1085496718383546573),(1579,21475319864),(1580,21475319856),(1581,828762947891413043),(1583,522480785271013458),(1584,1612416773058781222),(1585,13208990287230585585702),(1586,136905506611381),(1587,136904768413865),(1590,129758144053347),(1591,1121523866068074678),(1592,6308691985),(1593,8892393620597372199057),(1594,12416606363),(1595,986403230916870298),(1596,21475827765),(1597,1121528812259319953),(1599,1085497818096500936),(1600,133605092925590),(1601,136351656902713),(1602,1058462474557808840),(1603,1058470170803519626),(1605,134704336044232),(1607,1121523866068074649),(1608,15089945614031377539106),(1609,986399382491603098),(1610,1666395090622799925),(1612,1089958531535093784),(1614,1040445877025063113),(1615,1693419988063158360),(1616,13208413748962376736809),(1617,282280554205729115229634494482),(1619,114363102478351),(1621,133605092679827),(1622,1121529913046376658),(1623,1121529913046393045),(1624,1094495119531794579),(1625,1085496168627699915),(1626,1058460275534569670),(1627,9187564044874373759177),(1628,9187564044874642219212),(1629,1085485721589465289),(1632,10551947485560669921311),(1633,121510196502728),(1634,1338782651207984607975840436797446),(1638,1044962121035997319),(1639,127008023109779),(1640,136904701190297),(1641,130306356682952),(1642,936862535436583047),(1643,1094492920844198035),(1644,118211594543305),(1645,1094495120404373705),(1646,134705007132872),(1647,1950089428668301334),(1648,1080993118353195178),(1650,74962367014719950362837190),(1652,116009685147786),(1653,118211392749703),(1654,51681006321693),(1655,539769060099315557196938428422),(1656,175925820260381),(1657,1094503917571096746),(1658,136905372541104),(1659,1711427238203187229),(1664,1747451634491203618),(1665,122407096840658888262115334),(1666,14832697501),(1667,13960282269),(1668,175925820301337),(1669,1819509228529131554),(1670,819754099772031030),(1671,995408229805039670),(1673,120960977551507),(1674,544997684231733304),(1675,601707171482019217629267410998),(1676,1121529913046163637),(1677,1414189112973811741),(1678,1288079523287638030),(1679,1040448076048335047),(1681,9150639029324163661929),(1682,968388282986668167),(1683,86871888076830),(1685,1085481323207401670),(1686,1116991675178483832),(1687,8117553796213143863435),(1689,13355929156955920539687),(1694,98416425255046),(1695,986402131404865678),(1696,1089988765688963158),(1697,8966135548799832473746),(1699,1094498968963571890),(1700,1094498968963571893),(1701,16616688737389691836617105506075492358),(1702,73450582456316567458594962),(1704,247724370334785558),(1705,1040455772025569414),(1708,131957301944492),(1709,1040455773166624934),(1710,1040449725651321031),(1711,8523413693780991590534),(1712,1058470171944542378),(1713,13355924648408021327914),(1715,11031603344631304355874),(1716,508936997012971542),(1717,51680268075046),(1718,11437499272096421175334),(1719,127008023109782),(1720,1058460275534078091),(1723,128107534688406),(1724,133605831123152),(1725,11584825526706189508647),(1728,127008760782983),(1729,1693419988063158328),(1730,21475319825),(1732,8486488680436583743688),(1734,1089992620221554834),(1735,1121528813870399654),(1736,166037463367722),(1738,1657391190910009447),(1739,132506722099376),(1740,8892141388778314014750),(1741,1121528814205984944),(1742,7490215850328657715346),(1743,16175038676),(1744,1085496717980688557),(1745,1121528812594897041),(1746,132505379938449),(1747,599232500292500700848365093064),(1748,13651113095330339184727),(1749,1288077327485624345),(1750,1630362445917470779),(1751,7674777888648294801542),(1752,124806650757288),(1754,1103514962096447634),(1755,134706416476340),(1758,1116992770998689846),(1760,13872496542763753201720),(1761,130304208887976),(1762,13577853039091116277777),(1763,136903225057464),(1764,7932924197298468274200),(1765,1080950781651591198),(1766,544998783139414076),(1768,8486430102296889712670),(1769,1094501713648107550),(1770,1040418382992457758),(1771,136905573703833),(1772,1094495120404078731),(1773,87421375152144),(1778,927840490828922958),(1779,1035941176207327271),(1780,981870484633411611),(1781,86446239585475346231975950),(1784,963853886832238615),(1785,1053944579600334891),(1786,711654509138894875),(1787,936862535571259531),(1788,6862891406993494630427),(1789,7896044219949998620695),(1790,963870386016215063),(1791,8486186851288941322263),(1792,481935191867383825),(1793,1035926881885814886),(1794,1117019163639873575),(1795,1085495067438088337),(1796,1094502817254269129),(1798,1094502817254269082),(1799,11437373169657520111647),(1800,411077715929231053555777610326019267510278),(1802,21475762236),(1803,175925887426585),(1804,11437247068317056942099),(1805,1288081175776321558),(1806,423369153378959377),(1807,9187573055373639852232),(1808,118211594313875),(1810,963857187447382031),(1812,8670987648569691422859),(1814,91284894117785883143143462),(1815,1116992772810154000),(1816,50180425894264476946820392258879422498),(1817,963856641651556376),(1818,931042135182631542382517485616),(1819,1441288232415395900),(1820,1094495670428459155),(1821,1040445877024596103),(1822,1914089222441812010),(1823,1058466873409659027),(1827,1058466322915647623),(1828,940900323176949429703350386746),(1829,1085487920612253835),(1830,129206173704365),(1831,1085496717511090311),(1833,86447051251231686191079479),(1834,131951865233469),(1835,8855419025868774957083),(1836,1085496716705767594),(1838,1085496717511073962),(1840,10994736881380184383515),(1842,75264524655622965469823183),(1843,16174932061),(1844,1121523862443753616),(1845,1657386792259280913),(1846,117658415185936),(1847,8966135553199758000274),(1849,1121529914053157073),(1850,1035948325181448397),(1852,264946977058585738129508089873),(1853,19260702749),(1854,14765686991),(1855,1044949476249239623),(1856,4243174508307478405146),(1857,136905372786805),(1858,62266542610603331790561302),(1859,7584071739),(1861,891425031574052344718489354278),(1863,9150269686874108518416),(1864,1414189110893436978),(1866,8892294512816187121750),(1867,52174511276858908223245567086349860904),(1868,7584071736),(1869,53175488790292735857097501167413706792),(1870,11142108172536653242382),(1871,7584071740),(1872,936862535235256395),(1873,136905372786872),(1874,8043744286519219970071),(1875,4243233078744483184682),(1876,1010267275345448851108805279782),(1877,487304290122605574901487157182466651111458),(1878,931039112868096016611281748041),(1879,1932094270001618958),(1880,175937967849528),(1881,134702188298408),(1882,136349911810109),(1883,8707655931444491026493),(1884,6863008500583537827867),(1885,100065222246449),(1886,122406174435901208373977103),(1887,66528037552183),(1888,1612413468081176614),(1889,136905506594969),(1890,13208332681419566997542),(1891,16616688715104353277841031299877453839),(1892,1080992567254687822),(1893,64684505060910222651138134),(1894,1117005969499996217),(1896,936862535504150543),(1897,13208386729564038815799),(1899,931005871798895159290219675704),(1900,9150269673679834308631),(1902,94909827478753528142594168),(1903,1080992565912535083),(1904,1094492920978464918),(1905,927843788423381007),(1906,963849490866495503),(1907,6862891436128740794384),(1908,8670956114573656211590),(1909,1094503917571096749),(1910,708163969013848120577982390350),(1911,5801363422547628973613459480379486),(1913,8670987648569691291786),(1915,932356183070220359),(1916,86446239720610825192595478),(1917,8117553796212875042955),(1918,74961924180243597642252408),(1919,8043618171433854951451),(1920,126457193234599),(1921,86446239585475346231975958),(1922,522479686363365468),(1925,981886983817895994),(1926,86446239720617425618026527),(1927,72544183234991230505156638),(1928,8966153568148090634440),(1929,15052930516600733884422),(1930,6272586617478584557643),(1932,981871590654828571),(1934,120410953146515),(1935,166033839439910),(1937,1094496219781808306),(1938,133053390143549),(1940,986399382491603083),(1942,1035914235689615384),(1943,175929980821521),(1944,1080950231963402264),(1946,203417369329699),(1947,1117026308049682566),(1950,2312442299146564760276648040136722),(1951,8486466158036507517062),(1952,1085496716705276043),(1953,1288112512864739359),(1954,1094495120404177043)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568061 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19c431882a10cc1 0x2bec4d786751202 0x3962918367000e 0x3241814025804a) (w 0x53e0df87ec825f 0x56e32e85790c4d 0x13a20aecb8b1065 0xfc456c421382b6)) (q (w 0x16040c881488607 0xc7e003891a8293 0xd3e003899d0335 0x354a1a9c11b1871) (w 0xefc60a84ef005a 0xe421cec55b0713 0x1c4d3439f9906 0x25ec562892a87c7))) (q (q (w 0x2b4c5bf86f710ca 0x1c29182a504fe 0x201c44687e90656 0xf8a1f5c87d110e) (w 0x100e15283ff84fe 0x2b1441b440f8a7e 0x25ec456881b11ba 0xe4468786f716fe)) (q (w 0x107e00385231906 0xe041bf82a504fe 0x14fc01283eb081e 0x1f240a38e7887d7) (w 0x21f444388071046 0x343c5bf8eb4881f 0xdfc152827f07c6 0x6ec0e2840f000e)))) (q (q (q (w 0x94291853f07d6 0x1f24040803687d7 0xde08e838110fa 0x1b413582650c0d) (w 0xd5c1aa809d00c2 0x121401b8be30072 0x15e45b5830b08b2 0x2c8469e80c90752)) (q (w 0x29f431584ed09d2 0xe9426084c7156e 0x2e0c012852307d6 0x154418140378076) (w 0x1e9424489e7169e 0x22241ba80a5068e 0xe643e8887100e 0x107a01dc007173d))) (q (q (w 0x320c01d8e550512 0x3ad2030c37f0702 0x1c72a8d0f1d7e 0xe4030853e80db) (w 0x18601b8523004a 0x29640581211029 0x295c1bf806d07c5 0xe4030853f038a)) (q (w 0xe62918037004a 0x1c57d806515dd 0x51c3d3881480c3 0x1c03380611cae) (w 0x291c3188b4c80c3 0xfc457d8f050242 0xc0c4fe829c80cb 0x21f444388071112))))) (q (q (q (q (w 0x206c5bf88048617 0x7140308a5706ea 0x1c29183811742 0x1544064830b057e) (w 0x131c55b84ed0c56 0x148c01b80390982 0xb746294037804a 0xe0c75f88648073)) (q (w 0x208a030c007004a 0x2c842448061122a 0x9440381391706 0x13045904061800e) (w 0x22340308888857f 0xdc09c8039004a 0x24041cf40619706 0xdfc185c0070cea))) (q (q (w 0xfae0dd81bd14ae 0x1b60368c830719 0x39c52b875104f1 0x2404368806d038a) (w 0x1c21a842b0cea 0xe429f83eb06fe 0xdc09c82bf00c2 0xdfc0c040379706)) (q (w 0x203c46380251102 0x3a7a01bc007006e 0x1c0324039800e 0x26fc55880a480c3) (w 0x196003806915f6 0x1b6330831315a5 0x24043d286710c62 0xdd4284874712f6)))) (q (q (q (w 0x21f4443880707e2 0x192052c0071102 0x19659084890702 0x2b4c0e2831b0fe1) (w 0x246c14386f70fa2 0x203c4368375134e 0x2941bf800700ca 0x2a645c88b210912)) (q (w 0xdc29180250ef6 0x2ac441340659706 0x2ac441840a59016 0x142405283f1102a) (w 0x347441340a5800e 0x4a441141819016 0x117c0be412990fa 0x221c40388890f92))) (q (q (w 0x371432e417d90fa 0xfc431887d711b2 0x26bc3dc85090ce2 0x1bdc37c86fd12f6) (w 0xfae0038375071e 0x5f60de838102f9 0x3b245a286a30301 0x84c5cc86f88303)) (q (w 0xfac1ba8489071e 0x1efc1f8807287d7 0xfac0038815102e 0x1ce52b80e70302) (w 0x21a45a28147034d 0x60640587ed104e 0x2b4c3fc831b10e9 0x84a0d3c3751c2a)))))) (q (q (q (q (q (w 0x29433884890c62 0x1bdc37c897b135e 0xcb20d3c375034e 0x1f7c04780eb0636) (w 0x69c3ff8805102e 0x7141bf8181000e 0x148c0be812900e6 0x1ce01b8065004a)) (q (w 0xa74094c6df1c29 0x230446181a786ea 0x148c0398213901e 0x1c57d407380ca) (w 0x2941f5c9bf065b 0x84c590848902fa 0x2e0c012852300e6 0x395c431406580ca))) (q (q (w 0x1ce00388d91066 0x20bc41083750211 0x23c0a38968814b 0x4d2052c007014a) (w 0x1ffc4028813011e 0x26ea052c181014a 0x21b41ba808f03f2 0x228440788bf1056)) (q (w 0xa6c19981c5014a 0x187c13f8e4d0cc2 0x173415285ab0462 0x330c0a68c550ba6) (w 0xafc29f84351642 0xdc5c180650272 0x1f540fc87c6814b 0xdd45d588328213)))) (q (q (q (w 0x1c5cd414d97d2 0x2944a08a8c82fb 0xafc661853f086a 0xdc03281391642) (w 0x30b41d340379706 0x19601b853b0a7a 0x3c8a052ce211741 0xa6439441398982)) (q (w 0x12245264181852e 0x84e00384ed09de 0xcce43e8121110d 0x24640708d7716d5) (w 0x1a40e180e7000e 0x14f46828a99036e 0x2adc5a78489006e 0x103e291806501be))) (q (q (w 0x14f46828a99196d 0x84c3568f42883f 0xdc20f840e8847 0x19603280df156e) (w 0x209c43480f10fd9 0x2ba450240f1800e 0x1db43d283030cda 0xdcc3a1897b0f72)) (q (w 0x17641f883470a12 0x14f46064303800e 0xc0c24483478a76 0x21f44438889111a) (w 0x21a2181c56b0a46 0x1c45688a91d7e 0xd7c118835c881f 0x6841c58279027e))))) (q (q (q (q (w 0xa2437b89890d1e 0x1edc489808f063a 0x20c443988d91236 0xe04207812111ba) (w 0x1c31284890a46 0xefc27780e106fe 0x34120d0cd05068e 0xc0c1bf81a10712)) (q (w 0x686012803700ca 0x303430f8bef1a09 0x18e29d853d00c6 0x386a094c12914b5) (w 0x21d441987f901d6 0x18c0d04303800e 0x3afc43641a1806e 0x230c00388c706fe))) (q (q (w 0x940d080631102 0xcca0d0c065006e 0x365445243338a46 0xd1e4568ec91152) (w 0x2ae055828911b1 0x246c3bb83470242 0xccc0db852306fe 0x37c55b8b4f0912)) (q (w 0xdc01280650342 0x9644364333800e 0x20ac1bf808f0512 0x1c45f88c3036e) (w 0x9419988a11102 0xcce0d08065006e 0x21f4443852300c1 0x276c6bb40619112)))) (q (q (q (w 0x198432e82a30626 0x1ed4318868b0c52 0xdfc003886915fa 0x1d1a1a3c0df1d92) (w 0x1a4284808f0846 0x7040524069800e 0xfc403484890c5e 0xd1c06f83810156)) (q (w 0xccc01280611a0a 0x148c01b80650342 0x194012806106fe 0x964047882a80c3) (w 0x1c1bf886d0702 0x9444088a10512 0x68403088c3117e 0x1bdc797406180ca))) (q (q (w 0x70c48d87e90f92 0xdc003888d0382 0x2cb42844065804a 0xd7405284890c4a) (w 0x37fc0a54069800e 0x320c63887c10f8e 0x2624034823104fa 0x2bec3db80f1137e)) (q (w 0x7040e1800701ce 0xe041ce8597031a 0x148c1bf8d051532 0x14f429d806500c2) (w 0xe742664069806e 0x161c71a40ab8ab6 0x22947668c290512 0x228c44788431152))))))) (q (q (q (q (q (q (w 0x1ddc37b8afb135e 0x3c6003891b0f2a 0x9640758f3114ad 0xc740fc808f05f6) (w 0x1c46988751066 0x6fc2c385a68343 0x1bdc75f839f10e2 0x1c144891b0eee)) (q (w 0x1ed434580f10342 0x23c28a40f1800e 0x22b441b88e11c0a 0x1c3db898901e2) (w 0x34141ea8523036e 0xdc03080690156 0x20ba032c06506fe 0x2c3417b81f91bfe))) (q (q (w 0x1a600387b50d16 0xc74055c0071d31 0x33d461f866481e3 0x6dc77141a18b52) (w 0x684444828904b2 0x1c43286751202 0x34140318025110a 0x17b44f941a1806e)) (q (w 0x28c67a86650386 0x1e82051ca990b52 0x1bdc1c883131622 0x9e4208890f1762) (w 0x295c0738231048a 0x6340c481c306ba 0x341405181b70a7a 0xdc03081a10a76)))) (q (q (q (w 0x2ebc06180a48313 0x19468281b70312 0x136a061c03700c2 0x1c6e389650626) (w 0x84c1218f148313 0x199463383070e52 0x1f2404e877d0b0a 0x6242cb818b0386)) (q (w 0x148c05188890512 0x21f4632853d0a76 0x208c6828353107e 0xdc1c180611dc6) (w 0x9403280c31956 0x196061837f000e 0x27646981f910e9 0x1fc43e880eb1c39))) (q (q (w 0x6dc0e081c31056 0x21b418e8037000e 0x30e03288c700ca 0x1bdc0e08b5d0fe1) (w 0xa24047827b121e 0x7e40db88c31056 0x18c68288bf0146 0x228403080370a76)) (q (w 0xdfc03280c310da 0x9603280251102 0x386a01bc0070f69 0x2dfa030c007133a) (w 0x1c5634063800e 0x2c8415f8da680cb 0x1c0cd40a3804a 0x626003819e8187))))) (q (q (q (q (w 0x6720c5c00709b9 0x1c0cc418d800e 0x66e003850c8333 0x14220cec0070a15) (w 0x1c271419f800e 0x84e00384e48343 0x1442121c00709bd 0x1c2224307800e)) (q (w 0xd1e00384468667 0x1d221a9c0070891 0x1c48c4389800e 0xf560038970873b) (w 0x272220fc00713b1 0x1c5684423800e 0x110e0038926886f 0x2c32222c00715c1))) (q (q (w 0x1c5874447800e 0x119e00387ba8893 0x1eda240c0070ce9 0x1c1db4487800e) (w 0x105e0038416876f 0x2bba264c007160d 0x1c5d444cd800e 0x1ee003807a89a3)) (q (w 0xd6a26cc0070d8d 0x1c62f435b800e 0xb1600382c489b7 0x247226ec00719d9) (w 0x1c57e44df800e 0x138e0038dea89c3 0x1baa272c0071b99 0x1c3574505800e)))) (q (q (q (w 0x142e0038a5e8a13 0x2dba286c0071d0d 0x1c753450f800e 0x14560038d6a8a23) (w 0x2c2212cc00704b1 0x1c579451b800e 0x14ee0038e1c8a57 0x3a0229ec00715e1)) (q (w 0x1c7824543800e 0x151e003869c8a8b 0x3bba2a4c0071e05 0x1c77c454b800e) (w 0x15f60038e848af7 0x31c22cbc0071445 0x1c3d745af800e 0x187e0038af88be7))) (q (q (w 0x1d2003c0071c35 0xfac58d462d9d5e 0x2c8c2168ba68c6f 0xf52216c4730c12) (w 0x29bc051464f83f2 0x19a639d81a08147 0x19b66fe87571041 0x19d62f68e4d0c11)) (q (w 0x23da33cc99f0425 0x37e2301c4790c06 0x14fa344c0c311f6 0x22ca346cd9f054a) (w 0x193e414886b0c9e 0x622349ce250f9d 0x1f40c4469780fe 0x1a765db83468d37)))))) (q (q (q (q (q (w 0x2d0475182e51b6d 0x33c4479818c8d43 0x24422a46ab828a 0x1ae608a89668d5f) (w 0x199433085a91915 0x1b1e04783468d7f 0x1984188837f0871 0x1b760a2818c8db7)) (q (w 0x1b7e0018009023d 0x1ba625c80bf0e09 0x352a375c21104ed 0x2dc025801b0422) (w 0x6240c6827b04f2 0x1bbe16a86ad0da2 0x2b6a378c4a715c9 0x366a379cb5704ce))) (q (q (w 0x86c62147018bda 0x1bae3758e308e07 0x24041c886ef071d 0x1c1634780c28ddf) (w 0x38c09880b50185 0x1c7e3568480816b 0x1e9461441998332 0xd9c240831f1202)) (q (w 0x1ca64d7832c8e43 0x1322396c9010901 0xdd470a47338476 0x1a9c3458e0e8e6f) (w 0x1cfe23986f28d4f 0xc1a3a1c48f00c9 0x7143ee4747891e 0x154c46e47498ffa)))) (q (q (q (w 0x1d5e3a083068ea3 0x1d6639386ad0319 0x19923aec3ef0e8d 0x89c333475f844e) (w 0x1d1454a42278b56 0x1d663ac83328ccf 0x30723b5c5a90c15 0x1f40c6476f863e)) (q (w 0x1df62158b168ef7 0x22023c2c48f0425 0x23da2a4c5490d12 0x121a344c5cd0852) (w 0x3b412147938f72 0x1ee44aa479789f6 0x202a3ccc4870ede 0x1c14371479d8382))) (q (q (w 0x1c1639d82128dc7 0x19ba3d3c6e50901 0x1a3c0c647a98e52 0x1ebe04787ab80ea) (w 0x121a30dc61b0659 0x11dc30447b38e46 0x20a4349818c8f6b 0x1eee47980c28f6f)) (q (w 0x3b2a429c6ef0901 0x168c305437986f2 0x21fe06781e490c7 0x121a477c3130cc9) (w 0x17643d448f58eda 0x23f613982fa8f53 0x15cc481c929090d 0x203418d8e32921f))))) (q (q (q (q (w 0x21ac211876f1223 0x347a48ac2891227 0x24ec229845507f6 0x19b418d841e87f7) (w 0x2466414886b0fde 0xa2448a869310a5 0x211c45881af1052 0x1e9c17b41af9122)) (q (w 0x2e434047a783f2 0xbdc17d82d110a7 0xa3c48086e5071a 0x24563b784810526) (w 0x2ef248dc2d10d01 0x2424569491d8432 0x24b2484c64d135a 0x248632689ad063e))) (q (q (w 0x9fc03149278b0a 0x9fc2c2890a925b 0x1eda485c6090c0a 0x35044fa47b7827e) (w 0x3a0c3374933863a 0x175c49988bb0e52 0x3a8a499c35f0abe 0x366c5e48e9513e6)) (q (w 0xc7401d49399176 0x157c1af89331272 0x12142d787ce9267 0xc740d788b71273) (w 0x24b4431494190d6 0x250448585ed1092 0x15742af831d1a82 0x24b643581af116e)))) (q (q (q (w 0x11041ae83810f6d 0x171c4f98d9a9287 0x186415189430482 0xcfc37b88f10f62) (w 0x15742a888b90f9e 0x3a8c220886b1266 0x22dc2af892d1176 0x24e456d45c7835e)) (q (w 0x22dc2af85c71d2a 0x3a0c49688bb035e 0x24b445d8ea30626 0x171e2af81af116e) (w 0xcdc1c086931231 0x6bc45b859f0cca 0xa1c2e384410abe 0x164437d47b18f9e))) (q (q (w 0x35044a089ef0c16 0xa6c3d888bb135a 0x6bc45b886b0f9e 0x16462e381eb03d2) (w 0x249c305827f1225 0x22dc45d8d411282 0x24422e3c591035e 0x21ac1c7839106ea)) (q (w 0x244648985908f63 0x246613f84850c15 0x16442e3859f1222 0x16460d788b70abe) (w 0x171e0d78485116d 0x5d628f81750f6d 0x4d413e857f1165 0x22d42ea86030462)))))))) (q (q (q (q (q (q (q (w 0x15340ba88af07e2 0xfbc44f87cf0102 0x20419983470752 0x1ab439285c70f9e) (w 0x227c24080750da2 0x6bc45b886b0882 0xf8a0bac4590b22 0x11cc0ba457f850e)) (q (w 0x2efa0bac1af116e 0x3b9413c45c78a72 0x24466a089208f6f 0x3843f7803d0065) (w 0x25cc17b82fd0636 0x1f3c5ad80b3055e 0x23404082830502 0x9dc2b9806f010e))) (q (q (w 0x4d41e6820b059a 0x167c2d4884903f2 0x244445d85ab138a 0x6bc45b886b0b0a) (w 0x120437286d11172 0xce44f84871252 0x9fc01ec9130f6d 0x91412080330c16)) (q (w 0x6bc45b84410462 0x5d444f84810da2 0x2c40e280408417 0xcc0018a3900a6) (w 0x9fc143860b0f9e 0x227c24086d1007a 0x6bc45b84bf02ea 0xce2c8820b0baa)))) (q (q (q (w 0x19cc308838705ed 0xccc384842109c2 0xc7c3d282711a16 0x1d439284810dca) (w 0x244c7728258807b 0x15cc25a83ab007a 0x7e41d382cd0aea 0x16ac4e285a91092)) (q (w 0x22c42c289111176 0x22dc4358891108e 0x121c49488b9035e 0x1fbc377892e807b) (w 0x1f3c406831b0102 0x9fc48984230ede 0xcc01e80538c16 0x21ac44888471162))) (q (q (w 0x12fc0ba889f0902 0xfbc05381af116e 0x82c2e785d70baa 0x271445d40338b22) (w 0x21ac2c289111da6 0x121c49488b9035e 0xcc45a848100a6 0x224442388b1113e)) (q (w 0x5d40d788b710d6 0x7a432482268067 0x18c48988bb0536 0x9fc302826710d6) (w 0x5d40d788b70c16 0x6bc45b8b6b074a 0x193a01ec5b702ea 0x38b4647869305e6))))) (q (q (q (q (w 0x19fc3f786bb0366 0xdbc18d8319101a 0x1dbc489842306e6 0x21ac42388b107c6) (w 0x1104305827f0682 0x1b440d788b70b22 0xf60ba803d0902 0x21ac01e80631175)) (q (w 0x6bc45b860b04fe 0x1614488403d82ea 0x22dc01e859f1176 0xc7c3ca4053835e) (w 0x22d44818ed28417 0x294412c42279172 0x25422a426790d6 0x4d4730818c84ef))) (q (q (w 0x340c07a80c28757 0x20a41d580891746 0x342c68086bb04ee 0x1f3c2f68849059a) (w 0x9fc14382810c12 0x244445d85ab04ce 0xd0444888471162 0x22bc35685b70882)) (q (w 0x24a42ba83a91576 0x89c2408033090e 0x21ac0fc803d0b0a 0x22dc0ba80531166) (w 0x26b401d4033835e 0x188c1ab851c807b 0x22dc2d5803c80a7 0x1b0436a403d835e)))) (q (q (q (w 0x15cc05c82b70aae 0x5d60fc82f705f6 0x2034113c72d15a5 0x19844d6426786f2) (w 0xf413382778626 0x5d2133c35f0882 0x1a2c3ad86570c7a 0x39b44144175920a)) (q (w 0x16e409a808f0102 0x121c49481f90ae6 0x271449088ba856f 0xc7c3d2866f056e) (w 0xd7c2c281af10d6 0x203215bc2670c62 0x168c45d83791212 0x22dc22088b3138a))) (q (q (w 0x99c3188585035e 0xe340ba86fa86f3 0x183c1a0886b135a 0x161445d84410066) (w 0x17c21d5c37906be 0xe9c13189e30852 0x16ac2d486411092 0x6bc45b88b50756)) (q (w 0x98e13382e90066 0xe4c13f8a2d0be1 0xf8c44f884916c6 0x16dc15b803d01be) (w 0xde42b5835104c6 0x11040d788b70066 0xf613382e906be 0x6fc3e7872d13dd)))))) (q (q (q (q (q (w 0x98e4358227101a 0x13341ce8ebd088d 0x99e63c839f1a16 0x11400b863d13c1) (w 0x62417c82fb0cae 0x23c44c989050186 0x19b413386f70df6 0x22c41c0882904c6)) (q (w 0xd044358891108e 0x161422080330c1e 0x9b2131c9ad1176 0x9042f685f10866) (w 0x190c3208849074e 0x9b62a8890e84cf 0x1104019826709aa 0x16a42d5803d0b0a))) (q (q (w 0x271443581f9116e 0xbda01ec1af04c6 0x21ac31482a304ee 0x368c3e742678066) (w 0xe043494277850e 0x21ac13b87b104b2 0x110445b85ab1092 0x99c32081af138a)) (q (w 0x346424086f70dca 0x7e401e80df063e 0x167c220803310d6 0x6bc13189c5116e) (w 0x98e1368d18807b 0xdd4349831b032d 0x1f3c1f182590b5e 0x27140fc82631d2a)))) (q (q (q (w 0x1614220803310d6 0x6bc45b803d04fe 0xcc4d6876e8067 0x22ea019c03d04fe) (w 0x21ac031876f11de 0x1f3a01ec27f0066 0xfbc1994197890a 0x1a4c14386ee84c7)) (q (w 0x211c45883811052 0x110424080a11122 0x6bc45b860b032e 0x19ca019c03d0066) (w 0x8dc503403d8e52 0x6341a68047002a 0x25f403a868f099a 0x1e5456e40a1865a))) (q (q (w 0x116c38641978dee 0x19a403a41af88ba 0xa540d14267875a 0x94416c8a0684db) (w 0x2d409882170026 0x4e0c481330722 0x138201ec3670079 0x154c46940b58c66)) (q (w 0x14646ce851c8263 0x85e051854e8267 0x2b4010813b007d 0xfb42c084550446) (w 0x862d283bb0cca 0x1cba009c0130719 0x170a01fc1150236 0xc7444640ad91ea))))) (q (q (q (q (w 0x230c0ac88888277 0x9de58f84808447 0x2c9215bc2ad0991 0x12dc24b42d992fe) (w 0x315a0d0c1a10426 0xe0444582e98e5a 0xd461c18877063a 0xf433784bd0c7d)) (q (w 0xde618f87a506ce 0x1afc5f084c51171 0x235423e88ab0b0a 0x366c30487b50c0e) (w 0x1acc3c683790bae 0x1f6c62b8313062a 0xa0c14386f70eb6 0xc7c01b827f0502))) (q (q (w 0x21dc42e88cd0346 0xd44471888b0706 0xc6c64c43518702 0x21dc26e876f1032) (w 0xd4446f82890706 0xf8a1a8c3811116 0x222a1d5c2891e4a 0xf361a8883502da)) (q (w 0x3521f6c71f1665 0x97c37c8313028a 0x14e462c8b011032 0x344c13f85d70a46) (w 0x1c6c70386050dc2 0xeec2bc8675142e 0x2aec203855f0126 0xd4441a8ef304ba)))) (q (q (q (w 0x35672584771116 0x1b2468083611d35 0x63414082830036 0x8ec4a8839d04fa) (w 0x1ab4368831f0dee 0x1ed212fc4810d22 0xfbc2e085d7043e 0x291c12f806f08a6)) (q (w 0x35446d823b065a 0xe1417683cd118a 0x2174466889b08ee 0x237c4458351106a) (w 0xbb412f40d58756 0x226c46d838500fa 0xd4441a885d119a 0x87e06a87db1116))) (q (q (w 0x2fc42eb83670ce5 0x147c64985231a56 0x4fc0a284071032 0x20d4599818d118a) (w 0x26bc37b88f106a2 0xd4441a807d0df2 0x97c6c2888a84bf 0x222c06a87db043e)) (q (w 0x367a06ac3ab11be 0x2fcc2eb803d0a46 0x2bfc199421f8746 0x14e464983ef04bf) (w 0x4fc0a28819043e 0x7740c6827f118a 0x1d435686ef0e4a 0x233444d808f0902))))))) (q (q (q (q (q (q (w 0x237c1a8883510ba 0x222c1d580d51156 0x87e0e287da81ab 0x26d21a8c4071c51) (w 0x101c4754361818e 0xc6c075841e8757 0x10ce0478352879b 0x230a220c31b05f5)) (q (w 0xa2452e407380e6 0x11761d6878488b7 0x14aa23ec7930c01 0x15e640987d506ea) (w 0x12c22c8ca5707c5 0x39541c744b18986 0x17c614488a88b73 0x174a258c4b10cc1))) (q (q (w 0xe44194405880a 0x1c4e184328c0b 0x18fe047882e8c47 0x1dba327c3750f7d) (w 0x23c039466984fe 0x1ce45488171066 0xd1a360ce730de5 0xf7438146e188be)) (q (w 0xcc4321865e8df7 0x1c0e19a86648663 0x115238dc0031e7d 0x1112214c4570852) (w 0x3c045a142d985b2 0x3a3c349420d841a 0x454278469380fa 0xb9a3c2c3c50952)))) (q (q (q (w 0xe9462a46af8d5e 0x41608681048f1b 0x1da2010c46d0041 0x25e43a74769886a) (w 0x1e4e4bc8d2e8e9f 0xafa3d8c3a31c3d 0xe8416e42bf8746 0x1ede2b2891c85bb)) (q (w 0x1aba349c1930d25 0xe6437446af8006 0x180e23986028dd3 0x6320a6c5290299) (w 0x1f3e03e828711f2 0x1fbe0af80451609 0x114a423c31d1041 0x1f62424c8eb19a6))) (q (q (w 0x1a3c2a5486b8102 0x4be097862a9117 0x56a44fc1191901 0x1d040c6415b8c82) (w 0x3ac436419d833a 0xcac44647418fe2 0x3ac00348ab8fd2 0x22840ac887c915f)) (q (w 0x3bfc0c648b3904e 0xb0c31744e389c6 0xb3c4f048b58952 0x1e6614a87989173) (w 0x219245dc847106d 0xc74470413b8276 0x1e9c3f348c590ea 0xc7462b47a78fea))))) (q (q (q (q (w 0x22a246dc8c711ab 0x34a46fc833011e 0xdd440340d3820e 0x363429048e386ce) (w 0x370c2ea48f58a3e 0x102479448f98b9a 0x8466e854e920b 0x167c239878d1682)) (q (w 0x24262068c108f1b 0x18ba062c6430189 0x147469e80c703b2 0x129458a840d09da) (w 0x31447c490f926a 0xb5c129867e818b 0xe3c1c682150ce6 0x1f8419588369223))) (q (q (w 0x247608c8dc89227 0xee45168df71975 0x1f0411d8a449243 0x13d2493c06f05d6) (w 0x13d616084a90f0a 0x13044c68df71309 0x29b23c2c3c516aa 0x263422984550856)) (q (w 0x22d41758dca925b 0x1bc2fc8f0f04b2 0x182413f8258925f 0x20bc037892f1066) (w 0x238c493492f81be 0x20c41bf84f51046 0x148c0d3883289eb 0x1d8a493cd050ffe)))) (q (q (q (w 0xcc42cf86c118ce 0xe2499cdd3124e 0x20cc68287ff06ea 0x20da499c933189e) (w 0x1ffc49cc37509ca 0x25f468d892a9283 0x374c3ff882b065a 0x34144998941106a)) (q (w 0x197a499c52314de 0xc4c45d86710c62 0x249c196803b135e 0x34143ff852306ea) (w 0x20c232fcdd31266 0x34143ff8523034e 0xdd427241a79066 0x24e62918938924f))) (q (q (w 0x34143ff865f106a 0x250e6828d269283 0x3c7c14482ef0715 0x174c2a882310c3a) (w 0x20840cf83ef1762 0x26fc50786d10dee 0x1204537882b065a 0x250c33985d7106a)) (q (w 0x197c0d3831f0f4a 0x69e29188331266 0xcc3308a1d09d9 0x69c244848f0c26) (w 0x25044a186710c62 0xc7c24087a50dca 0x2084537882b0a46 0x69e499865f106a)))))) (q (q (q (q (q (w 0x20dc29184e51069 0x69e0d3865f189e 0x69a1c5c48f082d 0x69e68287ff06ea) (w 0x20d468289390ffd 0x5f6318817c882f 0x34143ff83750a46 0x197e19a86608c27)) (q (w 0x184c240890100d9 0x1b668287ff082e 0x34143ff8313044d 0xe9c1708762882f) (w 0x199432086430b56 0xb8603684170cc2 0x148c152827f1759 0x34143ff86610c62))) (q (q (w 0x69c06f8ab7074e 0x2082152c2e100da 0x9449684f5125e 0x10d4152817f109e) (w 0xb8406f8ab7074e 0x1ffc53785230a9a 0x5fe03681a71a0a 0x34143ff852316f9)) (q (w 0x69c0bf8a790bae 0x23720bfc7290a9a 0x208a0d3c8731476 0xd473f42a58376) (w 0x39ac05486e10b0a 0x117c3dc86950e46 0x37d44034035852a 0x2a66f48881028e)))) (q (q (q (w 0x1372170c3651015 0x13ec0cb4417850e 0x13d611d851a832f 0x1f22309c1c30fa1) (w 0x3ae443646438386 0x226452b86ee8d2b 0x2312370c8591196 0x204a394c38d1c2a)) (q (w 0x24b640b881b09be 0x1f82497c45f16d1 0x2612499c83709f6 0x1f7a02cc93700b2) (w 0x183c62849398656 0x3404119867e9283 0x4d2119c3150632 0x38624a1c239010e))) (q (q (w 0x8442b9495581f2 0x8ec50a42118436 0x366c2188ada92b3 0xe9c516876a8863) (w 0x18ac63a86608ed7 0x28b463b8641093e 0xe32237c40708de 0x154c4424963944a)) (q (w 0x2bd44394967910e 0x25b611d893e92d3 0x8fa4b8c7670b39 0x4fc3d546c58d8a) (w 0x11d42398a5692e7 0x20bc0de87d492eb 0x20ba4bbc08f0102 0x7140de87f5079a))))) (q (q (q (q (w 0xa244bb80350faa 0xcc582882e92f3 0x2aec03783b9067a 0x21c44bc88a504ba) (w 0x6341bf89de92f3 0x2344478897912ff 0x1cdc09486f70dfa 0x2606417881306ea)) (q (w 0x182c2f680af1cd1 0x32e42d48a4b04ba 0x26064c6898111a6 0x23443cd812911a5) (w 0x6b44c0498584ba 0x148c4c6898500de 0xdd42998a6f0a62 0x20ba4c0c5351026))) (q (q (w 0x25e43ea81bd12fe 0x1bf446888f1006a 0xdd439b81290dee 0x148c2a689771026) (w 0x29bc4c088a50a6a 0x234c2d481e2806b 0x29bc4098375006a 0x23b201ac5230a6a)) (q (w 0x56418341298b0a 0x153603e86ee83c7 0x1bf644d88350fb6 0x204a2a6c2870a99) (w 0x36a4458483586ea 0x15a42b188bd119a 0x1fd40e088129137 0x1f6403e88329163)))) (q (q (q (w 0x25de52b876e91db 0x1df24bcc54d0901 0x132c1d3442f885e 0x4f609e8dc70cc2) (w 0xd9c6fd84cd1045 0x58609f88e302c2 0xa0468489071581 0x232c42c88330506)) (q (w 0xe41f187f91132 0x3332265c4811202 0xbfc315477d8b3e 0x1b2c1d3849f0c82) (w 0x107a17fcccd0b4a 0x1fe418986cb81da 0x11f4330865f1066 0x161400280511492))) (q (q (w 0x295c55d845900de 0x14e449880930efa 0x28dc04c81871082 0x33342d2837f0792) (w 0x306459e82ff0aba 0xbfc2ae8a37004e 0x2d9a0c3cb3d0792 0x25da17fc54f085e)) (q (w 0x263432086610626 0x81c4c382ff08ea 0xbfe3be81870792 0x2224461816d1065) (w 0x11d42c28a5708fa 0x61c1bf8383199a 0x71a0c3c4590efa 0x153c68384c70cbe))))))))) (q (q (q (q (q (q (q (q (w 0x61c65a8e3b074e 0x169417f855d0706 0x61e1e48ccd167a 0x8c10684290279) (w 0xc4401482010062 0x8e19a810d030e 0x153c0e0842b0a7d 0x36d4656898d162e)) (q (w 0x198401186210872 0x8e0c38005066a 0x1a3c05481c30af5 0xf2014c075099a) (w 0x25d430485d71cce 0xd9c62c84cb04fe 0x240403a868f0022 0x4601180510902))) (q (q (w 0x446fd80291045 0x463b883830046 0xe3a011c29509b9 0x253a014c53511c6) (w 0x295c4ba809319aa 0x153c4808028827b 0x61c73a813d0902 0xa63b8837f0022)) (q (w 0x14741c781c102c1 0xe9c54684c30266 0x39d409e838314de 0x1dc41bf8011030e) (w 0x1cb4014846d000a 0xa47278e648053 0x61c3b8837f0022 0xa65af8cb88023)))) (q (q (q (w 0x22fa09ec0271435 0x15fa0b0c82f02da 0x9fc75b418786ce 0x174a100c391071a) (w 0x13ba02fc40b00be 0x238c01d420d9e02 0xca4329885685ff 0xb4431a442b864a)) (q (w 0x195c6e0859516f2 0x1c2421585e50c66 0x1ddc3d287870bc6 0xc7c01b84e5016a) (w 0x151440488011022 0x29c4606442b8c66 0x1234245880f101a 0x1d542aa84db0912))) (q (q (w 0x17945bc8687096a 0x204427280b505aa 0x151440a88091002 0x196432a821b0c66) (w 0x24b4105863309be 0x82e40d86330bf2 0xf6c32b83870c01 0x15343df43db8b26)) (q (w 0x1f7c0dd81c50ffe 0x1e541ed842b09fa 0xc7c24084e50eee 0x202440088110416) (w 0x2012105c81b0c66 0x68c031880706fe 0x206c0e287bf052a 0x106c1db880a87b7))))) (q (q (q (q (w 0x1efc389870d08ea 0xe7c3cc8c791922 0x2024400881105da 0x13f403a87250dee) (w 0xc7c3ca8dc109fe 0x13ec2a784590c66 0x110c10585230fbe 0x82e40d83db1272)) (q (w 0x82c402837f05fd 0x82e40d83db1272 0x2e0058db11b1d 0x9402cc3c500b1) (w 0xedc1878a2c876f 0x4bc330430f804a 0x4be24d864109da 0x39641fe8675048d))) (q (q (w 0x16ac3af43c588d2 0x2a6423f877287b7 0xa7e14f8b208857 0x56e1d3815b09d1) (w 0x215215cc2b91cdd 0x10be0e681d11ac6 0x3244308879106f1 0x17641b485bf09b2)) (q (w 0x120434884870eda 0x315a1bcc3670f52 0x1e3c2fe4439862a 0x16fc26c83790c22) (w 0x121c3b687b906d2 0x1ea425e84810d22 0x176401e842106ce 0xda41ee8b8e86d3)))) (q (q (q (w 0x142c2fe83190842 0x240424387b912c2 0xd9c3d484bd0902 0x218414485d9007a) (w 0x223446e88cf113a 0x223424089010872 0xde61a88ef286d3 0x35643b837f01a9)) (q (w 0xc9e14183270edd 0x3521eec5af0fb5 0x1fec1ee80d58636 0x70c113881887bb) (w 0x3563fd80d507ba 0x87e06a8287043d 0x21740e281bb0df9 0x120410f80d5119a))) (q (q (w 0x133405d830681ab 0x87e03a874502a6 0x34aa113c4d7068d 0xd1422343dd8776) (w 0x30a210c4cd0076 0x70c3de44398fde 0xa8c64187a6891b 0x18cc06a8aeb0c52)) (q (w 0x132e06f87fd0c62 0x12141c782870f79 0x13ee33885230a9e 0x1f8c0db89790fc1) (w 0x1ef42a2c7f30fd6 0x13ec1ba87df0386 0x132c18f86f70f4a 0x1236143848c8997)))))) (q (q (q (q (q (w 0x163c1ba8e110fbe 0x13ec05c82d101f6 0x1e944af82fb0cae 0x240436886e50f2a) (w 0x1fac3f18481063e 0x320c3f081f90fe6 0x1ff41bf87e70702 0x15fe1b983e289f7)) (q (w 0x163c05c86810502 0x1b940ba895f05f6 0x18f46418481006e 0x1f8c0fc84fb0c66) (w 0x16dc1a087fd0fe6 0x1fd4265837f0fce 0x24046418c5682eb 0x132e0ba87e90902))) (q (q (w 0x153c6cf849b053d 0x24843f244fb94a6 0xe8c490458f99ae 0x227c7a081c68b27) (w 0x29bc593853f0f46 0x1f942c98a791a0a 0x11cc26587711956 0x132c27280d48997)) (q (w 0x5d43f483670ffa 0x382430644cb8a46 0x3541f1802504fe 0x11fc01e84e50bae) (w 0x1ff429184cb0146 0x132e0ba87e906ce 0xc942a986b10cdd 0xa4426d85270f4a)))) (q (q (q (w 0x13941f1803b051a 0x12243f88633063e 0xa7c24c80d50f7a 0x153c6cf84fb090a) (w 0x1fa41b384cb14a6 0x17e43f187fd02ea 0x141c19941758fea 0x6dc3f0807f15be)) (q (w 0x1fda146c5290fbe 0x67c09083ef0b9a 0x1ab439189bf051a 0x2c0c2408487065a) (w 0x157c3de84890fe2 0x121414f84990986 0x153c6cf84fb08b2 0x1f82090c7ed02ea))) (q (q (w 0x39ec003428d8356 0x1f7c55a80e10fda 0x2ad414680250a6a 0x314433280250626) (w 0x5d409080a30b52 0xe8c2c78c508147 0xa3604b81c68243 0x1f8456981470f75)) (q (w 0x198418980e10356 0x294c26084c709da 0x9641c187e68523 0x1bc057828d0136) (w 0x1a343bf827f08a6 0x1fc43ef8291074e 0x24dc09086cd1a0a 0x5d40518a5308e6))))) (q (q (q (q (w 0x11cc02c40a38fea 0x5d6472830e8243 0x2fac53785a10291 0x153c27484c102ea) (w 0x18242eb80b48293 0x35462787fd17be 0x29bc3ef87f1076e 0x148c0a483bf1a0a)) (q (w 0x249a0a4c0a30a9e 0x5d606a87fd0a52 0x1ef40ba85450fbd 0x28820bac149090a) (w 0x14a44fc428d8f66 0x6dc29d87e08523 0x12143de82910fbe 0x18c427680e10292))) (q (q (w 0x3a8c5a086a10626 0x1f920bac0a302ea 0x13b458a879306c2 0x5d43f88a6f0932) (w 0x52423c847f1532 0x5c414687f082eb 0x2e82146c7ed0fee 0x1b3c56181ab116a)) (q (w 0x13a41d4828d0ab6 0x11fc0ba849b09da 0x4840a484591532 0x8c3ef40a38146) (w 0x1fe40de81b70f7a 0x8e1c087e90146 0x1e1401285310351 0x5262918bd88243)))) (q (q (q (w 0x1fcc3f587e312f1 0xa3639b87de82eb 0x24040ba87bd0386 0x1fe401187e10902) (w 0x1a7434b40238146 0x261c06a40a380fe 0xa4609783a682eb 0xa7e1568d7b1ad9)) (q (w 0x21d2187cd4701a9 0x8a1b0c7f901e6 0x11fe33683b781d6 0xd3a265c3a91d41) (w 0x11cc229434f828e 0x151631780d48a0f 0x15120b8c17101a9 0x163e24485510c2a))) (q (q (w 0x16560128e0914dd 0x37c22e6cc1701a9 0x282c33f4615876e 0x18a60e1881a8c43) (w 0x1dba317c0ff0739 0xf8a31ac8bb1b96 0x2a31ec8891292 0x21f20d8c6f30362)) (q (w 0x94c358465582da 0x156c30189168d1b 0x1bf669188d88d3b 0x1382384c15915cd) (w 0x2b32293c5270bc6 0x3bea322cbf90c8a 0x9da3afc4090a72 0x9de15b82ad04ea))))))) (q (q (q (q (q (q (w 0x35215bc86b1151 0x129406a47739372 0xb2e30782ca894b 0x35215dc2bb01a9) (w 0x189c06a42bd857a 0x18ae31580d48c4f 0x19222adc55b01a9 0x255c06a46498c1e)) (q (w 0x1576307855c8efb 0xb22312c62501a9 0x126c06a42c98c1e 0x127e24f80d48937) (w 0x12ba251c4a301a9 0x183c25944af8c1e 0x12ae25580d48967 0xb1a254c4a901a9))) (q (q (w 0x190406a42c78c1e 0xb0e16180d48c83 0x352160c2c101a9 0x183c2af477f94ca) (w 0x1e1656180d48abf 0x3523c7cab901a9 0x2e5c06a4791969e 0x1e8e5fc80d48f27)) (q (w 0x3523d3cb7501a9 0x2adc06a47a9921a 0x1f6e5b180d48f7b 0x313a3f2ccaf01a9) (w 0x2fec06a47ef8c1e 0x203647280d48ff7 0x35240cc84f01a9 0x319406a484f9956)))) (q (q (q (w 0x217665880d490af 0x352435cce501a9 0x353406a487799b6 0x23366a480d4913f) (w 0x35226ac4d501a9 0x346406a48e59766 0x243668b80d4920f 0x352490c60f1899)) (q (w 0x35e406a49279662 0xe4e1c980d4925b 0x35248bc91701a9 0x35c06a41838306) (w 0x1b3e36780d481af 0x35249ccd4301a9 0x383406a494f9bb2 0x25fe55a80d492af))) (q (q (w 0x3524c0cb3501a9 0x143c06a49859cde 0x261e67980d48a1f 0x3524c5ce3901a9) (w 0x3c4406a498f9dd6 0x1ec63d880d4932b 0x1da22cdc59b01a9 0x3cdc06a47698c1e)) (q (w 0x266677080d4932f 0xb4a4cdcf4501a9 0x9406a42d38c1e 0x24d649a80d4804b) (w 0x3520d4c1a901a9 0x183c350499d975e 0x3600680d48d43 0x3524cfc60f1b6d))))) (q (q (q (q (w 0x14c06a49919322 0xcc619880d480a7 0x352258c60f0961 0x32b406a46c18d82) (w 0x23d630788f4934f 0x1b2487c90f01a9 0x242406a406d8c1e 0x11be23780d49213)) (q (w 0x35245ac8b501a9 0xae406a40c5818a 0x56e0ad80d48573 0x352307c60f1135) (w 0x4bc06a442b8856 0x226e64080d4825f 0x35227dc4fb01a9 0x48406a41398272))) (q (q (w 0xa4614880d48243 0x3522cac59501a9 0x3b0c06a41b18362 0x1a7634e80d49357) (w 0x222206ac64501a9 0xd9401d46459292 0x14a43338074935b 0x26c618d803a8ccf)) (q (w 0x26d624385531c79 0x26024dcc6110cdd 0x186a198c33101be 0x1a441548e9105b6) (w 0x1bec2fe42db8902 0x3b4c43246fb8bfe 0x21d24c0c887110a 0x1cca10ec7f9043a)))) (q (q (q (w 0xdd448849c5855a 0x272609f84cc9223 0x1f1a4e5c739006d 0x20e443781c312f2) (w 0x27360db882110ce 0x31ca4e8c5350049 0xc741c644838906 0x120e2d4848293ab)) (q (w 0x3aaa4ebc07d04b1 0x51c3d749d98506 0x66613b819893b7 0x227c18780c912fd) (w 0x199418989f88193 0x148c4e688050f22 0x12944ab878f0a3a 0x9de06f80d70c62))) (q (q (w 0x324187805301ad 0x20ec3a6827680a7 0x129453b81830352 0x9de064830f0586) (w 0x3240bc81831219 0xb0c3de82768587 0xf2c4ca405380a6 0x12942788a7b0782)) (q (w 0x45c266882084ef 0x147409f827701c2 0x31c4bf4277894a 0x147402e82771076) (w 0x29ba02ec4a5126a 0x33da13bc05d10ee 0x11142eb86a5135e 0x219441088050ba6)))))) (q (q (q (q (q (w 0x1d340b98909129e 0x148c28b80c71076 0x25fc070818300ba 0x188c41040c7894a) (w 0xfbc20681d90226 0x60c02980c70efe 0x25fc070880d0752 0x29ba063c27710d2)) (q (w 0x203402980df077e 0x1f1a029c0c700ba 0x146a9405d838a 0x122c25e84da818f) (w 0xb0e3c3803684ef 0x1d21e0c32b0b5d 0x123c30d448b8e0a 0x1c162ec89b48a2f))) (q (q (w 0x275a44fc24f047d 0x7043ff428b8516 0x1f0414384dd121b 0x32c01382eb023e) (w 0x4140088932926b 0x372c28549338e22 0x115422c84731066 0x1ce410983a91062)) (q (w 0x12244148079006e 0x24d408281c501c2 0x90a285c37f1046 0x1b7c49989359396) (w 0x32c24480e10a16 0x268432d450b9052 0x20dc48985850486 0x47c4998011199a)))) (q (q (q (w 0x32c24480e10dbe 0x20ca285c50b1052 0x1164239897508fa 0x1e6441b465b8d5e) (w 0x11d438188330f82 0x1abc2c2845908e6 0x90c10983a90cb6 0x142c08280370e72)) (q (w 0x41607084891052 0x1c82072c0e50a9d 0x2074412882d0a46 0x20cc68a84ff0a9e) (w 0x5fe0bf8d9e8a17 0x244c285465b8b26 0xdfc41180e5106e 0x164417891d0222))) (q (q (w 0x1dc4388865b131a 0x244a02cc1050196 0x372c3b783130cc2 0x1304529854f08ea) (w 0x41408880590986 0x164070839c80b3 0x1f41ce40e580de 0x3960728456820b)) (q (w 0x15ec260c1590ead 0x10241bf87d10f92 0x122408283ef001e 0x142e195803a820b) (w 0x1643b8810501c9 0x23ea082c0e10196 0x2444ad44c18982 0x2a4266465b820a))))) (q (q (q (q (w 0x24ec528839c8e43 0x20fc260884d0932 0xfbc082865b06fe 0x1224070877101ca) (w 0x1a4a082c0590196 0xdc39c824308ea 0xdfc09e8051073a 0x1224070811f0022)) (q (w 0x47e08280590196 0x25e4037895b001d 0x1bd40e4870b073a 0x32c070811f021a) (w 0x127c1d3410d80b2 0x4f4214855d1596 0x47e0138583146e 0x1c840df871f0af5))) (q (q (w 0x43436f80e106fe 0x39202cc059020a 0x16608680590812 0xea4072c4890915) (w 0x139c070837f00a2 0x295c1c7405980b2 0x1f4717876e820b 0x1a3c0c4847512ea)) (q (w 0x38409e810d80ea 0x72602c80cb024a 0x17ca214c4f908a1 0x11d423988331b96) (w 0x20dc417813d08b2 0x16406581250392 0x494017802d023e 0x30f208fc0590196)))) (q (q (q (w 0x47c214898d0986 0x494013802f013e 0xe7208fc0590196 0x162428041c991da) (w 0x90c0cf84250b0e 0x1cec3a285ff0c02 0x372c18f80750eee 0x209441788331056)) (q (w 0x1efa0cfc489105a 0x51c55f881b13de 0x2a340e080c30312 0xbc016817501c2) (w 0x230a214c6ad1202 0x10a446387d10f32 0xbc0168175151a 0x1d439d82430902))) (q (q (w 0x4f422c819f0912 0xe9420a802d02ea 0x9c001845707de 0x12d42618125005e) (w 0x32c25984ad0746 0xcc04f8127023e 0x268c52980e100b2 0x27c0e280cb023e)) (q (w 0x156c6a9402f80b2 0x1c64145800e813f 0x3e388883b0e5e 0x1bc1758dcb04b1) (w 0x164589811c823f 0x3a013c0cb004e 0x11d402c80cb03da 0x139c013845508e6)))))))) (q (q (q (q (q (q (q (w 0x14ec3ec400f805e 0x25d409ec47d1066 0x11cc23a84590626 0x25d4641813c833f) (w 0x1984239847508b2 0x4f62c08585033e 0xc7c37b8975073d 0x3c087813d151a)) (q (w 0x11b44c684730986 0x384674802708aa 0x3e01784e700b2 0x11cc23a810d0c69) (w 0x20cc45d80aa804f 0x38401386ae821b 0xbc02c800f09ce 0x3c27386ae804f))) (q (q (w 0x4dc258413d805e 0x4f44c684990936 0xc08e802f004e 0x6ac0658059001e) (w 0x9e28989a2801f 0x3542017c1f91ad1 0x16ac332405983f2 0x2fc5c48496827b)) (q (w 0xeb4133848b096e 0xe7426680450116 0x6ae179876e833f 0x165a0f6c7b30865) (w 0x2b2145c89101fe 0x21ec1cd83970476 0x2d540078d6e85d7 0xe641cb81e2873f)))) (q (q (q (w 0xe5c1ca81ec83c7 0x10a61cf889083db 0x11461cc83950915 0x15da24bc7b306a5) (w 0xe6c1ca81f91206 0x19041d344b1912a 0x2040de87ca8967 0x7b4391882506a6)) (q (w 0x12d61cb8395090e 0x223c258c39f0961 0x6ec3f544c1896a 0x1304448859701e6) (w 0x12c414544c19396 0x223c26088251396 0x29bc487428b896a 0xfac0f144b190ee))) (q (q (w 0xfae43d84b11126 0xa8c09f83670a09 0x1e142a2851d10f6 0x12c614588670ab6) (w 0xdfc1d38401190d 0x166c37a8207182a 0x130614588670ab6 0x1304261c40d0f11)) (q (w 0x12c62ad84b1093e 0x21ec3fd85d70079 0x14c4260837f081a 0xa2c43384b10a46) (w 0x219c1bf82ea807b 0xf4175c8970516 0x12c61bf887a807b 0xa241bf81a310f5))))) (q (q (q (q (w 0x1b32260c28b10ce 0x223c13f897519ea 0xdfc43d81ed0346 0x130444c8383104a) (w 0xea0f6c28b10ce 0x24a40c585710ca6 0xd9c03a84870e76 0x21ec1cc839b072a)) (q (w 0x2274145886706fe 0xf601e889503da 0xfac0708623111d 0x209401e889112fe) (w 0xe5c1ca837f0706 0xf6175828b10ce 0x19d419088571b61 0x78c1c1882483db))) (q (q (w 0x219c01e889310f6 0x1d43a2837f0516 0x12c201ec28b10ce 0xa2c433803b06ca) (w 0x20240e187ca83c7 0x1faa0f1c1e30b5e 0x1944095889d0cbe 0x1cec318818b03c6)) (q (w 0xe54228807509b6 0x219c01e83990736 0x12d444784290516 0x62e5378a528257) (w 0x9fc1bf8c5910f5 0x78e14588671b2e 0x2264595865d1139 0x1d6c473858503c6)))) (q (q (q (w 0x120401b86311202 0xe641cd839509b6 0xf60958895007a 0xf601e84b5111d) (w 0x27a44c686410785 0x1dcc05385ed0822 0xb8c1aa87c511f2 0x89431385451272)) (q (w 0x360400280030f52 0x4ae0ba82070ab6 0x24b44ce860310d5 0x1ea42ad83a30fb6) (w 0x78c60c84ac83c7 0x81c002802d0256 0x27e04f812b82ea 0x5d42ad83090a89))) (q (q (w 0x156c18487da83c7 0x12b2145c09f02ea 0x5d40f1828b0322 0xe4a0c8c009013e) (w 0x74c12382c103d6 0x27c095855b06fe 0x16c20f1c19102ea 0xc242a283a71986)) (q (w 0x8942ad85a5018a 0x27c3d4817503c6 0x1f6c16081d283c7 0xe0c6d7853e844b) (w 0x29c208898d1cfa 0x64411281e3130e 0x156c0ba812b013e 0xc0433287a2813f)))))) (q (q (q (q (q (w 0x156c05383a7182a 0x4ac63787a28257 0x10440048985095a 0xe9c1dd83e5077e) (w 0x27c2ad80a7130e 0x190449386608257 0x102c48b41918256 0x309c2da803103a6)) (q (w 0xc62ad85f703ce 0x294c2088003079d 0x1dcc251849b0062 0xe8c04f80a7130e) (w 0x6442ad812b0f7a 0x3b3421b886883c7 0x62435487230866 0x153c070873509ee))) (q (q (w 0xf3c49c84ed0702 0x294c759820515ee 0xfbc3b983a9097e 0xe8c04f80a7130e) (w 0x4ac3ed82a30f7a 0x78c06a855b0c4e 0xc3461d40d58322 0x79c2768c270b6a)) (q (w 0x1dcc06a85f70062 0xe8c04f80a7130e 0x6442ad812b0fb6 0x112c49640d583c6) (w 0x261c06a80090822 0x156c095809f014e 0x4ae4c6868881ab 0x153a0c8c3bb1909)))) (q (q (q (w 0x156c09581910b9a 0x153a095c7fb013e 0xe943de88f70896 0x27c2ad87fb0256) (w 0x6462ad892c8257 0x64434e83550d9d 0x1f6c3de88e514a6 0x17242ad83a3074a)) (q (w 0x4aa0c8c0d50256 0x91a0f1c1911652 0x30ec4c2837f0012 0x26a440c82211d66) (w 0x30541f283bf11ca 0x172404f855b0742 0x64406a812b04c2 0x11ec2a7409f83c6))) (q (q (w 0x4ae6d2860881ab 0x64606188f30719 0xe9a0f1c6ff0319 0xac72342058c8e) (w 0xe9a015cbd3080e 0xafc28e42218802 0x23cc70b42258932 0x12641d34247915e)) (q (w 0x147c689817a84c3 0xa2e31f8de682f7 0x349215fc4070efd 0x98427642eb88ee) (w 0x383c02288b884c3 0x1b942ac8b0505fa 0x1bc2180c03d0d5a 0x4560028d5f022a))))) (q (q (q (q (w 0xf2c27884a5013d 0xd564bf809e8613 0xe5618f86f70e51 0x72c0d5886f0ddd) (w 0x12040a5808f04f6 0xe5e01e84871312 0x21c42c381c50b4d 0x1ee413d8e0500c6)) (q (w 0x320c14484871312 0x71464143998156 0x2ac1cc80811c5e 0x21c33b4399881e) (w 0x25ba1cdc03d011a 0xe8601e87af0096 0x22241d083811065 0x34041cd827d0686))) (q (q (w 0xbdc03180b905a2 0x27447088c505f6 0xe64465885910ea 0x262401b868b081e) (w 0x22221ccc395090e 0xe0432243a18702 0x23144bb81b5079f 0x12c0c643eb872a)) (q (w 0x4344b78ba304fa 0xb446808d0b07d6 0x1a3c26982fb0172 0xe54031868b1312) (w 0x27401b848700ea 0x238443a88591196 0xca1f5c03d118a 0x2c14214c0e11ade)))) (q (q (q (w 0x1d43478875073a 0x25bc168867e886f 0x9cc04182fb05ee 0x1a2c1408283086e) (w 0x232c01b839500c6 0x2314470887510b2 0xc0221bc03d07d6 0x12043b7808904e6)) (q (w 0x30a225c0ff073a 0x114601e81890e7a 0x214223dc58d1d59 0x12b60e581d11d8a) (w 0xbe2258c6410c55 0xf2c0ba44b58dc6 0x1f62016c309005a 0x1b1a184c817036a))) (q (q (w 0x1a8c0c643cb8f66 0x1ac225fc8331caa 0x12fc0c282d7084e 0x26bc34f8e5510b2) (w 0x205c56982150d4a 0x63447886f70b72 0x16e425f82531066 0x20cc0c688f10dee)) (q (w 0x95c34185e885af 0x2ec00a841d0092 0x2ac40cd81850ce6 0x25ec34f89af0186) (w 0x14a437b86f911e2 0x191401d4185807a 0x107613886dc84af 0x1d431e851b0d1e))))))) (q (q (q (w 0x191440b88891066 0x5dc25fc13f084f 0x1b720b2c16502de 0xaa412582151d8e) (w 0x146c12b863d0d1e 0x216403a84cd0a0a 0x205c44488331196 0x13320b7c03d0c8a)) (q (w 0x85474b417781fe 0x2404348838f071a 0x133429a846484af 0x25fc07081131066) (w 0x44e25581650a3a 0xa8c4d78b490c55 0x3fc22282d90d4a 0x6ec19d42d986d6))) (q (w 0x18ac3308abd057a 0xdac16c883302fa 0x14742918535102e 0x22dc44484ab02ca) (w 0x89c8750226 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14794586003383372562438),(3,157235464626198),(5,9187564043223227007144),(6,8043744285425212391538),(7,14161666199),(8,136903090692231),(9,3568508561317665567577733999289327069268459530),(16,136904701501641),(17,14429650968),(18,995415378846400626),(19,995413179554685074),(20,5050916749138848424991060429242575),(21,8855495625552529318023),(22,1058472920454586482),(23,508963386432888854),(24,2765619115073187683853327991137435515696070770),(25,14362787926),(26,1121522765885300838),(27,420),(28,925756),(29,491576),(30,67),(31,8855405529915917942896),(32,128103306305670),(39,63778922627101),(40,14362820694),(41,986406528108871734),(44,463901001410355222),(46,100065826226192),(47,1062978718636040331),(48,2914837795464362057750),(49,8120623152),(50,50583642456090),(51,1116992773749702686),(52,8486213926214160539698),(53,1080993112984207494),(54,995405479415799838),(57,72544183235002225621434480),(58,428),(60,8671005660219421343883),(61,12322888955985366491143),(78,1080990366620844071),(79,129208120197234),(80,145657469730896578290034604044681771958290),(81,100955858443749603603111953),(82,7933045807684426907800),(83,129207784546474),(84,8043618172539943247899),(85,925752),(86,58830449360938),(90,66528171884636),(97,157232243359766),(98,9187537018878160076914),(99,1040455772025569427),(100,8338914727845095194738),(102,1121524415823773900),(105,64987511238522682488291475),(106,14765686929),(107,1099002568590942322),(108,1116992773749694494),(109,86871082917903),(111,15705358563),(114,116004315774998),(115,113260302041103),(119,11437526317883373985814),(120,8121098295),(129,118477903405421912725274630),(130,175937967751228),(132,1035927979517337616),(134,1117024661198323742),(137,616566683193807928531144818800),(138,8523413695980551921811),(143,594273786597976320471179124766),(144,8523391175782653059186),(145,8855279415932480438384),(148,1612416773058781282),(149,1085497266796888209),(150,12322888959833724805134),(151,1121514519010951282),(152,8855473046524315656291),(153,66499000698567076326113426),(154,56628540162062),(156,121510330515570),(157,1116994974383554617),(158,136905372401833),(160,123615100178952994481725446),(164,1711543796973150267),(165,5301854230),(166,8855148787899491303453),(167,927827844632526872),(173,75264155635162102235725938),(174,1080992564033462302),(175,1825580289944514897476308764278790),(176,1035947771666677819),(178,1080984317495238768),(182,6107389983),(183,594267439737468364271726575634),(184,8634062631926278717554),(186,1058472919313989746),(187,47832447049754),(189,66499000662538279307149450),(190,16442425404),(191,1085484071851900958),(192,8892168412026620747834),(193,120410952753266),(194,53337545223216151992012019755085152271),(195,483345),(196,157232243326990),(197,132505849684168),(198,157232243359758),(199,121508719665298),(200,270246766048395286),(203,15201202598604196995097),(204,4243016879569862082582),(205,1558296054712582170),(206,3394610782210705539086),(207,2312449737668424247285254487007254),(208,846853145309220564801958363154),(209,483376),(210,94909310753744483003056154),(211,11807033228536776048688),(212,8523382168583935721586),(213,30239791308823),(215,123314603015258981840576578),(216,9187564043225106022514),(228,8855148803294062960662),(233,91819019944070),(234,94018043199622),(235,98416089710726),(236,124804368777350),(237,111234457600773039487164461),(238,1288079526509109279),(239,14905419600110310195234),(240,92918531571846),(241,252227969492402190),(242,99515601338502),(246,616566986015743304429209051250),(255,10847144912192706764806),(256,11806979151805337927736),(257,1040455771018895529),(258,1121531011081502901),(260,9187564044875917443254),(261,1116978477213294620),(262,1035946123070857366),(264,1612345298024603689),(265,1540278906820018198),(267,1035946125755531464),(270,72542264476330953554747414),(271,50032745373715),(272,1058466323184050376),(273,8855419042361449373723),(274,8486488680436583743642),(275,100948589850123809736286222),(276,8670987639219748421766),(277,72846414698920232821072078),(279,711652309847171095),(281,960732748074450556284108587042),(287,10994736881380184383498),(289,1540279456911474710),(291,355817359602343961),(298,2028404386284037923462673126735878),(299,1072090532096617398152890515498),(300,56628540211214),(301,616566986015657720641381187614),(302,1058466322915647630),(303,1504323227123007502),(304,986406529585971350),(305,1504313881341321230),(307,463919145969901590),(310,7583784977),(315,517967839459205205),(325,69520835506141546326319119),(326,1441237652866998296),(328,9187446934790850691186),(334,1711429987989159965),(335,777520040665260331767880409137),(336,21476352059),(338,102264849514526),(345,11289668611578937106450),(346,11289920813158069854226),(347,1080977169931173903),(348,68312352552513623454531698),(349,102816485367922),(351,8670956121173276180594),(352,100617327632498),(353,371),(354,3691380761),(355,837769598330101875),(356,819754100241612915),(357,837768498751094899),(361,8080637788417044865139),(363,594258977182745922239916621838),(365,517972786523103285),(366,1117025214175879373),(368,927827290380279867),(371,7674777888648294695046),(372,483384),(373,1085485721588998279),(383,12483526712),(384,8782565635006407006921443971874822),(385,86447051359343370377756751),(386,247607957051781775102520213519),(387,1558295504352788506),(388,1080951329259749392),(389,136351656902704),(391,1017933926738837618),(399,413),(400,136905372393641),(403,335897),(406,416),(407,2434136757675242939008448914014232),(408,9187564044872695849074),(409,1504246261309063182),(414,1058466322915647647),(415,21475295249),(419,1504246261309030414),(423,27505128679287941501263894),(424,1058470171944542347),(425,1504245711217672206),(426,1058472920454709362),(429,517972787932479526),(432,8855256894083166822423),(436,9150639005135377670199),(440,12617969311018801094687),(444,1058470171944542394),(445,9150422813659485626426),(446,9150548930945954291766),(452,270242368001851406),(453,36574286205931623916429337),(457,1117016964482875506),(458,136355549462588),(459,100060860121119),(460,1117024664419942582),(461,1751943688038268943),(462,2080555022),(463,15503909071),(464,131952066560058),(469,1058466322848489614),(473,12027664488512367419398),(474,12027736552154121953286),(475,968357486459609111),(478,1085481323139809415),(480,8120377361),(481,1117024664621293736),(482,8892389103253648261258),(485,43985767284767),(486,247724369865023502),(487,1080951332213227581),(490,216193674915266574),(493,136905372598441),(494,1085494517682487497),(496,7600896314770914394139),(497,491568),(499,7416487435122425118868),(500,86871149625372),(501,1117024664419745904),(502,50031738740750),(506,12175256455500821782538),(507,12175328513094859710474),(508,12175328519691929477130),(509,8523382166934332252302),(511,1450044),(513,132505983885372),(514,1062978718434410635),(519,1117024662809133134),(521,8634062630277010899082),(523,3959660561),(526,10551803349480799199261),(527,252227969492369422),(528,265743168031678486),(529,393245),(531,8855274911783164182554),(532,1040445325590577175),(533,8892366589653826519154),(534,596757829582484924594896044208),(535,1630431714076123171),(536,1121528813870227632),(537,1504245711217672223),(539,9150666038282174726175),(540,3189129079498663883898924197566310465832894470),(544,1396146123604959254),(545,66528171720760),(547,30790016974870),(548,544983387359035417),(549,4206249493862954754079),(552,14943150779228225789974),(557,202317723689040),(558,103367400792108542871592982),(562,8855274911783164182555),(563,544999334170427496),(565,579421832554398342737652990090),(567,75264524660120517112094834),(573,113652235457531251960594505),(574,62129386946608),(575,6715326495137976279063),(576,432),(577,9187564045973415370897),(579,424),(581,47834259308566),(582,86321863729176),(585,12470404365078758055954),(586,12470512451469814947858),(587,43435675926542),(589,118211795902578),(590,968387733029568659),(591,120410819158130),(593,117112149532786),(594,120410953375858),(596,118211661160562),(597,120410684416114),(598,1612415116274950179),(599,963886882650996851),(600,1121513419297931378),(601,1121531011081502834),(602,2066283061724846440470),(607,8855274911783164534896),(609,1058470172011749515),(610,1049465171444646094),(612,32438948806682),(613,936862531476611143),(614,2080587798),(616,114860719424482289627127837),(618,9187577556224219463794),(620,3959832618),(621,63779392733266),(622,3959816221),(623,544999334170386520),(624,7785513052),(625,10552519497145680912398),(626,66528171753532),(629,968389381894381715),(634,58827899101210),(635,132505178193935),(637,1085493968799195250),(642,32989308665882),(643,132505044336782),(644,58827899101234),(645,8120664089),(646,925755),(647,126037084249176273226006554),(648,517972787932512298),(650,3221569574),(651,522480784801194034),(653,32989308600346),(659,63779258458189),(661,32987429388305),(663,247616118703174372530829410332),(668,121510733349021),(669,30788406132753),(670,43432789852177),(672,36574249204354882658869273),(673,517946946456313882),(674,124258908258418),(675,189172077151043598),(676,10552519497145680912406),(677,708174245916458614943049252976),(678,15975330764081374421009),(682,194620672491619),(683,194621209395299),(684,1288077325875011610),(685,129208120270962),(686,15705333875),(687,15436898419),(688,837771247731761298),(700,8486204914619946098710),(702,7600896314770914009110),(703,393261),(711,97863179329587),(712,16107307068),(713,1085485721589457035),(714,1049460223642288242),(716,13282160193960348811304),(717,1017933924591100018),(718,13282196226605859799080),(726,1085494518957547689),(727,458769),(729,74962293200719307437859016),(739,8670956116774760177821),(744,136351656960057),(750,202317723697256),(755,1441238752646594590),(759,1058458625931436205),(760,131955220398129),(770,131951999025182),(775,1666451723256750181),(777,119857304256528),(778,83566574952471),(781,63779392602162),(783,50031738740758),(784,487303293079914278591639439115360198246434),(785,355825057190371350),(786,124808731189362),(788,136349173612572),(789,134154512908402),(790,50029859676174),(791,47832447049742),(795,481935193209561117),(800,136905641074802),(801,102265117949968),(802,1080966175620202557),(804,134704402956403),(807,85771571142672),(810,927843783927250975),(817,136904768422005),(819,481935193209544730),(820,1450040),(822,963870386419859479),(826,1085496716772851885),(827,14351864145614343323654),(828,1292580927314640918),(829,14499438098204019736582),(830,14647012050793696149510),(831,14315123789751604543522),(832,2312442300355490579888528234397714),(833,14942159955973048975366),(834,15089733908562725388294),(835,15089887040847405711394),(837,3449143),(838,277331515939561726011110653986),(839,3514655),(840,3547451),(842,8043618185727237677083),(843,1288072926217814033),(845,157232243326993),(848,1121528813870276723),(851,10588822942266880737311),(853,265738768374538254),(854,3547423),(855,936862535235387531),(856,277331515939561726010775109666),(857,14794739135668052885538),(858,3187043),(859,2069053383902744706177133699153926),(860,118211795673235),(861,3186987),(863,1121528812528042168),(864,1121528813869965426),(866,14905446625006609326090),(867,1504246261309030431),(868,117570471193471488694116358),(869,3209985696794954375182),(870,14698545352),(872,3547439),(873,3186995),(876,3318087),(877,9187428909396083916950),(878,1288061931101593614),(880,15975961310915394265102),(882,3547447),(883,927821796849270862),(884,2028471242300489109506482273075206),(885,50180425894265383714990096123265630242),(886,98967590625448),(887,130869909619362316039741454),(889,1121528813870252205),(893,61146921975065661993044060364001869858),(894,9150666053128802877545),(896,9187564045425672847533),(897,136904768413849),(898,517976086736068650),(899,3318099),(900,1414180314733232159),(902,15052993570294320398402),(906,1062978719843827884),(908,1035908187906162790),(909,1035945575932190859),(911,287),(914,3514703),(917,3187027),(918,321),(919,1080944184179867760),(921,58827831918618),(922,1058472916629209118),(923,21475762205),(925,3514711),(927,1121528813870244013),(928,8043600154838469697559),(929,517964540790104090),(930,3514715),(931,12765664862997775466522),(932,136347495104528),(933,1116972981198831736),(934,1058466323049701515),(935,1053963273782313099),(936,9150638968851158327395),(940,2951834876848101343246),(941,3449191),(942,12766061192959392145434),(943,8080619774019407945867),(945,810742502202261534),(948,1067473522573025395),(949,9187564032779678744752),(950,3481963),(951,458800),(952,118211393020039),(954,122408203798455938494070850),(956,1085496168627437740),(957,157232243359761),(958,842271545871089778),(959,986406529451376754),(961,1360145915297710094),(963,3449203),(966,1121528814138876111),(967,1017933926604423282),(968,1117016966630621298),(969,120410953326706),(971,12618117929806504124441),(973,1085496166949920910),(974,113259965956124),(975,1121528814071316649),(976,1121514518809747640),(977,9150643533480191475826),(979,1121528813870293106),(980,1058473471284658290),(981,2080587790),(983,5301854234),(984,1121528264047370354),(986,1085497266461343889),(987,277330306866150144393750085666),(989,176473696845846),(990,124259646742642),(994,98968060395688),(999,32987429421073),(1005,124259109585010),(1010,1121520566459342962),(1015,1121528813870358643),(1025,175925820325917),(1030,120410953269362),(1039,1441218405171699737),(1050,126454307012669),(1053,819735405792378934),(1055,837749804301860922),(1056,837756402579759239),(1058,8633787858466026315806),(1059,819742001720664094),(1060,1067469673812541582),(1063,118209782112370),(1065,2312442300355490579888528234397719),(1067,136901480063090),(1069,2454431560583041301546289728946210),(1070,986399381619105906),(1071,508966136889966640),(1073,1085494517749383337),(1077,74962256311735308865028210),(1083,986406529787306098),(1087,950359037580492934),(1093,1062225097152077373564198781040),(1101,118211795402866),(1103,10994750418568285085706),(1109,1116994972370288697),(1112,126450682527768),(1113,8043708259925788049435),(1114,1017931725836279922),(1117,1116992773749678110),(1122,1117024661197946937),(1126,1017933926738862194),(1130,175929981100087),(1133,11807033219734508625975),(1135,1080977170870697999),(1137,12483526717),(1140,196819561537571),(1141,113813011112078),(1142,1080950781652107279),(1143,16712007737),(1144,3383583),(1146,8080637785666051260531),(1148,1058470170803470504),(1149,1288079525166702614),(1150,11437233557518913028111),(1151,1058459725644046478),(1152,3547457),(1153,359),(1154,986402131270672523),(1155,1121520564580032626),(1156,8670956121169920614514),(1157,8892393607397393727544),(1158,86871686496284),(1159,1058466873409724530),(1160,117279825469321911719968797),(1161,1116979579207491614),(1162,282284484801080870261500461090),(1163,71032952232058840738758770),(1164,132506721591345),(1165,2312442301262406305528384630046738),(1166,968374535332282392),(1167,1117021357562339383),(1168,136904768725107),(1169,3383611),(1170,594245071879327059109264850984),(1172,3481959),(1173,12281397278),(1174,124259109830770),(1175,1657386792527716369),(1176,1058466873409683663),(1178,48384350765078),(1179,118211460325511),(1181,116562259992721),(1182,1360130521396756497),(1183,1360143716006101034),(1184,136905372541043),(1185,463914196288331787),(1186,21475762232),(1187,75264229273503114548084790),(1188,1080949679992578107),(1189,114363101986887),(1190,118210788794503),(1192,1360145915297792014),(1193,91282533294887394091450382),(1194,11437373171306787553299),(1195,1049459124130234482),(1196,58827831902222),(1197,113812742217870),(1198,282280554095039643588122443794),(1199,1396182408629731366),(1200,175925820325936),(1201,1441288230401441847),(1202,118211527385238),(1203,8634112156672665083962),(1204,8634112154473641828406),(1205,131955691208861),(1206,11142315362309506523184),(1207,117570471175457090184601610),(1208,15053083657681976754216),(1209,10402127886),(1212,450396248902721553),(1214,3416379),(1215,120410952876146),(1216,886435798775119776134854410298),(1217,121510733422799),(1220,3481903),(1221,990912327095312498),(1222,14228791503),(1223,1058472919582482546),(1224,1058473471284396146),(1225,3383607),(1227,1116972981198831730),(1228,968388832742522994),(1229,986406528176250994),(1231,134704335847539),(1234,1116992773615460380),(1235,1121520566325100658),(1236,132506722140336),(1237,136901345615986),(1238,3959881757),(1239,3416445),(1240,4026982425),(1241,990912328437547147),(1242,517973337956999210),(1243,120410952876179),(1244,14020043469356679004211),(1245,32988570370062),(1246,927841589400092687),(1247,3416411),(1248,968388282987126926),(1249,2744607),(1250,517972784979566618),(1251,8486484121853924925523),(1252,10402127894),(1254,12215099446),(1255,128653330300989),(1256,995413728974577778),(1257,13208413754460270542886),(1258,175929981108279),(1260,487304290122605574901487157185215698616354),(1261,50033080918045),(1264,282270278373146871828672757766),(1271,175929981067281),(1273,101716705247376),(1274,63778922659896),(1277,1035947773277192231),(1281,27649343544),(1282,4464639043075850993704),(1284,264949393987766173110248816646),(1286,1116979576859156510),(1287,3416435),(1288,21475229725),(1289,32988570402830),(1295,1666398390298755122),(1298,136349642858551),(1300,1117021362931564587),(1301,990912328639144095),(1302,132505379938511),(1304,1612345298024710199),(1306,129207784136843),(1311,986406529451647123),(1313,990912328639144083),(1315,3416427),(1317,1121528814205788361),(1321,16175038671),(1322,1058466323049865370),(1323,16107307057),(1328,118211393167510),(1329,968387733030002838),(1331,1040449725315760270),(1335,14832853192),(1337,968388282987135177),(1338,936862535503691847),(1339,120410617782426),(1340,9150670557827942711496),(1347,175925551767569),(1348,16711614569),(1349,16710967353),(1350,1121530463741853896),(1352,233649442471950),(1353,132505044336838),(1354,12765628834750780792858),(1356,16174973137),(1364,3209985700644520189978),(1367,1035911480870232088),(1373,1058466322915647686),(1375,819734300642762767),(1376,1288077324264357913),(1385,21475295261),(1386,262471398731836522570574807046),(1387,1085496168627806416),(1388,1630365194696540234),(1389,1121528813870252208),(1393,64987548258139110620332170),(1403,1085494518957400233),(1410,1288077325875011598),(1418,14430126215),(1419,114363102478471),(1420,968389382498762887),(1421,12765628834200219279389),(1424,1035946125889749192),(1426,1414162721943052317),(1431,136904701657257),(1436,13208386729564038815782),(1437,8560329705974331457736),(1438,1040455772629557383),(1440,136905574195431),(1442,113260167282749),(1443,8671005660219757420744),(1444,208923651702844),(1445,12618090908207934595091),(1448,7302553858654636807934968194465862),(1449,1058466323251216591),(1451,1121528814205984976),(1453,29922832695026112912244742),(1461,1085496168627699916),(1464,1842027227269890082),(1472,13208332681419566997559),(1473,121510666248348),(1488,7933045807683017572498),(1489,14942159955973921456143),(1490,255045873673483131460744527882),(1496,1080993118353596618),(1498,1080993118353457354),(1500,1058466873409249419),(1504,114363101405199),(1507,1058466322848104590),(1515,16711614581),(1516,1711543796972093499),(1520,13208337187767973437495),(1531,127008022667399),(1534,118210789040281),(1535,122105972343534686665277474),(1536,1378133375638200343),(1538,1085496717980950733),(1540,1630361895557636173),(1541,13318999609771288756258),(1545,1058466873409495179),(1546,127008761258150),(1548,127008022642823),(1549,1085494518219350199),(1552,1288108114348269599),(1555,9150666051479267508390),(1558,132506856513737),(1559,14429085719),(1560,1666466566462398514),(1561,1414224295265525810),(1565,1044962122311057576),(1568,12765664862997775114269),(1570,1085496717980852429),(1571,1121528814004502732),(1572,172630506692658),(1573,127008022913159),(1579,21475319864),(1580,21475319856),(1581,828762947891413043),(1584,1612416773058781222),(1585,13208990287230585585702),(1590,129758144053347),(1595,986403230916870298),(1596,21475827765),(1597,1121528812259319953),(1599,1085497818096500936),(1601,136351656902713),(1602,1058462474557808840),(1603,1058470170803519626),(1608,15089945614031377539106),(1609,986399382491603098),(1610,1666395090622799925),(1614,1040445877025063113),(1615,1693419988063158360),(1616,13208413748962376736809),(1617,282280554205729115229634494482),(1619,114363102478351),(1625,1085496168627699915),(1629,1085485721589465289),(1632,10551947485560669921311),(1633,121510196502728),(1634,1338782651207984607975840436797446),(1638,1044962121035997319),(1639,127008023109779),(1640,136904701190297),(1644,118211594543305),(1647,1950089428668301334),(1648,1080993118353195178),(1653,118211392749703),(1655,539769060099315557196938428422),(1656,175925820260381),(1658,136905372541104),(1664,1747451634491203618),(1665,122407096840658888262115334),(1666,14832697501),(1667,13960282269),(1668,175925820301337),(1669,1819509228529131554),(1670,819754099772031030),(1673,120960977551507),(1682,968388282986668167),(1686,1116991675178483832),(1689,13355929156955920539687),(1694,98416425255046),(1695,986402131404865678),(1705,1040455772025569414),(1708,131957301944492),(1709,1040455773166624934),(1710,1040449725651321031),(1711,8523413693780991590534),(1712,1058470171944542378),(1715,11031603344631304355874),(1718,11437499272096421175334),(1719,127008023109782),(1720,1058460275534078091),(1729,1693419988063158328),(1730,21475319825),(1732,8486488680436583743688),(1736,166037463367722),(1738,1657391190910009447),(1739,132506722099376),(1740,8892141388778314014750),(1743,16175038676),(1744,1085496717980688557),(1745,1121528812594897041),(1746,132505379938449),(1749,1288077327485624345),(1750,1630362445917470779),(1752,124806650757288),(1758,1116992770998689846),(1761,130304208887976),(1765,1080950781651591198),(1768,8486430102296889712670),(1770,1040418382992457758),(1771,136905573703833),(1773,87421375152144),(1778,927840490828922958),(1779,1035941176207327271),(1785,1053944579600334891),(1789,7896044219949998620695),(1790,963870386016215063),(1791,8486186851288941322263),(1792,481935191867383825),(1793,1035926881885814886),(1794,1117019163639873575),(1795,1085495067438088337),(1799,11437373169657520111647),(1800,411077715929231053555777610326019267510278),(1802,21475762236),(1803,175925887426585),(1814,91284894117785883143143462),(1815,1116992772810154000),(1819,1441288232415395900),(1821,1040445877024596103),(1823,1058466873409659027),(1827,1058466322915647623),(1828,940900323176949429703350386746),(1829,1085487920612253835),(1833,86447051251231686191079479),(1835,8855419025868774957083),(1836,1085496716705767594),(1838,1085496717511073962),(1843,16174932061),(1854,14765686991),(1861,891425031574052344718489354278),(1870,11142108172536653242382),(1873,136905372786872),(1874,8043744286519219970071),(1876,1010267275345448851108805279782),(1877,487304290122605574901487157182466651111458),(1880,175937967849528),(1885,100065222246449),(1888,1612413468081176614),(1892,1080992567254687822),(1894,1117005969499996217),(1896,936862535504150543),(1897,13208386729564038815799),(1899,931005871798895159290219675704),(1900,9150269673679834308631),(1902,94909827478753528142594168),(1903,1080992565912535083),(1905,927843788423381007),(1907,6862891436128740794384),(1908,8670956114573656211590),(1910,708163969013848120577982390350),(1913,8670987648569691291786),(1915,932356183070220359),(1918,74961924180243597642252408),(1925,981886983817895994),(1926,86446239720617425618026527),(1929,15052930516600733884422),(1932,981871590654828571),(1934,120410953146515),(1935,166033839439910),(1942,1035914235689615384),(1944,1080950231963402264),(1946,203417369329699),(1950,2312442299146564760276648040136722),(1952,1085496716705276043)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568061 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbb444488c505d1 0x18ac1b3817c857b 0xaf20bec4ab0582 0x2222089c8750226) (w 0x59428e852302fa 0x295a089c4ab0226 0x91c3fc89bb038a 0x2741ae88df06be)) (q (w 0x156c2e588a91066 0xdfc43a8a550702 0x44c002877d0a8a 0x240b284ab0a42) (w 0xe7403783fa82fb 0x3fc41980df0392 0xdfc43a8ccf116e 0x104c28e862b098e))) (q (q (w 0x12ac2a2817d01be 0x1400481130efa 0x44c1c0883302ca 0x5f63b385988227) (w 0x14120e4c1bf102d 0x91e444864508ca 0x25f43708b250391 0x20cc46f832d0902)) (q (w 0x7261c188890546 0xaf645481b91ca5 0x6cc52b8cf1102d 0xaf415b8b051066) (w 0xc7c03a86f70d1e 0x22dc44481c910ea 0x112433088e08393 0x72443a87f90546)))) (q (q (q (w 0x44c16382df116e 0x14d41c1854a856f 0x59403a868f0a3a 0x13b415b81c901a2) (w 0x34400280091a7a 0xade69e84ec8393 0x23644698edf0a21 0xd9c28442bd94aa)) (q (w 0xa8c46c8889058f 0x3440b281c914aa 0x20cc46f862e8393 0x20cc6108d3e85b3) (w 0x115216fc68f02ca 0xcee41989831842 0x29bc52144138d1e 0x11141dd833a888b))) (q (q (w 0x290c45b88750d1e 0x12842898e7c8677 0x21d445b82df0676 0x263455d42df8702) (w 0x1a44619433b8776 0x1da43c585d306d6 0x324c1d3861d102e 0x24779833b0aa2)) (q (w 0x128424481131112 0x170219dc1650a26 0x2d6c02684458cd6 0x187412881f103ee) (w 0x1db450789510f06 0xcb430d82db1312 0x3b7c4e28509090e 0x34fc037833b11b2))))) (q (q (q (q (w 0x59405984890a26 0x11260898889055a 0x44c52a855d018d 0x31e0b28521089a) (w 0x7bc3c1837f1111 0x1bc22680c70b06 0x26242ae88d90a42 0x44c0b28a55090e)) (q (w 0x31243088670818f 0x2224291853711c6 0x305452b8d90889b 0x25f422683a707f6) (w 0xcb405687a51312 0x31c76f831f090e 0x14841f7851d14ee 0xdfc089855d11b2))) (q (q (w 0x5ba1fdc16514aa 0x59415e416f88ca 0xfbc1bf83fb0226 0x252215ec1650a42) (w 0x263422a43fb8a72 0x31c1fd83a30776 0x31e44481650a3a 0x186c28f83ef0889)) (q (w 0x1db406384890892 0x3b7c2848115090e 0xab40b288d90aba 0xcea063c1131112) (w 0x31c71f8a55073e 0x44c44482ad02ca 0x23b43708480818f 0x122a08ac3811066)))) (q (q (q (w 0x122407f839d1782 0x128449d83811066 0xdfc43a84a7116e 0x3b7c28a4115822a) (w 0x31c2af809d1de6 0x241c1887514ae 0x23b419dc113022a 0x11164ac88d887f7)) (q (w 0x11145e3833b0135 0x594004800514ae 0xcee1fd81151112 0x6240c680fd0d91) (w 0x1a3c44488591066 0x14521fdc03d00ea 0x121c4c48783060a 0xfec6804305807a))) (q (q (w 0xc44189876f04e6 0xe0c419830503de 0x32c46588590166 0x3b7c25388b701a2) (w 0x222424488d905b6 0x1872065c113022a 0x21d415680c70262 0x23641968a0f0196)) (q (w 0x44c08a88890912 0x324c23282d6818f 0x2542af85230776 0x3bcc71f8abb00de) (w 0x31c2db8407178e 0x128408a833b1276 0x25608981650012 0xab426c40c7857a)))))) (q (q (q (q (q (w 0x44c76f80c710ea 0x22240b2809514aa 0xea41c08412818f 0xb7c469809d06b6) (w 0x21d452188d9116e 0x295403a80c706fe 0x32e0898165012a 0x1bdc43a835f1c2d)) (q (w 0xea427587f9063e 0x357c469809d06b6 0x44c2ae800506fe 0x5940638a5511b2) (w 0xd72068c0cb012a 0x2b411880d1056e 0x32c6af88d30aa6 0x31c1bf852107de))) (q (q (w 0x25452a88d90aba 0x44c0b28009000a 0xdfc43a82d9012b 0x52a063c8b70702) (w 0x129c065c4ed01c2 0x22a41c08833018e 0x25ac32440c7812a 0xa8c0e482e3048e)) (q (w 0x34608980c7012a 0x52a08ac55311b1 0x22dc45487f901da 0x7260e0816e8263) (w 0x72441980950261 0x25608980c70166 0x129c004803f09d9 0x3ac10e403f812a)))) (q (q (q (w 0x4c643a88330ff2 0x4c406980dd02dd 0x22240b280b3007e 0x129c0688113018e) (w 0x2560dd803f812a 0xb1201fc383007d 0x26dc45b40d194ae 0xfc10e80e106c2)) (q (w 0x44c0638889012a 0x6cc1e78104807f 0x25618f86f70372 0xc22063c31b067d) (w 0x1bdc18d80c71006 0x1fe41c18875063e 0x1f3a04ac3a1012a 0x25441980c786ce))) (q (q (w 0xfc1bf88890446 0x70c3ec80951066 0x1fe418d853a81a7 0x21d430a81c30fb2) (w 0x25441981c101a6 0x37601e897881a7 0x222411182ad0969 0x34c72b84cc8227)) (q (w 0x4c601f80951066 0x230c41988ed0c59 0x25401f80d3102e 0x20cc0988615038a) (w 0x2cc0b74131812a 0x4c443a837f012a 0x9c41f1409581a6 0x41c27640d38a36))))) (q (q (q (q (w 0x59601e8a088263 0x19f20b7c03d0ee9 0xf400041b3807a 0x72601e86828003) (w 0x1c3210ec03d0d09 0xf433b4247807a 0xaf601e867a856f 0x340a16bc03d0a5d)) (q (w 0xf45d242d9807a 0xb7e01e885a85b7 0x38420a0c03d0281 0xf45d142e3807a) (w 0xcee01e896e8613 0x1b2212ac03d04a9 0xf40af433f807a 0xd8601e89e082bf))) (q (q (w 0x2821d0c03d0ddd 0xf400940a1807a 0x6be01e81ae8027 0x33121e7c03d0a99) (w 0xf421c43fb807a 0xf601e819e8827 0x21d404e8cdf0901 0x10e643a819f8636)) (q (w 0x16bc3ec81b51d61 0xc6c21c80eb1066 0x10e618f86f710ea 0x22a2222c3a90c45) (w 0x13a443b83a90c46 0x148428e83ef14de 0x112607089c9094a 0x29dc3fc81210871)))) (q (q (q (w 0x48c0858a2b0e5e 0x11244198119022e 0x42e4bf803f094a 0xc0a08bc37f0871) (w 0x1d4068868f037a 0xdfc45487f910ea 0x45e3fc8117073e 0x42c0dd81c100e5)) (q (w 0x153a039c11706aa 0x9403983d112ca 0x532039c4ef0216 0x341c31888170376) (w 0x26341bf83eb151a 0x230c039839f14c2 0x13b424d84890216 0x28c3ec4073822e))) (q (q (w 0x6ec0e284591066 0x1a3c39281218a9e 0xf1c454802500ea 0x13bc085811700e6) (w 0x15141d48ec080e7 0x1d6c17e82a309d2 0x234c04e80370d16 0x21d4039800f01c2)) (q (w 0x34208bc39f06fe 0x48441987f9037a 0x1d434787250296 0x42c012807301c2) (w 0x34608b88a910ea 0x46441988df0739 0x1cc070811701a2 0x2a60c980a880e7))))))) (q (q (q (q (q (q (w 0x10aa068c19308fd 0x64c2be410b88e6 0x8b41658310822f 0xe208cc3c303d2) (w 0x5a425f812191c6 0x114a091c37f0706 0x102402a8123145a 0x1c7c36e4123893e)) (q (w 0x204440080dc829b 0x20f406e41e98f7e 0x534116c7c91106 0x105c3ff414d83d2) (w 0x5360a687c11046 0xb2e3e081871045 0x634181ce9d071d 0x120434789010da2))) (q (q (w 0x102469f431180ea 0xf4601c888a8787 0x5321f5c3bb0d5d 0x14d41e1806f0122) (w 0xe0c1bf84090a3e 0x15420488ea882f 0x1bdc70a442b882e 0x4cc2158a6e8873)) (q (w 0xe0c20b81690246 0x24aa091c00906fe 0x1f2441e888301ba 0x61e0c381339c96) (w 0x6c02880e50ebd 0x356c60a87bf003e 0x342c0f781450392 0x25c4a887830f82)))) (q (q (q (w 0x1f4c3e1804300de 0x141c24086d11c96 0x142427a82a90562 0x392c0c387d706ce) (w 0x4cc20481230aba 0x7e091839f05a6 0x24267871b11e9 0x254a072c1230812)) (q (w 0x982099c7c1050e 0x241428f88e30806 0x1b44099818901c2 0x25c03a84810d1e) (w 0x32ec725806f00aa 0x102400f80e500a2 0x3962048506803f 0x141a00fc37f003e))) (q (q (w 0x157c1cf88f500aa 0x1024004801f06a2 0xe4213401f8246 0x238c0b9813f003e) (w 0x61e47186048267 0xe444486ab102d 0x24404b8a57030e 0x7e471801f00de)) (q (w 0xf0a0c3c1450a35 0x1d7a00fc133003e 0x2594227413399b2 0x4cc00789050772) (w 0x102400488f50812 0xdfc00f81690246 0xe3414a8e2e803f 0x48e240890107c6))))) (q (q (q (q (w 0x4ce07f86790ab1 0x1f1a130c7370ffd 0x20e443782b181ba 0x221c46a88dc85a7) (w 0x260c1f5440390e6 0x3fc16943eb94de 0x20ba20bc033073a 0x2a4c20b8821023e)) (q (w 0x1bc00f84090012 0x25c4d983eb0122 0x964417411f8786 0x24420b88211b96) (w 0xf0c037809707d6 0xf9a1f5c9b3003e 0xe144f9835d031e 0xd4433a8625038e))) (q (q (w 0xf941f58b6b1b2e 0x24420484af023e 0x260c537853500ae 0x4944d985330a62) (w 0x25c00f80030012 0x29cc20485210786 0x10244d98a6f1306 0x21242528b5280af)) (q (w 0xd442e980790abe 0x15c02a805b0812 0x15c02a80e480f3 0x37c064871a8123) (w 0x7c02b817900f2 0x1c742ed83f4812f 0x219410e8dad015a 0x25a443988751be6)))) (q (q (q (w 0x291c07f80f71072 0x4fc0d240e5865a 0x5e4240869102d2 0x47e03c801f00ae) (w 0x8742c48f1306b5 0x221441e898103f2 0x150a092c9c51112 0x494443881506ca)) (q (w 0x54072811f01ea 0x1334347875b031a 0x10ec04b8075006e 0x5a409f80430a06) (w 0x15c0bc80790122 0x540d04097803e 0x19fc12a872b0762 0x94439d82850066))) (q (q (w 0x145406482d10556 0x132427a8075026a 0x20cc11d81f9138a 0x2074418882f1046) (w 0x37c2818821105a 0x47e15782fc81cb 0x1e4048809701c9 0x5e409f801f0086)) (q (w 0x2d4a021c05702e6 0xb0c30e80798912 0xd442e985511092 0x4fc4e282ad1062) (w 0x102400f882100b6 0x5e40b9882300aa 0xdac27a409180ae 0x1ffc41180911baa)))))) (q (q (q (q (q (w 0x5cc0bc8169027e 0x146a048c0570086 0x37cc402886506d6 0x5e40b4813f02ee) (w 0x10c53380330122 0x7c02b80550812 0x4fc03c8132812f 0xcc04884570752)) (q (w 0x174c424801f14ce 0x154204809700b6 0x1eaa021c04300ae 0x2440218475157e) (w 0x15c09f805508a6 0x8a200fc409003e 0x7c0ec801f1c7e 0x129428e40439a26))) (q (q (w 0x15e45a80c880ab 0x2ce202dc2871279 0x17c1e240799206 0x1eba048c4690bd6) (w 0xe842404097827e 0x4961258ca281cb 0x7043f44169842a 0x63e0e180e682e7)) (q (w 0x1dbc1b983290cfd 0xc7c37b8c7907c6 0x208c6d587e88343 0x70c3e041a590fa) (w 0x9461e880748453 0x1dc412881c50b21 0x264049814c84a3 0x1714496409380de)))) (q (q (q (w 0xef404f8b4714f2 0x9445e384730a0e 0x24c3b883831082 0x119421340938022) (w 0xd24025834a8133 0x141417884cc829b 0x3846b7805084a3 0x222415681131552)) (q (w 0xadc33f41138446 0xa16203804284ab 0x36c447c42ab9c8e 0xd261d684968587) (w 0xb9675182e51681 0x218a1a8c8f10185 0xaf408142998532 0xdae18481de8207))) (q (q (w 0x1c3a1d8c55b1875 0x82c40b42bd857a 0x7640eb83928417 0xef606f87908727) (w 0x150a1e1c9c30d8d 0x126c25843c59e32 0xf9600784e887a3 0xd721f3ca610772)) (q (w 0xa2407242c98592 0x38ec1e4846a81cb 0x30bc03240038006 0x1c5c1fc4065899a) (w 0xe8c0d443eb8366 0x54c266415b82b6 0x5c00c835a87eb 0x12c02680ac802f))))) (q (q (q (q (w 0x10263ce87ec87f3 0x163a20bc3671361 0x7e45c082fd0546 0x10ae1b186ea884f) (w 0x269a224c3f90319 0xff4259444d893e 0x119601f872e889f 0x27344368c411009)) (q (w 0x11fe0e080a888d7 0x125e0e681cb04f9 0xd42250c9cd1009 0x208a1a8c6f701c2) (w 0x1a9c58240d981b2 0x12ce1408256895f 0x12fe0d1823b0902 0xd141b044c186ce))) (q (q (w 0x8743aa434585a2 0x31e468044c78aae 0x134e291850e8993 0x1eda273c1c50f91) (w 0x110c32b837309fe 0x1fa4455803b0ede 0x18cc18f8795107a 0x238c72444eb911a)) (q (w 0x26bc63c84eb0382 0x2234240832d1202 0x1eba275c5f90ad6 0x13ae27584f182b2) (w 0x23c06e864309c5 0x10bc03a868f1106 0x13ac04f832d148e 0x77603a868f03ba)))) (q (q (q (w 0x23c06e861309c5 0x1d434788bd1096 0x3cd456a41dd83ba 0x123c3a180f70e8e) (w 0x20c0448d6f00a2 0xfb43a28a0f01c2 0x56403a832d0c3e 0x13ae27387e8885f)) (q (w 0x21a227cc0dd0f2e 0x13fe43e88ad11aa 0x1b5a1bdc1c106f5 0xb441b045018612) (w 0x1334223807100ee 0x195203bc03b073a 0x263c161450f83ba 0x156c004840b0572))) (q (q (w 0xeec2d087a88573 0x265c16087db074e 0x2cf4622839f0572 0x143a15cc55b15ee) (w 0x65c3f442c1873e 0x1f2423b81c5032f 0xb04028831f01ba 0x143c441883d111a)) (q (w 0x64c1c242c182da 0x294c29184e48777 0x143e4408367118e 0x144624084b30345) (w 0x143c15c84bf1181 0x228445e82ed06ce 0x776160888103ba 0x774436831d05d1)))))))) (q (q (q (q (q (q (q (w 0x7761608881118e 0x19fa15cc3f7043d 0x65407242c18676 0x22241fbc7af0296) (w 0x12fe441883d10fa 0x63c170450f83ba 0x12041f689011c2a 0x143c27888a90326)) (q (w 0xd9c70a44f183ba 0x120448088c31102 0x1f22278c1dd09e2 0x714455450f81ba) (w 0x2224289c22d0156 0x73c375452183ba 0xd8c30787330476 0x35bc144842f064a))) (q (q (w 0x283c07089451c2a 0xcb430f89010da2 0xbb421d856b0902 0x70c476442f82b2) (w 0x14a60c983ed0132 0x1f41b286290fb9 0x12041f689011c2a 0x13c42908529085e)) (q (w 0xf043e8442f83ba 0x203c0e081c30fe2 0x12044808e1506ca 0x10bc1e0c8c3118e) (w 0x44a217c1dd0a42 0x13c40ee8875118a 0x7041854113885e 0x223414a84dd1036)))) (q (q (q (w 0x320c30a84b4852b 0xab414a87dd038a 0xa56446887902b2 0x44c14a80f110c9) (w 0x33042504295885e 0x1ab41b2839f00a2 0x142091c4810246 0x1bc1cf84530eba)) (q (w 0x56403a83ed0e8a 0x44c14a812308ea 0x21b2089c42f09e2 0x48e46388c301e2) (w 0x44e0ee842f0226 0x187c07f839f00a1 0xfb60e287cc852b 0x206c0e18e010fb9))) (q (q (w 0x28a41a6442f86ca 0x10bc70a86f71246 0x2222217c15911ba 0x77428984b58a52) (w 0x1ccc42a836a89bb 0x159c2fe436b92ba 0x3dc1b585138aca 0xd8c3bb839f00a2)) (q (w 0xc7c30f83250652 0x2ac01c82890622 0x12d426e8159085e 0xbb408981dd013e) (w 0xf04440436389e2 0x27a1b1c1dd06c6 0xa5443c41138226 0xd9407b80a086d7))))) (q (q (q (q (w 0x273443988050c3e 0xc94194886f1072 0x2012050c159063a 0xa541e0c9cd135a) (w 0xdac1cf80510142 0xd8c27881130a42 0x2860ee83630246 0x210c19f84c90345)) (q (w 0x44e04780891146 0x1f72069c36701a5 0x233c430812381ba 0xcfc1928d0083bb) (w 0x1ebc188803b01fa 0x255a14ac08f0296 0xc3469e8991146a 0x156c1aa802d061e))) (q (q (w 0x367c24c8518861b 0x3bf21b1cc1b14de 0x38521b5c40d1e3a 0x238c277814506a2) (w 0x29bc29a83bf1036 0x1b721a8c88d0142 0x385404786f711e2 0xd445dc881b06ca)) (q (w 0x223478e8c4b0e96 0xdac1b188e10142 0x32a1a8c0a1115a 0x312c60d86e715c6) (w 0xd8c200840d1e3a 0x14d447184e48197 0x25c28f43638a46 0x64204bc87d06c6)))) (q (q (q (w 0x51401180e10656 0x82c4718bfd09de 0x2845378535077e 0xd8e01c80988323) (w 0x312c0358bb911c6 0x64c04b81911a26 0x64605083510196 0x3ba40ec81d3184d)) (q (w 0x6442068f1d1896 0x3b62065c0a10196 0x22b40ee814b038a 0xffc4d4419180a2) (w 0x14c429a85a111c6 0x31c3e641d394de 0x153c09f84850f5e 0x25e04b81d30a3e))) (q (q (w 0x52c06e84e71bf5 0x21f441e88830326 0x1c9412f40c78196 0x1b2a0eec08f00ea) (w 0x202c0e087ed0656 0x12143e682870d56 0x153c12fc19309ee 0xfbc06381d303ba)) (q (w 0x32c0288191012e 0x3cc440b40978142 0x514076828914ae 0x23c3d7814b0622) (w 0x31c04b80cb00a2 0x1f340e182e08197 0x210c45480dd0072 0x25c06380cb1146)))))) (q (q (q (q (q (w 0x26ea04bc193070a 0x238c4d481ef04fe 0x14c429a85a1182a 0xfbc3ac40c794de) (w 0x127c22c813f0a32 0x31c6cf854f0f1e 0x156c43e8ee3018f 0x23c06340cb8326)) (q (w 0x74c2a740c78ab6 0x32c06388ad04be 0x28404b830d00a2 0x2ec401387a2818f) (w 0x1c52013c55b0a62 0x3054613803103ce 0x1ac200820702ea 0x156c2cd830d190e))) (q (q (w 0x166c06380270986 0x25c2ad80a1061a 0x62a013c193070a 0x260c64e403187ba) (w 0xc408c409794de 0x24c400782ab1c7e 0x25c0218207199a 0x3fc0cc40c7880e)) (q (w 0x31c0f189cd0276 0x295c22b886b00de 0x11d41e4813f08e6 0x10c28f817b08da) (w 0xe7c02880970556 0x2840138407003e 0x139476e40278326 0x238c0c984810d22)))) (q (q (q (w 0x31e15682c6812f 0xc2417186bd03fd 0x32e18883e30112 0xc9406586b70609) (w 0x10aa065c23b0652 0x233c430888d1452 0x944401411985aa 0xc7c37b814506ca)) (q (w 0x75c0ec830e82eb 0x64607d818882f7 0x666140823b04ad 0x72e0e58f1f10b1) (w 0x342c0e480e90295 0x7043fe8d090346 0x5140aa81511036 0x218444688ad0f5e))) (q (q (w 0x74e18f86f7119e 0x9c2918535012d 0x8ac2a740978142 0x1fc113853c83af) (w 0x1d4392887d0f92 0x135c1a3825e83bb 0x12140ee84f7073a 0x1c940c9854f08b2)) (q (w 0xc7c3ca8c9f00ea 0x75c0288b3b0b0a 0x15740e98c2d012e 0x238204bc0a1004e) (w 0x233c43088ad07ee 0x6240c7811683a7 0x45e03a868f0326 0x125c0ebc33f1a01))))) (q (q (q (q (w 0x13320eec18d0606 0xc7c37b81890226 0x237a089c0750d1e 0x1e0a0f1c1930a1a) (w 0x236462b80cb0036 0x125c0a882891196 0x44c0f1818d0606 0x1b4404b81d3097e)) (q (w 0x1d424086f70d1e 0x9c176856b063e 0x14c429981a88037 0x5c45378d9e812f) (w 0xd9c12b40cb985a 0xa2414088cb1dbe 0x32c25f81e30622 0x6c17680270902))) (q (q (w 0x30b40c5401b8142 0x28400d80270197 0x70c286822c8227 0x2cf4232803911c6) (w 0x6c2ae80a1003e 0xd8a00dc113004e 0x28647181130326 0x3b7c0d183670965)) (q (w 0x5c624088891196 0x464195850d02e5 0x5c470a8289128a 0xc7c24086f70da2) (w 0x9c05082ed0ad6 0xda200dc1130036 0xeea050c8c5063a 0xd940c3401b8036)))) (q (q (q (w 0x4660d785fa8227 0x61e0b6850d1185 0x62e11b85e10b7d 0x54415482db0609) (w 0x28a427a850902aa 0x62c46e8861119e 0x62e2a9832d148e 0x26d20d4c3fd14c5)) (q (w 0x16142eb807904de 0x6be13f8d970f6a 0x1d4347841d0225 0x206c0e181228227) (w 0x218444681a30226 0x106c1994123919e 0x21f42eb807f016a 0x365c30387c908b2))) (q (q (w 0x161416f81c30c16 0x238c1b9827f09fa 0xec3b784430cae 0x1c943ca88ab0fd2) (w 0x1bdc63c863300ea 0x6c442883d063e 0xca4296868c80ff 0xec1f184e50cde)) (q (w 0x1fc0e088e3100e 0x18cc3d285f9107a 0x1bdc2db812318f2 0x1614474407f863e) (w 0x109445886070d62 0x44c19585d704a6 0x1394337827f042a 0x1fc1b381a318ae))))))) (q (q (q (q (q (q (w 0x1d6c091863318f2 0xc7c01b86f70f4a 0x1fe2db85f90036 0x27d2091c5350509) (w 0xd9c0c541e38bae 0x6c46b888d11ba 0x1784359418b80fe 0xacc47186d50cde)) (q (w 0x22ac18e83290382 0x2d20ffc83d1106 0x12dc16f85df1812 0xec221865706e6) (w 0x31e430c80c103fe 0x1e543d28787148e 0xdc19684db0dee 0x22144438967063e))) (q (q (w 0x91a05ac633107a 0x1a1c028847b04ee 0x1f8c3fa80230aa6 0x1d6c18f87950fee) (w 0x1ec08141ff806e 0x202c3df8155025a 0x63405b88b11002 0x64c27b839d0dba)) (q (w 0x1d4392868f0036 0x704242847308b2 0x109412981ff0a9e 0xcac291866f0ace) (w 0x1e9410a831d064a 0xc7c0d1803b09ca 0x62c05a83670c66 0x82a03dc01b00fe)))) (q (q (q (w 0x9b43ee81130386 0x1fe470888d0346 0x274c50f81ef18b5 0x2ff427683a90912) (w 0x77c0b780510222 0x22ac19485e30bca 0x119c63c83130276 0x1e543ad87870cae)) (q (w 0xc7c01b85870dee 0x20f4442888909be 0x1ac205ac6331106 0xc9410a850d10b2) (w 0x94c27284250076 0xd9c18f87a50cde 0x40e0d1807f0c66 0x136c23d84b91249))) (q (q (w 0x40c2ec88d30aa6 0xc94337842504a6 0x1e543d2875b042a 0xdc0d1803b09ca) (w 0x2d41b38633063e 0x1ee00d807b00fe 0x257a03fc3e71a09 0x7140f440b583ea)) (q (w 0x201407f84208207 0x65401e4113934a 0x27041d3416f8692 0x6fc40d418b9276) (w 0x7d6796881283d3 0x7fe24a821d0e61 0x13ea103c1c311c5 0x89e21d820b804a))))) (q (q (q (q (w 0xd9c47d88f10871 0x6c11381d28457 0xea0e9c07b0876 0x294a113c87904a2) (w 0x25f438482a309a6 0x5641b388fb0d4a 0x316405c8168845b 0x1bdc384834d18ae)) (q (w 0xd9c35288f112fa 0x330c276416982b2 0x13bc1dc8a530a0e 0x3840b4818d00de) (w 0x231c0ac88cf045a 0x1aa116c2ed111a 0x114c20583fd093a 0x63403787711332))) (q (q (w 0x238411580e102d2 0x1ec0e988ad045a 0x56411382ed119e 0x5a64468367118e) (w 0xec10a80f70249 0x68c266851b0a0a 0x89c176816900a2 0x2234463836702b2)) (q (w 0x143a092c07b119e 0x2a441e88830386 0xcac0e087f082d3 0xd9c0ac803b03a7) (w 0x114a115c0a902d2 0x8ac3d741a98352 0x1bc0d4422d824a 0x1a3c070818d1332)))) (q (q (q (w 0x8ac43e8075099a 0xb3c45e895c8353 0x5b414182810172 0x68c26685050076) (w 0x6a41b3822b05da 0x6a603d8125045a 0x324431d866b0231 0x13ec1118ed70b0e)) (q (w 0x1e543bb843b004a 0x275418e806318f2 0x2354442883d1106 0x46618f86f70d2a) (w 0x24540ef81fd05b1 0x1fc27d82230526 0x22041b981191166 0x2754441883d110a))) (q (q (w 0x1a5403188d5063a 0x1bdc63c81930152 0x4943d7807f863e 0x46600d81a900f6) (w 0xe9c1fe899908a5 0x38427783b91136 0x634037811909fe 0x1bdc347807f099a)) (q (w 0x6c0d4831f00ea 0x37ea03fc12500f6 0x2a40c9814b0382 0x56445e82948233) (w 0x144256811906ce 0x6c03f80370eb6 0x11cc0cb4119824a 0xc245ff41978382)))))) (q (q (q (q (q (w 0x6a641e88830156 0xadc0ef82930341 0x6a40c480fd05b2 0x31e403a868f00a2) (w 0xc7c41e88830dee 0x15fa0d4c15302ae 0x65c11181a9051e 0x2a418f80511102)) (q (w 0x5640e98c568353 0x2a408c88b30352 0xc7c37b81250326 0x714786411980fe) (w 0x1a3c0c98dfb0382 0x63406984cd00ea 0x1fc03a868f0232 0xc1c29281fe80ff))) (q (q (w 0x2141f88a95043e 0x1a3c0c680150e8a 0x141a042c4cd00ea 0x17646ca40d38b66) (w 0x34c092c8890233 0x21443e8a611332 0x13340c680e100de 0x1d43bb868f02d2)) (q (w 0x22144408887063e 0x1fc00d883d111a 0x1fc2042c4cf00f6 0x231c01d832b08fe) (w 0x6320b4c36702b2 0x2e416782b50a02 0x1334282868f039e 0xd9c0b480750076)))) (q (q (q (w 0x21603d82ed010a 0xd240ca837b04cd 0x46411141a987e2 0x2a40d488b3032e) (w 0x223444087770326 0x7044034119863e 0x65e56087e90cce 0x34e239879b01a5)) (q (w 0x1bc0cb887d024a 0x22044438119031a 0x1ddc028888d110a 0x46603a868f063e) (w 0x5a428d82710319 0x1a3c08c83670346 0x1fc00d808500ea 0x3bc48d82f8810b))) (q (q (w 0xd8405a867e8233 0x54c08c80fb0676 0x3ac0b940b582ae 0x238c1b980b5099a) (w 0x219409d8c7913aa 0x20f444688851102 0x1bdc01b868b1106 0x1ec042801b063e)) (q (w 0x1a540ac88da816b 0x100c05a836709ea 0x21403f831f0dee 0x22ac29a82fe80ff) (w 0x21602a897f0222 0xadc0af85231221 0x13405b80fd0a3e 0x140c0b7803d07de))))) (q (q (q (q (w 0x4fc18f87a50dee 0x20fc4718092816b 0x295428f84ab0a6a 0x13e2049c01f080e) (w 0x37c3c787910912 0x14405a887d0126 0x1ec03f813f010a 0x2214446883d1106)) (q (w 0x21600d80750e76 0xc2415b8d0b0341 0xc7c37b8c790106 0x25fc02880f70127) (w 0x13340c680e1002a 0x1ec03a868f010a 0x223441e888300fe 0x2d6685838e810b))) (q (q (w 0xd4c20c804d07d5 0x10341de4119825a 0x49640d874b0a6e 0x46c092850b0045) (w 0x25fc3bf80550222 0x44609f84a51336 0x12ca08cc0fd0231 0x5bc45684071452)) (q (w 0x206c29a851f07de 0x140c467886111ae 0x68c028813f05da 0xd9c0a281110902) (w 0x15a42b3866e8237 0x1d6c2568294824b 0xc7c3d28125006e 0x109416b412d86ce)))) (q (q (q (w 0x13cc328866f0ce2 0x1224245824307ae 0x2f1c06f878f0f22 0x1cec281839d00de) (w 0xc7c3d2812500ea 0x65407e81dc82a7 0x494096840902a6 0x1b4408d83250656)) (q (w 0xec37b87a50d1e 0x14418f80750902 0x6c09f81450222 0x2141b3807f00f6) (w 0x243c29186708223 0xc3c31580df0c62 0x25f44d7834b0546 0x3844bf411b894a))) (q (q (w 0x46c35280c3025b 0x4944ae411b86ce 0x1e9407b82cf0496 0x1334282851b042a) (w 0x1440d1831f0076 0x2141b381110236 0x1fc03d801b05da 0x21f4222880c810b)) (q (w 0x37c07083ef057e 0x6c064897f0efe 0x4fc042807b00fe 0x2f4077891a81ef) (w 0xec223868b06e6 0x3dc02880ff006e 0x223441e888300f6 0x4ec432801b110a))))))))) (q (q (q (q (q (q (q (q (w 0x4b426680ef810a 0x14207bc07f00f6 0x219407780f702ee 0x41c3a540ef810a) (w 0x2694484897f021e 0x3240ba88d501be 0x1bdc1b3803b00a6 0x34c05040f7863e)) (q (w 0xf403788ad178e 0x235c43c80ff160a 0x1d4347850310c2 0xec64180f700a2) (w 0x6c04280ef06ce 0x273201ec07b00fe 0x514089803d11aa 0x14418f86f7027e))) (q (q (w 0xd9c01d8c8301ee 0x1ec03f808501de 0x2e479e401b8036 0x141428d84cd064a) (w 0x49400d822704a2 0xc7c01d82150f4a 0x21407783670346 0xee4642401b80f6)) (q (w 0x1ee53083a6807b 0x2a03fc5231691 0x216379829905ca 0xe82050c3db0361) (w 0xe42077c6d1092e 0x64207bc3190526 0x54416d408b8116 0x1b6c276410782aa)))) (q (q (q (w 0x13b2087c13d041a 0x3a8a088cb41133e 0xc7c37b8c570626 0x8944a083a68227) (w 0x41a08dc55f180a 0x229c28487830552 0xa0409f811b06ce 0x1a3c43e8311031a)) (q (w 0x229424086d100ea 0x75a083c01b1146 0x9c426c851b0552 0x41c04483670346) (w 0x41e421887d1146 0x634076814f07c1 0x1d43478193073a 0x210c45180dd0f9a))) (q (q (w 0x12943c9815a81db 0x13bc24c8d5c8237 0x1904330412d89da 0x16842d683b0828b) (w 0x3c69e8544829f 0x53e2ad814e801f 0x187430c84bb0925 0x52c6f382fc82a3)) (q (w 0x5560e884c682a7 0xeca0acc5a918fd 0x3fc07d80f5057a 0xabc153816482b7) (w 0x1a2c1ce82fd0112 0xb3c1b04169806e 0x7e404482fd05f6 0x7243624045808a))))) (q (q (q (q (w 0x4d412c804b0496 0x5be07a80fb032a 0xe9c1dc83e500f5 0x30c022818880f7) (w 0x21f2022c6ad0dca 0x5ce442888108ba 0x13341f086971dcd 0x5d603a868f0326)) (q (w 0x122a0bbc4a70261 0x25540aa8101084e 0x7e41d68b811286 0x1d6c24086e50b6e) (w 0x13443f84155806e 0x3cc0b941918fbe 0x16a456b40f38fd2 0x64e23986cd0a9e))) (q (q (w 0x36600d82ed01b1 0x1ea0cbc1010391 0x6d447141a19136 0xba42d787c90076) (w 0x6c618e80d90353 0xd9c17681b91c6d 0x1bdc4b1831f0dee 0x6c44468367063e)) (q (w 0x6dc47140d981b2 0x6d62e88c568363 0x19943308c310989 0x73408082e28373) (w 0x7e449f82fd12aa 0xbb41c241d38686 0x15a42b1861883af 0x186c2c2866283bb)))) (q (q (q (w 0x13b41d484890aea 0x1b9417e80e109de 0x7fe01b875b0902 0x101c0158bb10085) (w 0x10e28688328057 0xc7c37b81bd0209 0x4160eb81b711c6 0x24fc16a831903a5)) (q (w 0x1b9436883e30ede 0x4bc03d41d38902 0x8361e3894c825f 0x8560a28c470cc9) (w 0x71430a84410fd1 0x37424087c90dca 0x220c442882303f2 0xcec1144223907a))) (q (q (w 0x49411982fd078a 0xa7c0e6823904de 0x1b943488367050e 0x68c26c87a50da2) (w 0x88c156831f0902 0x13aa092c55f06f2 0x201c21189b1050e 0x105c0c8422391c6)) (q (w 0x1d43d286910e8a 0x88c0dd831f0902 0x157c1bc8125036e 0x142b08660824b) (w 0x14fc1e986410272 0x6b40db8b8308aa 0x4bc1c28a53067a 0xbb423981250122)))))) (q (q (q (q (q (w 0xe9a092c0d9020a 0xbf2097c9411b12 0x9bc6858955032e 0x68c18a81cd0472) (w 0xab40ee8c5709b2 0x1204372831f0dee 0x203209cc0370f0e 0x3242a88a310752)) (q (w 0x32617680370eb6 0x8540a285eb0255 0x2e0443e41918f9a 0x5643054197910a) (w 0x208a095cda50256 0xc4c051838d0362 0x11e424286bf0f92 0x250410b8b2108b2))) (q (q (w 0x26c43f440a390fa 0x104c3e48375038a 0x3fc0458b4b0d2e 0x1d439d84810d5a) (w 0x26c2045c503107a 0x6ec0db87e911c6 0x22e045882302b3 0x5cc07980ff0549)) (q (w 0x28c01983ad0116 0x414176888510fa 0x1ab418f86f7024a 0x1d439d87250902) (w 0xa840dc408b81b2 0xdc3c3831f0dee 0x28c09c80328147 0x49404582ed055a)))) (q (q (q (w 0x324012408b81b2 0x19a44d440a389f6 0x135433286410626 0x65c5f085510b0a) (w 0xdc3ad80a30066 0x414092888510fa 0x32604582ed01b2 0x13ec05180350049)) (q (w 0x5540dd87f4806b 0x315c13f83130322 0xcc20b8d850346 0xe1418f86f7006a) (w 0x364176808b0192 0x258201ac125020a 0x24043728691053e 0x101c018408b86ce))) (q (q (w 0x4ec0d488228063 0x28e01a802705da 0x1bdc46a81b5106d 0x9c17680a3063e) (w 0xea42454027806a 0x334419b800a8147 0x6a40eb400b9d46 0x414064cea30626)) (q (w 0x312013c027006a 0x234a01ac4d5089e 0xe1c6b640f3822a 0xab428481f912da) (w 0x4960e681ca822b 0x4e62ec83730df5 0x4ee46c8289034d 0xc541b987770df5))))) (q (q (q (q (w 0xa240558039063e 0x16ec199415581e2 0x16c497808108be 0x2061f487c080b7) (w 0x24fa0b9cc0b0b39 0x5320c8c2350502 0x25540e982b7070e 0x8cc0ff80330202)) (q (w 0x7e408a82fd10aa 0x1a4437286d105da 0x1e1c15681dd0902 0x1122080c313006e) (w 0x1c624086ad00e2 0x72419d82af088d 0x19fc3b38e8b03fa 0xdbc1b98b7103be))) (q (q (w 0x1d6c18f86f7071a 0x2f5c30c4115806e 0x27620a6c0370f0e 0x1bdc1c6876f06de) (w 0x65e01b875b063e 0x22a0d3c3191d55 0x452045c8d10202 0x70c3e48a8700e2)) (q (w 0x4142fc838d11c6 0x220c41e831f0dee 0x6c3268027110e 0x2a4785806480e3) (w 0x64c4408065885a 0x238c1f1827f19ea 0x1c418d87e90382 0x6c0138967110a)))) (q (q (q (w 0x532054c1051046 0x2a40e2817505e2 0xc4c18d87e90382 0x259c411801b00e2) (w 0x1c60ac8885004e 0x1c4063808b0805 0x120418f86f705da 0x1dc3e44071804e)) (q (w 0x238c0e081c30c2a 0xc7c37b8071071a 0x238c03f8d9e80ef 0x1fa40e08661028a) (w 0x6c03b83130636 0x41418f87a500e2 0xdbc141885280ef 0xe343b782f705f6))) (q (q (w 0x1204372831f0dee 0x1fa403b82a480ff 0x7e40c8807f0636 0x20f44418887110a) (w 0x9c24086d100e2 0xa65168028804f 0x105c6c281bb1bb5 0xc7c37b802703ae)) (q (w 0x1c65b8817c804f 0x1de3d38a990141 0x41401380c901b1 0x21942e883c0804f) (w 0x1ae41d3408b804e 0x1b743ef40a99282 0x32625184b0818f 0x8a206cc4590995))))))) (q (q (q (q (q (q (w 0x6c0e089130b5e 0xa1c0e287c08203 0xd9440f838f0fc2 0x208c41b81010ffe) (w 0x6e00d831f0dee 0x22e00d83830116 0x1f22080c1870085 0x12041e783e3040e)) (q (w 0x222441181058512 0x119208ac83d1106 0x4400f81230242 0x412090c08b070a) (w 0x4164448883107a 0x40609081010229 0x4e2021c0431045 0x70c04c412185aa))) (q (q (w 0x7c4618e010fb2 0x222404a88d90e5e 0x40404583850022 0xa2462c8114812b) (w 0x25408ac31f0dee 0x5c42868104812b 0x10c0808095004e 0x157c62280a88087)) (q (w 0x114c03780ee812b 0x11dc7038cb304fe 0x220c24080dd0f92 0x101c0f640a9907a) (w 0xe14045846f06f2 0x3c27741018086 0x213c2c983b903b2 0x10c1c280110522)))) (q (q (q (w 0x32cc229400f8116 0x32cc6538a12820b 0x167c218846904fe 0x11cc4a086cc8247) (w 0x141c057829a8273 0x2b6c659855d0406 0x2be2cf873f0f1a 0x2546fd81c30a91)) (q (w 0x1f240e28f41107e 0x220c24080dd0d5a 0x10c09c8011107a 0x294a04ac08b070a) (w 0xc7c4d786f70292 0x2540458043065a 0x6bc2118806812b 0x221406e87c90386))) (q (q (w 0x10c41e8883110e 0x6bc3e84149812a 0x5b40d18d851182 0x4e418f86f702c2) (w 0x52404a808b0086 0x11cc0458385015e 0xa5c17340958086 0x17b4525860907a6)) (q (w 0x3c1908857001a 0xe1400880910202 0x3e02184730116 0x1f240e1818100c9) (w 0xcc405480dd0b52 0x2204441883d070a 0x254045800f0326 0x22f40cc40118086))))) (q (q (q (q (w 0x5b41b381a31182 0x64c00880270902 0x254021808b001e 0x11cc04580950142) (w 0x134404040118086 0xcb43488d85137e 0x120441586f70f4a 0x1442032c139063e)) (q (w 0x1304418409186ce 0x208c0138065001e 0x22c0218011105a 0x8ec1b38122801f) (w 0x1e345ab88310bea 0x44411800f0e7e 0x3e021808b08e6 0x143443a40118706))) (q (q (w 0x3aea021c02710ca 0x20141b283e3037a 0x6dc013886500cb 0x11f2007c011001e) (w 0x4614480ab1516 0x22e3d8802501a9 0x25602183830229 0x237c04c81c30dc1)) (q (w 0xe0c00784811066 0x31a021c043012a 0x43a04acdab011e 0x1f3c02e4099866a) (w 0x2be00783ec8153 0x2bc04786dd0205 0xf8c356828709ce 0x2be0e088e30902)))) (q (q (q (w 0x148c450810709f5 0x3c43e8bd902da 0xc7c3d286f70086 0x3562d48920818f) (w 0x3c2a7821713a2 0x35410b41018086 0x3c24c8a991b3e 0x116408040d58086)) (q (w 0x31c04783cb09c6 0x13bc1d480750d1e 0x6c007811701c2 0x31c06a84a4818f) (w 0x6c08b80e109da 0x63c07640c7801e 0x1d4347800f1dda 0x36ac246831081ab))) (q (q (w 0x1d4347808f012a 0x1d434781a501aa 0x14400780af012b 0x3c04a40af818e) (w 0x247404c409580a2 0x12143e040998fc2 0x1bdc4a08d85042e 0x3c4118043063e)) (q (w 0xc4c31881e2818f 0x71c332865d0906 0x4042ca876306ce 0x42c27d8857042e) (w 0x2640938321018e 0x20844118043001e 0x26600d8027015e 0x121467a806d0a9d)))))) (q (q (q (q (q (w 0x68c6c2827f0f82 0xc7c37b88230086 0x1882036c0af0036 0xa0c11d826f1a12) (w 0x68c04887e10502 0x24a403682cb038a 0x374418f84870dee 0x20b4417809900a2)) (q (w 0x9c0578823103a 0xc4c5014051801e 0xd9436e8ea311e2 0x21944e689bd100a) (w 0x1b6021800f004e 0x14ec0c483c30f99 0x13b427480e10752 0x116424284f70626))) (q (q (w 0x1fbc2a78ea30d42 0x10c00d8051001e 0x167c0368703012a 0x1dc02180510036) (w 0x3e02180510036 0x6c02881130085 0x192007c00f1046 0x9c432800f036e)) (q (w 0xd04007c00f0706 0x9e38288d68037 0x237437e891f1b05 0x10e18f879510e6) (w 0x3a013c02711c1 0xddc00740518576 0x1b6120800e80cb 0x3a03bc245001d)))) (q (q (q (w 0x5e400740918efa 0x2660b5800e812b 0x3a057c167001d 0xd7400740c782c6) (w 0x3b600d823e81ab 0x3a080c01b0565 0xe04007410386fe 0x42e1ab800e820f)) (q (w 0x3a087c359001d 0x217400741139826 0x45e483800e822b 0x3a091c01b1801) (w 0x6c71641398e9a 0x5364c5800e8293 0x33ba0acc5ef001d 0x6c0af41618036))) (q (q (w 0x58e2e3800e82bf 0x3a0b3c01b0d01 0x22d4007416b9b42 0x5c600d83fa82db) (w 0x3a0bac01b113d 0x6c1804179947e 0x60600d844a82fb 0x3a039c073001d)) (q (w 0x6c0b7400f8592 0x61e00d891a82df 0x1fa022c01b0089 0x25a430e401b8036) (w 0x1fe07a80b90176 0x15c4668b150725 0x1ef43a74057894a 0x35c25280570c96))))) (q (q (q (q (w 0x36f430b4057919a 0x1d4446b40b992d2 0x626382887081af 0x2d420c7c0631041) (w 0x64e19d815b0ec2 0x2be05780c703c9 0x31e082812908a9 0x127c28e41298aa6)) (q (w 0x1c1441841998a62 0x284440241a3905e 0x63c41b41a5939a 0x6b60a384a08353) (w 0xe740c68b051d4a 0x6be03a868f0066 0x21cc4028b1b10d1 0x21d20d8c86d139a))) (q (q (w 0x20ca0c4c8730312 0x1cb40d241a38346 0x20dc42385e6836b 0x240407f81a4836f) (w 0x2c820ddc481099a 0x19b20dec4a50f42 0x2920e5c0e112fe 0x25fc18781bd026e)) (q (w 0x26c43f64137894a 0x5426641bd968a 0x74e03a868f031a 0x21a443686371009) (w 0x12ba0ebc82110e6 0x11d469241dd863a 0x7b621b839883c7 0x3c7c13c893f0515)))) (q (q (q (w 0xac1cc41fd8512 0x149c15c42038abe 0x20c319871d0612 0x38144fd868703be) (w 0xdcc1b7851304f2 0xe5409282891e3e 0x121c4c4831f0eee 0x4341cc843b086e)) (q (w 0x1b4376820f0406 0x10da101c2310b6e 0x68c0c4839901e2 0x80c013c043004e) (w 0x5bc0c641a38462 0x86c2ee416f873a 0x9242eb81df0407 0xa2428985cf19c2))) (q (q (w 0x17641018164840f 0xc241038043004e 0xe8400780890166 0x4941af82d50a26) (w 0x26241ca80ab0512 0x121c240810d0eee 0x7b40d1855f063e 0xa8c06a410d821a)) (q (w 0x2cc17141a386be 0x7b61188275001e 0x934101cd670291 0x93c6b38174840f) (w 0x85e17183e282eb 0x88e45f82d903bd 0x6ac01584cd06e6 0xe428a893f03fa)))))))) (q (q (q (q (q (q (w 0x2ac18a86f701ee 0xa2428980e50112 0x2624092831f0eee 0x2240f681fd890e) (w 0x144c1af831501ca 0xe4055812501ee 0x1ddc37b855f0512 0x7b62438989063e)) (q (w 0x7b40d2c2890349 0x3b20f6c31f0dee 0x19fc02382258d76 0x3c7c13d837306de) (w 0x7e4144803901ee 0x2074416882f1042 0x121c37b898903da 0x23420f6c5b7063e))) (q (q (w 0x2cc00742278242 0x24fc114c2e30462 0xc54044822703f2 0x3dc28983a106be) (w 0xa2401c80ab024a 0xc7c3bb86f70902 0x26f2115c4871312 0x9d41ad806f01b2)) (q (w 0x21cc072845b15b2 0x21bc43889690312 0xcb4523822b1072 0x209a06cc31f0eee) (w 0x9ec1f7822b9da2 0x2b641d48459087a 0x21141ad845b0512 0x20bc410883103f2)))) (q (q (q (w 0x291c3bb898901b2 0x7b4196831f090e 0xc5417b40d98c9a 0xdcc0a441ed854e) (w 0xc243618d0b07c6 0x2ed41f7821f0366 0x20c01588ff1186 0x5bc03788df0112)) (q (w 0x216406e87d90b6e 0x121c4c488cb1066 0x6440d381968293 0x5240cbc0f311b2) (w 0x2624494868b03da 0x1d424380370d1e 0x232c43a88d3013a 0x19342af80d910b2))) (q (q (w 0x15940b2409d821a 0x1fc07d828300f2 0x1a3c1ce825902de 0x1a2c0f6878700ea) (w 0x3ba06cc1cd006e 0x1152086c27504de 0xce409e41a788ee 0x5ba116c7f5027b)) (q (w 0x262403a868f092e 0x744049416f890e 0xea42ba85770aca 0x24a407080f509de) (w 0xbec04481f9090e 0x7e42db816f063a 0xbea119c0370d16 0x7b40318d010676))))) (q (q (q (q (w 0x1a2c76688a31086 0x8de041808f006e 0x8cc019831d1c1d 0x8ce0fc80370d16) (w 0xc245ad8d0b0afd 0xfbc1d4821f0aee 0x11dc463845308aa 0x1f740f6820f178e)) (q (w 0x233c4308d2d115a 0x23c041807d0466 0x7e40b7806f0112 0x2742af816b0b6e) (w 0xdc34584871252 0x1c61ef80708467 0x275410784430cae 0x235c7018633063a))) (q (q (w 0x1e5411988511192 0x5ac2fc831f0dee 0x1962119c55f013a 0x1e544ea865700e2) (w 0x209a038c31d0dee 0x8c409a8e070736 0xa8c157823981aa 0x19fc32b895f0b0a)) (q (w 0xd7c1b787950d16 0xdc13f82810f82 0x16bc01d820f063e 0x211c3b181f9031e) (w 0x20b44178a0d106e 0x2740b58233103a 0x295476642338abe 0x13432b886d0866)))) (q (q (q (w 0xb6c2b6856f05b2 0x21e4437883903f6 0x9f402580ec8477 0x1864244823b0097) (w 0x1aec36981010c36 0x2dc1408d0b1a02 0x16dc1ce818d01de 0x1a3c240886f1072)) (q (w 0xc7c3ca80750e4a 0xdc3c384871312 0x114c1f7821e8203 0x8ee5e3847710da) (w 0x1bc04489bd0126 0x1bdc3e38c790202 0x21e46de831f01ba 0x20e443788711042))) (q (q (w 0xbda119c09d0466 0x77a11fc2a7062e 0x3b4c0e48ca10aca 0x3ec11e82350aa6) (w 0x125c09a816f00fe 0x121c4948989073a 0x1a2c0fc823f0f0e 0x8747544241806e)) (q (w 0x1fc07d8219047a 0x1e1c1ce8259026a 0x24a40fc8573006e 0x159432b4243890e) (w 0x1fc18e8093048b 0xdc3c3831f0f2a 0x92e12080890c66 0x92a127c4771295)))))) (q (q (w 0xc7417d82f7039e 0x92e0fc80370d16 0x1bc04781a71159 0x28c412187dd0752) (w 0x218406b88dd01ba 0x24a42fc824b119e 0xa0c03840d7890e 0x232446b863300c6)) (w 0xc7c2fc80d710a2 0x17840248254834f 0x4d44da80ad002e 0x93)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1805962143481282566),(1,70730683825116388485349511),(3,157235464626198),(5,1121528813869957273),(6,8043744285425212391538),(7,56826228947471803238989939),(8,16711032912),(9,435608955238972847604334823372807269957642),(11,517972787932028935),(13,34458075460063492045062178),(15,14698537099),(16,136904701501641),(17,14429650968),(18,995415378846400626),(19,614090803668837648576975626282),(20,616566985978863333128791556303),(21,1080993118353580239),(22,1058472920454586482),(23,508963386432888854),(24,1085496718316495055),(25,14362787926),(26,616565172294882412766738841714),(27,420),(28,925756),(29,491576),(30,8670938105125499658439),(31,131956093378672),(32,128103306305670),(33,74962256307231158273204330),(34,15975393834818532007958),(36,156547669297411123247643494176387217244178),(37,91284894117778185890521102),(39,63778922627101),(40,12148170866),(41,986406528108871734),(42,990912328974418034),(43,74962034910267431640809586),(44,463901001410355222),(45,111233499189736339107602449),(46,100065826226192),(47,1062978718636040331),(48,2914837795464362057750),(49,8120623152),(50,12685058205),(51,1116992773749702686),(52,8486213926214160539698),(53,1080993112984207494),(54,15772000427),(56,8356652373256976575611691388436514),(57,131955824672880),(58,428),(59,15771984011),(60,517972787999858726),(61,118211728761036),(63,916146359717950851494646571027),(64,86863432089616),(66,1121528813870252177),(69,616566683599780431486732345458),(72,98415552807026),(73,36573695545296705414094854),(74,14698111115),(75,1040453024656056434),(76,14698127515),(78,72544035498905755708506227),(79,129208120197234),(80,1121528813870252146),(81,109407246106646),(82,7933045807684426907800),(83,129207784546474),(84,6715303926562237440026),(85,925752),(87,99516339675270),(90,14906410418417684611106),(92,916150591106109664907825397814),(97,157232243359766),(98,9187537018878160076914),(99,886437914542977147263095988322),(100,1121513417150193778),(101,1085496168560681167),(102,1121524415823773900),(104,819738698756382743),(105,9150670556728431075470),(106,103366039781530),(107,5030634339535196587879493823553567),(108,38884584281562563884103205838773280782),(109,86871082917903),(110,54977863344145),(111,15705358563),(114,508961735756210190),(115,113260302041103),(118,1342130966025822218),(119,1950113617454293006),(120,8121098295),(121,8855491124144945102947),(123,175929444196393),(128,337599157749727006119230058049429651578894),(129,183),(130,8892384613398117736590),(131,159),(132,1035927979517337616),(133,1466523),(134,1950113617118814239),(135,1400987),(136,75264524642103917632733299),(137,129207382007947),(138,120410080436338),(139,136904365744242),(140,30510028758989411291672900727860142936095195283470),(141,1121523315506864242),(143,11437499269896189689875),(144,7464223873909345674024313214599202),(145,168229104672791),(146,20268843043),(148,7261699395936068790379283141714023),(149,9187564045424397779089),(150,1040451924875903126),(151,616566985831239838743653875827),(152,118211594100883),(153,3210102802481504575514),(154,56628540162062),(155,5050889512039726661007334119293042),(156,129207314825355),(157,11807033231838801215594),(158,136905372278937),(160,15089589791726120427526),(162,136903493353586),(164,47524769209515747459825392575314296870),(165,5301854230),(166,120960977100914),(167,8892389116447519326322),(168,916177787546131378791088799762),(169,767592345192441855355444781078),(170,508966138366320674),(172,129206375235757),(173,193140409412957761349448032266),(174,1080992564033462302),(175,27202085446041802861789190),(176,65889777709046191922167814),(177,1058466322848481437),(178,32342455257716895141478406),(179,282280554021248159845097685010),(180,2332742053813523996023376488685590),(181,132506923581613),(182,124259243548786),(183,477438189041344526),(184,16322417255883433553510406),(185,2434166482744992814041768730624034),(186,269902968788015713165857013770),(187,120410952900755),(188,120410953302163),(189,8080642258478279213170),(190,1072090531616979522691889545222),(191,1085484071851900958),(192,513458190034591775),(193,120410952753266),(194,53337545223216151992012019755085152271),(195,282280554353289553171869614098),(196,72544183289032224123830314),(197,7933054828629254611086),(198,157232243359758),(199,819742001720590366),(200,1360145918250639405),(201,32702437332454480851705722888155690388986840408074),(203,267914992636017768424495537763701549064878216756641826),(204,120410818691186),(205,1558296054712582170),(206,3394610782210705539086),(207,72544035498868365399891990),(208,968387733029568626),(209,93468823625779),(210,175934075183158),(211,614091105900292552231383130143),(212,1116992773749604382),(213,30239791308823),(214,819705163584626715),(215,981902378725007374),(216,104580717454789900360925215),(217,1787947744971800582),(218,12214255664),(219,11807033199947863523358),(220,916150893189923075179802419250),(221,819702964158717978),(222,927827295346475063),(228,1823976541990764550),(229,8080493646288585113623),(233,2080587783),(234,94018043199622),(235,70730204155713533485744182),(236,124804368777350),(237,111234457600773039487164461),(238,4464503909244412878862),(239,14905419600110310195234),(240,92918531571846),(241,118211392708743),(242,99515601338502),(244,1116976829959176220),(246,1396179110094872614),(250,1035907635733561368),(254,39881606809325063425073466111930220575),(255,616559126115843452928707149862),(256,11806979151805337927736),(257,6125550173816197136596717717995554),(258,1121531011081502901),(259,50180507023905007173686413099050254370),(260,9187564044875917443254),(261,8892366591303496614002),(262,118211392774279),(264,1612345298024603689),(265,1540278906820018198),(266,1121528812058116210),(267,6125535304028468266673183198953478),(270,1841990940500246534),(271,50032745373715),(272,1058466323184050376),(273,313096001099201908641827875508563434758150),(274,1751958532116537354),(275,61149234459442074659741255117815808034),(276,1851395308294185065628113977463991046020379852918137044998),(277,62871595996366088616263695),(278,9187564042672732422168),(279,711652309847171095),(281,614089292363773003819205738611),(283,5030547668012389264287838186496015),(284,291106374559475934086366775448119497163149239646404626),(285,40047760251839636884966989448144478227),(287,11437526324480443850790),(288,4746653354683151576632161246371854),(289,21377026279407790071524577756815434329300891066382),(290,1693419988130242616),(291,1837523629186318408),(295,1085481319381712967),(300,56628540211214),(301,616566986015657720641381187614),(302,1058466322915647630),(304,1441238752647061534),(305,1504313881341321230),(326,1441237652866998296),(334,1711429987989159965),(344,6715263416155823685663),(347,1751918947952836614),(352,2028377149487147582856308617043978),(353,1058456975187476648),(354,3691380761),(361,100065222246431),(364,14942272545964605792262),(365,31133529438102815655477258),(366,1117025214175879373),(369,50180385232885341968700090921890496518),(370,136905372786869),(373,1085485721588998279),(388,1823976542863245327),(389,136351656902704),(391,1017933926738837618),(399,413),(403,335897),(406,416),(407,2434136757675242939008448914014232),(409,1504246261309063182),(413,14351814606019314769930),(418,4206132396422405898246),(420,463918595677175822),(423,27505128679287941501263894),(426,1058472920454709362),(429,517972787932479526),(440,12617969311018801094687),(446,9150548930945954291766),(452,270242368001851406),(453,36574286205931623916429337),(459,100060860121119),(460,1117024664419942582),(461,1751943688038268943),(462,2080555022),(463,15503909071),(464,15975330754185769771022),(469,1058466322848489614),(472,8671014676762847412338),(473,12027664488512367419398),(474,12027736552154121953286),(475,968357486459609111),(486,247724369865023502),(487,1950113616514768913),(488,1121514519010885746),(490,216193674915266574),(497,491568),(506,50029859618835),(507,508961738776133663),(508,58830448975883),(514,1062978718434410635),(519,1117024662809133134),(527,252227969492369422),(529,393245),(531,886458763679773548575596142614),(532,1040445325590577175),(537,1504245711217672223),(539,9150666038282174726175),(547,30790016974870),(550,1121520566727778418),(552,14943150779228225789974),(557,202317723689040),(565,104580126996799920915529759),(567,75264524660120517112094834),(573,113652235457531251960594505),(576,432),(579,424),(587,20267163662),(589,118211795902578),(591,120410819158130),(592,12214255644),(594,120410953375858),(596,118211661160562),(599,3209985700643714883598),(614,2080587798),(624,7785513052),(626,66528171753532),(635,132505178193935),(637,1085493968799195250),(649,202317723639856),(650,3221569574),(651,522480784801194034),(661,32987429388305),(669,30788406132753),(672,36574249204354882658869273),(675,189172077151043598),(682,194620672491619),(684,1288077325875011610),(685,129208120270962),(686,15705333875),(687,15436898419),(700,8486204914619946098710),(727,458769),(750,202317723697256),(760,131955220398129),(775,1666451723256750181),(781,63779392602162),(790,50029859676174),(791,47832447049742),(800,136905641074802),(807,85771571142672),(822,963870386419859479),(826,1085496716772851885),(831,14315123789751604543522),(837,3449143),(839,3514655),(845,157232243326993),(854,3547423),(858,3187043),(861,3186987),(864,1121528813869965426),(872,3547439),(876,3318087),(882,3547447),(884,2028471242300489109506482273075206),(896,9187564045425672847533),(899,3318099),(908,1035908187906162790),(914,3514703),(919,1080944184179867760),(922,1058472916629209118),(925,3514711),(928,8043600154838469697559),(930,3514715),(932,136347495104528),(941,3449191),(945,810742502202261534),(949,9187564032779678744752),(950,3481963),(951,458800),(956,1085496168627437740),(957,157232243359761),(963,3449203),(966,1121528814138876111),(967,1017933926604423282),(969,120410953326706),(973,1085496166949920910),(975,1121528814071316649),(983,5301854234),(984,1121528264047370354),(986,1085497266461343889),(989,176473696845846),(994,98968060395688),(999,32987429421073),(1005,124259109585010),(1010,1121520566459342962),(1050,126454307012669),(1053,819735405792378934),(1058,8633787858466026315806),(1059,819742001720664094),(1071,508966136889966640),(1087,950359037580492934),(1101,118211795402866),(1117,1116992773749678110),(1122,1117024661197946937),(1135,1080977170870697999),(1141,113813011112078),(1142,1080950781652107279),(1143,16712007737),(1144,3383583),(1150,11437233557518913028111),(1151,1058459725644046478),(1152,3547457),(1157,8892393607397393727544),(1158,86871686496284),(1163,71032952232058840738758770),(1164,132506721591345),(1172,3481959),(1178,48384350765078),(1179,118211460325511),(1184,136905372541043),(1186,21475762232),(1187,75264229273503114548084790),(1197,113812742217870),(1199,1396182408629731366),(1204,8634112154473641828406),(1208,15053083657681976754216),(1209,10402127886),(1220,3481903),(1222,14228791503),(1225,3383607),(1227,1116972981198831730),(1231,134704335847539),(1237,136901345615986),(1239,3416445),(1240,4026982425),(1244,14020043469356679004211),(1245,32988570370062),(1246,927841589400092687),(1251,8486484121853924925523),(1254,12215099446),(1255,128653330300989),(1261,50033080918045),(1271,175929981067281),(1282,4464639043075850993704),(1286,1116979576859156510),(1289,32988570402830),(1298,136349642858551),(1304,1612345298024710199),(1306,129207784136843),(1315,3416427),(1321,16175038671),(1323,16107307057),(1335,14832853192),(1338,936862535503691847),(1339,120410617782426),(1348,16711614569),(1352,233649442471950),(1367,1035911480870232088),(1375,819734300642762767),(1385,21475295261),(1388,1630365194696540234),(1410,1288077325875011598),(1419,114363102478471),(1420,968389382498762887),(1431,136904701657257),(1442,113260167282749),(1445,12618090908207934595091),(1449,1058466323251216591),(1453,29922832695026112912244742),(1473,121510666248348),(1488,7933045807683017572498),(1498,1080993118353457354),(1507,1058466322848104590),(1531,127008022667399),(1538,1085496717980950733),(1548,127008022642823),(1555,9150666051479267508390),(1558,132506856513737),(1584,1612416773058781222),(1585,13208990287230585585702),(1590,129758144053347),(1595,986403230916870298),(1597,1121528812259319953),(1601,136351656902713),(1610,1666395090622799925),(1616,13208413748962376736809),(1640,136904701190297),(1648,1080993118353195178),(1653,118211392749703),(1664,1747451634491203618),(1669,1819509228529131554),(1670,819754099772031030),(1689,13355929156955920539687),(1705,1040455772025569414),(1708,131957301944492),(1712,1058470171944542378),(1719,127008023109782),(1720,1058460275534078091),(1739,132506722099376),(1740,8892141388778314014750),(1743,16175038676),(1745,1121528812594897041),(1752,124806650757288),(1758,1116992770998689846),(1761,130304208887976),(1768,8486430102296889712670),(1770,1040418382992457758),(1771,136905573703833),(1778,927840490828922958),(1779,1035941176207327271),(1790,963870386016215063),(1791,8486186851288941322263),(1793,1035926881885814886),(1794,1117019163639873575),(1795,1085495067438088337),(1799,11437373169657520111647),(1802,21475762236),(1815,1116992772810154000),(1821,1040445877024596103),(1827,1058466322915647623),(1835,8855419025868774957083),(1836,1085496716705767594),(1838,1085496717511073962),(1843,16174932061),(1854,14765686991),(1861,891425031574052344718489354278),(1873,136905372786872),(1877,487304290122605574901487157182466651111458),(1880,175937967849528),(1892,1080992567254687822),(1897,13208386729564038815799),(1915,932356183070220359),(1935,166033839439910),(1952,1085496716705276043)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568061 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x964413827f1b2d 0x1240b28019075e 0x186411f8585055e 0x7e47698ca11462) (w 0x283441b8831108a 0x69c40e882d105e 0x1e1c34584871252 0x10943744019806e)) (q (w 0x5c416884e50cde 0x741ad40ad8182 0x6341fc80ad03f6 0x1e9403a868f073a) (w 0x11ec01b87870c32 0xc7c3ca84871252 0x1bc06989bc815b 0x21e46de8873015a))) (q (q (w 0x21c441080b912d2 0x1e1c00c883910de 0x30604e8233006e 0xc4c07f81ff0065) (w 0x1a2c0fc82f705fa 0x86c7074171806e 0x15cc74583d90766 0x318a0d3c1f91462)) (q (w 0x13b4277899f0752 0x7e407080ff0066 0x24a4544857483ff 0x13dc22a421b890e) (w 0x340410b423380de 0x1c4c0d385630632 0xc2410e82b70eca 0x20c044864d0bf2)))) (q (q (q (w 0x16dc0b7808f1312 0xbec0b882a7055e 0x1a2c243892903fe 0x5c40e781f9006e) (w 0xe74075822c842f 0x229463d87d4845b 0x8b411fc08f00fa 0x3040b582171c06)) (q (w 0x209a10bc55f013a 0x11641f783331b2e 0x9fc118825b0baa 0x16ac4178259026a) (w 0x8a2116c16b0ec6 0xa1c1c7851506be 0x262418f86f703da 0x1f0401b868b090e))) (q (q (w 0x83c416881d18f6 0x366427b825a8453 0x1d8c00a822901ce 0x1c9411681f902d6) (w 0x30410b882f00ea 0xbea00ac55f013a 0xdc345801511de 0x20bc3b181f90b56)) (q (w 0x3042af816b042e 0x154c1214015813a 0x121c4c4849702de 0x1f5c127821a842f) (w 0x1d9438981a70aa6 0xabc1898309043a 0x7fc0b882fb039e 0x121c494864d0bf2))))) (q (q (q (q (w 0x1bc0fc80370d16 0x1f4041808f0112 0x8440b28048839f 0xbec17e80bd059e) (w 0xd6c1ec8193099a 0x228c42185531da6 0x23c04181cf114e 0x17e40fc82170112)) (q (w 0x1a2c24389290c9a 0x6fc41a4049806e 0xc4c06e803b0faa 0x1fd4276899f0cc2) (w 0x2c1407080eb0066 0x214403a868f073a 0x105205ec0491192 0x2402083d302ee))) (q (q (w 0x9ac00780b1000a 0x18241d282691b86 0x368c2298455020a 0x380c3cd8477052e) (w 0x1f411f88a50faa 0x12405e806f011e 0x86411a8172800b 0x4a2004c259026a)) (q (w 0x20c4243892909ee 0x1832007c06f105e 0x10fc2de85d709ee 0x3c07388271b32) (w 0x16141ec8c950012 0x20c44228ed31462 0x1440e882d105e 0xdc494876d0f0e)))) (q (q (q (w 0x19342fc8015090e 0x3ba002c09d0182 0x3743e384811232 0x31ec4de883910de) (w 0x34344a380dd0f8e 0x21bc41c85f902d6 0xb441c6400f9042 0xb6c31c86190246)) (q (w 0xc7c37b886f0492 0x436a80370f0e 0xe82000c83903f6 0x20e4686879f04fe) (w 0x8744b8401590de 0x9ec00e83d90432 0x52020c35b00f2 0x1fc1fc80410002))) (q (q (w 0x19342fc839d031a 0x1d434784811072 0xdc3c384871312 0x6439896910e2) (w 0x26f455f84770251 0x21cc000801580de 0x20842438929001e 0x157c060800510e2)) (q (w 0x7ac6704001813a 0x3e2af81fc800b 0x1d434781f90291 0x14118800f11a6) (w 0x3e00082cd0abe 0x3c7a03cc2250cfd 0xe44a28319040e 0x20cc0fc809d8512)))))) (q (q (q (q (q (w 0x3c40e882d105e 0xc7c37b8001059a 0x3e2db84871312 0xfbc78f821f05b5) (w 0x145da83730462 0x2afc5e388ff10da 0x3940378083137a 0x21c441088750072)) (q (w 0x157c007883910de 0x121c4c48001059a 0x3e1ec815a800b 0x162c1fb815b02d1) (w 0xf642b2823d039a 0xd6c24389291da6 0x10dc11b40b183f2 0x9c05888e10482))) (q (q (w 0x1e2013c1f90086 0x144c12680b10106 0x49418c8f1f01b2 0x1bdc1448039128a) (w 0x121c4c4831f0eee 0x232c0cb404383f2 0x9c326804310b2 0x24a44c482cd03f2)) (q (w 0xc741134027890e 0x234c1448039128a 0x1ddc37b802710a2 0x2ec30e4027863e) (w 0x5c0b282af05fa 0x162c1448f1f04b2 0x20c442281f91da6 0x9c416882f1066)))) (q (q (q (w 0x121c4948989059a 0x5e01b87870d16 0x11641f78a7506b5 0x62422d8ad9021a) (w 0x21cc072806f137a 0x21c4410887512d2 0x1400b883910de 0x121c24087770eda)) (q (w 0x1452002c001063e 0x2a44243401783f2 0x1e64a08204804f 0x22940618bc70445) (w 0x7c40d5806f06e6 0xf8c1cb868f03ee 0xb3403a8515004e 0x20bc46488510002))) (q (q (w 0xbd416c81508163 0xe74582818d01ea 0x1a3c38381f704e6 0x2ee01b878700ea) (w 0x20c184833b023d 0x262434580bb04fa 0x1ad42aa8487006e 0xb340588d0b1a02)) (q (w 0x232442885b70002 0x1e46eb40b1905e 0xb14138839c80f3 0x29c03c87f501d6) (w 0x42af80b10462 0x235a058c82f000a 0x1c205dc0b100c6 0x18cc05d8283063e))))) (q (q (q (q (w 0x232442880050bf2 0x69a058c0b111ae 0xd7c38987671372 0xa8c15780d5043a) (w 0x8c42e785d702e2 0x1e942af8017039a 0x1a2c2438929063e 0x20c0478089006e)) (q (w 0x2ee32685b702de 0x2f67038c610465 0xea41578b5b1461 0x4166823302e2) (w 0xa0414180830112 0x121c49485b702de 0x142fc80b10176 0xcec15781528183))) (q (q (w 0x228c6858d010612 0xb3405d80c11086 0x1a2c00285f90002 0x5bc041808f006e) (w 0x80a05dc5b70162 0x18c18c8373119e 0x5c0e6876f07c6 0x16dc243898903f2)) (q (w 0x30e07a811e8183 0xea411982371159 0xa040618b5b0aee 0x20c05d80c10506) (w 0xb340b78089011e 0x7e42db80050002 0xdc34584871252 0x1e43f040bb8162)))) (q (q (q (w 0x1dbc118831b014e 0x68c03440c1802e 0x1e43f0831b1362 0x114a06ac55f014e) (w 0x3663da84770b92 0x3e418981b90065 0xe6c15782fd05ee 0x4d403780d9104e)) (q (w 0x34043e080d50462 0x157c060827f050e 0x7e40028001059a 0x2c401b87870d16) (w 0x30605d882d103a 0xabc3e085850471 0x195c13f8d010546 0x6a44af89ef00ca))) (q (q (w 0x20dc45d81b7141a 0x2ec40e882d0182 0x7e40028001059a 0x1a2c18f87950dee) (w 0x58a032c0b1006e 0xca058c76b0746 0x2c4434812f0692 0x1344368805180a)) (q (w 0x7ec16d82d90286 0x21c443788390abe 0xe740c680b70096 0x262403a868f0b6e) (w 0x9cc05e404b890e 0x1f1c35d804b137a 0x3746858d010502 0x416681b504fe))))))) (q (q (q (q (q (q (w 0x20844378839000a 0x19443884871252 0x2afc11d83088097 0x404685806f137a) (w 0xb340258dbd036a 0x21bc41c80050002 0x12e03288711042 0x8d411e81f10581)) (q (w 0x2624013827b073a 0xc6c0fa404d890e 0x1f43ea876f0846 0x232442882cd009a) (w 0x50c0df8812809b 0x634075833b0fea 0x214403a868f073a 0x9cc061830880cb))) (q (q (w 0x342c68087d500ca 0x4166804d01ba 0x232442880370d16 0x13602588d1105e) (w 0x154c076824d071d 0x1b0c3898767034e 0x22404781b3043a 0x19340fc85f90186)) (q (w 0x1dba023c047039a 0x3b4c2c2806591de 0x5c12c80471062 0x121c494831f0dee) (w 0x6402680370d16 0x1de2058c0050096 0xa045ad85730b0a 0x85c04480830506)))) (q (q (q (w 0x17e416681eb0186 0xdc34584871252 0x3aaa05dc27f03f2 0x20b442282830502) (w 0x193405880bb103a 0x17e400082cd0032 0x12c2438929000a 0xb6a00cc04d03f2)) (q (w 0xe7411e823500fe 0x121c4c4802704f6 0x52026c0370f0e 0x21cc41084871252) (w 0x10414082da802b 0x20e42fc82cd0c9a 0x36f4056404190de 0xfe402088790172))) (q (q (w 0xe740c6804d00fe 0x1d434782cd002a 0xdc3c384871312 0x2084438886f1072) (w 0x12c00c887312d2 0x25cc000c001000a 0x564e38132800b 0x20d418481850169)) (q (w 0x1c6405780b31026 0xea400a803305d6 0x11dc12e8455117e 0x14037807d0faa) (w 0x28d42fc85b7059a 0x229446488510abe 0x16000813f0f5e 0xc7c00ac63300e1))))) (q (q (q (q (w 0x83c4b9823f11ae 0x214446480051c06 0x42af816b0bf2 0x33ac43f84ec800b) (w 0x1f4c04987dc8033 0x62020c07d0f86 0x4fc26680e1146a 0x1e408780a68033)) (q (w 0x1fb44218093115a 0x5bc3d780191146 0x3d407581d30b6e 0x1ff200cc13f099a) (w 0x7442b18093038a 0x11dc22a83a91462 0x1bc0e981ff0082 0x121c49485b702de))) (q (q (w 0x12e26680f501d6 0x3794049813d1159 0x12c45187ed1086 0x3ac07a80330032) (w 0x5bc26681d301fe 0x409f87af000a 0x162af816b0b6e 0x20ac00cce670335)) (q (w 0x4fc2ea8d6107de 0x1f02025c55f0002 0x9fc143806f01b2 0x12c1188017026a) (w 0x4bc0db404b905e 0x10441a480990066 0x8c405385d507de 0x157c0008a35026a)))) (q (q (q (w 0x12c413831f0dee 0x1441780750e8a 0x1e62138212809b 0x374403c81c5045d) (w 0x104203cc827105e 0x43c05385d5025e 0x72203fc55f146a 0x22ec68582f7055e)) (q (w 0x1e4019807f0352 0x13406d8087011a 0x1a2c0f6804b104e 0xdc39d87451252) (w 0x20bc0fc8075090e 0x4002881d105a 0x21b41f78018800b 0x634037825d08a6))) (q (q (w 0x1f1c347874508ee 0x1ebc06e807510d2 0x1441c886f1042 0x5d2002c001027e) (w 0x5540fe80f706de 0x214446488d30072 0x6618f86f70b6e 0x33ac03580cf09d9)) (q (w 0xcc26680e1146a 0x4fc03a868f0ab2 0xa2407b82e28097 0x228c42181ed1c2a) (w 0x640fc804b11be 0x74c0c680f50106 0x4fc2af87af099a 0x1bdc03a868f0002)))))) (q (q (q (q (q (w 0x1a2c2438989063e 0x27200cc005006e 0x20bc41981f903da 0x16dc00c881d105a) (w 0x121c4c4831f0dee 0x6600280370d16 0x1bdc00c81a510e9 0xb8a002c005063e)) (q (w 0x6607b831505e6 0x3cc518800f0ae5 0x7e4243892910b2 0x1f540e287f4801f) (w 0x3ac03a868f0ef6 0x5a025c13f099a 0x193402480bb008e 0x24a418f86f701ae))) (q (q (w 0x12c0c6868b090e 0xdc09f80750d1e 0x10a00bc001000a 0x7e400b800f03da) (w 0x13340c680830096 0x1a3c000813f0f5e 0x1401b868b00ea 0x18641578164801f)) (q (w 0x4d400486331942 0xf6401b8787192a 0x24a476981f906b6 0x7417d4017890e) (w 0x1a2c0048017108e 0x1e1c64a882d103a 0x7e41ad83d9006e 0x2624389291da6)))) (q (q (q (w 0x6a200bc47308a9 0x10fc2e1827100ca 0x240378017104e 0x1614422876d0bf2) (w 0xea424389291da6 0x20bc0fc883106b6 0x10fc22c822a8013 0x2b6422d825907de)) (q (w 0xea400488330512 0x20c442281f906b6 0xc7c3bb800f105e 0x2600284870eda) (w 0x17fc1f78ef70aed 0x176456c827504e2 0xc7c3bb88750312 0xcb452380370eb6))) (q (q (w 0x1bc439887112d2 0x3c23b80c6801f 0x6343e3886900de 0x2084438877b0f5e) (w 0x1ab43ad800912d2 0x1409f8481006e 0x6401c40018002 0x228c45485f1128a)) (q (w 0x38407a80331ade 0x23c04484cd0ab2 0x494356831f0dee 0x395a002c4810da2) (w 0x76c0ef40098386 0x1564214400f8eca 0x5e24086ad099a 0x22b411b827300c5))))) (q (q (q (q (w 0x6ac13d4019811e 0x21bc41c80e4803b 0x18bc019404390ea 0x2d2c1da8370808f) (w 0x3c36c83090922 0x1b443bb81250a26 0xc7c18c83150e76 0x2ac01c80750902)) (q (w 0x3e07880890512 0xc2c024c6e511f9 0x1012025ca250902 0x44c6ac804d80ee) (w 0x4b4397840102b2 0xa2401f87f917ee 0x1b4407080eb003a 0x3252032c481073a))) (q (q (w 0xb643a98d0b0aaa 0xa2446588c300ef 0x3ec092801d031a 0xe7436886ad0f0e) (w 0xcc0328481006e 0x42db856b0c5e 0x8c4636861880cb 0x19ac013827b05de)) (q (w 0xa2405580390bae 0x1e1c24086d102aa 0x20744198027806e 0x196000856b00ca) (w 0xe7407082e50221 0x1c04132820080f3 0x2c189806d0bda 0x1e4023400b8cca)))) (q (q (q (w 0x9f417a861c80f3 0x29dc2a882310912 0x12043688c051cba 0x38409680370f0e) (w 0x233c03b88c680ff 0x18cc122801480ef 0x1e5403b8087863a 0x125c09f807f0506)) (q (w 0x1b443c3818d003a 0xc7c01b80fb0d1e 0x15ac1ce80750902 0x1e402385f90b6e) (w 0x561418014808f 0x11e03280470001 0xc6c2d78ad30101 0x2a03bc4811202))) (q (q (w 0x1dc3f0400b8b3e 0x1204480800b00ef 0x11c032800b8002 0x207400a81a880f3) (w 0x5641b831f105a 0x1942fc804700f2 0x186a023c0010ad6 0x27418482ef017e)) (q (w 0xc6418a866b03be 0xe448086d10bca 0x120400281550156 0x210c451856b11be) (w 0x13dc0424065811e 0x11c03280e70002 0x11c00c80010b6e 0x39c0e1826080cb)))))))) (q (q (q (q (q (q (q (w 0x1e6240890111be 0x5402380650016 0x11c03280790bf2 0x2b4a005c0010ad6) (w 0x57c023cd01062a 0x10cc1f983f10676 0x232c46c84ef0752 0x38424b801d0512)) (q (w 0x240439280fb01ea 0x1a3c5828033031a 0x1204368839d00ea 0x39445440658016) (w 0x1b4424b80651146 0x3b240aa40658902 0x19404788df1086 0x19600580010ad6))) (q (q (w 0x12044808ad303d1 0xbcc0b2827c80f3 0x1ff43ee8079062a 0x3ac07a88dd119e) (w 0x74141828701f6 0x21c24086d1073a 0x1e542b5801d0506 0x1b4424b839d063e)) (q (w 0x157410485f90902 0x403282090032 0x55200cc00b0aba 0x42b5883302ba) (w 0x640058065903a 0x17e4104801480f3 0x42b58079002b 0x2e00c800b0aba)))) (q (q (q (w 0xe7407f839f0065 0x41cf800a8033 0x3e21d800e80f3 0xcc007800911d9) (w 0x1409f8bc700f2 0x2c00c806f0ad6 0xf244ad40098002 0xfe00f803f0e5e)) (q (w 0x230c6a9848f0145 0x3c476803f0006 0xe7c0028033032a 0x6403780090aba) (w 0xe000800b0ad6 0x1600080190015 0x58415b80470845 0x2d2c109848f1096))) (q (q (w 0x1e41d4860f0066 0x4fc0ca8233178e 0x5c39d89010f0e 0xc03a8481006e) (w 0x20c03780010016 0x102002c0050112 0x12c0e287d107ea 0xe74044807d0196)) (q (w 0xcc07f80030412 0x2c002855d073e 0x1bc47540038002 0x15ac130802702c6) (w 0x42408901103a 0x20cc00584070006 0xbbc28b40058006 0x2ac1b7866b013a))))) (q (q (q (q (w 0x1b4448081551c2a 0x20a4002882b0902 0x2c2b58833073e 0xc000882d103a) (w 0xc400540058b6e 0x13a004c0050002 0x20dc45d890b0bae 0xe2c3f081c10ffe)) (q (w 0x11cc3c68a0d106e 0x2441580791052 0xc000800b000a 0x540018065000b) (w 0x15ac00180050aba 0x18b425040038002 0x17ac026883a800b 0x13b460c812d094e))) (q (q (w 0x2e0e282b08013 0x52c07080091bfa 0x26434886f1072 0x10c004800510d9) (w 0xa241ba885e800b 0x147c22c82628013 0x30b40d88a6f0a9e 0x1d409f87250e8a)) (q (w 0x26f400280430f5e 0xc410800110d2 0x120448081a4800b 0x56001800f90ea) (w 0x1f9c0ce81c5157d 0x148c2a08147091e 0x294c43c880510da 0xcc3c689cd0062)))) (q (q (q (w 0x29bc2354017873e 0x1d43a28c2d14a6 0xe7c0198015002e 0x40018821000a) (w 0xc941b6838c8003 0x160e18b448007 0x24a00ac0ed04f9 0xeb408c40178112)) (q (w 0x1aec00a4019816e 0xe841408d0105b6 0x232a00ac6d1092e 0x9e2b285670bba) (w 0x4844e781c30fad 0x193405580390512 0x20d2018c31f0eee 0x40c000403f8386))) (q (q (w 0xa343fc4001820e 0x5e2020ceb10636 0x193c01d4043880e 0x16c46240478b5e) (w 0x4ec207876f1c5e 0x240403a872514ae 0xc7c3bb84810da2 0xd540b6811c8097)) (q (w 0x21a2026c02d0ab6 0x882027c7ed0636 0x2cbc1d880c50b4a 0x27c2ad805b889a) (w 0x52c20740658002 0x1f1203cc0010e6a 0xe9c2d187db00a2 0x5ac602814f122e)))))) (q (q (q (q (q (w 0x19b404f806500f2 0x136000855b009a 0x1463f0831b1041 0x9fc143812b0f8d) (w 0x1fe022848080cb 0x2064e68ad31009 0x1840fc803f0211 0x23c437b838d0102)) (q (w 0x21b2003c0070a76 0x14c01fc80513b6 0x1c0688dfd139a 0x141c640078002) (w 0x14ec4c987cd0dee 0x21a46f380d105f6 0x6a002c04d000e 0x1863b780078502))) (q (q (w 0x20b4410882f03f2 0x1340008005103a 0xfe4e6803e800b 0x40a580d10396) (w 0x140288005009e 0x13c0c040058206 0x19b4000814b10d2 0xdcc00d404d8066)) (q (w 0x3440a5404f9362 0x14c4e681d680a3 0x1f340e181bc810b 0x34418d80510a76) (w 0x8c0028001010a 0x1dc4104005809a 0x160838103000a 0x152011c31b0155)))) (q (q (q (w 0x82a026c001012e 0xf422a40518002 0x40c0403d88a6 0x1ddc01380ee80ab) (w 0x1203bc31f0902 0x156c0154085873e 0x21e18d81808057 0x1904066408d8002)) (q (w 0x23e00086610cca 0x1f8441080231065 0x1fe42ec8154812f 0x23604687e30fee) (w 0x14ac22c8e3b0f8d 0x20142ec83750012 0x21d44e688731076 0x25c2b58103011a))) (q (q (w 0xac0108a6f029a 0x2143368033003e 0x27c00080050206 0xc443a40098002) (w 0x49404b869b011a 0x2424086d10d5a 0x40c04280330cda 0x11cc05040098ad6)) (q (w 0x2600280090002 0x1eea010c4a51631 0x58c63b8041027e 0x101c08a806b1c8e) (w 0x2aba018c01f0002 0x1bc52b83d5079a 0x391c01883ab08e2 0x4203811500d6))))) (q (q (q (q (w 0x71a018c005003e 0x391c0188475139a 0x45403580210cda 0x40818407003e) (w 0x20ba018c0050012 0x1f844108833005e 0x1ac010866d0062 0x40818407022a)) (q (w 0xbe0048005003e 0x40c252816d1741 0x1fc04640318002 0x19b404b800f0002) (w 0xbc06f80310066 0xb0a007c0090206 0x45472381e503c2 0x7c203846f0cea))) (q (q (w 0xc4014402f8002 0x3c01780df089a 0x3e00480050002 0x8c014c07f0fe9) (w 0xb6c17140318002 0x224041832306e6 0x2ac01c83f50da2 0x21b4240839d064e)) (q (w 0x20e443787e710e2 0xf42018c2890062 0x23fc0c5849b014a 0x4081806f157e) (w 0x1f8401188208083 0x21d40cf87f88047 0x208402c882e810b 0x21414480310fc2)))) (q (q (q (w 0xc6417140598cda 0x6d416a8dff01ea 0x1b440448027024a 0x2ac01c80770eee) (w 0x40c018831f0902 0x16403980230512 0x3c00480010206 0x22404183448047)) (q (w 0x26c41ce84cd088e 0x401480010636 0x368c6864031876e 0xe600081170fca) (w 0x20ec04880c900c9 0x37c0208f410742 0x1f1c1758c7b0072 0x20e4437848101ba))) (q (q (w 0x8c00081030062 0x13a011c0050012 0xc6417831b03f2 0x207441687e11042) (w 0x408180090046 0x21c00080288047 0xa600081030066 0x207441680310fc1)) (q (w 0x4081866d0052 0x21b40d684cc8053 0x8c33680291042 0x260818009001e) (w 0x1a6435680830025 0x21bc3f3837d0dee 0xc7c240839d1072 0xe7c019866d0302))))))) (q (q (q (q (q (q (w 0x1408180091906 0x2814699400f8002 0x1c4523801b0cd6 0xc7c078832d0502) (w 0x20dc0d48067064e 0x20b43f088211baa 0x320c2b5800f103a 0x3e00081030012)) (q (w 0x101c0218021132d 0x4e0028001003e 0x12043b780490739 0xe741fa80168037) (w 0x20e4437886d10f2 0x2464180130036 0x34402940138206 0x55c00a40178206))) (q (q (w 0xec356836f031a 0x3a407180930902 0x21bc3f3887110f2 0x5c3a083b71072) (w 0x3c64185b70026 0x4e00081030012 0x10dc1ce806f01a5 0x61a00ac1030156)) (q (w 0x3d403487f30fc6 0x54040800101d6 0xec37b82810506 0x320c009831f0ede) (w 0x140818009001e 0x22405f8092800b 0xdf41ce84cd126a 0x15441c886f10f2)))) (q (q (q (w 0x320c00280330cda 0x63a002c1030012 0x4416881d000e 0x20bc41b81f91042) (w 0x320c00780051042 0x1608381030012 0x12040a580451149 0xfc43440078002)) (q (w 0x3e000807e8013 0x42ad810300b5 0xb409c80908027 0x42ad84a5061e) (w 0x1e3c08587da802b 0x30140a783a6802f 0x5e000855b002e 0x12940bb813902f5))) (q (q (w 0x6e00080050306 0x1e01980ff000d 0x1aa010c3cf0f8d 0xdcc19740239ae2) (w 0xe2420f81f306de 0xa6002812707aa 0xf42016c0ff00f1 0x83403d840b0122)) (q (w 0x1b42f68e590ba6 0x27a018c001000a 0x15e2009c0010026 0x1401cc1c50382) (w 0x39c4c6825c8077 0x1ec452b83d500de 0x140e280130002 0x8c472e8214807f))))) (q (q (q (q (w 0x39c25785470626 0xec0fc803f005e 0x714009800101fe 0x2c5c035403f800a) (w 0x101c00f898d022a 0x640cc8869005e 0xa439387cf027e 0x201414383cf06ea)) (q (w 0x273443887c7157e 0x401f883910de 0x140c009864d0b6e 0x6c0198005038a) (w 0x22c07380768037 0xa600080730512 0x10d40e2805f0135 0x39f403d803d126e))) (q (q (w 0x43d88029131a 0x36c2017c0050026 0x1445c180350062 0xbc0e084fb027a) (w 0x1400980011356 0x3fc0078038805f 0x14009802f0066 0xdd405440138036)) (q (w 0x21b44e68805028e 0x4e002801b0026 0x79c670401b805a 0x284c0f78231184e) (w 0x201414483751376 0x6c4e68875137a 0x5401980170056 0x5600980010ab6)))) (q (q (q (w 0x265a00bc49f16a5 0x60c25281770272 0x1d2200dc0050002 0x7e40ee83d5050e) (w 0x7040e280e70af2 0xae002812701fe 0x14ac3e787270031 0xdd40e287c7079e)) (q (w 0x21c44de8869100a 0xac41c886f139a 0x358200cc503000a 0x263472381d503b2) (w 0x101c00f8115002e 0x5400d80330032 0x5600985b70002 0x401284fb0731))) (q (q (w 0x400a809f000e 0x1e00a80090026 0x107c1ea831d1c09 0x38bc1a787be8013) (w 0x2200bc7d10212 0x2600b807d050e 0x400284a90261 0x11d40f180228033)) (q (w 0x3c43ee401b8032 0x7c03e8076803f 0x403982890036 0x38400785788037) (w 0x294c0e282dd0342 0x27c002801b0382 0x4c00a80070002 0x6e0e28004800f)))))) (q (q (q (q (q (w 0x3fc0e081c50011 0x4c00280070066 0x1e0008015013e 0x1c0da828700b9) (w 0xdd44864007800a 0x20cc2d4817e8013 0xc5404e81450cca 0x1bdc4c483131176)) (q (w 0x7e418f848700c2 0x20b44108735105e 0x16dc0008007103a 0x1a6c71740078206) (w 0x1a3c00080ff0302 0x21bc010401380ea 0x120401980131072 0x257c14181668027))) (q (q (w 0x18c001819101ea 0x1f0c3e987d70f7e 0x1f743ea80170212 0x1a2c18f86f70002) (w 0xe2438989006e 0x1f4143801d0d35 0x1a3c24389890006 0x14cc73e400380ea)) (q (w 0xc4c0738145011e 0x7140008181073a 0x91a00ac0ff000a 0x19bc2318461097a) (w 0x176422d829d0282 0x14ac3e7887501fa 0xdd436087810f5a 0x1f1c4028d0d079e)))) (q (q (q (w 0x20e443789cd10e6 0x46c0e28033002a 0x334400089ab000e 0x3a8c0394015800a) (w 0x402380110626 0x942a784590382 0x6c0028001073e 0x11440ef4011802a)) (q (w 0xc5401381250fa2 0x1a3c03e81950632 0x1dbc0dd87771312 0x121c03a81af036a) (w 0x9243608a57063e 0x6c0088033001a 0x144d58cd1002a 0x2540ec400d8002))) (q (q (w 0x15c5fb8019009a 0x4a008c0050002 0x1c00880138036 0x226c6cf4011801a) (w 0x341ce804b01c2 0x40088025000e 0x4c1cf801b01ce 0x1ec09b400d801a)) (q (w 0x46000844d0f26 0xb4c07f800f0075 0x3406f80110066 0xa2007c01b000e) (w 0x1f41d0401180a2 0xdd41c387bf1002 0x18c427086710ace 0x11c29183130cc2))))) (q (q (q (w 0x120400281c11cfa 0x6c19689af0022 0x37c00087e5001e 0x5f2008c007001a) (w 0x2afc044810901fe 0x4401981af00fa 0x400d800f0902 0x15c009400f801a)) (q (w 0x3c00380df0002 0x7140014001801a 0x1c00080050382 0x2a000c00d001e) (w 0x14000883910de 0xa1c00483e28003 0x1400081c50f82 0x1070206))) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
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
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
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
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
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
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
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
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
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
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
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
  intro h23 h32 h55 h59 h61 h62 h80 h95 h97 h108 h112 h114 h125 h126
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u31 := (R u95 Z1553 95)
  have u96 := (R u32 Z1606 32)
  have u34 := Z1712
  have u98 := Z1713
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u64 := (R u63 (R u62 (R u32 Z3268 32) 62) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568061 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3941,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z951,Z1886,(R (R Z2884 u55 55) u64 64)⟩,⟨⟨(R u23 Z310 23),Z4055,(R u23 Z310 23),(R u23 Z310 23)⟩,(R u32 (R u23 Z1184 23) 32),(R u112 Z2055 112),Z3324⟩,⟨Z532,Z1369,(R Z2249 u48 48),Z3619⟩,⟨Z689,(R u127 (R u95 Z1595 95) 127),(R (R Z2645 u119 119) u123 123),Z3832⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3964,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z997 82),(R u34 Z1916 34),Z2947⟩,⟨⟨Z353,Z4104,Z353,Z353⟩,(R (R Z1233 u87 87) u96 96),Z2097,Z3458⟩,⟨Z561,Z1404,(R (R Z2328 u111 111) u125 125),Z3682⟩,⟨(R Z750 u31 31),(R u98 Z1735 98),Z2679,Z3866⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3991,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1058,Z1976,Z2994⟩,⟨⟨(R u1 Z426 1),Z4128,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1277,(R u98 Z2148 98),Z3517⟩,⟨Z619,Z1447,(R u63 Z2394 63),Z3735⟩,⟨(R u112 (R u80 Z816 80) 112),Z1781,(R (R Z2724 u55 55) u61 61),Z3897⟩⟩,⟨⟨⟨Z244,Z4013,Z244,Z244⟩,(R u82 Z1109 82),Z2027,(R (R (R Z3120 u108 108) u123 123) u128 128)⟩,⟨⟨Z512,Z4163,Z512,Z512⟩,(R u82 Z1322 82),(R Z2194 u59 59),Z3577⟩,⟨Z648,(R u32 Z1501 32),(R (R Z2539 u97 97) u114 114),Z3793⟩,⟨(R u82 Z901 82),(R u34 Z1815 34),(R u62 Z2762 62),Z3919⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3947,(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z964 u87 87),Z1893,(R (R Z2909 u119 119) u128 128)⟩,⟨⟨(R u23 Z317 23),Z4061,(R u23 Z317 23),(R u23 Z317 23)⟩,(R u32 (R u23 Z1191 23) 32),Z2064,Z3331⟩,⟨Z544,(R u95 Z1378 95),(R Z2297 u61 61),Z3635⟩,⟨(R u80 Z701 80),(R u32 (R (R Z1627 u16 16) u31 31) 32),Z2653,Z3839⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3970,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1009 82),(R u98 Z1932 98),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨(R Z378 u16 16),Z4110,(R Z378 u16 16),(R Z378 u16 16)⟩,Z1242,Z2106,Z3464⟩,⟨Z574,(R u32 Z1412 32),(R u62 Z2339 62),Z3690⟩,⟨(R u80 Z755 80),Z1746,Z2690,Z3875⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3996,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1076,(R Z1984 u55 55),(R (R Z3016 u114 114) u126 126)⟩,⟨⟨(R u65 Z446 65),Z4141,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1285,(R u98 Z2161 98),Z3536⟩,⟨Z624,(R (R Z1469 u31 31) u61 61),(R u63 Z2401 63),Z3745⟩,⟨Z830,Z1791,Z2736,Z3902⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4038,(R Z295 u66 66),(R Z295 u66 66)⟩,(R u82 Z1120 82),Z2040,(R u62 Z3194 62)⟩,⟨Z517,(R u82 Z1332 82),(R (R (R Z2217 u108 108) u111 111) u123 123),Z3589⟩,⟨Z653,(R u62 Z1507 62),(R u34 (R u18 Z2561 18) 34),Z3801⟩,⟨(R u82 Z907 82),(R u98 Z1837 98),Z2776,Z3924⟩⟩⟩,⟨⟨⟨⟨Z88,Z3953,Z88,Z88⟩,(R u18 Z972 18),(R Z1900 u97 97),Z2921⟩,⟨⟨Z330,Z4081,Z330,Z330⟩,(R u32 Z1199 32),Z2080,Z3339⟩,⟨Z548,(R Z1391 u123 123),(R Z2302 u61 61),Z3649⟩,⟨Z722,(R (R u32 (R (R Z1631 u16 16) u31 31) 32) u64 64),Z2657,Z3849⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3976,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1023,(R u98 Z1943 98),Z2965⟩,⟨⟨Z402,Z4116,Z402,Z402⟩,Z1254,(R Z2115 u97 97),Z3489⟩,⟨(R Z588 u16 16),Z1424,(R u112 Z2356 112),Z3706⟩,⟨(R u95 Z762 95),Z1766,(R Z2696 u114 114),Z3881⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4005,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u18 Z1087 18),(R Z2006 u111 111),Z3087⟩,⟨⟨(R u65 Z452 65),Z4153,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u18 Z1293 18),Z2171,Z3543⟩,⟨Z630,(R u95 Z1474 95),Z2488,Z3771⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z1795 u97 97),(R Z2749 u119 119),Z3908⟩⟩,⟨⟨⟨Z302,Z4044,Z302,Z302⟩,(R u23 Z1132 23),Z2044,(R (R u62 (R Z3200 u61 61) 62) u64 64)⟩,⟨Z521,Z1344,(R (R Z2222 u111 111) u123 123),Z3595⟩,⟨Z658,(R u32 Z1514 32),(R (R Z2615 u55 55) u59 59),Z3813⟩,⟨(R u23 Z922 23),Z1866,Z2795,Z3930⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3958,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z983 18),(R u34 Z1906 34),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z344,Z4095,Z344,Z344⟩,Z1227,Z2091,Z3432⟩,⟨Z557,(R u32 Z1399 32),(R (R Z2323 u111 111) u125 125),Z3666⟩,⟨(R Z746 u16 16),(R u34 (R u1 Z1668 1) 34),Z2670,Z3860⟩⟩,⟨⟨⟨Z158,Z3983,Z158,Z158⟩,(R u23 Z1037 23),Z1955,(R u62 Z2972 62)⟩,⟨⟨(R u1 Z420 1),Z4121,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1265,(R u34 Z2122 34),Z3496⟩,⟨(R u80 Z603 80),Z1440,Z2364,Z3719⟩,⟨(R u80 Z808 80),Z1777,Z2707,Z3885⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4009,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1100,Z2011,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z471,Z4158,Z471,Z471⟩,(R u18 Z1305 18),Z2181,Z3564⟩,⟨Z634,(R u95 Z1487 95),Z2513,Z3786⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1802 34),(R u62 Z2755 62),Z3914⟩⟩,⟨⟨⟨(R u23 Z306 23),Z4048,(R u23 Z306 23),(R u23 Z306 23)⟩,(R (R (R u23 Z1153 23) u31 31) u55 55),(R u112 Z2051 112),Z3318⟩,⟨Z528,(R (R Z1364 u31 31) u59 59),Z2232,Z3615⟩,⟨Z664,Z1534,Z2623,Z3827⟩,⟨(R u23 Z935 23),Z1877,Z2859,Z3936⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3942,(R u65 Z24 65),(R u65 Z24 65)⟩,Z952,Z1887,Z2897⟩,⟨⟨(R u23 Z314 23),Z4057,(R u23 Z314 23),(R u23 Z314 23)⟩,(R u32 (R u23 Z1187 23) 32),Z2056,Z3325⟩,⟨Z536,Z1370,Z2276,Z3620⟩,⟨(R Z694 u16 16),(R u127 (R u95 Z1598 95) 127),(R (R Z2646 u119 119) u123 123),Z3833⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3965,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z998 82),(R u34 Z1917 34),Z2948⟩,⟨⟨Z357,Z4106,Z357,Z357⟩,Z1235,Z2100,Z3460⟩,⟨Z563,(R u32 Z1406 32),Z2329,Z3684⟩,⟨(R u80 Z751 80),(R u98 Z1736 98),Z2680,Z3868⟩⟩,⟨⟨⟨Z194,Z3993,Z194,Z194⟩,Z1059,(R Z1979 u55 55),Z2995⟩,⟨⟨(R u65 Z440 65),Z4129,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1280,(R u98 Z2151 98),Z3521⟩,⟨Z620,Z1452,(R u63 Z2396 63),Z3738⟩,⟨(R u112 (R u80 Z818 80) 112),Z1782,(R (R Z2726 u55 55) u61 61),Z3898⟩⟩,⟨⟨⟨Z249,Z4014,Z249,Z249⟩,(R u82 Z1113 82),Z2030,(R (R Z3121 u108 108) u123 123)⟩,⟨⟨Z513,Z4165,Z513,Z513⟩,(R u82 Z1323 82),(R Z2195 u59 59),Z3578⟩,⟨Z650,(R u32 Z1502 32),(R u34 (R u18 Z2551 18) 34),Z3794⟩,⟨(R u82 Z902 82),(R u98 Z1826 98),(R u62 Z2767 62),Z3920⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3949,(R u65 Z29 65),(R u65 Z29 65)⟩,(R Z965 u87 87),Z1894,(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z318,Z4062,Z318,Z318⟩,(R u23 Z1192 23),Z2067,Z3333⟩,⟨Z545,(R u95 Z1379 95),(R Z2299 u61 61),Z3639⟩,⟨(R u80 Z712 80),(R (R u32 (R Z1628 u31 31) 32) u64 64),Z2654,Z3841⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3971,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1010 82),(R u98 Z1936 98),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R Z379 u16 16),Z4111,(R Z379 u16 16),(R Z379 u16 16)⟩,Z1247,Z2109,Z3465⟩,⟨Z575,(R u32 Z1413 32),(R u62 Z2348 62),Z3697⟩,⟨(R u95 (R u80 Z756 80) 95),Z1752,Z2691,Z3876⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3997,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z1077 18),Z1985,(R (R Z3017 u114 114) u126 126)⟩,⟨⟨(R u65 Z447 65),Z4145,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1286,(R u98 Z2163 98),Z3538⟩,⟨Z625,(R (R Z1470 u31 31) u61 61),(R u63 Z2402 63),Z3756⟩,⟨(R u18 (R u1 Z833 1) 18),Z1792,Z2745,Z3904⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4039,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u82 Z1121 82),Z2041,(R u62 Z3195 62)⟩,⟨Z518,Z1337,(R (R Z2218 u108 108) u111 111),Z3591⟩,⟨Z654,(R u62 Z1510 62),Z2594,Z3803⟩,⟨(R u82 Z910 82),(R u98 Z1841 98),Z2782,Z3926⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3955,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u18 Z974 18),(R Z1901 u97 97),Z2922⟩,⟨⟨Z333,Z4083,Z333,Z333⟩,(R u32 Z1200 32),Z2086,Z3341⟩,⟨Z551,Z1394,Z2307,Z3651⟩,⟨Z724,(R (R u32 (R Z1632 u16 16) 32) u64 64),Z2664,Z3854⟩⟩,⟨⟨⟨Z139,Z3977,Z139,Z139⟩,(R u23 Z1025 23),(R u98 Z1944 98),(R u62 Z2966 62)⟩,⟨⟨Z406,Z4118,Z406,Z406⟩,Z1256,(R Z2116 u97 97),Z3491⟩,⟨(R Z590 u16 16),Z1429,(R u112 Z2357 112),Z3708⟩,⟨(R u80 Z804 80),Z1768,(R Z2697 u114 114),Z3882⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4006,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u18 Z1089 18),(R (R Z2008 u111 111) u119 119),Z3091⟩,⟨⟨Z455,Z4154,Z455,Z455⟩,(R u18 Z1296 18),Z2175,Z3553⟩,⟨Z631,(R u95 Z1476 95),Z2499,Z3773⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z1796 u97 97),(R (R Z2750 u119 119) u125 125),Z3910⟩⟩,⟨⟨⟨(R u23 Z303 23),Z4045,(R u23 Z303 23),(R u23 Z303 23)⟩,(R u23 Z1135 23),(R u112 Z2045 112),(R (R u62 (R Z3201 u61 61) 62) u64 64)⟩,⟨Z522,Z1349,Z2226,Z3596⟩,⟨Z659,(R u62 (R u32 Z1515 32) 62),(R (R Z2616 u55 55) u59 59),Z3816⟩,⟨(R u23 Z924 23),Z1868,(R (R Z2800 u114 114) u126 126),Z3932⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3959,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z985 18),(R u34 Z1910 34),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R Z347 u87 87),Z4097,(R Z347 u87 87),(R Z347 u87 87)⟩,(R (R Z1229 u87 87) u96 96),Z2093,Z3434⟩,⟨Z558,(R u32 Z1400 32),(R Z2324 u111 111),Z3668⟩,⟨(R (R Z747 u16 16) u31 31),(R u34 (R u1 Z1669 1) 34),Z2671,Z3861⟩⟩,⟨⟨⟨Z159,Z3984,Z159,Z159⟩,(R u23 Z1038 23),Z1958,(R u62 Z2977 62)⟩,⟨⟨(R u1 Z421 1),Z4122,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1268,(R u34 Z2125 34),Z3498⟩,⟨(R u80 Z608 80),(R Z1441 u96 96),(R u112 Z2368 112),Z3722⟩,⟨(R u112 (R u80 Z810 80) 112),Z1778,Z2710,Z3886⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4010,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1103 82),Z2014,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z472,Z4159,Z472,Z472⟩,(R u18 Z1306 18),Z2183,Z3572⟩,⟨Z637,Z1490,Z2525,Z3787⟩,⟨(R u18 Z890 18),(R u34 Z1810 34),Z2756,Z3915⟩⟩,⟨⟨⟨Z307,Z4051,Z307,Z307⟩,(R (R (R u23 Z1154 23) u31 31) u55 55),(R u112 Z2052 112),Z3319⟩,⟨Z529,(R (R Z1366 u31 31) u59 59),Z2233,Z3616⟩,⟨Z665,(R (R Z1549 u96 96) u126 126),(R (R Z2641 u119 119) u123 123),Z3828⟩,⟨(R u23 Z936 23),Z1880,(R (R Z2880 u55 55) u64 64),Z3937⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3944,(R u65 Z25 65),(R u65 Z25 65)⟩,Z953,Z1888,(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z315,Z4059,Z315,Z315⟩,(R u23 Z1189 23),(R u112 Z2057 112),Z3327⟩,⟨Z541,(R u95 Z1372 95),Z2277,Z3632⟩,⟨(R Z695 u16 16),(R (R u95 (R Z1600 u87 87) 95) u96 96),Z2647,Z3835⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3967,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1000 82),(R u34 Z1922 34),Z2958⟩,⟨⟨Z366,Z4108,Z366,Z366⟩,Z1236,Z2102,Z3462⟩,⟨Z564,(R u32 Z1407 32),(R u62 Z2335 62),Z3686⟩,⟨(R u80 Z752 80),(R u98 Z1739 98),Z2681,Z3873⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3994,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1069,(R Z1982 u55 55),Z3001⟩,⟨⟨(R u65 Z441 65),Z4130,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1282,(R u98 Z2152 98),Z3524⟩,⟨Z621,Z1453,(R u63 Z2398 63),Z3739⟩,⟨(R u112 (R u80 Z821 80) 112),Z1789,Z2732,Z3899⟩⟩,⟨⟨⟨Z261,Z4034,Z261,Z261⟩,(R u82 Z1114 82),(R Z2032 u48 48),(R (R (R Z3122 u108 108) u123 123) u128 128)⟩,⟨Z515,(R u82 Z1329 82),(R Z2196 u59 59),Z3579⟩,⟨Z651,(R u32 Z1503 32),(R u34 (R u18 Z2557 18) 34),Z3799⟩,⟨(R u82 Z903 82),(R u98 Z1828 98),(R u62 Z2768 62),Z3921⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3950,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z966 u87 87),Z1898,(R Z2911 u128 128)⟩,⟨⟨(R u23 Z319 23),Z4063,(R u23 Z319 23),(R u23 Z319 23)⟩,(R u32 Z1196 32),Z2070,Z3335⟩,⟨Z546,Z1381,(R Z2300 u61 61),Z3641⟩,⟨(R u80 Z713 80),(R (R u32 (R (R Z1629 u16 16) u31 31) 32) u64 64),Z2655,Z3847⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3973,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1011 82),(R u98 Z1937 98),(R Z2962 u123 123)⟩,⟨⟨(R u80 Z384 80),Z4112,(R u80 Z384 80),(R u80 Z384 80)⟩,Z1248,(R Z2112 u97 97),Z3467⟩,⟨Z580,Z1414,(R u62 Z2349 62),Z3703⟩,⟨(R u95 (R u80 Z758 80) 95),Z1763,Z2692,Z3879⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3998,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z1081 18),Z1997,Z3071⟩,⟨⟨(R u65 Z449 65),Z4147,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1288,(R Z2166 u108 108),Z3539⟩,⟨Z626,(R (R Z1471 u31 31) u61 61),(R u112 (R u80 Z2476 80) 112),Z3763⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z1793 u97 97),(R (R Z2747 u119 119) u125 125),Z3906⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4040,(R Z299 u66 66),(R Z299 u66 66)⟩,Z1126,(R u112 Z2042 112),(R (R u62 (R Z3198 u61 61) 62) u64 64)⟩,⟨Z519,Z1341,(R (R (R Z2219 u108 108) u111 111) u123 123),Z3593⟩,⟨Z656,(R u32 Z1512 32),Z2598,Z3806⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R Z1850 u108 108),Z2783,Z3928⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3956,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z981 18),(R Z1903 u97 97),Z2932⟩,⟨⟨Z335,Z4091,Z335,Z335⟩,(R u32 Z1202 32),Z2088,Z3395⟩,⟨Z554,(R u32 Z1395 32),Z2309,Z3661⟩,⟨Z735,(R u34 (R u1 Z1663 1) 34),Z2665,Z3858⟩⟩,⟨⟨⟨Z141,Z3978,Z141,Z141⟩,(R u23 Z1027 23),(R u98 Z1948 98),Z2969⟩,⟨⟨(R u1 Z411 1),Z4119,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1259,Z2117,Z3493⟩,⟨(R Z591 u16 16),Z1430,(R u112 Z2359 112),Z3716⟩,⟨(R u80 Z805 80),Z1769,(R Z2699 u114 114),Z3883⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4007,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z1094 18),(R (R Z2009 u111 111) u119 119),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z459,Z4155,Z459,Z459⟩,(R u18 Z1299 18),Z2177,Z3559⟩,⟨Z632,(R u95 Z1484 95),Z2511,Z3774⟩,⟨(R u82 (R u65 Z862 65) 82),Z1799,(R (R Z2752 u119 119) u125 125),Z3912⟩⟩,⟨⟨⟨Z304,Z4046,Z304,Z304⟩,(R u23 Z1141 23),(R u112 Z2046 112),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨Z524,Z1355,Z2227,Z3613⟩,⟨Z660,(R u62 (R u32 Z1516 32) 62),(R (R Z2619 u55 55) u59 59),Z3823⟩,⟨Z926,Z1874,(R (R Z2804 u114 114) u126 126),Z3934⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3961,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z986 18),(R u34 Z1911 34),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R Z350 u87 87),Z4099,(R Z350 u87 87),(R Z350 u87 87)⟩,(R (R Z1230 u87 87) u96 96),Z2094,Z3445⟩,⟨Z559,(R u32 Z1401 32),(R (R Z2325 u111 111) u125 125),Z3670⟩,⟨(R (R Z748 u16 16) u31 31),(R u34 Z1719 34),Z2673,Z3862⟩⟩,⟨⟨⟨Z172,Z3985,Z172,Z172⟩,(R u23 Z1039 23),Z1959,(R u62 Z2978 62)⟩,⟨⟨(R u1 Z423 1),Z4125,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1271,(R u34 Z2134 34),Z3505⟩,⟨(R Z615 u108 108),(R Z1443 u96 96),(R u112 Z2370 112),Z3726⟩,⟨(R u112 (R u80 Z812 80) 112),Z1779,(R (R Z2721 u55 55) u61 61),Z3895⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4011,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1107 82),Z2017,(R (R (R Z3118 u108 108) u123 123) u128 128)⟩,⟨⟨Z486,Z4160,Z486,Z486⟩,Z1311,(R Z2191 u59 59),Z3574⟩,⟨Z638,(R Z1498 u125 125),(R (R Z2537 u97 97) u114 114),Z3789⟩,⟨(R u18 Z891 18),(R u34 Z1811 34),Z2757,Z3916⟩⟩,⟨⟨⟨(R u23 Z308 23),Z4053,(R u23 Z308 23),(R u23 Z308 23)⟩,(R (R (R u23 Z1155 23) u31 31) u55 55),Z2053,Z3321⟩,⟨Z530,(R (R Z1367 u31 31) u59 59),Z2239,Z3617⟩,⟨Z669,(R (R Z1550 u96 96) u126 126),(R (R Z2642 u119 119) u123 123),Z3829⟩,⟨Z937,Z1881,(R (R Z2881 u55 55) u64 64),Z3938⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3945,(R u65 Z26 65),(R u65 Z26 65)⟩,Z963,Z1892,(R (R Z2907 u119 119) u128 128)⟩,⟨⟨(R u23 Z316 23),Z4060,(R u23 Z316 23),(R u23 Z316 23)⟩,(R u32 (R u23 Z1190 23) 32),Z2060,Z3328⟩,⟨Z542,(R u95 Z1373 95),Z2285,Z3633⟩,⟨(R Z697 u16 16),(R u32 Z1617 32),Z2652,Z3837⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3969,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1007 82),(R u34 Z1924 34),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R Z377 u16 16),Z4109,(R Z377 u16 16),(R Z377 u16 16)⟩,Z1239,Z2103,Z3463⟩,⟨Z565,(R u32 Z1411 32),(R u62 Z2337 62),Z3688⟩,⟨(R u95 (R u80 Z753 80) 95),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2682,Z3874⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3995,(R u1 Z206 1),(R u1 Z206 1)⟩,(R Z1070 u87 87),(R Z1983 u55 55),Z3007⟩,⟨⟨(R u65 Z443 65),Z4131,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1283,(R u98 Z2160 98),Z3528⟩,⟨Z622,Z1455,(R u63 Z2399 63),Z3741⟩,⟨(R (R u80 Z824 80) u96 96),Z1790,Z2733,Z3901⟩⟩,⟨⟨⟨Z262,Z4036,Z262,Z262⟩,(R u82 Z1115 82),(R u112 Z2039 112),(R (R Z3123 u108 108) u128 128)⟩,⟨Z516,(R u82 Z1331 82),Z2211,Z3582⟩,⟨Z652,(R u62 (R u32 Z1504 32) 62),(R u34 (R u18 Z2560 18) 34),Z3800⟩,⟨(R u82 Z906 82),(R u98 Z1829 98),Z2769,Z3923⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3951,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z970,(R Z1899 u97 97),Z2912⟩,⟨⟨(R u23 Z320 23),Z4079,(R u23 Z320 23),(R u23 Z320 23)⟩,(R u32 Z1197 32),Z2076,Z3337⟩,⟨Z547,(R u95 Z1384 95),(R Z2301 u61 61),Z3644⟩,⟨Z716,(R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64),Z2656,Z3848⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3975,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1012 82),(R u98 Z1942 98),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R u80 Z387 80),Z4114,(R u80 Z387 80),(R u80 Z387 80)⟩,Z1251,(R Z2114 u97 97),Z3488⟩,⟨(R Z586 u16 16),Z1418,(R Z2351 u48 48),Z3704⟩,⟨Z761,Z1765,Z2693,Z3880⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4003,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u18 Z1083 18),(R (R Z2005 u111 111) u119 119),Z3085⟩,⟨⟨(R u65 Z450 65),Z4149,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u18 Z1290 18),Z2170,Z3540⟩,⟨Z628,(R (R Z1473 u31 31) u61 61),(R (R u112 (R (R Z2482 u108 108) u111 111) 112) u128 128),Z3765⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z1794 u97 97),(R (R Z2748 u119 119) u125 125),Z3907⟩⟩,⟨⟨⟨Z300,Z4042,Z300,Z300⟩,(R u23 Z1130 23),Z2043,(R (R u62 (R Z3199 u61 61) 62) u64 64)⟩,⟨Z520,Z1343,(R (R (R Z2221 u108 108) u111 111) u123 123),Z3594⟩,⟨Z657,(R u62 (R u32 Z1513 32) 62),Z2610,Z3809⟩,⟨Z917,Z1852,Z2789,Z3929⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3957,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z982 18),Z1905,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z341,Z4093,Z341,Z341⟩,Z1224,Z2089,Z3424⟩,⟨Z556,Z1398,Z2311,Z3665⟩,⟨Z739,(R u34 (R u1 Z1666 1) 34),Z2666,Z3859⟩⟩,⟨⟨⟨Z146,Z3979,Z146,Z146⟩,Z1032,(R u98 Z1950 98),(R u62 Z2971 62)⟩,⟨⟨(R u1 Z417 1),Z4120,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1260,(R u34 Z2119 34),Z3495⟩,⟨(R u80 Z597 80),Z1436,Z2362,Z3718⟩,⟨(R u112 (R u80 Z807 80) 112),Z1770,Z2700,Z3884⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4008,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z1095 18),(R (R Z2010 u111 111) u119 119),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z460,Z4156,Z460,Z460⟩,(R u18 Z1303 18),Z2179,Z3560⟩,⟨Z633,(R u95 Z1485 95),Z2512,Z3784⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1801 34),Z2753,Z3913⟩⟩,⟨⟨⟨Z305,Z4047,Z305,Z305⟩,(R (R (R u23 Z1151 23) u31 31) u55 55),Z2047,Z3317⟩,⟨Z525,(R (R Z1363 u31 31) u59 59),Z2231,Z3614⟩,⟨Z663,Z1532,(R (R Z2620 u55 55) u59 59),Z3826⟩,⟨(R u23 Z934 23),Z1875,(R (R Z2805 u114 114) u126 126),Z3935⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3962,(R u1 Z104 1),(R u1 Z104 1)⟩,Z995,(R u34 Z1912 34),Z2946⟩,⟨⟨(R Z351 u87 87),Z4103,(R Z351 u87 87),(R Z351 u87 87)⟩,(R (R Z1232 u87 87) u96 96),Z2096,Z3452⟩,⟨Z560,Z1403,(R (R Z2326 u111 111) u125 125),Z3680⟩,⟨(R (R Z749 u16 16) u31 31),(R u34 (R Z1729 u2 2) 34),Z2678,Z3864⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3986,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1048,Z1971,Z2989⟩,⟨⟨(R u1 Z424 1),Z4127,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1274,Z2140,Z3510⟩,⟨Z618,(R Z1445 u96 96),(R Z2380 u126 126),Z3733⟩,⟨(R u80 Z814 80),Z1780,(R (R Z2722 u55 55) u61 61),Z3896⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4012,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1108 82),Z2021,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R Z510 u66 66),Z4162,(R Z510 u66 66),(R Z510 u66 66)⟩,(R u82 Z1316 82),(R Z2193 u59 59),Z3575⟩,⟨Z643,Z1500,(R (R Z2538 u97 97) u114 114),Z3792⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1813 34),(R u62 Z2761 62),Z3918⟩⟩,⟨⟨⟨Z309,Z4054,Z309,Z309⟩,Z1182,(R u112 Z2054 112),Z3323⟩,⟨Z531,(R u95 Z1368 95),Z2243,Z3618⟩,⟨Z670,(R u127 (R u95 Z1592 95) 127),(R Z2643 u119 119),Z3830⟩,⟨Z941,Z1882,(R (R Z2883 u55 55) u64 64),Z3940⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
