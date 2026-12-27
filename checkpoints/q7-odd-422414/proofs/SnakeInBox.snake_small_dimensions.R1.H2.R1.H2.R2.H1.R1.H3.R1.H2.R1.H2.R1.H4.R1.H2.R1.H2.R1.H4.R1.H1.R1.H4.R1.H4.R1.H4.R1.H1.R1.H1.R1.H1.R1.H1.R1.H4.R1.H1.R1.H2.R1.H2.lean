import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s2577052 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 10469818396) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 95668720124038) (lf 15906611405) (lf 68727329415221)) (node (node (lf 2080514063) (lf 1597494) (lf 2080514063) (lf 2080514063)) (lf 97318524510351) (lf 14832803989) (lf 3244315)) (node (node (lf 30238247673875) (lf 138553498501216) (lf 30238247673875) (lf 30238247673875)) (lf 1396146674501828630) (lf 123709890978005) (lf 3490127)) (node (lf 51129237069837) (lf 1630403) (lf 16175145161) (lf 3309941))) (node (node (node (lf 4764852231) (lf 15369224222) (lf 4764852231) (lf 4764852231)) (lf 8560118009301034123400) (lf 6510223433) (lf 68727329366077)) (node (node (lf 783705509597364358) (lf 12483076154) (lf 783705509597364358) (lf 783705509597364358)) (lf 7583703081) (lf 48934106505241) (lf 3326245)) (node (node (lf 84023517546404981246148614) (lf 15704408170) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 32439015923739) (lf 8265136760400524181660) (lf 3391835)) (node (lf 10551960965571011592206) (lf 6912811079) (lf 68727060930667) (lf 83572547584016))) (node (node (node (lf 92919001325703) (lf 14630469667) (lf 92919001325703) (lf 92919001325703)) (lf 129205167055019) (lf 132506252353681) (lf 8658067569)) (node (node (lf 1812111379) (lf 1597542) (lf 1812111379) (lf 1812111379)) (lf 32439284424723) (lf 51133398212635) (lf 3359031)) (node (lf 50029859676187) (lf 4094124061) (lf 70925010280529) (lf 3424615)) (node (lf 123155772539024) (lf 14564335817) (lf 139104127393965) (lf 9664610320))) (node (node (node (lf 10403045515) (lf 11677384750) (lf 10403045515) (lf 10403045515)) (lf 11879686315) (lf 116562394103954) (lf 3482023)) (node (node (lf 14161240211) (lf 933974) (lf 14161240211) (lf 14161240211)) (lf 4094074901) (lf 1810525) (lf 3473729)) (node (lf 102814874558611) (lf 851282596235411612) (lf 860261) (lf 3244397)) (node (lf 1876141) (lf 129207314768011) (lf 132507057660081) (lf 128653061865496)))) (node (node (node (node (lf 1597575) (lf 138548935098396) (lf 1597575) (lf 1597575)) (lf 7046766631) (lf 5436432399) (lf 16980549813)) (node (node (lf 3154239499) (lf 827446) (lf 3154239499) (lf 3154239499)) (lf 96768768688270) (lf 48934106587159) (lf 3522845)) (node (node (lf 30238247673863) (lf 15705350250) (lf 30238247673863) (lf 30238247673863)) (lf 3825655861) (lf 139103053766869) (lf 3293523)) (node (lf 10478164998020038606860) (lf 11953940565911115726914) (lf 59930564976683) (lf 3187075))) (node (node (node (lf 9597689991) (lf 10604134430) (lf 9597689991) (lf 9597689991)) (lf 58827831877675) (lf 6510223377) (lf 14020102025498824769596)) (node (node (lf 10035389073414974177288) (lf 131953878499386) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 97318524493969) (lf 12691792317210304249880) (lf 3244331)) (node (node (lf 1253401) (lf 16912449650) (lf 1253401) (lf 1253401)) (lf 1414163272302936090) (lf 6510338139) (lf 3539291)) (node (lf 10671595673) (lf 13423403202) (lf 68726792478765) (lf 95667175669776))) (node (node (node (lf 900812294115631238) (lf 1876003) (lf 900812294115631238) (lf 900812294115631238)) (lf 8633913991695816810658) (lf 50033618231379) (lf 1056881)) (node (node (lf 5570224147) (lf 16107724912) (lf 5570224147) (lf 5570224147)) (lf 92484965266054652776169490) (lf 12765570287955624935450) (lf 3506487)) (node (lf 50031738724379) (lf 8389107765) (lf 12987084341976450662480) (lf 3211625)) (node (lf 417827) (lf 15638012041) (lf 9298240007367613317292) (lf 10200834072))) (node (node (node (lf 13624369291) (lf 11677646894) (lf 13624369291) (lf 13624369291)) (lf 11879686285) (lf 5973385299) (lf 3293449)) (node (node (lf 15944596496403) (lf 15369715802) (lf 15944596496403) (lf 15944596496403)) (lf 12685090997) (lf 53332555816989) (lf 3178821)) (node (lf 120409073885339) (lf 8657510449) (lf 1908965) (lf 3375473)) (node (lf 30239724216359) (lf 5436448843) (lf 132506990543024) (lf 86871887822876)))) (node (node (node (node (lf 1335443) (lf 10603642910) (lf 1335443) (lf 1335443)) (lf 7046897705) (lf 1504253957957566534) (lf 2007257)) (node (node (lf 3154370575) (lf 16107044918) (lf 3154370575) (lf 3154370575)) (lf 3288719405) (lf 12617996333166656897046) (lf 3473695)) (node (node (lf 47830836371475) (lf 1876082) (lf 47830836371475) (lf 47830836371475)) (lf 3825541145) (lf 139103053766813) (lf 3424599)) (node (lf 121508719730837) (lf 1679561) (lf 1630362445917274154) (lf 3416479))) (node (node (node (lf 13355835527) (lf 442403) (lf 13355835527) (lf 13355835527)) (lf 58827831861259) (lf 62128917192777) (lf 139104664395965)) (node (node (lf 9731956873) (lf 1597526) (lf 9731956873) (lf 9731956873)) (lf 132503030800529) (lf 15101272265) (lf 3408175)) (node (lf 10330573028832560988180) (lf 103366643826858) (lf 6376087639) (lf 3375457)) (node (lf 15100797081) (lf 5973286983) (lf 139104396091627) (lf 9664380944))) (node (node (node (lf 2885804043) (lf 15704342563) (lf 2885804043) (lf 2885804043)) (lf 1417261) (lf 63228026216531) (lf 3195139)) (node (node (lf 10134659219) (lf 16913031292) (lf 10134659219) (lf 10134659219)) (lf 98968060313746) (lf 121510733373595) (lf 3440955)) (node (lf 50029859659787) (lf 68723570810909) (lf 123709823844560) (lf 3342697)) (node (lf 1466531) (lf 7181279307) (lf 62129722499121) (lf 102264782405656))) (node (node (node (lf 24740957921293) (lf 15369355310) (lf 24740957921293) (lf 24740957921293)) (lf 26941189349415) (lf 5973385237) (lf 3522833)) (node (node (lf 10182981059645284720658) (lf 14630666330) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 16443154581) (lf 51133398229021) (lf 3293509)) (node (lf 120407194820747) (lf 175930450870320) (lf 1612345848116297766) (lf 3359091)) (node (lf 56628540203047) (lf 7315529805) (lf 64329148424243) (lf 10469425180)))) (node (node (node (node (lf 1006706695) (lf 10603905054) (lf 1006706695) (lf 1006706695)) (lf 12416589993) (lf 1712209) (lf 16443580633)) (node (node (lf 96217938927759) (lf 13087752250) (lf 96217938927759) (lf 96217938927759)) (lf 62125695688721) (lf 53332287348821) (lf 3195173)) (node (node (lf 47832447049751) (lf 16107044966) (lf 47832447049751) (lf 47832447049751)) (lf 1531963) (lf 123709890863261) (lf 3178841)) (node (lf 10551960965571011592206) (lf 1876181) (lf 129758144512170) (lf 3441023))) (node (node (node (lf 13745036271623) (lf 1597475) (lf 13745036271623) (lf 13745036271623)) (lf 102816082665643) (lf 132505178579089) (lf 139104597278908)) (node (node (lf 14027202705) (lf 1876035) (lf 14027202705) (lf 14027202705)) (lf 32439284441139) (lf 1008925627771322520) (lf 3178801)) (node (lf 1269787) (lf 102816283967642) (lf 6376054815) (lf 3162467)) (node (lf 15100780689) (lf 7047159881) (lf 139104127639725) (lf 15369109520))) (node (node (node (lf 5033517067) (lf 933923) (lf 5033517067) (lf 5033517067)) (lf 4094042157) (lf 102157552558725185994768402) (lf 3293443)) (node (node (lf 10403111059) (lf 1876054) (lf 10403111059) (lf 10403111059)) (lf 7852171315) (lf 120960977617050) (lf 3277117)) (node (lf 85232590831888008332066826) (lf 139100906021037) (lf 106994141370980030466244642) (lf 3457387)) (node (lf 1417385) (lf 58829979607051) (lf 13577380161132188794928) (lf 123155503644696))) (node (node (node (lf 17043571204107) (lf 11677876270) (lf 17043571204107) (lf 17043571204107)) (lf 1360113478899417102) (lf 16443416787) (lf 3326231)) (node (node (lf 954862087519248530) (lf 15033221216) (lf 954862087519248530) (lf 954862087519248530)) (lf 31339772698647) (lf 68725987057741) (lf 3359055)) (node (lf 6862900449933387776138) (lf 581699) (lf 62129454243913) (lf 3506547)) (node (lf 88859811084653856798556166) (lf 14832738507) (lf 1666395641519685682) (lf 119857237147676))))) (node (node (node (node (node (lf 1138823) (lf 128653330300956) (lf 1138823) (lf 1138823)) (lf 1384489) (lf 14832738445) (lf 13724904574675183108148)) (node (node (lf 3154255887) (lf 704566) (lf 3154255887) (lf 3154255887)) (lf 96218744414351) (lf 16443416725) (lf 3293467)) (node (node (lf 47830433718291) (lf 835685) (lf 47830433718291) (lf 47830433718291)) (lf 1396146674501730326) (lf 123709890977997) (lf 3539279)) (node (lf 51131384569869) (lf 1663171) (lf 16175145129) (lf 3342709))) (node (node (node (lf 2617434119) (lf 10604036126) (lf 2617434119) (lf 2617434119)) (lf 1400875) (lf 7583965257) (lf 68726792364093)) (node (node (lf 1187857) (lf 15369453626) (lf 1187857) (lf 1187857)) (lf 7583703057) (lf 53332287332377) (lf 3162407)) (node (node (lf 87421443301523) (lf 138554169589866) (lf 87421443301523) (lf 87421443301523)) (lf 11584825526706189451290) (lf 9298167940976811344028) (lf 3440987)) (node (lf 10671579287) (lf 6912925767) (lf 62129722712141) (lf 85771570872336))) (node (node (node (lf 110511187435657) (lf 14631067738) (lf 110511187435657) (lf 110511187435657)) (lf 129204361715851) (lf 1008921229187940496) (lf 8658067553)) (node (node (lf 5570207763) (lf 15704342595) (lf 5570207763) (lf 5570207763)) (lf 63225878470707) (lf 50033349713947) (lf 3408183)) (node (lf 32437539397651) (lf 8389107771) (lf 106390194929471084095537232) (lf 3457383)) (node (lf 1335331) (lf 15638077641) (lf 9298240007368016167116) (lf 138548129792016))) (node (node (node (lf 11476787339) (lf 102266258800686) (lf 11476787339) (lf 11476787339)) (lf 12684992683) (lf 981901281160872082) (lf 3514795)) (node (node (lf 14161436819) (lf 16912449622) (lf 14161436819) (lf 14161436819)) (lf 12416622771) (lf 53332555817045) (lf 3506497)) (node (lf 120407060603027) (lf 1135011022027194524) (lf 893029) (lf 3309933)) (node (lf 1876149) (lf 981896882577490058) (lf 132506789224625) (lf 131951596797976)))) (node (node (node (node (lf 1204363) (lf 10603487262) (lf 1204363) (lf 1204363)) (lf 3825606697) (lf 5436399631) (lf 16443416757)) (node (node (lf 25840603750407) (lf 1876022) (lf 25840603750407) (lf 25840603750407)) (lf 96768768655502) (lf 48934106488855) (lf 3359007)) (node (node (lf 47830433718279) (lf 16107044965) (lf 47830433718279) (lf 47830433718279)) (lf 3825655849) (lf 121510733455517) (lf 3342675)) (node (lf 10478164998020038557708) (lf 1646787) (lf 58830516477995) (lf 3219847))) (node (node (node (lf 11208302727) (lf 138549069316126) (lf 11208302727) (lf 11208302727)) (lf 32438747488267) (lf 7583965201) (lf 14020102025498287898684)) (node (node (lf 10035389090457605750796) (lf 12483182650) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 132503030849705) (lf 15101272277) (lf 3309867)) (node (lf 31337759301653) (lf 1414162721943142426) (lf 6510338135) (lf 3244381)) (node (lf 10671595665) (lf 13356253318) (lf 110016382146554406048989228) (lf 9664118800))) (node (node (node (lf 900812294652502150) (lf 1335397) (lf 900812294652502150) (lf 900812294652502150)) (lf 8633859947400709554314) (lf 63227757764691) (lf 1056865)) (node (node (lf 3422773267) (lf 933955) (lf 3422773267) (lf 3422773267)) (lf 92487031319405306755432466) (lf 12765570287405265141786) (lf 3522871)) (node (lf 32437673615379) (lf 4094009373) (lf 15101305049) (lf 3228009)) (node (lf 811043) (lf 8560262142083443769480) (lf 1974385) (lf 10939990040))) (node (node (node (lf 13624500363) (lf 119858445107246) (lf 13624500363) (lf 13624500363)) (lf 15906250925) (lf 7852433491) (lf 3326217)) (node (node (lf 29139004497941) (lf 14630568026) (lf 29139004497941) (lf 29139004497941)) (lf 16443187381) (lf 68725718605909) (lf 3195205)) (node (lf 102815008776339) (lf 175925887434800) (lf 1941733) (lf 3408241)) (node (lf 56628003282983) (lf 6241755211) (lf 132506722107568) (lf 10469269532)))) (node (node (node (node (lf 1597587) (lf 102265185058846) (lf 1597587) (lf 1597587)) (lf 11879653543) (lf 1504253957957566478) (lf 2007225)) (node (node (lf 87420906365067) (lf 933942) (lf 87420906365067) (lf 87420906365067)) (lf 3288719401) (lf 12617996333166656798742) (lf 3490079)) (node (node (lf 47832446984211) (lf 16912449637) (lf 47832446984211) (lf 47832446984211)) (lf 12416622745) (lf 139103322218709) (lf 3473751)) (node (lf 1302559) (lf 1745097) (lf 1630361895557480490) (lf 3359103))) (node (node (node (lf 11208417415) (lf 1335350) (lf 11208417415) (lf 11208417415)) (lf 90067113590792198824411146) (lf 62128917192721) (lf 139104127525053)) (node (node (lf 11879456911) (lf 14631329882) (lf 11879456911) (lf 11879456911)) (lf 797232803100295312) (lf 123709622395033) (lf 3457327)) (node (lf 10330573028832560988168) (lf 103366643826842) (lf 778331) (lf 3490145)) (node (lf 15100797073) (lf 7047028807) (lf 132507057873101) (lf 119856431841296))) (node (node (node (lf 5033287691) (lf 15704809578) (lf 5033287691) (lf 5033287691)) (lf 3288703019) (lf 50033618214931) (lf 3227907)) (node (node (lf 10403094675) (lf 14630469718) (lf 10403094675) (lf 10403094675)) (lf 1482805) (lf 120410684874907) (lf 3473723)) (node (lf 50031738740763) (lf 68723570745373) (lf 1859683) (lf 3359083)) (node (lf 1859747) (lf 7181393995) (lf 62129454063665) (lf 13087473688))) (node (node (node (lf 9887797121270329483274) (lf 11677777966) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 26941189349391) (lf 7852499029) (lf 3277077)) (node (node (lf 99516071190675) (lf 138553095848026) (lf 99516071190675) (lf 99516071190675)) (lf 9002857885867424759956) (lf 68725718605853) (lf 3342661)) (node (lf 120409073901723) (lf 175930450837552) (lf 1612345848116068390) (lf 3391859)) (node (lf 56628003266567) (lf 5436448781) (lf 63228563054643) (lf 102265050841116)))) (node (node (node (node (lf 4764803079) (lf 119857371365406) (lf 4764803079) (lf 4764803079)) (lf 11879653513) (lf 6510223437) (lf 134155989614776)) (node (node (lf 96217938911371) (lf 12482953274) (lf 96217938911371) (lf 96217938911371)) (lf 3288702993) (lf 48934106603545) (lf 3227941)) (node (node (lf 47832446984199) (lf 933990) (lf 47832446984199) (lf 47832446984199)) (lf 33539064487979) (lf 139103322218653) (lf 3211609)) (node (lf 1288081172555055126) (lf 1026937276964864194) (lf 129758144315562) (lf 3473791))) (node (node (node (lf 40133852274697) (lf 1597603) (lf 40133852274697) (lf 40133852274697)) (lf 129204361732267) (lf 132506252353737) (lf 139104060407996)) (node (node (lf 7674638247921714299016) (lf 1597541) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 63225610018867) (lf 1794139) (lf 3211569)) (node (lf 17044376608787) (lf 1548349) (lf 778271) (lf 3309923)) (node (lf 15100747921) (lf 5973286921) (lf 139104396091597) (lf 9664512016))) (node (node (node (lf 10403029131) (lf 1335410) (lf 10403029131) (lf 10403029131)) (lf 3288702989) (lf 102158438020455122562727954) (lf 3326211)) (node (node (lf 12013723795) (lf 835670) (lf 12013723795) (lf 12013723795)) (lf 4094107701) (lf 120960977551514) (lf 3350935)) (node (lf 85232590957988797898440714) (lf 139100906021021) (lf 125359560868002) (lf 3506539)) (node (lf 1482921) (lf 99740291233316286277107722) (lf 13577380161131920359472) (lf 10201374744))) (node (node (node (lf 1140973579) (lf 138550143057966) (lf 1140973579) (lf 1140973579)) (lf 1360113478899384334) (lf 14832836821) (lf 3375385)) (node (node (lf 954862087519273109) (lf 128657893703776) (lf 954862087519273109) (lf 954862087519273109)) (lf 30239992635415) (lf 53332555702301) (lf 3408207)) (node (lf 8043618171440365453450) (lf 614467) (lf 62129454243881) (lf 3539315)) (node (lf 96218610196615) (lf 15906480331) (lf 1666395090623021106) (lf 123155772080156))))) (node (node (node (node (node (lf 1204359) (lf 131951865233436) (lf 1204359) (lf 1204359)) (lf 3288670247) (lf 8707854109071898132620) (lf 13724936101521842143284)) (node (node (lf 25840603750411) (lf 14630469686) (lf 25840603750411) (lf 25840603750411)) (lf 792729753094504590) (lf 9003002018649834406036) (lf 3375389)) (node (node (lf 30238650343447) (lf 1876070) (lf 30238650343447) (lf 30238650343447)) (lf 1396146124410372118) (lf 139103322218715) (lf 3162451)) (node (lf 10478020865789331144716) (lf 1728707) (lf 15638012073) (lf 3252619))) (node (node (node (lf 4764917767) (lf 128653464518686) (lf 4764917767) (lf 4764917767)) (lf 32438747504683) (lf 5436416017) (lf 14020102025498824900700)) (node (node (lf 26939175854093) (lf 12483084346) (lf 26939175854093) (lf 26939175854093)) (lf 91882494582086001678942224) (lf 53332287234073) (lf 3309863)) (node (node (lf 87421443301511) (lf 16107061360) (lf 87421443301511) (lf 87421443301511)) (lf 1414163272303001642) (lf 9298167940976811278492) (lf 3473755)) (node (lf 10671579279) (lf 5839052807) (lf 62129722712109) (lf 86871082516496))) (node (node (node (lf 110512261243017) (lf 15033172003) (lf 110512261243017) (lf 110512261243017)) (lf 129205167022219) (lf 1080978823225868432) (lf 1056893)) (node (node (lf 1812127763) (lf 15705071722) (lf 1812127763) (lf 1812127763)) (lf 63225610002451) (lf 12765570287955625001034) (lf 3424567)) (node (lf 50029725442067) (lf 68723570860061) (lf 12987084341976450695256) (lf 3506535)) (node (lf 319523) (lf 14027399305) (lf 8855504637150434525356) (lf 85772107743256))) (node (node (node (lf 13624270987) (lf 11677491246) (lf 13624270987) (lf 13624270987)) (lf 15906218155) (lf 119860928987282) (lf 3547567)) (node (node (lf 7748434236364146507923) (lf 123159932829786) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12685058227) (lf 53332555817037) (lf 3522881)) (node (lf 102814874558603) (lf 4094107697) (lf 958565) (lf 3342701)) (node (lf 1026919682631073954) (lf 1053954476615417994) (lf 132506990739664) (lf 10201481240)))) (node (node (node (node (lf 1335435) (lf 10940039198) (lf 1335435) (lf 1335435)) (lf 3288670217) (lf 5033746447) (lf 1135041811574325428)) (node (node (lf 2080497671) (lf 835638) (lf 2080497671) (lf 2080497671)) (lf 96218677297294) (lf 47834326425623) (lf 3408159)) (node (node (lf 47832447000599) (lf 16108003440) (lf 47832447000599) (lf 47832447000599)) (lf 3825655833) (lf 139103053766861) (lf 3359063)) (node (lf 10537361549) (lf 1679555) (lf 1630362445917470794) (lf 3375485))) (node (node (node (lf 10134610055) (lf 11677319203) (lf 10134610055) (lf 10134610055)) (lf 58827831894059) (lf 62128917192781) (lf 139104664527069)) (node (node (lf 10035389090457605750792) (lf 138550948364346) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 132503030849681) (lf 123709622493337) (lf 3326251)) (node (lf 31337759301641) (lf 103916399648939) (lf 794719) (lf 3342685)) (node (lf 15100797085) (lf 1646665) (lf 110016824868412175078228012) (lf 102264245534736))) (node (node (node (lf 1006739467) (lf 835619) (lf 1006739467) (lf 1006739467)) (lf 8633913990596238000266) (lf 63228026200147) (lf 3162371)) (node (node (lf 5570256915) (lf 1597554) (lf 5570256915) (lf 5570256915)) (lf 102816485367955) (lf 121510733439179) (lf 3359035)) (node (lf 50029859659795) (lf 8389107757) (lf 15101305041) (lf 3260777)) (node (lf 1368227) (lf 1663051) (lf 62129722695761) (lf 95667712540696))) (node (node (node (lf 7453250302387237781643) (lf 123156980039726) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 15906349229) (lf 6241853525) (lf 3178765)) (node (node (lf 46731190542357) (lf 128657491050586) (lf 46731190542357) (lf 46731190542357)) (lf 12685058197) (lf 51133398294557) (lf 3227973)) (node (lf 120407194820755) (lf 1441222253529727024) (lf 2007269) (lf 3457393)) (node (lf 56628540153895) (lf 7315497035) (lf 1085497268139327664) (lf 10940022812)))) (node (node (node (node (lf 873787397950750854) (lf 10603749406) (lf 873787397950750854) (lf 873787397950750854)) (lf 12416524455) (lf 1504253957957533710) (lf 1908953)) (node (node (lf 87420906365063) (lf 16912449590) (lf 87420906365063) (lf 87420906365063)) (lf 3288719377) (lf 12617996332616565440534) (lf 3522847)) (node (node (lf 30238650327047) (lf 16913309820) (lf 30238650327047) (lf 30238650327047)) (lf 12416524441) (lf 123709890928797) (lf 3490135)) (node (lf 17044242358287) (lf 1876169) (lf 130307900137643) (lf 3383707))) (node (node (node (lf 13356032135) (lf 12482723875) (lf 13356032135) (lf 13356032135)) (lf 90068884478223274941366282) (lf 132506252353741) (lf 139104597410012)) (node (node (lf 14026940559) (lf 15033172035) (lf 14026940559) (lf 14026940559)) (lf 1080961228892078224) (lf 15101272217) (lf 3506479)) (node (lf 10268876937) (lf 103366643761306) (lf 6376087583) (lf 3514795)) (node (lf 10537345169) (lf 5973352521) (lf 132507057873069) (lf 123154966773776))) (node (node (node (lf 2885902347) (lf 16107044899) (lf 2885902347) (lf 2885902347)) (lf 4094009387) (lf 63227757748243) (lf 3260675)) (node (node (lf 12013707411) (lf 15033172054) (lf 12013707411) (lf 12013707411)) (lf 3825639475) (lf 120960977617098) (lf 3506491)) (node (lf 50031738707987) (lf 95509714816837451367415836) (lf 63229100089443) (lf 3391851)) (node (lf 10773348927599370633250) (lf 6107521035) (lf 13577380161132188991568) (lf 10201251864))) (node (node (node (lf 774704907479523466) (lf 128654538260526) (lf 774704907479523466) (lf 774704907479523466)) (lf 26941189316623) (lf 14564368595) (lf 3162391)) (node (node (lf 117110136316053) (lf 15033213024) (lf 117110136316053) (lf 117110136316053)) (lf 31339772796967) (lf 68725987057749) (lf 3162443)) (node (lf 120409073868947) (lf 1441222253529727024) (lf 1612345298024710182) (lf 3424627)) (node (lf 56628540137479) (lf 7315628109) (lf 1666395641519816786) (lf 13087506460)))) (node (node (node (node (lf 1543626759) (lf 123155906297886) (lf 1543626759) (lf 1543626759)) (lf 15637815465) (lf 7583965261) (lf 2072701)) (node (node (lf 96217938911367) (lf 119859250413626) (lf 96217938911367) (lf 96217938911367)) (lf 7583703085) (lf 53332287348809) (lf 3260709)) (node (node (lf 84022336846697872777953286) (lf 16912449638) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 33539064487963) (lf 139103053717661) (lf 3293529)) (node (lf 1288081172555055118) (lf 1630279) (lf 129207784521898) (lf 3506559))) (node (node (node (lf 9740205152083657170950) (lf 704547) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 129205167038635) (lf 123709085524113) (lf 1056863)) (node (node (lf 1204243) (lf 1876163) (lf 1204243) (lf 1204243)) (lf 63225878454323) (lf 51133398278219) (lf 3277107)) (node (lf 17044376608779) (lf 4094124085) (lf 1843297) (lf 3359079)) (node (lf 86871888822416) (lf 14027399367) (lf 139104396091565) (lf 128652524994576))) (node (node (node (lf 11476770955) (lf 16912449571) (lf 11476770955) (lf 11476770955)) (lf 7315267629) (lf 120410819158163) (lf 3350935)) (node (node (lf 14161207443) (lf 15704342614) (lf 14161207443) (lf 14161207443)) (lf 3825639445) (lf 990912328639266970) (lf 3375425)) (node (lf 102815008792731) (lf 139100905971869) (lf 1876069) (lf 3539307)) (node (lf 1876137) (lf 129207314784459) (lf 132507057856721) (lf 15369175064))) (node (node (node (lf 1140973575) (lf 12482723894) (lf 1140973575) (lf 1140973575)) (lf 1360112928808026126) (lf 16443449557) (lf 3522841)) (node (node (lf 1237015) (lf 131956428636256) (lf 1237015) (lf 1237015)) (lf 11437233557518980268054) (lf 68725987057693) (lf 3440975)) (node (lf 1286173) (lf 680003) (lf 13282128667113555558440) (lf 3178869)) (node (lf 95668787273890) (lf 14832771277) (lf 2007157) (lf 10469810204))))) (node (node (node (node (node (lf 1335431) (lf 10469916700) (lf 1335431) (lf 1335431)) (lf 3825541159) (lf 5436432455) (lf 16980549845)) (node (node (lf 2080497675) (lf 15033172022) (lf 2080497675) (lf 2080497675)) (lf 96768768688294) (lf 48934106587207) (lf 3490077)) (node (node (lf 47830836387863) (lf 15704342629) (lf 47830836387863) (lf 47830836387863)) (lf 1515577) (lf 123709890977949) (lf 3277139)) (node (lf 10478164998020038606868) (lf 1859779) (lf 1925227) (lf 3449251))) (node (node (node (lf 4765048839) (lf 131951999451166) (lf 4765048839) (lf 4765048839)) (lf 58827026571307) (lf 7584096337) (lf 14020102025498824900668)) (node (node (lf 10035244958226898321416) (lf 128655343566906) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 132503030849709) (lf 12691760790363645214744) (lf 3162411)) (node (node (lf 83573018345606) (lf 138554572243056) (lf 83573018345606) (lf 83573018345606)) (lf 1414163272303001626) (lf 9298167940976408625308) (lf 3490139)) (node (lf 87421510402190) (lf 6912794631) (lf 68726792478797) (lf 10939924496))) (node (node (node (lf 756688309946753158) (lf 15033720928) (lf 756688309946753158) (lf 756688309946753158)) (lf 6862972516324592599178) (lf 1728595) (lf 8657969249)) (node (node (lf 3422740499) (lf 16107044931) (lf 3422740499) (lf 3422740499)) (lf 63225878437907) (lf 12765570287955625000986) (lf 3473719)) (node (lf 50029725442059) (lf 4094074909) (lf 12987084341976450695248) (lf 3178857)) (node (lf 352291) (lf 15638143177) (lf 9298226494919463764140) (lf 86871619387416))) (node (node (node (lf 11476885643) (lf 13087653934) (lf 11476885643) (lf 11476885643)) (lf 12685025453) (lf 1744981) (lf 3383707)) (node (node (lf 1220629) (lf 14630559834) (lf 1220629) (lf 1220629)) (lf 16443154611) (lf 68725987057755) (lf 3547567)) (node (lf 120407060603019) (lf 8657543225) (lf 1876195) (lf 3285391)) (node (lf 1368103) (lf 1679437) (lf 132506990739632) (lf 138548666662936)))) (node (node (node (node (lf 1597579) (lf 95668115193886) (lf 1597579) (lf 1597579)) (lf 7046832169) (lf 6375923727) (lf 2007273)) (node (node (lf 3154239495) (lf 15704342582) (lf 3154239495) (lf 3154239495)) (lf 1450033) (lf 12617996333166656897094) (lf 3440927)) (node (node (lf 30238650327059) (lf 933989) (lf 30238650327059) (lf 30238650327059)) (lf 3825639449) (lf 121510733389981) (lf 3408215)) (node (lf 14832607389) (lf 1745091) (lf 1630362445917470762) (lf 3391869))) (node (node (node (lf 11208351879) (lf 11678277678) (lf 11208351879) (lf 11208351879)) (lf 58827026554891) (lf 53331750395921) (lf 139104664527037)) (node (node (lf 10035389090457605734408) (lf 704579) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 132503030833297) (lf 14564368537) (lf 3359023)) (node (lf 48932092846101) (lf 103916399583387) (lf 6510338079) (lf 3318163)) (node (lf 10671562897) (lf 5436416071) (lf 110016824881924623227781164) (lf 13087408144))) (node (node (node (lf 1812062219) (lf 1335398) (lf 1812062219) (lf 1812062219)) (lf 8633913991695749628042) (lf 63227623530515) (lf 3187075)) (node (node (lf 5570453523) (lf 16912449603) (lf 5570453523) (lf 5570453523)) (lf 102266662445218) (lf 121510733439131) (lf 3391803)) (node (lf 32437673615371) (lf 8389107741) (lf 15101272273) (lf 3309929)) (node (lf 1400995) (lf 6107537483) (lf 62129722695729) (lf 10200989720))) (node (node (node (lf 15944059559947) (lf 11677769774) (lf 15944059559947) (lf 15944059559947)) (lf 1433647) (lf 7852466261) (lf 3375377)) (node (node (lf 46732801187861) (lf 131956025983066) (lf 46732801187861) (lf 46732801187861)) (lf 16443220149) (lf 68725718605901) (lf 3260741)) (node (lf 102815008776331) (lf 175930450870328) (lf 1612345848116297798) (lf 3482023)) (node (lf 30239724199943) (lf 6241787981) (lf 64329148555315) (lf 95667980976156)))) (node (node (node (node (lf 1105927) (lf 13087522846) (lf 1105927) (lf 1105927)) (lf 15637749927) (lf 1504253957554880526) (lf 1908921)) (node (node (lf 96216999387271) (lf 12482797626) (lf 96216999387271) (lf 96216999387271)) (lf 7583703087) (lf 1777753) (lf 3178789)) (node (node (lf 47830836371463) (lf 15704342630) (lf 47830836371463) (lf 47830836371463)) (lf 101716906541208) (lf 139103322218701) (lf 3539287)) (node (lf 52228882915351) (lf 1745101) (lf 129758144512202) (lf 3408255))) (node (node (node (lf 7305658333200028598407) (lf 12483584058) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 90068884532266470469812234) (lf 123709085556881) (lf 139104597409980)) (node (node (lf 11879456909) (lf 15033983072) (lf 11879456909) (lf 11879456909)) (lf 1466419) (lf 14564270233) (lf 3522863)) (node (lf 7969822186296669536392) (lf 846779546229620890) (lf 778327) (lf 3539297)) (node (lf 15100780697) (lf 7047094345) (lf 139104127639757) (lf 9664503824))) (node (node (node (lf 5033385995) (lf 16107462768) (lf 5033385995) (lf 5033385995)) (lf 7315234859) (lf 63228026183699) (lf 3285391)) (node (node (lf 14161191059) (lf 827478) (lf 14161191059) (lf 14161191059)) (lf 4094074931) (lf 990912328639266970) (lf 3522875)) (node (lf 50031738707979) (lf 139100906021045) (lf 106993846205060452603936802) (lf 3441003)) (node (lf 1482915) (lf 7181262859) (lf 13577380161132188991536) (lf 119856968712216))) (node (node (node (lf 1171471) (lf 131953073193006) (lf 1171471) (lf 1171471)) (lf 1360113478899417126) (lf 14832804051) (lf 3211543)) (node (node (lf 810733705035423890) (lf 15369764960) (lf 810733705035423890) (lf 810733705035423890)) (lf 31339772796951) (lf 53332555767837) (lf 3342667)) (node (lf 120409073868939) (lf 1597507) (lf 1908841) (lf 3473779)) (node (lf 88858040197222780681601030) (lf 14027432139) (lf 1666395641519816754) (lf 10469687324)))) (node (node (node (node (lf 2617368583) (lf 10604027934) (lf 2617368583) (lf 2617368583)) (lf 15637749897) (lf 5436448785) (lf 68727329366109)) (node (node (lf 711647915559436422) (lf 123157785346106) (lf 711647915559436422) (lf 711647915559436422)) (lf 3288670225) (lf 53332287348761) (lf 3309861)) (node (node (lf 84023517438318590189256710) (lf 131957099724906) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 33539064422427) (lf 139103053652125) (lf 3359067)) (node (lf 1288081172555022350) (lf 5839069255) (lf 1941613) (lf 3539327))) (node (node (node (lf 84122371432583) (lf 1335382) (lf 84122371432583) (lf 84122371432583)) (lf 102816082649227) (lf 132505178546321) (lf 25636634718)) (node (node (lf 1543675923) (lf 835651) (lf 1543675923) (lf 1543675923)) (lf 63225475784723) (lf 51133398278171) (lf 3309875)) (node (lf 32437673631771) (lf 4094124077) (lf 53332555800657) (lf 3408231)) (node (lf 123155906789520) (lf 15638012103) (lf 132507057627309) (lf 131951059927056))) (node (node (node (lf 13624254603) (lf 16912769148) (lf 13624254603) (lf 13624254603)) (lf 7315365933) (lf 119860996235458) (lf 3449251)) (node (node (lf 12013756563) (lf 16107044950) (lf 12013756563) (lf 12013756563)) (lf 7852204085) (lf 120410617757850) (lf 3408193)) (node (lf 120407194837147) (lf 139100905906333) (lf 827491) (lf 3178861)) (node (lf 1482925) (lf 120410282221707) (lf 132507057856689) (lf 10201382936))) (node (node (node (lf 25840603766799) (lf 548918) (lf 25840603766799) (lf 25840603766799)) (lf 97318524510375) (lf 16443482325) (lf 3162395)) (node (node (lf 17044108140563) (lf 15033319520) (lf 17044108140563) (lf 17044108140563)) (lf 1396146674501828646) (lf 105181121517887267174711324) (lf 3457359)) (node (lf 33537051025421) (lf 811075) (lf 13282160193960214593576) (lf 3277173)) (node (lf 92370185240710) (lf 15906513101) (lf 68727329415253) (lf 15369207836))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1ea2495c5630b59 0x1042496c2a3052e 0xe6a497c4270a5a 0x1e5439e49318782) (w 0x1a2e3ca868a8e7b 0x1e5436e49338dba 0x24de4998370926b 0x1b9249cc1530335)) (q (w 0x198c37146e58cca 0x152249dc69306e6 0x1a2c398493d8a5e 0x199c3c9863e927f) (w 0x1cc43ca87928ccf 0x250e2a489418c7e 0x1d0a366c7950d99 0x25162ba87438cc2))) (q (q (w 0x24c2357c9350d5d 0x1e543b4494787ee 0x199434a49498f26 0x1bb43c287608d2b) (w 0xa322d6c3890b5a 0x7c413b494b8482 0x253e14b8372929b 0x254647784e91009)) (q (w 0x198c4a9c79d0c7d 0x19943cf49558d26 0x1dbc34849578c7e 0xd0440249598d66) (w 0xe0c1c3859692b7 0x257e219854892bb 0x9e24b0c1530339 0xd0c1b64963845a)))) (q (q (q (w 0x98c132863692cb 0x25a636686dc92cf 0x165a4b5c5b10bc9 0xd6c199496d8b62) (w 0x22c441f801492df 0x20cc04d801492e3 0x1cca4b9c8611102 0x25d637187338e6a)) (q (w 0x1dbc37f49778a8e 0x25e625a861a8dff 0x1c024bdc64b1039 0x1ad635a87018e6a) (w 0x1b124bec27b082a 0x24fc2a3497f8cbe 0x260e298881a9303 0x59e0b181670029))) (q (q (w 0x1cc438fc7950e3d 0x261e33186d4930b 0x1a344c4c7910d9d 0x261e4c387269317) (w 0x24024c6c64b113d 0x6dc4c7c64b0c8a 0x264e32588e49323 0x226441b81671139)) (q (w 0x22cc421801482cf 0x5a40b081651087 0x25dc1b8416182ce 0x217c468801482cb) (w 0x211c45b801482cf 0x226441b8014908f 0x19cc3b3869c906f 0x1bca4bbc0f103aa))))) (q (q (q (q (w 0x265635083890cba 0x1b2a3ccc7990c7d 0x144c1cd495792ae 0x25d41b849978a2e) (w 0x14cc29b88d29333 0x267633086b29337 0x23524cfc6e104f6 0x5e24d0c52d0a6e)) (q (w 0x20620bcc00f0026 0x13524d1c53b0a6e 0x1b024d2c383070a 0x269e36e86c18f2a) (w 0x198c36449a98606 0x18d24d5c6930606 0x1c424d6c56b0ada 0x26be34787118f0e))) (q (q (w 0x1e5438649b18926 0x26ce4bf868e8e1b 0x20ce44088330029 0x18fc359876f0f35) (w 0x1ada4dac27b0d67 0x26de13d86b78cca 0xe6a4dcc7110df9 0x1c3439849bb8a1a)) (q (w 0x26fe3c8878e937b 0x1af2331c6630d25 0x195e34e82cb0cae 0x1a4e46c883f03c9) (w 0x18da41fc6e90711 0x7924e0c56b0ada 0x1a8242fc91510be 0x1bcc32ec1d50cba)))) (q (q (q (w 0x1362350c38905ba 0x5cc0d349c381ba 0x5bc0b58842938b 0x26c0d349c782e6) (w 0x9042cd49c982de 0x27364c486c29397 0x151a4e7c99f06e1 0x1e5437c49d18a56)) (q (w 0x265a4e9c7310df3 0x1e4439049d58876 0x209a4ecc70f13af 0x2756410882b13aa) (w 0x10544edc6ff0d21 0x277e228881a93bb 0x15cc4f0c7430e25 0x27964ee819e93c7))) (q (q (w 0x279440749e7904e 0x203c29c886893cb 0x26c64d8819e93d3 0x1bf24f5c80f10d2) (w 0x260c40c49ed8f0e 0x14e429a88d29307 0x114447549839306 0x20224f8c91b13df)) (q (w 0x1e4a4f9c3430682 0x1e4e31f8371126a 0xd044004935869e 0xd0445549f5914a) (w 0xd3c43d49f7900e 0x24ec0cf49f98fde 0x20bc43380149277 0x27ee2aa8824905f)))))) (q (q (q (q (q (w 0x155447d49fd9052 0x1fec0a088e493ff 0x9ec4ac819e9403 0x208c09f880092b3) (w 0x1cd43ce4a03914a 0x28164aa819e8f3b 0x281e1e083c70bd5 0x2392330c6610ed9)) (q (w 0x1db63fd890109e6 0x2826131826d0b35 0xca23a9c7950ea5 0xa541b94a0b845a) (w 0x283e3c38774941b 0x179a3b8c7950ee1 0x86415947958b3e 0x284e10a81fc9423))) (q (q (w 0x285644281f111d5 0xcca50bc56b0b8d 0xc9a50cc2e305d2 0x1e24326496992d2) (w 0x75400086971437 0x287e113822f143b 0x1cfa510c7910ee5 0xdc2511c7730f22)) (q (w 0x2512c2790d5e 0x1daa326c64f0c9a 0x270c0d3464f937e 0x2734182476b82da) (w 0x98412649c3864a 0x28a63c886b0944f 0x289e1468a270515 0xa32515c4770a4d)))) (q (q (q (w 0x289c516c1cd039e 0x7f60e681fc944f 0x1b5a517c17309b1 0x3f40d346658cca) (w 0x28c60f885748daf 0x28ce0e985670ab5 0x28d603380690b39 0x110a51bc6dd06dd)) (q (w 0x28e62f385e90786 0x28ee03180650b39 0x18d251ec5b10b31 0x9041444a3f8bfa) (w 0x17f419d86389483 0x27364e682fe9487 0x17ea522c5b10c69 0x14244dd4a478586))) (q (q (w 0x29264d383009377 0x28a43b94a4b86de 0x17d42cf8a3e8ee7 0x29360ba84d89453) (w 0x18d2527c76f0eb1 0xa22528c63b05de 0xa22529c26504d6 0x18ec52ac26304ce)) (q (w 0x84c1444a5394a6 0x84c01981fe94af 0xc9a52cc289051a 0x1e443aa4a5b8586) (w 0x118252ec6c30eab 0x17842e24a5f88f2 0x236c2aa88e094c3 0x29962cf863a94c7))))) (q (q (q (q (w 0x16343ba87870ead 0x199419247758bea 0x197c36282fe94cf 0x1b160b983388cbf) (w 0x137a534c59f0bc9 0x1c12535c383070a 0x15dc2b747058f12 0x1bd63c486f494db)) (q (w 0x29be43b82950f7d 0x29ba538c26f052e 0x1684315492d925a 0x29ce2d085d894df) (w 0xe6a3c3c7870e81 0x15542ba4a758a06 0x29e6258839a94ef 0x163253dc50114e9))) (q (q (w 0x293c2c84a299452 0x29fe4ce827894fb 0x1f2e3e987cb0029 0xe240008a1b0dd1) (w 0xe601d80390dd3 0x4c409980ed01d2 0xae41608a1c8077 0xae621d839a81db)) (q (w 0x75250dc53711b1 0xa3c2f64995932a 0x11f623e86349503 0x2372541c5371161) (w 0x14dc3d84a858a6e 0x2a2629b8868950f 0x1fda545c53711bd 0x1f32546c8d30292)))) (q (q (q (w 0x1492547c861061a 0x136a291c523072e 0x18e2292c50d07ba 0x269c1b94a918a0a) (w 0x195c0ea49a78602 0x137c1fc84d88caf 0x14e4083819a9527 0x2a5e3c8868c952b)) (q (w 0x1e5a54cc9410a89 0x18fc2628a9b93ae 0x14a432184e7153b 0xf3c1ea86e8953f) (w 0x135403483e49543 0x26cc0cf406989b2 0xd3c1b74aa38602 0x10042e34aa58c8a))) (q (q (w 0x2a9e0b983328b8f 0xc862c983210bf5 0x1522554c5a10b19 0x1c824dec493137a) (w 0x132449c8721952e 0x11243744a9782a6 0x12b41cd444988a6 0x12ac53c44ad8966)) (q (w 0xae621a82b88967 0x29e61e981410991 0x17ac2f2826b0b8d 0x1d643b787249557) (w 0xb9c17783308eb3 0x2ab609f819a8edf 0x151252bca570519 0x1de24c2c4c7130a))))))) (q (q (q (q (q (q (w 0x2abe39385f50e6a 0x151a558c5b70b2d 0x255c1804ab3884e 0x1e6e3cd863e92af) (w 0xc0255ac9550335 0x28124d9c19b1366 0x109c2ea4ab78102 0x18fc3ce87149573)) (q (w 0x2aee3cb863e8f3b 0x2a6255ec4fd1531 0x1e443cb4abf89ce 0x189431f878f8f1e) (w 0x1bce37983888c4b 0x18aa38ac7350e29 0x1f323c7c63f0f1e 0x4644f247978362))) (q (q (w 0x10643d4880f0102 0x27962a881bb0362 0x18fc19586650f3d 0x1b2e37386ca9583) (w 0x1ea23c8c7911575 0x123a561c429035e 0x4640cd4ac58746 0x10041ff8550958f)) (q (w 0x18fa565c39b1593 0x1bb41c449499292 0x1b3e3c886ce8ddb 0x140c26a47918652) (w 0x54c2644acd87ba 0x1bc63788388959f 0x15bc2ba82090afd 0x1c9e39a872695a3)))) (q (q (q (w 0xc02569c17709bd 0x1ac1f14ad58232 0xc9a56bc5990b2e 0x27b43a046cf8d9e) (w 0x27b628986348e83 0x131a4a0c9410a8d 0x104254dc63f1536 0xe8c4974ad98746)) (q (w 0xcb41318246925f 0x2b6e040819c865b 0x67256ec30d06e5 0x28ca4eec08113ba) (w 0x7341004a33870e 0x18362b6860c8403 0xea21d5c3810755 0x74416843818702))) (q (q (w 0xea61c2846285a3 0x922123c1cf048d 0x73c1264249839e 0x92e0e7824a849b) (w 0x117a1f1c38307c5 0xe14230445f870a 0x118e1c2846488c3 0xb3a0ffc1cd03fd)) (q (w 0x73c12742cf83a2 0x11962b585c4849f 0x251a1f2c38307c9 0x15ac2e445c58706) (w 0x170e2b585c28b93 0x297a4a3c1cd1425 0x74c2ad4a13870a 0xcb60e8832c8ab7))))) (q (q (q (q (w 0x24f211ac1c70469 0xdec1ed493d8c96 0x8de0e3823687b7 0x15fa2bec5610af9) (w 0x1594302457f8ac2 0x180e2b286028c0b 0xb22165c1c90595 0x7140fb42c98392)) (q (w 0x16be2b185ae83ef 0x116a2d5c5630b55 0xdf422c445b86fa 0x8ce0e3823288b3) (w 0x155a0fcc1c503f1 0x72c2ac45578396 0x297e2b58a608ab3 0x257a49cc5351271))) (q (q (w 0x205c4ea495f8c8e 0x28b65168a5893ab 0x26f250fc1c7143d 0xdec55049bd8a56) (w 0x29862948abe94b3 0x2612224c37d0891 0x14ec4ee49858a52 0x24d6322893493bb)) (q (w 0x24f4c9e913d5 0x196c00046598cb2 0x194632880008cb7 0x2329c6530001) (w 0x1a5c0ea40018caa 0x1a5e34c81d48cab 0x75234cc69b03a9 0x1a7c0ea469b8d3a)))) (q (q (q (w 0x1a76375838883ab 0x18fa1c4c6ef0711 0x1cd4343463f8f3e 0x19c637386708d0f) (w 0x1a2233ec6e70cf9 0x1e2439c46898dce 0x19d63c486748d3f 0x1a8a33fc7890cfd)) (q (w 0x1e2435346a38f12 0x19463c586508d4f 0x1a7234bc78b0d2d 0x1e143a5469d8f16) (w 0x194e3c286528dcf 0x1bb234cc7850d31 0x1d9c3a646eb8f0a 0x63b380008ddb))) (q (q (w 0xe2234dc7670d35 0x1cbc33443898ece 0x1a0e39786828cd3 0x1c72377c72f0e11) (w 0x1cbc32c47098e5e 0x1bc639786f08cb3 0x19e2335c6db0cd5 0x1b6c35646798db6)) (q (w 0x196e36d865a8d5b 0x520e6c1cd0029 0x74c00a41d783ae 0x70e0e1801483a7) (w 0x520e7c1cf0029 0x212c00a41d183a2 0x1c7640680148db7 0x52397c84f0029)))))) (q (q (q (q (q (w 0x215c00a473590b6 0x1d2e3f680148e73 0x523a6c8530029 0x1c0f240158f4e) (w 0x3600681e4800f 0x792008c01103c9 0xdfc2ab41e59076 0x15661bf85588aaf)) (q (w 0x15622abc55f0aad 0xe1c2ad45598abe 0x74e1c381d28ab7 0x1b6a0e1c8390385) (w 0x22f40f246db9176 0x1d9e1ff8a5e83cb 0x1cba38ec8170e39 0x233439a472f9182))) (q (q (w 0x1ce646487388e6b 0x1d323a5c7f50e95 0x1ebc00a474d918a 0x1e163228964802b) (w 0x2a5a3c4c539158d 0x190c530478b8a6a 0x1e9e4f0856e8f3f 0x132c24a8195082d)) (q (w 0x1e6c4eb87110dfe 0x2b623f6cabb0f32 0x275c37d480d87a6 0x212e4c483269077) (w 0x213e006800703a1 0x132a429c53310d5 0xd041b7485787a6 0x22f61e98a9c90b7)))) (q (q (q (w 0x92a4b2c4010bd1 0x98c12549e180ce 0x3844f5c3390666 0x199c36e4a5f8016) (w 0x2a5e4a485d894c3 0x1a3235fc6590d7d 0x26e420b484b9096 0x2a860a08788953b)) (q (w 0x285a55fc9d90995 0x2b1e2f285eb04d6 0x21dc5548a4f0f35 0x9b42324ad990ea) (w 0x5741994adf8c72 0x45c088865a95c3 0xd3432e4ae3833e 0xe941cf86e895cb))) (q (q (w 0x25264a485d495cf 0x92a574c4f314f1 0x29841b94aeb80c6 0x1c2a547ca8f15db) (w 0x1c417470b8cb6 0x1762417c00d0022 0x140bd4aef8856 0x2bce0a08a9495e3)) (q (w 0x21d443b85a10f1d 0x2bd62d08a968f1f 0x27e457bc92d0f25 0x1bf257cc1b3035a) (w 0x2bf62fa8afb941e 0x2bfe03e83a70829 0x1324580c45714b1 0x1312581c533098e))))) (q (q (q (q (w 0x1b941b74b059076 0x1f341868aa4960f 0x131c0a0880f0362 0x2aec33389d70dba) (w 0x1384430886908a2 0x14543f7851310f6 0x21c41cd850110d6 0x1404429887910ce)) (q (w 0x214e43388710736 0x1314584c7270e89 0x2c2e1e983a30ade 0x17a2586ca6106dd) (w 0xa3c3158b0f8b3e 0x2c4655d8935137e 0x17c43144b1393f2 0x2c562cf85968be3))) (q (q (w 0x26ca58bc4790c71 0xd6c31c49b38586 0x2c6e13285c89633 0x73258ec10d0921) (w 0x1bc43a74b1f805e 0x2c8e32d87509643 0x2c962d586f10ec5 0x123c2c68a4f0e25)) (q (w 0x11441e983a30aaa 0x2ca62228550964f 0x1752595c17309b5 0x43424a4b2d8b42) (w 0x11443cc87cd0e22 0x218443483a313ca 0xe6c255885310e6 0x21e4435886710e2)))) (q (q (q (w 0x2b7e56f8634965f 0x4e426c4b318c0e 0x2cd630386349667 0x2cde22383cd09a9) (w 0x1c4438084950822 0x1f34086879912a6 0x154420c83a313ca 0x21a443088730956)) (q (w 0x2ce609c878893cb 0xe6c42989e5165d 0x214e544886710e2 0xcca4f2c2ef0c75) (w 0x1312597c139056e 0x15dc2f24aaf955e 0x2cf61fc85969677 0x150a417c871105d))) (q (q (w 0x1ccc24784c5080e 0x2aec4a9871113ae 0x23437445438f32 0xf4c2aa858c967f) (w 0x2d062cf85b110ea 0xe6a2a1c4510a85 0x18ea28ec51d0a3e 0x19743b2451f84ce)) (q (w 0x11f623d847c9687 0x2ad40ce801d1605 0x6bc3f7880f0282 0x151c21487a9036a) (w 0x16aa581c82d10de 0x15dc5344b458ec2 0x27e60d489f894d3 0xef61df83bd0bc9)))))))) (q (q (q (q (q (q (q (w 0xefe2f483c30bcd 0xe94249801d082d 0xfbc1f58410968f 0x14c00e865a9693) (w 0xf925a5c4150822 0x57c26c4b4d87f6 0xb2617b82c8969f 0x13fa5a8c4271285)) (q (w 0x1162395c6eb0e56 0x33e2fb85f5019e 0x2d4e2d983dd0b2d 0x1054208805307b5) (w 0x2d56213854887b7 0x2d5e1fa83eb0b19 0x1d42373c6e70ec1 0xf8426d4b598cba))) (q (q (w 0xd641254b5b82ee 0x2cec2b74b5d8672 0x2d7e20c85e49677 0xb425b0c0870dd1) (w 0x2d9619a8b6385ca 0x26040cd4b678672 0xf041e3896a9303 0x2da636e8372878f)) (q (w 0x2dae26d80e108c1 0xe5c28183dd159a 0x2db61478370959b 0xd0c3c94b6f877e) (w 0x297e0718a5e96e3 0x8f42e44b7388c2 0x214a5bac59d0b2e 0x2dde2a8843b086a)))) (q (q (q (w 0x13645bcc4470bf1 0x2df61e684da96f7 0x3845bfc3e509b5 0x2e0603484610016) (w 0x2b5e2d88a3315ad 0x2e0e21582a30bb5 0x123c3f78447169d 0x1e6454c871109fa)) (q (w 0x13f45884b858746 0x1f344fc81a90fde 0x203c4398b85093e 0x13f43f749f990f6) (w 0x1ccc3e685470352 0x21cc5c28953093e 0x203c43689f90832 0x6a43f749f990f6))) (q (q (w 0x151c24f84fd0f9a 0x109c4a987330a92 0x203c43689f910ee 0xc1c1b749f990f6) (w 0x151c56187cc9623 0x254c54c8733093e 0x142c1cd4ac3901e 0x100458d450b8a1e)) (q (w 0x2b0a287c5970b3a 0x27e643689f909c2 0x2b0e34c86a90469 0x21a258dc4271281) (w 0x2dbc1cd49f993f2 0x165c303833b07ba 0x219c2d88a450c76 0x1bd441f4b6f90e2))))) (q (q (q (q (w 0xe8c1f586f587b6 0x11b4213892f093a 0x109c2a3854910d2 0x1ccc3728b6f10ee) (w 0x1e6c4a9863f0dfe 0x219443788731466 0x25aa5b7c58710d6 0x106421388770b02)) (q (w 0x26ec4a987330a8e 0x219c4fc8b6f09c2 0x27e6435886d10e2 0xf345b7c61f0b19) (w 0x57c38284db019e 0x14fc3f7883f170a 0x219443784fd09ea 0x1e64507855510d6))) (q (q (w 0x106c2108abb0eaa 0x1fbc589887a8e0b 0x1c145c2c1ab1627 0x21ec20c84290f52) (w 0xf345b785f48e0b 0x57c26c84db088e 0x21da5b7c4fd0fde 0x2dbc2a384270e0a)) (q (w 0x254c50787550e66 0x21cc2aa87991576 0x21ec43a880f10d6 0x13f40d587ee8e0b) (w 0x21ec5c284290f52 0x1ea421388770832 0x1c1443c4b6f8852 0x18d2382c9f910da)))) (q (q (q (w 0xf345144b858b76 0x28a626c84db088e 0x17da5c3c2c310c1 0x218c5c383271486) (w 0x1d54514813902e6 0x1e6455d8a0f1312 0x21d443c88730aaa 0x27e4407870510d6)) (q (w 0x1ccc5b785468e0b 0x218e270880f12a6 0xa3c30d830706e5 0x16042f285eb0c5a) (w 0x1064213849710ee 0x1ccc27085471532 0x26ec31f86e512a6 0x21c4433870510c6))) (q (q (w 0x1252382c86b10da 0xe6a431c4550222 0x106c5b049f98b02 0x104420b844b0842) (w 0xe8c5a38863091e 0x12dc257839a9487 0x111c5998788895f 0xe8c4308119092a)) (q (w 0x198c3cc871110d6 0x21cc382886912a6 0x12640438b3e96c3 0xe8c4318a43082e) (w 0x24c2521c41b0842 0x2812498c47b07fa 0x21a408c8a430812 0x20b4432886f10c2)))))) (q (q (q (q (q (w 0x1bfc3cc871110f2 0x13842a388730f36 0x1792521c9530e66 0x290c4364b3f8b66) (w 0x1352382c70516c2 0x282431d4a4396d6 0xd0c1b74a098b72 0x2dae1a1837096c3)) (q (w 0x8cc30082bd0bed 0x20b443786ad0cba 0x2ac61ee8ab08d5b 0x2dbe30483570c71) (w 0xcc419a80df05a1 0x2e261e68a42970f 0xe8c42984110726 0x254c3808869159a))) (q (q (w 0x2e2e2a8841910e6 0x17d25c6c70510d6 0x1ab422386f30bfe 0x13542bc857b04a6) (w 0xf442ec85d50b1e 0x283c3aa83cd07ae 0x1e6455d8ad90ed2 0x21bc43985550cce)) (q (w 0x154420c887910ca 0x21ec5c688750b42 0x1c144358b7710ee 0x6c41478a8e8d5b) (w 0x219c2c082b90bd6 0x17443154a8f90e2 0x199c3c6834f126a 0x23432d86f696ef)))) (q (q (q (w 0x218c20a83db010e 0xae458943db8746 0x104237bc87110ce 0x21dc28783cd16ee) (w 0x21ec43483a30dee 0x28cc28387ef09c2 0x140443989530e02 0x2c4e382886b0d5a)) (q (w 0x2dde32a86a70465 0xd141a983d70b1e 0x1e3c56c85a106a2 0x15d41048a8f10ee) (w 0x20b443783a30ade 0x141c3f784e110f6 0x2aec3aa87990f0e 0x21cc43c88750aaa))) (q (q (w 0x1ab4280850310a6 0x2a3e434870510d6 0xd441a983d11329 0x12543c78ad90896) (w 0x82443081190dee 0x21bc1d1856f0aea 0x138443d882d10ca 0x1c541d685070fde)) (q (w 0x15543cc878712a6 0x214c439887910ea 0x21ac35685010a06 0x21a4547880f0e0a) (w 0x14145c543519626 0xd4e382886b06a2 0xe5c356c3f71485 0x21ac1a885050aa2))))) (q (q (q (q (w 0x283c2fa46f78e0a 0xe4c5c0478f8f32 0x14141a986f710a6 0x21ac382886706a2) (w 0xd4e040893a86a3 0x17b41d1855514d9 0x2be449a828f10e6 0x1e643c381ad0fde)) (q (w 0x2a4a37bc87b10ea 0x66c2488139088e 0x1bdc3f7c80f020e 0x125c52185c507f6) (w 0x12d43e685030956 0x2b344a987150cc6 0x21ac43388710966 0x21e4382835110d2))) (q (q (w 0x2bdc54083708def 0x186419d87ef0366 0x17141fd86350c76 0x198c38a86f71486) (w 0x1f3433389530dba 0x12ac25a850310d2 0x1c141a884970966 0xd46438886710d6)) (q (w 0x1cc433187271605 0x126424e866712a6 0x139c2a1849f0f9a 0x21b443d887906a2) (w 0xbbc30645c590d2 0x2d2c08988608def 0x125429f849d0de6 0x21bc22883a3091e)))) (q (q (q (w 0x138c272882d10ca 0x1c54380886d10d2 0x21cc43c835112a6 0x21dc2bb896a8e0b) (w 0x8c20c84270ae6 0xf3c3798a591696 0x125424e8499018a 0xe8c2a184c7098a)) (q (w 0x20b4432886f08a2 0x254c39387150e02 0x21e41a887990f0e 0x1714439870510d2) (w 0xe5c42943cf90da 0x1e5c40745438726 0x1c5424a8119021a 0x21cc43083a312a6))) (q (q (w 0xf3c43c835108a2 0x43443043cf90d2 0x21a22e2c3150f9a 0x21a23cbc8bd08a2) (w 0x1c143cb47ef8746 0xd441e7887510f2 0x167c3f78b3a8e0b 0x1e1c3aa82b90b1a)) (q (w 0x15543cc8abb15b2 0x21c4433887b10e6 0xf3c43a83d310f2 0x150e382854306a2) (w 0x95c56886e70b5d 0x164c1db83f10b9a 0x1d54208856f0b1a 0x1e6455d87010f0e))))))) (q (q (q (q (q (q (w 0x21cc2aa87ef12a6 0x21d41e985430c3a 0x21e41a8886f079e 0xf3e2268b0086a3) (w 0x2cfa2a1c4511589 0x1e742a146e78572 0x1e5e50787988e0b 0x1e760a384ed0dd1)) (q (w 0x66a437c26d0c71 0xfec26a493b820a 0xff41cd4a6d8802 0x2a3e2138b2c9503) (w 0x91a562c5bd0c6d 0x8144ca4ad984ca 0xa9434b86ba95ef 0x17ec16c86048d77))) (q (q (w 0x181c1cd42d98bea 0x2c0624f8b1c95f3 0xe6a581cb310735 0x186a589c9bb166a) (w 0x142c26d4b1d8bfa 0xa74150865c8a17 0x2cc608c819e965b 0x180e37887810c05)) (q (w 0x16c41e3847d0735 0x2e2e08c8938967f 0x1de25c6c45d09b1 0x17f42fc47798e2a) (w 0x2e462288490971f 0x12525c9c451091d 0xc0a5cac4c513b2 0x41c4f44b97821a)))) (q (q (q (w 0x12cc2818a4293d3 0x2e6e304861a9733 0x21ea5cec64b10d9 0x18d25cfc3510c8a) (w 0x12cc30c854b0b6e 0x2e8e32483509743 0x2a8a5d2c6110c69 0x2c144064ba7820a)) (q (w 0x2e8c43b4b0587a6 0x150c2aa87a69747 0x2e8443988750746 0x21a443c85e50aee) (w 0x219c24b84b30b76 0x41c5ca4ba190e2 0x6ec228880f0f9a 0x1fbc43c88690366))) (q (q (w 0xf4c30d88731422 0x17ac43a85bd0c5a 0x265c2c0896b0bca 0x219c5d0855109c2) (w 0xd445ce886b10e2 0x18d23f7cba3173e 0x1c043ad4ba18bba 0x2d0443a880d1753)) (q (w 0x21cc31a8a4510d2 0xae428984190c0e 0x1fbc43c887110ce 0x2e744358b9f1746) (w 0x10042f247ef86a2 0x11d4034486b8736 0x192c1a84b418736 0x203c04089e89757))))) (q (q (q (q (w 0x38c23049e990d2 0x5cc26c8339175b 0x1ea44f481ad06c2 0xe8c125882f0562) (w 0x21dc2f6887304ce 0x18d430486190c92 0x1f341fd83df0c76 0x12ac4348acd1486)) (q (w 0x21c443384b3096a 0x191443d8505092e 0x2eac43683510fde 0x12cc25586ac87bf) (w 0x191443d850507be 0x21c44338bab10da 0x2e7a1efc7ef06a2 0x192c43685510a0a))) (q (q (w 0x1ab61ef87ef06a2 0x1e021a8cb9d06a1 0xb64162807b0cb2 0x2884180841515fe) (w 0x1c4c38786cb0dfe 0x20bc2e284950e2e 0x111c18382e910c2 0x1a430d83a30aaa)) (q (w 0x177443c887310ea 0x2a4452288690b7a 0x119c3038b130f52 0xae421a84410876) (w 0x18741a885051746 0x21944388867173e 0x10641ef87ef105a 0x18642f243518d5a)))) (q (q (q (w 0x19621efc5bb0c6a 0x88c2c745c587ae 0x1ea60a484c68d5b 0x1f3632a86a7046d) (w 0x11c416e80c312ed 0x131c105825b025e 0xdbc1b88189030e 0x1cc437286890e3e)) (q (w 0x1a82061c3410e6e 0x82c12d83f308e2 0x282097c189030e 0x90419c42dd84de) (w 0x11c6530878487e7 0x1322350c3450c55 0x14dc44147ef87a6 0x20be1228338905b))) (q (q (w 0x1eac27481ab0fe1 0x21b624f888290cf 0x196a438c1230f9e 0x18a2439c14b029e) (w 0x21d61a4836f05be 0x21de14882930ca9 0x21ee0a681510cb1 0x145628c85150735)) (q (w 0xc3c1b745198aa2 0xa4c0ea4977867a 0x5cc26f49e98522 0xcd4172833894c3) (w 0x440068832973b 0x18ea5cfc0071116 0xab41444ba386b6 0x2ebe12083349757)))))) (q (q (q (q (q (w 0x9044e585e10511 0x5b409181a69397 0x2ece17286389763 0x135253ac47b14e9) (w 0xa1a5dac4db01c2 0x41c4d84bb7849a 0x12ac37384b29363 0x2ee6156828a8dcf)) (q (w 0x2eee23d847509b1 0x2a4c26f824107c9 0xf4c2c94bbd8672 0x2f063898a4f177f) (w 0x2a761d18a9d0a85 0x2afe2288abf0a85 0x2f0e0b7816b1065 0x16742cc83fb07c5))) (q (q (w 0x2f1e1568a06978b 0x254a5cfc88b173d 0x9ac31d4bc98c96 0x85c0ff4bcb84ce) (w 0xcd406f8330979b 0x2f4613385e8979f 0x6725e9c7310a89 0x2cea5eac1410a6a)) (q (w 0x26ec26c4b3b8e86 0x2f6651185f497af 0x9e25edc2e705a1 0x2aa44804bdd8d6e) (w 0x2f861fb844297bf 0x292e31e830d1495 0x269a172c2e506c5 0x26a41b949a7861a)))) (q (q (q (w 0x2f8e06d81d09353 0x137c26d84771501 0x2f9612a8a1c9503 0x269a5f3c23f16cd) (w 0x73414649a78c7a 0xc344d44be9839e 0x2fae1a083709353 0x165a4e6c9cd064d)) (q (w 0x15d256cc59d15b2 0x111c2fd4bed873a 0x7cc0f58a1c97df 0x2fc616185f883d7) (w 0x15c25f9c6a70ca9 0x28842fc4bf58aee 0x2fe635b827697ef 0x2b725fdc2c305fd))) (q (q (w 0x1abc13b4bfd852e 0xdfc2af8a1c8d5f 0x1b7436082fe97ff 0x1bde31886f69803) (w 0x17ea601c26d0b91 0x118426f4c059442 0x5b406e81a6980f 0x57c28884da9813)) (q (w 0x2d765ae83329817 0x2b4c230847709b5 0xc005812695a7 0x303e23b8460981b) (w 0x2f5a608c1f111f1 0x29ac1c98509162e 0x17062e0863a962f 0x2872609c55511d9))))) (q (q (q (q (w 0x17da037c06f00e2 0x16042f240718aaa 0x16641fd859c982b 0x20c04887a4982f) (w 0x306e1d184149833 0x2812359c6b304f9 0x7c44da4c1d8122 0x30466088886936b)) (q (w 0x1fea60fc42b0f69 0x140c26d4c21869e 0x191c5aa4c2387ba 0x209c09f880496ab) (w 0x16d42cc4c259152 0x30a608c8aa2984f 0x104a615c649124d 0xe8c20b4c2d884e))) (q (q (w 0x191c55c4c2f9232 0x166460183349573 0x299c31f4c03982e 0x1aaa618c34314cf) (w 0x1cd2619c2330cb2 0x30d6488800d000e 0x3400381cf050d 0x3400381cd03ca)) (q (w 0x17a44484c3783ca 0x30ee20c842b1873 0x2c7a61ec83b0825 0x186144828700c2) (w 0x1384279863b1129 0x30fe5e78060963f 0xcd261bc011186d 0xe8c4114c3f987e)))) (q (q (q (w 0x133c23b83a89883 0x1c006871c8753 0x133e41080111042 0x179c2f583ff142d) (w 0x48c0b581a69887 0x26c04e81d6988b 0x311e07184de83af 0xa1a624c2e90661)) (q (w 0x2e1a625c219042a 0x2a4c1f24c4d86b2 0x21bc31a4a9389be 0x313e05081a690df) (w 0x16e611d85b90b31 0xcd2628c09d034d 0x3122629c23914aa 0x13a44044c4985c6))) (q (q (w 0x13842a84c5589ce 0x31661cb844298af 0x2c7a62dc2b90bd5 0x16c42f34c5d8b3e) (w 0x31862898c5a98bf 0x104a631c3d30821 0x8541454c6587a6 0x31a60b9833498cf)) (q (w 0x23ca627cbe3189d 0x315662a87f909fa 0x2232635c2d10671 0x10042324c6d8aaa) (w 0x31c61208bc498df 0x1db2639c2410b39 0x31bc31c476d98aa 0x25c1424c6f8c6e))))))))) (q (q (q (q (q (q (q (q (w 0xdb263ac2a903f6 0x10f41cd4c019802 0xcc1454437886e 0xa9c267402d805a) (w 0x26ec290443d8556 0x11fc28e83fd132e 0x8ee11d8c2698ef 0x2b4262cc39318b1)) (q (w 0x18c1264c798746 0x8540ec8c4b0516 0xac42674c7b8432 0x31c1644c7d855e) (w 0x6c01e42c985aa 0x2b42a484150776 0x2794522401b8852 0x31dc31d40ad8b62))) (q (q (w 0x192c4a043bb8c6e 0x10642de863b09c2 0x279621d881d1342 0x16f44f28267077d) (w 0x8b4504882493cb 0x2f8432583fd144a 0x204c19d881d0886 0x1e9414a8c1906b2)) (q (w 0x20842de89e50776 0x2cd415c4a09902e 0x27945048c77932e 0x282640b88210b7a) (w 0x31da63fc0770511 0x205c41085bd13ca 0x136c5da806098ef 0x151c274881b102e)))) (q (q (q (w 0x192c1fe89530e66 0x268440e844317c2 0x1064504880f18ee 0xd7c3f4826704c6) (w 0x20842de89e50776 0x30c54c4a09902e 0x202c27481490a8e 0x206a061c64b103e)) (q (w 0x268440e80c31626 0x1fa450484410872 0xeec1ac835f1026 0x208440b841913ca) (w 0xd5c31b40c38b7a 0x283c2fd49e58c12 0x114415b864b0f32 0x206441489fd05e6))) (q (q (w 0x120441185eb0c2e 0x14f44d084bb0a42 0x265c40e42f382fa 0x147440d87e905e6) (w 0x205c2f585811376 0x10041ab86091042 0xbce4f285b116de 0x1f1c325849f1285)) (q (w 0x268440e83131032 0x177449889d50c36 0x172c41088170832 0x199c24f8bd28a43) (w 0x268418987c70c96 0x192c54c46178a7a 0x206a504c53d1342 0x125c5044bd3964e))))) (q (q (q (q (w 0x206430b861b18ef 0x92a30bc4e10c12 0x31240de8067055a 0x146c30d83131432) (w 0x185c40e89970962 0x16c429082f30bbe 0x205c3048b6f13ca 0x186a033c61d1042)) (q (w 0x17942f5862d0432 0x275425882f38b06 0x18744108817132e 0x10644a045218b96) (w 0x20742708c769903 0x30644db4c838a42 0x7c432585470e6e 0xa3c63e843d101e))) (q (q (w 0x28224dbc4191022 0x186c18a87c7093e 0xbcc4db85e70c5a 0x207440c88231906) (w 0x160c27085211342 0x26de2438ad085e7 0x1bc43bf874f05b2 0xfac236849d0712)) (q (w 0x1cc42c685471286 0x199c3a18a4f1442 0x2054325879b1576 0x10642e5861d103e) (w 0x27f42f585e70b3e 0x160c62f88251052 0x205640c852b1046 0x18e418a835b0379)))) (q (q (q (w 0x320e22086070c36 0x17ac40a881d0572 0x20562c18821102e 0x2fb2642c2b90aa1) (w 0xe6c3cd83cb0e86 0x25ac2f289fd0b76 0x6fa5f6c821102e 0x192c5f685e11746)) (q (w 0x181c64289a1103a 0x86c407861b03e2 0x205463e843d0432 0xbcc2c18821102e) (w 0x2c320dfc8231022 0x268440e830d0c96 0xcec25784b30f8e 0x184431a86390b76))) (q (q (w 0x208440b8811037e 0x1e5c2fb41bf85e6 0x6fc267479793fa 0x1e5c414406780ce) (w 0x1ac21e8246837f 0x16c42cc859718be 0x204441182c3037e 0x160c0ed88210ab6)) (q (w 0x19c40988290bfa 0x6fe29e89a10c96 0xb0c325810d12ad 0xc5440c88290f8e) (w 0x204c0df861b060e 0x268403385831022 0xa544be41bf8a7a 0x1e9460c83a303e2)))))) (q (q (q (q (q (w 0x110440c89a3101e 0x17ac4118c7b0832 0x8646428607148a 0x160c4088821102e) (w 0x181c642455b8a42 0x2074290855b0c36 0x208440b8583037e 0x2a444ef41bf80ce)) (q (w 0x185c510881d0bf6 0x16c418089fd0d86 0x18e43e3810d0586 0x204440c88290c6e) (w 0x186c18382e90626 0x148630488231026 0x27f42adc5b10c6d 0x283c19385fb0676))) (q (q (w 0x1ea439487230cca 0x206c3f484510292 0x205c27089bb0a3a 0x30123cbc8291042) (w 0x192c2428abb088e 0x27f417685bb0736 0x1e5c52286390c6a 0x20a441088170a56)) (q (w 0x265c5d085508f2f 0x20a41618797103a 0x14842c088111032 0x6fc26786091046) (w 0x19c4098821102e 0x1792290c615037f 0x12cc40e47978c66 0x182431b85bb0c2e)))) (q (q (q (w 0x205c41089310f2e 0x185c17984ce8c2f 0x26a2179c521037e 0x43440781f10c96) (w 0x17ac408828f087a 0x20643e3881d1046 0x18d42dd84af0966 0x10f63088821102e)) (q (w 0x207432589990a91 0x11f419d82b91346 0x125c41088170776 0xa3c2f083c10832) (w 0x1a45e94617887a 0x268423a88231052 0x2094259839b1032 0x179c62f859f0b76))) (q (q (w 0x125c41088170c2e 0x14840df843d0782 0xc344ab443d85e6 0x2044414810d0586) (w 0x1f1c40e89a10c96 0x16ec25784b31032 0x6fc179843d14a2 0x208440b80671026)) (q (w 0x6fe35b871680cf 0x1362179c43f0735 0x1d042b7443d82d2 0x185e5ec856e8a43) (w 0x1d0632085a11291 0x206a3cbc22d0b1d 0x1ad413d480f89ce 0x2526270863a902b))))) (q (q (q (q (w 0x25f6325830d15d9 0x25162aa89450f35 0x15ca4ccc4511729 0x288c2fd49a98746) (w 0xe5c22249df8ade 0xf4c4914a238726 0x23ec24f87e09747 0x1f9424f88fe97a7)) (q (w 0xa2c031828697b3 0x30162208c1897db 0x11445c887790bf5 0x321e2c18c428ef3) (w 0x2a5e32482a3152d 0x1da42708a650bb1 0x322e21388909913 0x20ca0b2c34102c9))) (q (q (w 0x18ea646c123024a 0x9ac3b34c8f86c2 0x1bde23f86f68ecf 0x171a070c0e10751) (w 0xd40ff43a98ad6 0x171e3228b6a806b 0x29ca567c535159d 0x444274a738c82)) (q (w 0x29be3208a6e909f 0x29e25b5c5311721 0x14cc4064a798a66 0x2b6e29d8ada901b) (w 0x2582574c53315d1 0x14cc2a149618a6a 0x218e29c88628a87 0x2f22598c5391661)))) (q (q (q (w 0x72c5ff4b918a5e 0x2ace3238ab29793 0x1a25ffc64b06dd 0x15943014c91934a) (w 0x2a3e3238a8e8c07 0x2a02382c5330e09 0x71c6194a8194d6 0x2c5e1cc8b169867)) (q (w 0x2d1a643c1d9190d 0xe2c56b4b478a6e 0x2afe2998abe95af 0x21d25cac5311729) (w 0x7140f548758c8a 0x26c629c89b083d7 0x2e02571c53915c5 0x12ac5cc4b81934a))) (q (q (w 0x2c2e29b8b0a9733 0x2d523f6c53b0fd9 0x14ec1ed4b558a5a 0x6e296801a87b7) (w 0x165c2cc806b07c5 0x213e0f2884e9927 0x2e4a295c52b1601 0x14b46164b018a62)) (q (w 0x14b62968ab29727 0x2ff2559c00b17cd 0x14cc45e4be78c92 0x2b5e1c88ad6917b) (w 0x2c1254ec5371539 0x19145b84b058a6e 0x2ff63228c3096e3 0x2c9a4ccc5311331))))))) (q (q (q (q (q (q (w 0xd043c94b278a6e 0x30c61328464985b 0x136264ac2ad18b5 0x15542b84c9789c2) (w 0x2bc60018af09933 0x1e8a64dc4290f85 0x9941264c9d8852 0xa2a64fc28717da)) (q (w 0x179a650c07703ce 0x15bc0f38577193e 0x15a42b585e69947 0x329e1d1891c994b) (w 0x32a65f6809f0515 0x1eca4f1c9e30a85 0x11dc5944cab89d2 0x91a594c393072e))) (q (q (w 0x91e2cc859700d6 0x17222becb590af9 0x2fa22e4c599182e 0x2dac46a4cad8022) (w 0x12a657c8ff11ca 0x364199404b8792 0x32c62de863a81b3 0x18ea659c4510be9)) (q (w 0x9042cc4cb58a0a 0x32e600881cc996f 0x16465dc25516ed 0x1a6c36c4cbd838e) (w 0x32fe2bb861a8db3 0x33062a883f707c9 0x311e0ba8c470665 0x2dd2661c241187d)))) (q (q (q (w 0x2dd61c38383071a 0x61c07480eb00dd 0x4ec32d40e98312 0x1ccc29640eb827a) (w 0x33160b484da8277 0x29ca663c3d30b21 0x62a327ca6f0c9e 0x2cb4379407380e6)) (q (w 0x332e51d894a9993 0x33362e4826b0b31 0x137a667c4511615 0x111c64b4cd1879a) (w 0x334e0ba8060992f 0x186a66ac3a30ae9 0xc0237bc6f70a96 0xd5c1994cd78586))) (q (q (w 0x88c19d8c6899b3 0x33762a689a099b7 0xdb266fc5370fa9 0x443e5499f933e) (w 0x1f7400387dd001a 0x34003874c99c3 0x2582671c9090022 0x2f3a672c08112aa)) (q (w 0x1c0e74ce78472 0x4fc3fc4ce98022 0x333e2aa8cce99d7 0x7c42fb877304ed) (w 0x15fa3b9c2c30aaa 0xf4c4724ced9642 0x33ae0a98cea99df 0x7c43cb8a5d05fd))))) (q (q (q (q (w 0x2c8252ec2c30aaa 0x83c2bf83ed08d6 0x164c2fd85f70766 0x297413b85710aea) (w 0x1d0c4ce8555045a 0x1b0c51086c7149e 0x29760f882c305fe 0x2c860f38223050d)) (q (w 0x33c608c81050fa9 0x33ce43e822d111d 0x1d2c42384e91085 0x44003884699eb) (w 0x9341444cf7801a 0x318a67cc003005e 0x14cc42b4c638a66 0x251c67c81fe90af))) (q (q (w 0x41c4414947842a 0x223a67dccf10f9e 0x3400a4c6598ca 0x33de47b8cf699fb) (w 0x3400880070e5d 0x4461a4cff920a 0x9e435a8412986b 0x2fe65fc863e8d6b)) (q (w 0xc0a680c6410f35 0x1445f24d038232 0x24ea682c27b04ee 0x24440e4d07827e) (w 0x342e14b83709a13 0xc12686c30d06dd 0x34460628d0f8582 0xc9419380550469)))) (q (q (q (w 0x81c16f81d49a27 0x18244c74d158aca 0x256604889589a2f 0x18e25f8c45117e1) (w 0x238c46987f70a22 0x268c09f86ce9a33 0xf4c48b4d1b9032 0x347620a84130746)) (q (w 0x268a238c64508e1 0x2eaa68fc9a10362 0x10ac57a4d218132 0x33ec4d946418c82) (w 0x7ec14549b39106 0x348e03f881895eb 0x1bc2692c42711bd 0xd245724d2789ea))) (q (q (w 0x34a61368c3e95cb 0x8da695c2230b21 0x13d43794d2d80a2 0xf842ce4d2f89f2) (w 0x9dc696827a9a63 0x349e27c8d269a5b 0x16b2699c02303f1 0x293c2c745ad87ea)) (q (w 0x193269bc2231a6b 0x1a645a24d39829e 0x168469a8d00968b 0x34ee0db87f69a03) (w 0x34f615582a70d25 0x1e52297c52f1619 0xf742cd47958aee 0x65c1934d3f8b66)))))) (q (q (q (q (q (w 0x1b34333819799ae 0xb0c1a186450d82 0x1aa46894d4191c2 0x19945b882530d32) (w 0x235c4d0863f17fa 0x1a661a18645107a 0xd0c3228d41146d 0x350644188190d53)) (q (w 0x1b3c6a1c13f1a75 0xc3434c87d51346 0x9bc6a0830b0612 0xb0c40c83430c8a) (w 0x116234cc88311c2 0x17ec34d85ff0e0e 0x8a40a581530bee 0x2aec5fe86cf1442))) (q (q (w 0xc244d183430c8a 0x236c2aa86a90616 0xb0c40c883d11ae 0x65a354c88311c2) (w 0x65e16186c10d9a 0x1a6644d86a90d31 0x1aa636782f71569 0x234c4c181530d9d)) (q (w 0x4e40d34d419032 0x351e0d987b09a8b 0x18aa58dcb1b11bd 0x12cc2cf85e118ae) (w 0x23645668599199a 0x2fba62bc61d1162 0x2fbe46e8a930aaa 0x26c5f78c57050d)))) (q (q (q (w 0x79c09c8223034e 0xc944d0899b01fa 0x26fc66b8bfb064e 0x1b0436687710cce) (w 0x19141b786dd0dbe 0x220c47082c30686 0x25025f7ca3311b6 0x1fdc27e8c578852)) (q (w 0x347c0d881a911aa 0xa226a4c0990f62 0x2dc46a5c223051e 0x19146a48d1f17fa) (w 0xc343ea88e10586 0x2fbe441889b17de 0x1a6268fc4290f61 0x266c333469997de))) (q (q (w 0x18ac2c484c897df 0x352603b828a8b13 0xa126a6cd2703a9 0x79c4e14d4f83ce) (w 0x270e144828b0446 0x315a6a8c1150c99 0x13f429e89a10c8a 0x354e1868b0c98af)) (q (w 0xd761ae835f0d25 0x16f431d83bf0a39 0x151c2cf89489aab 0x1b8c33087330bb2) (w 0xf142f546e18dc2 0x32042f543c58792 0x10b46644949979a 0x355e3908a789903))))) (q (q (q (q (w 0xefc4dd4d5995b6 0x35760178bcc9ab7 0x316c3498217193d 0x22c446c8d550b62) (w 0x255a10bc51b0c76 0x33ec6a98ab5063a 0x354e44187d5061a 0x1e4a6aac4e90f51)) (q (w 0xa3c4d088d50c96 0x11ac3024d5f836e 0x358e35186549ac3 0x43c08a80510c99) (w 0x54c49c89611582 0x1ec42198a969acb 0x1a4c15582a911be 0x182431d859f04d6))) (q (q (w 0xc2c32a8d651a32 0x18fc33186e506e6 0x268446a864b1722 0x238c41e88d7115e) (w 0x5f444188e10586 0xcf419f833b051e 0xaa66af8819036e 0xd7431785830bcd)) (q (w 0x7d408a8304952f 0x94c32a88db0c9a 0xc240a5814f064a 0x2c3436789890d96) (w 0x22bc55d863f0f26 0x2384161883d11ae 0x160c30d4d5f8406 0x237c25a8d65862a)))) (q (q (q (w 0x357c325864911aa 0x357c1ae86389abf 0x288409c8b7a86bb 0xb0c6a08abb0d9e) (w 0x2dee2fe888311c2 0x18243038a97042d 0x192c32488d511be 0x268c40c835d16f6)) (q (w 0x220c34c88e30552 0x31fc4b0435d9136 0x254c56086630446 0x58c0304a9782a6) (w 0x234c26a84d90b2a 0x22c453188dd152e 0x28842fb85f9088e 0x18e42fe863b1576))) (q (q (w 0xcec44188e10586 0x1824303821682c7 0x192c32488d511be 0x1a64471863902c6) (w 0xaa41ae833b1136 0x206434c889b1346 0x23841618d1a82c7 0x1ec210bc3411106)) (q (w 0x235456d82a98376 0x1b5433182170c96 0x1fdc1a0813f064e 0x2384161881902c6) (w 0x23820b1c89b1106 0x220c44d82178586 0xa3c524836a86bb 0x1f54186881919f6)))))))) (q (q (q (q (q (q (q (w 0x1dc4e14a499106 0x292c1868a491546 0x1f54441881919f6 0x13642fe8b789387) (w 0x2ccc4d94a499522 0x17f42fc84471346 0x288449c88d30c72 0x335c36486c30cc6)) (q (w 0xc344e1833b11c2 0x226c0b187d519f6 0x206434c88e31106 0xfa4374416386ba) (w 0x45402986c388d2 0x131c2a28547021e 0x1ccc49c8961159e 0xc9c36a86630e4e))) (q (q (w 0xeb446a81530c96 0x144428e851b11a6 0x236446b88af1346 0x138440c88b1107a) (w 0x25a609f89689387 0xaac2c08b9b0d25 0x237c4cb84b5054e 0x192c324830711aa)) (q (w 0x2364147837106d6 0x1343264a4b9162 0x2ab40ce810f022a 0x14144c1404d827e) (w 0x13432a49839342 0x1a1c331818904b6 0xc2c18483270daa 0x235c457837106de)))) (q (q (q (w 0x4fc2708883107a 0x6262c08c5a809b 0x235446f89970a26 0x292c026864b0c92) (w 0x23644e187f712d2 0x260c40c88831162 0x45402886c2809b 0x131c2a28547021e)) (q (w 0x66c0ce832b159e 0x1a2c366871f0e66 0x1b0e0a986dd0dc6 0x14c1958987159d) (w 0x43c08a864d00a2 0x25a60a9819b033a 0x131c2a2844d094d 0x1a3434589d70e62))) (q (q (w 0x75438488e112d2 0x235c457830b0caa 0xeb40948883107a 0x1ec2384c64b02a6) (w 0x25a432a829f036a 0x25a641e88d7115e 0x1bc435583d30469 0x151c02c846907d2)) (q (w 0xcac56784c70a8a 0x1a2c4c489d70e62 0x1c241b989690d1a 0x23540a9864b0d86) (w 0x147428d88d3075a 0xd0419e87f70a22 0x235c457804d067e 0x220c458883d11b2))))) (q (q (q (q (w 0x260c270881904de 0xcfc2348af6809b 0xfa426382fd0a8a 0x1cc4686897706e6) (w 0x1b0c4c089d712fe 0x192c346868f0d16 0x23540a989390f16 0x147428d88d3075a)) (q (w 0x236446b88af0a22 0xc3427088b1107a 0x4fc4258d0685fb 0x33ec17e87f70682) (w 0x58c4c1804d0faa 0x238c441889b06ba 0x6a4026c8190d32 0xbf64d0866682c7))) (q (q (w 0xdbc1aec6dd035a 0x220c0b187d5061a 0x6b446a46c3809a 0x13436187098c96) (w 0xa3c1ae83728d87 0xd763ea830d0e12 0x2b0421480570825 0xa2c14380770446)) (q (w 0x2fec32a81e70c9a 0x1c040808109053e 0x254c4ab897d0d96 0x268446a87b10c7e) (w 0x235c45781ad0356 0x2384161830d107a 0x220c0b187d506ba 0xcf419f804d0e12)))) (q (q (q (w 0x1762080c89b0d86 0xbf436e41098866 0x2354325828f17d6 0x1fdc44d804d0362) (w 0x16c41f241638202 0x136c15a809b07f6 0x26840d981a70c6a 0x18fc09c8a8d01fa)) (q (w 0xbbc4708a5b19ae 0x238c133836103b6 0x1b04372804d0d32 0xc341b586dd0d9a) (w 0xd040b187d51106 0xa3c44d81010fee 0x2a3452489a085df 0xb0c52d863f0272))) (q (q (w 0x1a6447182ef11c2 0x1b743b886cd0dca 0x1f54441830d06d6 0x4043fb834102c6) (w 0x2a32177c28f1136 0x296c2aa81391452 0x1d4c36688db11c2 0x1a4c05688dd0ee2)) (q (w 0x192446f82a70556 0x238c17787f70682 0xc341b586dd0d32 0xd040b187d51106) (w 0xa3c44d81010fee 0x1a9c5318d1282c7 0xc2422386550bf6 0x4e4546836f09b2)))))) (q (q (q (q (q (w 0xa6c37286651442 0x18fc55d86cf053e 0x1ec447082c30f26 0x235c0d881af1342) (w 0x1341378883107a 0x226c08087f70682 0xd840ed81fe85df 0xbf61368c9f19f2)) (q (w 0xb0c5fd8b210649 0x1b7436086cd11c2 0xbbc3ea830d06de 0x4043fb83411106) (w 0x179a177c1631136 0xbf21aec62f0c1e 0xbf61ae8635148a 0x18e430386111909))) (q (q (w 0x192446a88df05fa 0x238c45888d90c96 0xbbc0b181010d32 0x58e16186ce8203) (w 0x2382177c1b30099 0x1cdc33282fd94b6 0x268446a8a8d0a8e 0xefc20c89971376)) (q (w 0x138445888d90bd2 0x88c04c828886bb 0x199415183250f62 0x2384161863f0f26) (w 0x26841478aec8d87 0x251c30d47098a36 0x16c42de8c9f0b02 0x147450383bf0c5a)))) (q (q (q (w 0xc3438488d91162 0x40444181a90faa 0x2c6c34c88e3009a 0x238c28d89a111aa) (w 0x1c2608084e10d32 0x26840b282ad1a3d 0x1fdc46a810109c2 0x3494147889b0e12)) (q (w 0x13844d088d502ca 0x226c38487f70202 0x2fbc36e4165851e 0xa3c0b2850517d6) (w 0x1fdc080869911c6 0x25220b2c89b0e12 0x16c42de8c9f19f2 0x220c36188df06ba))) (q (q (w 0x1384026869911c6 0x59444d83410202 0x1c243fb88d51342 0x1b7436682fc86bb) (w 0x237c151837105fb 0xd0445888d90312 0xbbc54687b10fee 0xd744cb85050a26)) (q (w 0x22c446c870902ca 0x1a6447188831136 0xbf41b541658202 0xd0414787d5061a) (w 0x1fdc54681890362 0x146c4cb85050a26 0x192c32488d511be 0x226c45888d902ca))))) (q (q (q (q (w 0x13434c88e31106 0x1a5456d404d8202 0x2502080c5470e6e 0x7d452c416589d2) (w 0x22c08a819e85df 0x198c0a5814f0c9a 0x1e4c5c886a910ee 0xc2429742fd8a5e)) (q (w 0xa5c5b842fd85fa 0x268417e88d486bb 0x220c41e88d7115e 0x238c1a1864510d2) (w 0xa5415442fd9032 0x20643228b711aa6 0x226c17e886911c6 0x15fa154c9a3009a))) (q (q (w 0x942b984150842 0xc146888273023e 0x23841618a5b17fa 0x21dc32e86750ea2) (w 0xa4c1488309061a 0x20f446b8b7106de 0x1c040f881930686 0x199436586e512a6)) (q (w 0x19143cc87870c7e 0x47e46d8b71052e 0x15c42ba83b30afd 0xb0468886ce85fb) (w 0x238a33ac63f0d96 0x226c4d088d5023e 0xaa402688691106 0x1a6614a8d46823f)))) (q (q (q (w 0x15d2354c6af0f09 0x196439d8559081e 0x1b0439e8303003a 0x1b7411582c30582) (w 0x1e143548c01133e 0x7c41a1864508e2 0x262410b83248583 0x1f5210bc2770d62)) (q (w 0xb04207c30d0362 0x161c471883d115e 0xb0644188db0d32 0x236a10bc343042d) (w 0x1a6410b847183e2 0x47c16088dd045a 0x13443488830552 0xc1208fc89b11c6))) (q (q (w 0x34e210bc27d032a 0xb0632a82a98296 0x18a2354c10f1aa1 0x8b453346b189ce) (w 0x15dc62f88de8d87 0x9ec2b9828f052e 0x75432c801d004a 0xc1446e822b044a)) (q (w 0x238416186c3064a 0x1e1c5ff830b0612 0x262437286b70d96 0x2aec31f87990cea) (w 0x268441e88d7115e 0x220c0f888d50c96 0x47c02688691136 0xdb6138836c8ceb))))))) (q (q (q (q (q (q (w 0x1b362fb8d610bf5 0x197434f87830aae 0xc2c18487098caa 0x1cdc1b682fe8e6f) (w 0x1b943658325044a 0x2aec31f89891442 0x235c47082c30d86 0x21a4441889b107a)) (q (w 0x268408f861d009a 0xdb633a88d50c96 0x346423784731309 0x3242fc85fd0c0a) (w 0x8ac18f801d0cb2 0x197413b827b0f06 0xc14185836503aa 0x1b2c47082c317f6))) (q (q (w 0x2aec31f8a210d6e 0x20f446b88af03e2 0x235432589a10c3a 0xd0419e833f0676) (w 0x220c44d836d11b6 0x47e08f804d10d2 0x22e04580850cb1 0x17a21b6c22504ed)) (q (w 0x6e43d846058b62 0x146c31d4675852a 0x1cf667d88188e6f 0x20644d189550341) (w 0x89435486548343 0x22bc56081a10456 0x2444d1883d11ae 0x65c51b41a19032)))) (q (q (q (w 0x19d44d34197961a 0x6dc3ea8cfb12ae 0x20640cb83410fee 0x27320cbc8830586) (w 0x19d61618d4308e2 0x4fc3d881b90fed 0x33ec55189b300fe 0x34ea3b8c8830586)) (q (w 0x18f43b886750682 0x65e4418819032e 0x220c47082c30341 0x7520d0c8191a86) (w 0x43c13b808b044a 0x198c0cd819d05f2 0x296c36986d5133a 0x68431e836706d2))) (q (q (w 0xc2418687d51a86 0x206447081970616 0x226c41e88d7115e 0x47c02688691106) (w 0x6860d687f6832f 0x11c45fd42258682 0x1a641b586dd0d82 0x103c112888310d2)) (q (w 0x220c44d819711c2 0x14ba026c11f009a 0xab42f4411f8c96 0x8962c18692832f) (w 0xd9e34e871b094d 0xda6130826b0b35 0x17a42f585bf13f1 0xbce21c82f2881f))))) (q (q (q (q (w 0xabc3494471881e 0x139c29644a78562 0xbac17486368a5f 0x16fe2aa85fa85d7) (w 0x4da33acbed176d 0x20c3d840438086 0x1b065a185ae8d33 0x14b2369c3ed0b5d)) (q (w 0x1e0c366471b89c2 0x2aec3aa85928ee3 0x1d4417e478b8aaa 0x1f5244dc65d1097) (w 0x6a43ea49478376 0x20c13c49498fee 0xb2e35f82ca92ab 0x310a35fc0811661))) (q (q (w 0x2cbc18049698472 0xce413183629303 0x1a040ad49838666 0x160c44846538ca6) (w 0xdf424a4681973e 0xa2c1a8498586f2 0xa3c03b81e704ea 0x72406582ca930f)) (q (w 0xc2c14f83728597 0xd5636c8354933f 0x28c236cc497026d 0xc2432a49a78746) (w 0x21c04686529367 0x127421089bc9387 0xf2402449cd873e 0x10a421387be8793)))) (q (q (q (w 0x199c36e8a0c93f3 0x1eac18687a09453 0x29260488810946f 0x292e67d810d0f8d) (w 0x33a2533c2970f25 0x1ef2546c1e5001a 0x251254bc7bf0b62 0x30d2551c1f10746)) (q (w 0x13ec4ca4acf9222 0x1f02576c49d0932 0x20c5124af78106 0xd646584b0d852a) (w 0x1ac2ca8b4c9637 0x34c24180f89643 0x1f0c27387b281a7 0x120e407882a81f3))) (q (q (w 0x203e402834f124d 0x2d0e402814111dd 0x25d62968975129d 0x2f525a6c64d0ebd) (w 0x13dc3794b799aae 0x192c46a4b7b89f6 0x2e6e0a98ab49723 0x20560f888151835)) (q (w 0x2f825dbc35f1961 0x4644424bef877e 0x5343744c0191a6 0x31fe3318bd4986b) (w 0x25044eb83e90991 0x203a64fc4e51576 0x34ba658c36f129e 0x4467e4ce995ca)))))) (q (q (q (q (q (w 0x54c43e4cfd800e 0x48633b81209a23 0x299a33bc2df0c4d 0xf3c2634a678c92) (w 0x7c44d443cf8992 0x3c009872e9353 0x346602886589a27 0x1d2a68dc3090cb9)) (q (w 0x347e00680070022 0x30b2692c5110c75 0x231c4ca4d398c96 0x310a69dc8551216) (w 0x19626a0c5e704da 0x2cc26a1c15502ae 0x138426e4d4793b6 0x354e22384dc9aa3))) (q (q (w 0x132a6abc44b0dd1 0x2a321ecc15107b2 0x358610e8d5f84c2 0x247a6b3c1f11931) (w 0x20aa6b4c8a9045a 0x1e8a6b5c8ad12c2 0x210a6b6c7ad027e 0x35be008800d000e)) (q (w 0x35ba6b8c3a31231 0x32ac64e4d6f91d2 0x1ee467e4cab8852 0x249c27e880499fb) (w 0x35d6296890c9ae7 0x35de3f3849f11c5 0x35e6404809117a9 0xcd26bdc49f0fbd)))) (q (q (q (w 0x1c843f74d7d82ba 0x16c41234d7f833a 0xccc58b8bac848f 0x2eb60b48511087a) (w 0x23ca6b5cd6b11e5 0x24926c0c8ad02a6 0x11fc3064d83884e 0x183621487c088ff)) (q (w 0x10b421884a30de5 0x361e122859c9b0b 0x340f280071971 0x362621388269973) (w 0x29ca6c5c1411139 0x16843124d8d8866 0x347e3ff8d1e9b1f 0xe5c1ee850f1485))) (q (q (w 0x326c27e8c9c87bb 0x1f8c24f88de8a1f 0x3646242839a9937 0x34a025c21f0095) (w 0x71468a40d385e2 0x306e29b8c1a85e3 0x35525c1c6491705 0x14d41ec45298a52)) (q (w 0x36606d80d887b3 0x253a06dc53b12b1 0x15842be45358c92 0x253e23a8b288afb) (w 0x32ea4acc1c716ed 0x158c5924b29838e 0x14e629c8c28964b 0x6225a2c5631689))))) (q (q (q (q (w 0x158c2d641898726 0x1b062b186c08b5b 0x3472285ca6b0a15 0x7240764b778a62) (w 0x103e0f0840e81db 0x25d2238c1e108e1 0x14ec60e49758c96 0x2a8e29b8aa28a77)) (q (w 0x1b825d6c35b1759 0x190c35846e18c8e 0x1fbe29987ee8d63 0x1de20c4c38b0311) (w 0xabc23845318a62 0xf765a983dc88e3 0x33921e7c533079d 0x10a420945338a66))) (q (q (w 0x30762148c1a8ef3 0x118423b839716fd 0x13a43d144779526 0x9945464b7f8f66) (w 0x32ee2d088fa9853 0x306a2f6c5770bd9 0x5244044ce58dfe 0x2dac1d188ea9a2b)) (q (w 0x5e45354d1d8926 0x355604187c282f3 0x22ba6c9c42b1835 0x9b42e44985930a) (w 0x20040a488ea84db 0x9045ba8c3e9b2b 0x2a5609f8a9496eb 0x26c21e2c3c50091)))) (q (q (q (w 0x1f0c3f38ca70102 0x1f0a6cbc8e31056 0xc9a6ccc82b0102 0x36761a28d9b827e) (w 0x289a6cfc7270fdd 0x141426a4da183ce 0x369611c8a8c9b47 0x9da6d3c4271835)) (q (w 0x3cc09b4da9852e 0x36ae04c81c081e7 0x1f8a357c6af06e1 0x13a42964dad835e) (w 0x34c61218d309b5f 0x2c426d8c51109b1 0x7468c4b118676 0xb546644d1983aa))) (q (q (w 0x327c367843108d2 0x594294836f1532 0xd042748d390292 0x254c39386670dba) (w 0x19de33b836e8a53 0x17ea664cc2705c9 0x16fa6d9c1c90396 0xfe41f145bf88a2)) (q (w 0x28f4131824687c7 0x7460e88b5c9b6b 0x32946adc6331ab5 0xb9e1738bb29b6f) (w 0x2efa5d9c2e906c1 0x11546ab4db98aaa 0x36ee29b804c9aaf 0x36924a7c94f08c1)))))))))) (q (q (q (q (w 0x3696145828d0432 0x2b4a6dec9970aa1 0xf2a569c00b02ee 0x5b45c64047808e) (w 0xe5c1fd8a42971b 0x253e4a789a09b7f 0x17926e0c2410565 0x17a26e1c5690ad6)) (q (w 0x7c46d44dc58752 0x1cf6525873c9b8f 0x1d24cac5a51329 0x30340d3405b80b6) (w 0x193e151864e9b93 0x1fda6e5c53711c5 0xfcc0504dcd8a6e 0xa8c5774dcf81c6))) (q (q (w 0x37461a78a6e95df 0x29bc54585811555 0x372c50d84e1150a 0x1341208a8894df) (w 0x16641118537161a 0x26fc315859f14de 0xd3c186836f0dbe 0x2a1c6e5882d14f6)) (q (w 0x28cc50d8a831b9a 0x138466f899b0a0a 0x6cc0d881ad0c7a 0x164229bc9a11346) (w 0x18d43a98dcb0b42 0xdbc3088a8b0dba 0xa0419d82230bd2 0x302452f83330672)))) (q (w 0x36fc1e6846101c6 0x36ec0b984db09b2 0x12cc1868acd150a 0x2a0c4168cdf0956) (w 0x14dc2a88a1b1336 0x26844d181b10c7a 0xa6f 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(13,479173073410974460017327329520702634205198),(22,96768768532615),(26,13356040359),(28,16617053857904989653505839888341221385),(29,3122240455364105195389349438561857214248787978),(33,65289410679054060817121425),(35,4706053881015717925517962442309766),(37,128103306305670),(38,1523798),(45,774704908217745549),(48,7158129430352400441490),(51,1139543208419901470),(52,8634067138824709439682),(55,16616688715103144019930474951534026758),(56,13651113095330943262770),(57,47193029763942231168648880212066566154),(69,122406174417886809864421391),(86,1139543212648267957),(97,9335137983717805637662),(103,916177787583101432530488442964),(105,134700644655253),(108,103366643605651),(109,216198623187427350),(112,14832787611),(116,3166841946425577600608726120151796729356886022),(117,123615100178952994481725446),(118,2028404386284037923462673126735878),(121,65288783476244755810246792),(124,9298140877039728304144),(128,316941969976585266137321914385),(132,111225898279994891748900881),(143,53330340937759),(144,118477903405421912725274630),(151,25942769225122153660684405521167855167062856146970),(157,235852828254300),(176,707150362641645626),(177,38689869402176441069002778),(178,4722803383716654219293),(179,1134987379708313724),(188,986395533261389980),(196,1085492869622997168),(203,1085497266528444561),(208,123705729138716),(223,2810159),(225,80273610948643),(230,873790146729820294),(231,873792345753075846),(232,5132029044302060292531397067882630),(233,124804368777350),(234,14905419600110310195234),(235,7158151948349799022735),(242,107214464712872),(245,2089335797133173826439968242941962),(251,10846928735012546469894),(252,10847144907794660253702),(254,11678318759),(255,11275657350),(256,11678310534),(267,6288294709540321106910483858055195),(274,1085495615381930070),(281,10994520702001000833034),(282,10994736874783114616842),(283,10994736881380184383498),(285,1085496717980590253),(291,76473450479738993033724076),(292,1053944579064430763),(293,1053937981860438154),(294,1053944578930204810),(295,1053944579064422538),(310,76171182140359338062487722),(340,117570471193471488694116358),(348,8892357587952331268290),(352,16616688732437931716369072554770653190),(356,1378133375638200343),(357,282270278373146871828672757766),(359,12483723443),(360,12081062034),(364,112443752373284640605765714),(366,648596970684858415),(370,1135011021960085660),(371,139102986346675),(373,139104060121269),(375,17115838912021634390165928339338182674),(376,1819518574713471015),(377,8892357580805304238225),(382,108816532138533191453835302),(400,7505387856700126030729720984199195),(406,851278747542053002),(424,11677712430),(425,38689094467781960478670865),(426,2515266397298923014271456770277404),(430,563012082136997935),(435,247614909629780805311978291224),(436,129206173704365),(438,11142099159290017587238),(448,1638599),(452,14794739153262386675778),(468,1135037413930541228),(469,1630342),(477,76473265980763713637466300),(478,132506990485703),(479,132506990485680),(482,8892123369431062618246),(483,1139543212648243401),(484,1049431081818857606),(487,7017998479299053705291418459914246),(492,12765628834200420605963),(493,3813882065300745560858799776979027927192846367),(494,1135036313882026189),(495,9335137989768072790221),(497,121510666264714),(498,128656552321162),(505,1058448728716075162),(519,8892285521011236274349),(539,8412728724089973784721),(542,990912328639144093),(548,2028466291749516060052333485178886),(556,12470404365078758055954),(557,12470512453668838203410),(559,14631469267),(560,14228807826),(561,14631461010),(562,1080994218401956012),(568,1085484071449370769),(571,1053962719663898762),(574,139104060383445),(575,138554908582068),(577,9298140884736309698590),(595,1085466478122246230),(598,8412728726838417309849),(599,1026940025743884441),(601,1026944424662892738),(615,810742502202261534),(645,8412701696994047139994),(647,9297861653862831333457),(650,8412728729037172129949),(652,68917073725758914401157277),(654,9335079443521531822237),(655,1139540462862213293),(656,1508763056686776390),(657,1135030266232520860),(658,1139539913039519898),(660,21269940092461194381818278452522139677),(661,12618009843415447429145),(662,193521630584924),(663,1585335795895246939),(664,34760233285634986286137366),(665,576510784042164241),(666,175929444204591),(667,1704031),(668,3209985700644520189966),(669,70371898548246),(673,12618090917005437370455),(683,194620672491619),(684,194621209395299),(685,1139544862318485692),(702,31738066224962816010682402),(703,1621357445551554600),(708,517286689427102108695301729244003095109658),(725,13429734148749316948012),(726,307042076882487431396084695084),(727,13429788193594314162220),(732,1139539913509036205),(735,111829881547431942942285874),(736,1139531665762648237),(737,1135039063399416012),(738,122407687177019236001398790),(739,175930249535536),(740,9298240006267967209642),(758,1085497266528452713),(760,940873120095320660024565923891),(769,35365286459720864111280180),(770,1139543212648169648),(774,79172488405073),(779,35063091988392191936053318),(786,4722929496601989464156),(799,28992077918),(800,4612194984015461482513),(806,14351864145614343323654),(807,37783101309053563100954641),(808,14499438098204019736582),(809,1825580289944514897476308764278790),(810,14315123789751604543522),(811,2312442300355490579888528234397714),(812,14942159955973048975366),(813,15089733908562725388294),(814,15089887040847405711394),(815,1896046233139953702),(816,3481969),(817,3514655),(818,3547451),(819,27717009502),(820,3318025),(821,3350793),(824,3547409),(826,8633913992795529773222),(827,114859759356126424738529333),(828,3350807),(830,3547417),(831,3186971),(832,1049437680767467574),(833,3318043),(835,3514653),(836,3547421),(837,3383583),(841,98967590600790),(842,3547423),(843,14499591230488700059682),(844,79170608947215),(845,14794739135668052885538),(846,14499591248083033849922),(847,3187043),(848,114852675792881974466011165),(849,3186983),(851,3186987),(852,117570471175457090184601610),(854,1630397080600928354),(855,4722636725238720970790),(856,14020088509750865256508),(857,4722789847075960176654),(858,28412708573288342992797710),(859,3547439),(861,2271877479334687806636249575604240),(863,1288077325875011601),(864,307042983687456028022492430370),(865,38689574254271261716135983),(866,986391134678106271),(869,3547447),(870,112443752373284640605503538),(871,4722789854223926706202),(873,13429788193594314154028),(875,87421510336535),(876,6789090952341407989849),(877,80273610948709),(880,794833976715789493585845026864),(882,3547457),(883,72846451646456524242100418),(884,2028448957264014187361744988487686),(885,14647165200672710262850),(886,3285353),(887,3318099),(888,14942313105852063088706),(889,15052993570294320398402),(890,454634856505791657618867499522093308493890),(891,1044958823440687288),(892,3383631),(895,3481935),(896,3514703),(898,4722884453457749278807),(900,503638508409663170661393010583121042931746),(901,12507189738243388162054),(902,3383639),(904,3449175),(906,3514711),(909,193528878473313),(910,711649014735487006),(911,3383643),(912,2842911),(915,3514715),(917,2515266406971510306941989988876316),(919,80273610948710),(921,3514721),(922,80273610948722),(923,1139540463197847709),(924,1080944184179867760),(926,86871619592215),(928,4612194984016132948048),(929,3481959),(933,702641815480746012),(934,1053922586415644778),(937,3383659),(938,3416427),(940,2974043),(947,130307833077937),(949,990912325216264334),(950,1135030266030686301),(951,134702725243050),(952,123324084749816303177859122),(953,2353044272575195376354240345006122),(954,35063092006408789468790858),(956,12322861942083848118286),(962,1441220604195176496),(963,3449191),(964,1288077325875011610),(965,38689869460746878073782314),(967,4722888963654916227154),(968,4722789854223926640666),(969,70375052902448),(970,132502963200105),(971,13355929156955920621615),(972,28186771550),(973,28455207006),(974,136128400889713847613745612530154444308486),(975,68725987041368),(979,1544791853705740358),(980,104575551798932480008347677),(997,684627416971264024),(998,2150183023526277184971203076702218),(1014,38688983926947801253593119),(1015,1558304301117038618),(1030,12322906983029065572432),(1031,1135039057962598461),(1034,255044061059643067450268180494),(1047,1058448728715903115),(1049,80273610948662),(1051,837749804301860922),(1053,2842959),(1055,14315123807345938333762),(1057,981864992377716826),(1059,1008886590141939808),(1061,123323641973908741550309414),(1063,1026919683100868776),(1065,8301953677456122576942),(1067,1558304301049856026),(1069,1441222253462618141),(1071,1135006073687965820),(1073,12618090908207934595091),(1075,5866501515736890392592),(1077,596757225045801650684908077250),(1078,53332287078425),(1079,139104597278893),(1080,5866744739803985289270),(1081,123615100291544634567647238),(1082,1711543788650594357),(1083,14315123789751940145186),(1085,122407096840658888262115334),(1101,59485224696296469153607600217912557602),(1118,576519582350270546),(1173,13429788191944845393964),(1174,131953073455153),(1175,12322934004627232448586),(1176,1026942225639678146),(1177,2629919),(1178,68725785362461),(1179,157788509012016),(1180,1288079525166702614),(1181,10551960978765486702617),(1182,1585320401054597151),(1183,2892063),(1184,576514084926357584),(1185,576514084926324816),(1186,38689869460746878073749542),(1187,123704789614616),(1188,87416945999896),(1189,1058448728514674830),(1190,11142297321521979711530),(1191,1080979918844723295),(1192,8855419025868775497821),(1193,28723642462),(1194,1360113478899417105),(1195,4722789852024635015190),(1196,247605539200129040543652315146),(1197,1080949679992578107),(1198,15839617219),(1199,12987016787982040104977),(1200,1288079525166702606),(1201,11142315338119512449038),(1202,1085489020191482032),(1203,139104596893867),(1204,623994626214584604382704558251),(1205,1139543212648366288),(1206,1139543212648317130),(1207,1139513522008596634),(1208,80273610948694),(1209,5866722219609307922478),(1210,508960090381287471),(1211,1441222253462593561),(1212,1099005867528224921),(1213,123155906568222),(1214,436900844592824345),(1215,3449143),(1216,93698687838109396166205462),(1217,9298001285247925452954),(1218,188022797131798),(1219,51680335159311),(1220,3416379),(1221,2580767),(1222,123157785616442),(1223,16913268865),(1224,138549002444929),(1225,123159933100122),(1226,153825742750172195953045889649568328777762),(1227,9335079445721964413122),(1228,34760011924705551143452694),(1229,1785951),(1230,3481903),(1231,1441222253194059793),(1232,1835103),(1233,1294431),(1234,14765744323),(1235,13208332681419566800943),(1236,13208337187767973240879),(1237,1292563883072208918),(1238,16980418780),(1239,2810143),(1240,3247018808625449869326),(1241,117269494108169190139822114),(1242,38689426680315922522431502),(1243,59822521190289023908253565546727628872),(1244,2810191),(1245,9335079443522806939842),(1246,38689205292383034577305622),(1247,3416445),(1248,16980418748),(1249,1825580289944514910987658006249487),(1250,986391133402873998),(1251,842260551895662682),(1252,842269348257251467),(1253,72846451542859436610936974),(1254,576514084456439830),(1255,4722636725238720937998),(1256,12987084341976316436560),(1257,2892111),(1258,68010231755542662560481310),(1259,3416411),(1260,2842967),(1261,2744607),(1262,360326455177199633),(1263,34760454700612563551961138),(1264,1053937981860438171),(1265,284757644907386598719949946918),(1266,139104060137653),(1267,594258975559351364665055821838),(1268,14905419600110645796898),(1269,8633918497494601515146),(1270,1139544861982859477),(1271,981847947531182163),(1272,119853613244499),(1273,138548934582331),(1274,102265051201597),(1275,102265051299901),(1276,131951059804241),(1277,8633787858466026315806),(1278,1053929181136314398),(1279,8634085096041432768608),(1280,8265123215508995563547),(1281,837756402579324955),(1282,576512431430483982),(1283,132505715417264),(1284,6510313560),(1285,11585037196439035699226),(1286,1441222253261217809),(1287,3449203),(1288,833263249520951440),(1289,16443400338),(1290,119852807610407),(1291,1135037413930401964),(1292,102816753819802),(1294,2028404384168011861222355525255174),(1295,2170465435547780508135207559380998),(1296,3416435),(1297,131955691233424),(1298,4722636725238720970766),(1299,8633913992245169733770),(1300,576512433108410385),(1301,9298167940976341516444),(1302,96218677174414),(1303,990912328639144095),(1304,13208332681418425950255),(1305,227),(1306,129207784136843),(1307,83572547854352),(1308,8892393616199057277072),(1309,129207784038539),(1310,1139543212648317098),(1311,139104060407925),(1312,1058448728581857422),(1313,120960977633482),(1314,1139544862318485724),(1315,13651108582383788974135),(1316,86865042857999),(1317,711652309847171095),(1318,990912328639144083),(1319,3481963),(1320,139104060407989),(1321,1139531663749259406),(1322,103915594293390),(1323,96218677321870),(1324,247615514018863101733507317766),(1325,11585073225236054728730),(1326,19109924334234076596652248870003597359),(1327,1053958323832209555),(1328,986403780672577695),(1329,7181459542),(1330,139102986403949),(1331,62128715694127),(1332,132505110683753),(1333,14698438810),(1334,130306826453197),(1336,131951059410991),(1337,13577366650333239574576),(1338,68917073748282960992862402),(1339,13208386729563971436582),(1340,12765628834750780399645),(1341,8412728729038447247554),(1342,1914089222441615402),(1343,1914056233065988110),(1344,8412701700842472407194),(1347,9664454672),(1350,1026919682631098536),(1351,13577366650333239771233),(1352,1139544861244612796),(1353,1053962723422060682),(1354,10551929455767118389273),(1355,9335119933581074186256),(1356,576514084926357592),(1357,4722789871818260496410),(1358,34760417753075723381850126),(1359,563003285842837578),(1360,10551947485560401289245),(1361,38689869460746877603864623),(1362,175930249510941),(1363,986391685037965471),(1364,13356005721448725102666),(1365,76171219020335037466517712),(1366,10551960980964509982742),(1367,287236849347507371761057022026),(1368,1139539913509396685),(1369,102816082509963),(1370,576512431430516758),(1371,576512431430483985),(1372,1657386792527921249),(1373,27918336094),(1374,4722929486155689426973),(1375,34760417753075723381850138),(1376,4722789853673566847002),(1377,2150183021712667094620374800023562),(1378,1139544862318100653),(1379,9298244509318241714380),(1380,130307229155533),(1381,71637267540893067799756994),(1382,129207717552333),(1383,98967590600818),(1384,891425031278863905493223014470),(1385,120410080764043),(1386,11437373169657520209951),(1387,1139543212648251593),(1388,8670987639222433071242),(1389,157232243359761),(1390,1441222253194117145),(1391,9335151511563212128460),(1392,846779546229530781),(1393,1012721393541574235948121702410),(1394,15089999657227509891106),(1395,2028456387322249135360833805762570),(1396,12765709907790410276893),(1397,1053937981860438159),(1398,136129065544308750253478729796626371854365),(1399,1657395039200706577),(1400,981886983818403975),(1401,10551947485558790660121),(1402,792729753027199111),(1403,79172487995407),(1404,9335156008563756302530),(1405,3039567),(1406,1508769654561849426),(1407,12322888963682014994439),(1408,12618090910408166268998),(1409,626470204061682465020520759490),(1410,32342566118351713927315536),(1411,238052857839672),(1412,2941275),(1413,264950604278852041718247383122),(1414,576493740806717457),(1415,132505111232621),(1416,175934545535104),(1417,76473265980769211464089794),(1418,129207784521837),(1419,1139531116543705242),(1420,1139544860908806301),(1421,1139543211641364653),(1422,127557845844085),(1423,8707709930654252056605),(1424,15906463915),(1425,13318846477486608433158),(1426,277331515939597768003812868140),(1427,34760602292582301121052759),(1428,247606446115881703097323814922),(1429,990912328102273183),(1430,15089945614031377539106),(1431,103366642786331),(1432,1288077325875011598),(1433,120960977616923),(1434,139104060408021),(1435,120960976576587),(1436,1288114711418036255),(1437,128457260727661745998151750),(1438,1062978719844114637),(1439,76473450479740094625972418),(1440,579424855274829802577048699074),(1441,8855419025868774957083),(1442,277331515939561726010775109666),(1443,12619077197077225750535),(1444,1504253958830006342),(1445,8296332500252484392701897606357010),(1446,13466420430076284846086),(1447,990912328638914717),(1448,576522881220722776),(1449,1085496717980950733),(1450,193521630584920),(1451,1630361895557636173),(1452,13318999609771288756258),(1453,1058466873409495179),(1454,76473192009122789901680778),(1455,132506990739537),(1456,1441222257891827768),(1457,12685041810),(1458,842271548018737298),(1459,102815746965650),(1460,226507985715248),(1461,12618090910408166268950),(1462,175933739761724),(1463,139102986395829),(1464,68725785452592),(1465,1053958875198742702),(1466,76171182131326297667141807),(1467,12323478933584403365902),(1468,3948017612969421807630),(1469,123314123386407213708361757),(1470,120960977158219),(1471,8043483056850581823504),(1472,1053963273782329548),(1473,202317723664401),(1474,1139544862318362829),(1475,103366643843242),(1476,120960977633355),(1477,10551947485560669921311),(1478,990912328840241299),(1479,1666466560019677234),(1480,15033442390),(1481,1504264404458881038),(1482,27808651550416138681237526),(1483,11437373169657520111641),(1484,8412728727938801418434),(1485,4722789871266356781078),(1486,102816485294234),(1487,98967590600758),(1488,9335151512112900833489),(1489,1135035757280059467),(1490,139104060408025),(1491,28411823044005510452027406),(1492,2974031),(1493,1085463728873414798),(1494,139102919286941),(1495,1058449279075868826),(1496,986375739837407374),(1497,851282596570955932),(1498,120960977551507),(1499,1139543211641249949),(1500,1085463728604979342),(1501,120411087610010),(1502,66196437098682903925309578),(1503,1630361895557619754),(1504,1544793502637580330),(1505,842260551895662646),(1506,1058470171877130378),(1507,1085486820698218641),(1508,29922832695026112912244742),(1509,139102986313901),(1510,15637733510),(1511,103366643761299),(1512,1085497266528559277),(1513,8634085116382599127127),(1514,1288079523287638030),(1515,76472970792326687394119834),(1516,1008889887065841751),(1517,16443138194),(1518,1950085030084952078),(1519,896344759033901351275193958474),(1520,1008921229120831632),(1521,873796744135131270),(1522,16616688737389691836617105506075492358),(1523,1441214006856900633),(1524,7158124910807975280774),(1525,1441222253462552605),(1526,96768768655499),(1527,72846488503905427805044880),(1528,111829918476942290041921591),(1529,11031603344631304355874),(1530,1612416766616289318),(1531,1878064824006098994),(1532,4722789847626051567654),(1533,11437499272096421175334),(1534,563001634427650090),(1535,175928370495544),(1536,119852807479319),(1537,76171182131347188388020378),(1538,8892344068353730928655),(1539,986404880183935122),(1540,986404327542382734),(1541,1139531115805270173),(1542,10201784459),(1543,14832787602),(1544,123151745146919),(1545,8634058074443668545626),(1546,132506990543049),(1547,129207784546474),(1548,86871082655759),(1549,1504258906229702670),(1550,12322888965331752198158),(1551,1008885488952279121),(1552,1008892086827352125),(1553,1058469622188712090),(1554,8855274911783164182555),(1555,1085496717980573866),(1556,1067478468093370536),(1557,138554572284028),(1558,576512433309745181),(1559,100954160879431757823819790),(1560,1080994218401956011),(1561,163425616307353245215308726278),(1562,136128068440738034159215693611858126782470),(1563,8412526042313250930856),(1564,1062963873080803382),(1565,1062946274518941713),(1566,1562800753113382926),(1567,7158183480145401471146),(1568,86867257647134),(1569,9298244509318241452204),(1570,842260551761551502),(1571,986399381686542483),(1572,102816753819818),(1573,101716571013289),(1574,1139513522142945450),(1575,480374841093338395980164317318),(1576,788217356300238983),(1577,842269349196808334),(1578,1135026963334570077),(1579,68725986533393),(1580,123159598211216),(1581,72846340947976033335263408),(1582,6936466715207572832285),(1583,1139543212648366256),(1584,626470506219350395132896100528),(1585,1504261105521393734),(1586,100953939437436430279163918),(1587,833262699832221838),(1588,986391685037899935),(1589,842272097774551186),(1590,63229100056630),(1591,9335151511563211866284),(1592,8670987648018593210506),(1593,1058470170803527855),(1594,788223404620783751),(1595,14563418204),(1596,891425031278863905493223137352),(1597,1053944579802652841),(1598,8892141388778314014750),(1599,1932094270001618958),(1600,18777373921608059924081185396179214370),(1601,344405803023438913179362321014186560528542),(1602,72846193360509896266252482),(1603,1135039612953428137),(1604,1020139063865796266407922106416),(1605,131947905556534),(1606,716156463526002742),(1607,76473265944722270892425372),(1608,1053963273782313164),(1609,1062978719844090060),(1610,596757225045819665082477830289),(1611,120406858768467),(1612,13208386729564038815782),(1613,1080947480969617497),(1614,702640713217220636),(1615,4722803383716654194714),(1616,96768767614991),(1617,59487841451501625295229686656497401895),(1618,16175112368),(1619,138546787311687),(1620,6494042135150621491334),(1621,8043483056850581823569),(1622,4624869764775942602002249773301894),(1623,12618581872587074895894),(1624,96723363809133164656787503),(1625,13651113095330339184727),(1626,1139540463198101692),(1627,1062978719843836079),(1628,1026919682631073959),(1629,8634085101539662078048),(1630,247610677466957843638193053736),(1631,134154915610729),(1632,8634089657373004750986),(1633,8670843516337842946223),(1634,990912328102273181),(1635,1630362445917413418),(1636,623994626251451072032072351900),(1637,8670987630975357599883),(1638,9298240006267967250602),(1639,34760565385583354886971479),(1640,120410617364555),(1641,66195846802871445708161179),(1642,1612345298024849446),(1643,11437499272096421175318),(1644,1139513522210095258),(1645,986391133402144811),(1646,14832771167),(1648,810742502202212376),(1649,1053941280395296874),(1650,1914086472320417806),(1651,846779546028318867),(1652,2535548817784198423396314847182882),(1653,981870484633411611),(1654,277330306792417224490123542568),(1655,1008926170479853643),(1656,83566574952471),(1657,1053944571010342955),(1658,67707889381477186628796509),(1659,1008905284121591904),(1660,70729023428980979902242951),(1661,10200801303),(1662,810742502202146832),(1663,98967590600806),(1664,4612194984015730294826),(1665,11437373169657520111647),(1666,3367548648892260790728930442054176270729756678),(1667,86441664356074460052430873),(1668,1008893184392421391),(1669,1441222257086529583),(1670,1441222253529718809),(1671,11437247068317056942099),(1672,837719562094108699),(1673,13087326310),(1674,9297861642867312123931),(1675,134705208270977),(1676,16616688715104353277841031299877453839),(1677,123616354661145993307029538),(1678,103371200875432571902287894),(1679,810742502202245148),(1680,1085463728873529489),(1681,711616023278788623),(1682,1139540462795194525),(1683,122408351372412926619615298),(1684,71636012991137276994363562),(1685,1630397080600928330),(1686,747805852612901954708832616486),(1687,123315045737123898500644930),(1688,1058470171944280203),(1689,10847144907794660253719),(1690,1914089222441812010),(1691,1914123857125269602),(1692,436900844861259805),(1693,594245071879327059109264850984),(1694,1085466478122491990),(1695,1085496717511073962),(1696,9298244509318241558704),(1697,122407096840672632358789126),(1698,87421241901083),(1699,1508753707616165902),(1700,96768768655375),(1701,96216797290539),(1702,20771215915288153484462606280588328994),(1703,792729753094307879),(1704,986403780672307293),(1705,990912328102002771),(1706,1134986279256449039),(1707,19109680895795185690677187267669344262),(1708,32342160285445503448203281),(1709,626470506071744914045481230512),(1710,15637733519),(1711,1026919682966642856),(1712,1049464069583937707),(1713,10884029392041627942946),(1714,1099010814726447257),(1715,108203104088588605979025455),(1716,8855491099955487432747),(1717,86447494243346119557873678),(1718,6862891436128740794384),(1719,981883686357368922),(1720,131948912238663),(1721,9298239962829606887517),(1722,1585399025598472284),(1723,1134990677303369817),(1724,86447493964088853303517215),(1725,684603224963620951),(1726,846779545692659869),(1727,32342234076958383396831246),(1728,9298140900131283918875),(1729,131949046538321),(1730,1010193227901060130431339872281),(1731,1058470170803527819),(1732,1080950778497736734),(1733,8043618117555973234715),(1734,111225787599529899735777297),(1735,38690238436166247341867100),(1736,4949472510447811734961015806771348),(1737,12322934004626560786446),(1738,981870487519322139),(1739,9297870665463286956120),(1740,1134993977180651535),(1741,11584825526706189361181),(1742,11585118260681968443421),(1743,1932103070188789786),(1744,8633913992243559088167),(1745,1139534415481422026),(1746,68915671633582329186009230),(1747,12322934004627232448526),(1748,1360149213027319846),(1749,8264929562378313597071),(1750,1080951331475030040),(1751,1585329197751689245),(1752,1139531116342124698),(1753,203417369329699),(1754,76473450479738993235148974),(1755,76473450416684750496833712),(1756,13355960682153648021546),(1757,1523807),(1758,76472970819351584230146242),(1759,130306893635789),(1760,71031291781874734907850896),(1761,16175112400),(1762,76171219020328988810018988),(1763,11142342383907002245162),(1764,716157013348958347),(1765,16912449631),(1766,10469761052),(1767,4766888724077685306370547600408710),(1768,14020088508102268911645)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577052,get4 s2577052 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577052 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x179410e82611b81 0x238a36fc5e90b32 0x1fdc46e88df1ba2 0x286e66e8536905b) (w 0xe6a327c34f0c9d 0x69a537c90d1192 0xc5c30d4a8380ca 0x78c0ee856d0ad2)) (q (w 0xf946068a82950b 0x26842a684db07ee 0x266c4d181730a6e 0x2a26183861a9507) (w 0x268c0d88a831b75 0x9040504a839342 0xce46648c689517 0x33264d181731506))) (q (q (w 0x88c1208b0d10a5 0x14dc31e843b1992 0x26844d181731846 0x2a2c3b545379506) (w 0x14dc4a78c03000a 0x372c6e68a87069e 0x2d6c26c81ad0366 0x28cc4cd81731436)) (q (w 0x2a0c4d189a11b76 0x18f62d88c928a6f 0x2a0c5098a45129d 0x14dc4d0899b0a0a) (w 0x146e7876a90a7 0x5cc5ad84d910a6 0x2a0c4d181b31b76 0x14dc4d0899b0a0a)))) (q (q (q (w 0x23ca333c6670a6f 0x23ca429c9230fde 0x22f4412494f9a2a 0x54c263499b9036) (w 0xc341a949a18a6e 0x1f443d682a3020a 0xd4e29b81b70372 0x24e649c87211341)) (q (w 0x1aca4d0c53716e1 0x133a359c53703e2 0x17ac2f485830b6a 0x14dc21481009347) (w 0xda41fe89648203 0x14dc4a0496587f2 0x284e65d88fc9283 0x5250dc9d70fdd))) (q (q (w 0x109c4774a838106 0x14dc4d5819a950f 0x2a2e2d883be9357 0x151254cc5371531) (w 0x1e4a5adc5370c96 0x5046ac47938a6e 0x229c3f988130f5a 0x32ee32288f296e3)) (q (w 0x1eaa327c42b0c9d 0x35fa664c7bb03e2 0xaac57a4cdd8a6e 0xcde111833695eb) (w 0x30aa509ca131201 0x8fc0e74c2b8c8a 0xa3c19d8c3e99bf 0x7c44484d1586de))))) (q (q (q (q (w 0x14dc3cc4d599232 0x345668a83728f33 0x2a6a6bfc6670e61 0x36ac0d34a9b8a6e) (w 0x36ee2c185e49b57 0x14dc1e98c3d0989 0x66e29b819a987b 0x123a0cfc537033d)) (q (w 0x14dc2a4448f8a6e 0x151629b85448a93 0x6620cec5370339 0x14dc4af41998a6e) (w 0x132629b84c892bf 0x1312263c537098d 0x14dc2a344c58a6e 0x124e29b84928a8f))) (q (q (w 0x124224ac5370929 0x14dc26544918a6e 0x104e29b84128997 0x104220ac5370829) (w 0x14dc20b44118a6e 0x281629b8a04882f 0x24d24f3c53713cd 0x14dc55649358a6e)) (q (w 0x255e29b8956955b 0x2aea31fc5370c7d 0x14dc4a94abb8a6e 0x1e6e29b879a92a7) (w 0x2d2a557c537155d 0x14dc5604b4b8a6e 0x2ad629b8ab49583 0x2d2257fc53715fd)))) (q (q (q (w 0x14dc37a4b498a6e 0xd4629b83508deb 0x250a617c537185d 0x14dc5fe49438a6e) (w 0x1ea629b87a897fb 0x25123a0c5370e81 0x14dc3c749458a6e 0x25f629b897c8f1f)) (q (w 0x24ea616c5371859 0x14dc632493b8a6e 0x1ad629b86b498cb 0x1b3a312c5370c49) (w 0x14dc68346cf8a6e 0x190629b86409a0f 0x1622680c5371a01 0x14dc36145898a6e))) (q (q (w 0xd7629b835c8d87 0x1b820b2c53702c9 0x14dc3c546e18a6e 0x2fe629b8bf88f17) (w 0x20524dac5371369 0x14dc4c348158a6e 0x327e29b8c9e930f 0x2ada3c8c5370f21)) (q (w 0x14dc69c4ab78a6e 0x2e9e29b8ba69a73 0x58a533c53714cd 0x14dc6c741638a6e) (w 0x347629b8d1c9b1f 0x2af23bcc5370ef1 0x14dc4c24abd8a6e 0x28a629b8a28930b)))))) (q (q (q (q (q (w 0x2e6a5a8c53716a1 0x14dc2944b9b8a6e 0x14de63f89528a53 0x107c03d807d0891) (w 0xe8c1e9880d082e 0x7d40a382ca80fb 0xc0c18087ef0682 0x1b9436589d706d6)) (q (w 0x2e5403e87030df6 0x232c48783d30746 0x224c3f2810d10b2 0x238418383131236) (w 0x2b3c30d87c105a6 0x325414782ab1242 0x201c4b585bd0c5a 0x10ec60a85810312))) (q (q (w 0x146c47883ad0962 0x244428289970a26 0x5044d5407d919a 0x6ec0d988290e7a) (w 0x186c0f883071422 0x18b4478880710f2 0x224c282851b00fa 0x9ac2c084b11236)) (q (w 0x62460a855109c2 0x36f203ec9110962 0x12ca4d5c911119a 0x1f44cb89ab07be) (w 0x24a203ec8cd1222 0x1f603e89ab8c8a 0x23844498d471835 0x6b441480811236)))) (q (q (q (w 0x31fe22087c10832 0xa1c4788223198d 0xa5422383511922 0x1d54388836b092a) (w 0x1c0c37d86fd0dca 0x36941a84cc79242 0x331c60d80770106 0x85418a87e5021a)) (q (w 0xc1c1748acf06c2 0x17742de833b0c36 0x224c1d1859f0ece 0x244447086350c72) (w 0x85648d8a450832 0x20c663c28906a1 0x181c10a4d4780ee 0x1f0421a843b132e))) (q (q (w 0x244415c84ab0882 0x1f603e8c7f119a 0x26aa10acb311051 0x1c54249407d80fa) (w 0x33ec39e88109357 0x369632288e298ff 0x329c48e87a7091d 0x9a40c6805a8f4f)) (q (w 0x16e2f48405016e 0x1f9a0c6c6451129 0x191448e4dbd8c8a 0xe1c2b382b89b83) (w 0x245632289149b97 0x35526e6c64511a1 0x148420b4d558c8a 0x191441545218746))))) (q (q (q (q (w 0x374e4c38c1a9b9f 0x248a6eac28b06a1 0x26bc24a4dd78c8a 0x37661d18494935f) (w 0x1f0a023c3ab008d 0xa41e543ab8c8a 0x14e444640298062 0x296a018c8db1046)) (q (w 0x204440984471666 0x1994388819f092a 0x306c38186fd0d2a 0xbc0ff45398746) (w 0x27f44d3402f8512 0x1a543c3819f1022 0x27f660d87030dfa 0xc2599c1ff1951))) (q (q (w 0xc644688a50586 0x32a621a85dd1925 0xa22373c6e70c35 0x23726aec2871aba) (w 0x234a6edc3d316ee 0x1ec26eec8eb1836 0xf4c5ca4d239a46 0x2040cf4ddf88a2)) (q (w 0x24fe49f85469bc3 0x128e25184a50de5 0x1da42a383f50bb1 0x10521fac42d0e62) (w 0x13942a3442d8122 0xd3c4034de38836 0x276c20a4de59252 0x37a615187c09bcf)))) (q (q (q (w 0x196a6f5c13f0339 0x15c32d4ded81fe 0x37be2a384131a5e 0x2f926f8c4270a91) (w 0x31402a8023040e 0x67c0ce827b04f2 0x2f9616d86950d6e 0x34bc32e8ae50ced)) (q (w 0x2f462de8bd08cef 0x15f24e9c9d30a8d 0x18ec494457d8422 0xdcc5f283709be7) (w 0x3040cd4be58dca 0x18fa060c0ff0262 0x37d60cc80ff8d2a 0x1e32417c16f105d))) (q (q (w 0x1e426fbc62b0cce 0x90452b4df98446 0x37f61168ac09bf7 0x19726ffc34f1a15) (w 0x8145724e0184b2 0x2a4a701c37306de 0x150a702c17501ba 0x300a4dccc1b1372)) (q (w 0x2a6a601c5990b6a 0x10e45894e0788a2 0x10642084e09887e 0x383622884ca9c17) (w 0x1632707c2e90c71 0x2dbc34947598eb2 0x1c842654e11809a 0x2c2e2aa8b0a8e43))))))) (q (q (q (q (q (q (w 0x6ec3df4e13918a 0x38565798adb0fc6 0x6b425a84971b2d 0x248a6cbc98f0372) (w 0x15dc3d385550b2e 0x1794228891d1466 0x1f453a84011976 0x10d46d284b1092e)) (q (w 0x30ac48a8dcd0966 0x278c65d4a75931e 0x118414684d703ce 0x6f4005809b00ba) (w 0x9a405b80750566 0x17a420285770b06 0x125c03e85e500b6 0x10d46d284ab096a))) (q (q (w 0x30ac48a8dcd0966 0x2e6465d405b931e 0x167c2d98923164e 0x1f448e8ca700b6) (w 0x29d46cb8da5092e 0x30ac48a8dcd0966 0x2d342d7405b931e 0x16342c9825700a2)) (q (w 0x1c0438a8755168e 0x148422a87450e7e 0x17942bb87a70ade 0x172c03e89230aaa) (w 0x233c42e83e7092e 0xfec653891d079a 0x3734259843500b6 0x263c6d28c2b122a)))) (q (q (q (w 0x22b40d986de80bb 0x2afc0a0894f1b9e 0x28cc02e8acd1976 0x16c1e683fb123a) (w 0x125c03e8d971012 0x373425984351b4a 0x19144c78c2b122a 0x176604846080b7)) (q (w 0x76c10c847f0dcd 0x36f40d88dce80eb 0x2de4c7810d0232 0x632134c6451159) (w 0x1ea4394866514b6 0x19144f98809129e 0x30ac03e8cbb08a2 0x6fc24a43e7931e))) (q (q (w 0x634086829504f2 0x6cc6de87c31aaa 0x19146bc8dcf0362 0x36942288dc10746) (w 0x1a544c78c2b00fa 0x63405b84950e2e 0x31c42ce83510446 0x13841f183e704d2)) (q (w 0x15446e083a31466 0x369465d845100b6 0x6fe4c78c2b00fa 0xf346c383e704d1) (w 0x1f465d80b71332 0x6fc0c6898f1856 0x37041d18a3309c2 0x369402d898f0aa2))))) (q (q (q (q (w 0x2c51a8c06837f 0x28845c786e687cf 0x12540de870f0626 0x37041d1844700ba) (w 0x63405b85810a02 0x154448a8dcd14f6 0x263c02d8c2b00fa 0xc346de44059b4a)) (q (w 0x1e2466b8dcf0362 0x1b54368866312fe 0x101426f81390656 0x30a41f38ad9192a) (w 0x1404519859d0446 0x16040c48075182a 0x9a41618da5016e 0x37340df8a7b031a))) (q (q (w 0x263c03e8551122a 0xf2a195cc2b00b6 0xae0ff802b006a 0x7c40d980db1b9d) (w 0x263c6e083510566 0x16541954035851e 0xac01a828d1296 0x16d403a818d016e)) (q (w 0x29ec2c08c150312 0x15446d28dcd037e 0x30ac02d898f122a 0x24e44a58268806b) (w 0x33ec22882b30056 0x373c65d85b500ea 0x26442c08c150312 0x14540d685070372)))) (q (q (q (w 0x13846d28dcd006a 0x263c03e89150aa2 0x375a01acc2b00b6 0x29ec65d84511616) (w 0x373455585770b02 0x15446e084e11b4a 0x16c4c7807d122a 0x1d402340db9856)) (q (w 0x26442c081890052 0x27a195c5150372 0x1d405980470362 0x28ec2c081890052) (w 0xd419581bf14f6 0x37342a88a3301b6 0x16c4c78c2b122a 0x1d62a6898e806b))) (q (q (w 0x1c4424a80b70319 0xe8c60d809f8dfa 0x1dc20c8da51b82 0x1a540ce40db806a) (w 0x104c6e781bf8e06 0x13641e68139034a 0x111c2288cbb09aa 0x30ac03e807501b6)) (q (w 0xd420c8da5131e 0x1d401a40db80ee 0xc1c2fe86e680eb 0x1b2c5108cd717e2) (w 0x114424a87170e1e 0x24546e68cbb1952 0x30ac03e8a33006a 0x36944c7818d016e)))))) (q (q (q (q (q (w 0x104459b84948657 0x1b1c36486ff0e2a 0x2a3430586e687cf 0x8ec14682ab0bc6) (w 0x79c0f883510516 0xf9c66b8305060e 0xae420c82c30656 0x36c48a8dcd006a)) (q (w 0x30ac03e8a331b82 0x263c03a818d016e 0x276c3c4423b9b4a 0x13641e681390822) (w 0x355460d432b89aa 0x290438983510dfe 0x324c22885e1092a 0x10d422084191976))) (q (q (w 0x28cc6e080db006a 0x63405b8c2b00fa 0x8ec1348da5131e 0xf344e58350880b) (w 0x369460d84111aaa 0x263c61584410832 0x28bc1958dce88ff 0x1bf43888495088e)) (q (w 0x8ec134840508fe 0x36946e0818d016e 0x1d406d80350832 0x36e1d18dc080eb) (w 0x32b203acda500ea 0x632006c00d000e 0x111c13485fb0586 0x29ec6488dcf1656)))) (q (q (q (w 0x104465d8081079a 0x1c045108c63082a 0x15542b787450e7e 0x37342bb8dc10746) (w 0x10646d2807d122a 0x11041d5843b086a 0x375c4c78c2b006a 0xf34595423b80ea)) (q (w 0x9a46f084111b9e 0x1c4c66b86950dfe 0x2dc24a83e70e2e 0x11e430d8307031a) (w 0x1f453d8c91088e 0x10d420c8da500b6 0x24546e682b90876 0x30ac01a84410756))) (q (q (w 0x16e11d8075131e 0x32ec228809f18c5 0x263c615807d00b6 0x375c01a84191b4a) (w 0xd66d280db00ea 0x16e0408de71bc1 0x1fea03ac64b19ed 0x192447e409f8682)) (q (w 0x297444340b78c96 0x22d447c88fb11fe 0xd4406dc64b11ea 0x7740f08074831b) (w 0x192c45b423b83c6 0x18dc1ac807484d3 0x160c195c03513ca 0x101609c84c68757))))) (q (q (q (q (w 0x249223fc64b11f1 0x114447744d78c92 0x2a32280c64911be 0x23ea290c3150626) (w 0x31245c345b58c96 0xc1c06d898d0d8f 0xbe01782868d93 0x172c36483511896)) (q (w 0x1b5632588fe8da3 0x8b423f858f0aaa 0x221a39fc98d0b6a 0x2f4403a47458c96) (w 0x1e9e01a863b14a2 0x6323d4c2c31151 0x636183898d18f6 0x22d64bd8c7f033d))) (q (q (w 0x345c467c3130c35 0x24e625880b6922b 0xd424a7c19d12f5 0xc34443498f851a) (w 0x272e3248a6e9323 0x20124edc6491151 0x192447749e38c92 0x29be324882694bb)) (q (w 0x237a53ac6490fc5 0x140426b4aab8c92 0x2c2e34689d7098e 0x150c2cf8b3b0e25) (w 0x2cee2aa83a3164e 0x1dd25a6c75f0b5d 0x283c25f82d908e6 0x23d23bac58d0eae)))) (q (q (q (w 0x2cec5c84b8f8c96 0x264c36a80b7092e 0x26ec1ef8b4097e3 0xdf422a8b229683) (w 0x2b44044801f038a 0x1e1c4b18277091e 0x1d743ab86b70e22 0x2dc2e5822d0e7e)) (q (w 0x1b542aa8319171e 0x1cfe23f83a30b6a 0x2dc4b1cbc70381 0xe445c08511096e) (w 0x1cfc1a880350726 0x125c1d6828f1722 0x2d045038c150b3e 0x2dc01a85b517e2))) (q (q (w 0x1cfe23f82690476 0xd439f861512d5 0x1864195473f816e 0xd42d8896b1b76) (w 0x18641d5432b816e 0x1b521d5c0b70bca 0x2e4424b8993164e 0x1d2411386969647)) (q (w 0x2b442c781c50412 0x1d0c527856f0aea 0x31a457589c48413 0x1c4c24980fd18fe) (w 0xb4c4b183510412 0x2e3c05b85cb092e 0x2eb41d68b910746 0x16d436a8555006a)))))))) (q (q (q (q (q (q (q (w 0x92c0358ad292c7 0x1d45c382ab15a7 0x167c5c0863312c6 0x2dc2dd84af0b7a) (w 0xe4c11d8269006a 0x2bae3168b8092c7 0x2c8c5a08963140d 0xcac2da83ab0b3e)) (q (w 0xd423f873f131a 0xcae134823b016e 0x20c1d5c64b0f69 0x1b544dc89928e7f) (w 0x2dc01a8e0908fe 0x258e20c82690476 0x2cfc2da8b2308fd 0x258c2cf80350872))) (q (q (w 0x125c11d82691722 0x2cfc648832b016e 0xd4179843908ea 0x9a41958931016e) (w 0x282c4c649638476 0x1a54332894f1656 0x17f42aa85f50ef6 0x16d422381390676)) (q (w 0x135454083bb0c6a 0x2f84134823b16a6 0x2dc36a844307fe 0x26e45c8477b806a) (w 0x11fc519877b1326 0x106424b89630daa 0xf0411d82691262 0x2c9c23f477b8656)))) (q (q (q (w 0x16d45c884970b3e 0x10e459f8c911326 0xbcc23a86d51262 0x8ec05b832b04d2) (w 0xcac179847d006a 0x2dc01a82690476 0x11d63bd873f0873 0xa9c1558a5100e9)) (q (w 0x2e1223ec0b7006a 0xffc23e85e70c32 0x11d41a884390886 0x9a419589310782) (w 0xcae01a80b70476 0xf0619588c50965 0xcaa1ffc54f0655 0x14145c044398956))) (q (q (w 0x22cc59d8d128887 0x12cc1e080091162 0xcac03e83ff092e 0x13144ec85428783) (w 0x13841e98451120a 0x26b446c890911d2 0x125c01a84430782 0xf06195807d0872)) (q (w 0xd41e0851707bd 0x29121e0c32b07fe 0x25742b48619132e 0xd41e085b112d6) (w 0xf0619584b107fe 0x24621ffc62d0bc9 0x32c61944398c92 0x164c1908257003e))))) (q (q (q (q (w 0x2c9c2ba804f0a62 0x246461785550746 0x293c3a186ff118e 0x275c2658a210e26) (w 0xf4c22884910e1e 0x135c13784970c92 0x3512190c3c11556 0x10e454e8abf00ee)) (q (w 0xc8407e810714de 0x29d4555849709ae 0xf4c1e0832b096a 0xc8604889b0820f) (w 0x1efc0418a9d09ad 0x19241908a6f0366 0x41c1a884390746 0x29d4555849707a6))) (q (q (w 0x41e19583c1096a 0x272c28b83fb1749 0xd419584ab1272 0x272c28b8a430782) (w 0x297419589390956 0x41e01a83c1020e 0x192448f85b71749 0x24e425589cb0a2e)) (q (w 0xf0408380350656 0xc861618304820f 0x1144406855515f9 0x104441d84c48657) (w 0xd421e0c3a308a2 0x276c03b891f1296 0x306c63181e703e2 0x1b2c37f830319ae)))) (q (q (q (w 0x43424a87170e26 0xe8c3248891061a 0x135c55584510872 0x1efc5a189dc8887) (w 0x6c40dd81b714de 0x2aac1d184430fc6 0x154420c86490872 0x11d652e80b7020e)) (q (w 0x12ae30482e91521 0xd440f3894b13b5 0x244186830319ae 0x31fc4f38a7507ce) (w 0x6cc0dd80b514de 0xe4c1cb8a231606 0x154420c890d1192 0xd423a80b7020e))) (q (q (w 0xe8c26b86491122 0x16a258caab0872 0x28bc4ed405b8232 0x43424a8cd7088e) (w 0x29bc0d88a75061a 0x1bf4365871100b6 0x1efc1e684110e06 0xe8c25884371486)) (q (w 0x224421c8aab09ae 0x41c2a8841908ea 0x192448688c9016e 0x6c42218a7488eb) (w 0x2dc23a850514ba 0xe8c21c4443806a 0xf4c2aa8aae8963 0x126c16282ee8a63)))))) (q (q (q (q (q (w 0x1b2c01d83010606 0x12541ea87170cfa 0xc3408685011332 0x2154448843909ae) (w 0xeb4270890b118e 0x146c4f1850514ba 0x6cc3df841f1556 0x265c22181b114ea)) (q (w 0x2434464803508ea 0x2aac25880b70c92 0x2d0c5858e148077 0x1384555803b14de) (w 0x278c2828a5d0c92 0xd405b84750a36 0x2de0d08b908077 0x104c1d0807b0dd1))) (q (q (w 0x154420c8aff0822 0x1c9c3f784e109e2 0x1b7a03dc3d30e02 0x16c42cb863d07ee) (w 0x181c30d41a1806a 0x179c2f282190572 0x279462686930b06 0x164c2c682230b3e)) (q (w 0xf4c531807b0eb6 0x1ec446d81a111ba 0x235c05b81b31466 0x13446c88b1107a) (w 0xec08380351722 0x113422884bb06fa 0xffc642407b88ae 0x2de303860f0572)))) (q (q (q (w 0x186c10c82e31519 0x16040c483350666 0xbbe2de89970c66 0xdac20980a50315) (w 0x121419d841901ce 0xbbc64286390aa2 0x1d6c37286890e02 0x2962cf858d0eba)) (q (w 0x39e4cb854d1829 0x298c05b80a50c6a 0x220c0d0830d11ba 0x1ec40d887d51466) (w 0x22c40d681b30fee 0xd45c8804d11b2 0x130c25f803b020e 0x111c228807b0272))) (q (q (w 0x1f436a407b8976 0x1ee01d807b014b 0x1dc2c78ba91835 0x155419c81a70446) (w 0x234c0b580d501a2 0xd8407b88ed11d6 0x167c2de82ed00d2 0x121431a8639148a)) (q (w 0x106421a82b90a9a 0x1ec05b807d035a 0x41c01d81b1088e 0x7b45ac4069806a) (w 0xdac1818ad10696 0x1d5c37286cb0f0e 0xcc4111858f0eba 0xb8c001809d144e))))) (q (q (q (q (w 0x35bc023802b05a6 0xc340868a110432 0x18cc14785550746 0x221430d859f0b7a) (w 0x1f5c47388d30ff2 0x62447688eb1082 0xeb42c08ad7182a 0x1a42a889970a0a)) (q (w 0x172c0d980b70362 0x1f401a8107035a 0x23a2034c03b00f6 0xd403489ad0a0a) (w 0x368c459406980f6 0x111c01a80690706 0x11c45f7406980f6 0x181c1b08bd104ce))) (q (q (w 0xd431a8a510c76 0x16c464840f784d2 0x28bc0af80f70b76 0x3de01a84d509b2) (w 0x186a0d0c73f1029 0x41c01a8d1705d6 0x2e440d0847e87ff 0xec15581a186a2)) (q (w 0x1dcc23f4439851e 0xd4436a85b5045a 0x17dc57d84128887 0x166c2a983cd08af) (w 0x1cfc2fe8443147a 0x99c13083510c6e 0xb0c21c8075054e 0x1d1420c843f051e)))) (q (q (q (w 0x1b544c68c15077e 0x3dc4dd858107fe 0xd44c982690476 0xec223807b00d2) (w 0x1ac11e8a9288eb 0x5cc26f835918d2 0x2c0358c6a8963 0x106421f8438897f)) (q (w 0x12fc549896b1516 0x137c25880750e8a 0x16041ff847502e6 0x9a411d80f71376) (w 0x111c03d80691326 0xd4223ac0350076 0x19436481a7145a 0x143426883e500d6))) (q (q (w 0xac14644c3806a 0x1b441a881d70bc2 0x63412680db00ea 0x5b40b98171131a) (w 0x186c18384c309be 0x16f42d886330c5a 0x3dc4dd858108ea 0x1a411d82691326)) (q (w 0x41c01a844700f6 0x289a034c03b0b96 0x178403a802b03ae 0x1b24368818d06a2) (w 0x18cc316824d0c36 0x160413485cb0b7a 0x110a03dc035020e 0x99c15386370bfa))))))) (q (q (q (q (q (q (w 0x10fc147843900ea 0x30541df87450832 0x26ec2c0807b07fe 0xec134823b01ee) (w 0x26340b8816d006a 0x28cc2cb407b82e6 0x137c03d85b101b7 0x115a03dc0350076)) (q (w 0x17f4161873f0aa6 0x18dc4c68351147a 0x99c25882a704c2 0x10fc3a2843900ea) (w 0x25ac54583ff0832 0x26ec2c086d50b62 0xec134823b01ee 0x75e03d83cd006a))) (q (q (w 0x10fc147873f0d69 0x8b460a83bf0832 0xec07b89bb131a 0xf3401a82690476) (w 0x10e60eb85b500f6 0x115e07b84d1097d 0xd4415382ab0019 0xffc22b8439077e)) (q (w 0x9a411d89bb0b02 0x14340eb83e500ca 0x1ec01a803b01ee 0x18b4261861a80cb) (w 0x1ec0eb80650c66 0xd407b89bb0b02 0x8ec01d85cb020e 0xe4c230406584d2)))) (q (q (q (w 0x16c42dd83e50016 0x12fc0c6407b806a 0x2c5c30d82e900ea 0xf9403d839b0c0e) (w 0x9a411d85cb09a6 0x41c2d885bb0b7a 0x2ecc30d407b806a 0x26ec3038b2b0c72)) (q (w 0x9a411d81070736 0x36aa07bc0351816 0x1b2403a8351122a 0x374623824d031a) (w 0x118407086330016 0x16c42e5861b1702 0x3dc1c98c0b020e 0x2bac01a85bd0b76))) (q (q (w 0x16f403d80f70726 0x1ee01a85b10b76 0x26341d182c313bd 0x2dbc2aa87451722) (w 0x26ec03a847f0daa 0x1ec2bb85810b06 0xec2de85b10b6a 0xd4134823b00d2)) (q (w 0x183c5c2407b80ca 0x8ec2c08b131376 0x179a070c03504d2 0x63631d80f784ce) (w 0xd20ebc0350a1a 0xda4221418d831a 0xefc3a2828f054e 0x133407b86370bfa))))) (q (q (q (q (w 0x8ec0eb8b13031a 0x6364c6803504d2 0xa3c15580db0885 0xd8431b83bf0bfa) (w 0x8ec4dd84cd0a22 0x1d43a2898d04d2 0x36e01a83ff031a 0x11f4209873f06a1)) (q (w 0x17942f3841905e6 0x302c3bb83cd0dfe 0x17f430383610bf2 0xb0c06d86350c76) (w 0x8ec4c6818d0e8a 0x38436a83ff04d2 0xec034806500f6 0x11f40d040db806a))) (q (q (w 0x179c20c82f3051e 0x9a411d803b0bca 0x1d1401a86350c0e 0x63603d803b01c2) (w 0x2dcc07182810671 0x28cc2cb846100ba 0x63426685090bce 0x1ec07080db02e6)) (q (w 0x17601d803500ca 0x203437683b515a1 0x2e443bf8b270746 0x1c9c26584c50eea) (w 0x1d5c3ad87870e02 0x172c30e85550b1a 0x1b541e98b8f0076 0x36ec3d34065806a)))) (q (q (q (w 0x165c31e83f707f2 0x17b430b407b806a 0x17f403a83a304ce 0x18ec31a8a511722) (w 0x16d42aa8069006a 0x29423f8a3300f6 0xcaa06dc03b00ba 0x38631a8b910bfa)) (q (w 0x264c01a80db0832 0x28cc03d85b508fe 0x36e01d805d014a 0x11fc4c980e10069) (w 0x294519807b0b6a 0x160c5af803b00ba 0x221a06dc03b01b6 0x15d42fd854105f6))) (q (q (w 0x1d0c3888a0f1602 0x1c8c1d18b05172a 0x13842628b910e4a 0x16d41e9855501b6) (w 0x11fc4c9806900f6 0xec02e80a51466 0x16c403285b4814b 0x264c23f80a50b3e)) (q (w 0x1a401d803500ba 0x15543ac84c480bb 0x23144598d1307a6 0x13844cb85050012) (w 0x15ac2c085dd0aa2 0x1932032c5b10b3e 0x22bc1d380a5809e 0x10644068c630826)))))) (q (q (q (q (q (w 0x1dd4270877d0aa2 0x132c26281c90196 0x283c38087270bf6 0x15542c687570eb6) (w 0x2b9c46d40db87a6 0x13c42a8841918c6 0x5140a384e109da 0x1c0439384cb098a)) (q (w 0x2004426890307a6 0x3642070c8bf035a 0x18bc00980e301aa 0x229419c833516c6) (w 0x6362b581391b2a 0x1c9437f8d470825 0x10ec2f0818d0996 0x6cc2a887bb0832))) (q (q (w 0x27d20c6c5bb035a 0x8641b583171892 0x230462d81b1051e 0x144c316861b060e) (w 0x1d6c2c88223031a 0xf4c06d80e10dc6 0x167c2b581ad0c3a 0x1a402e807d00ca)) (q (w 0x38601a81070076 0x2743898d370519 0xe8c0158047092a 0x234c10c82b3021a) (w 0x18b430d8c5b110a 0x167c642839b0572 0x1a403285bb0b7a 0x1f447585550366)))) (q (q (q (w 0x15ac45981b10fae 0x17401a81070076 0x374c181418d81c2 0x1b9436586ff06d6) (w 0xe8c24a87170e26 0x234c0d0c33b021a 0xc1c20c8639110a 0x181c289861b0aa2)) (q (w 0x23ac0d887d7031a 0x17403e806501c2 0xd4083803b00d2 0x223c0d088dc81c3) (w 0x154418384190c72 0x63630385130c36 0x289c4eb840505dd 0x1254001809d0e1e))) (q (q (w 0x4341d1802b008e 0x223c46e82190566 0x1384316861b18b6 0x634642839b0572) (w 0x245c0d981b10fc2 0x15ac07088c511da 0x1942d885bb0b7a 0xec034805d00fa)) (q (w 0x11da070c035020e 0xd840b98b2b097e 0x2e34548861b05d2 0x14144d28c850c0e) (w 0x16f42d8806501c2 0x41c0d680690ad6 0xec02e807d006a 0x38630389ec80cb))))) (q (q (q (q (w 0x22c4459832b1189 0x23120c6c9a512ba 0x63446041a192ba 0x18d42fe856d190a) (w 0x38403e85510832 0x22cc29888c4831b 0x15b405b863d1182 0x1f451980690bfa)) (q (w 0x63428b850509c2 0x174083803b00ca 0x2c1467141d7806a 0x8643498d6f19fe) (w 0x179c31e80f70832 0x186c17586370bca 0x1384282851703ae 0x41c01a8a33031a))) (q (q (w 0x19401d805d00d2 0x15bc58484ca81ef 0x230470988b0831b 0x145c4cb88b30c7a) (w 0x15dc31a84e10a0a 0x183c51985810ad2 0x17403e806501ee 0x17601a803b00d2)) (q (w 0x265a032c29b0cb9 0x104a034c50515ae 0x2a8444640f7837e 0x32542cf87a301b6) (w 0x18744cb8581182a 0xd428d8513020e 0x131439486951b86 0xf4c01d807d08a2)))) (q (q (q (w 0x2bcc3e941bf89c2 0x4c00a874b0376 0x1a540df8009001e 0x11441e984c50e52) (w 0x146c270803b00fa 0x32520dfc54d006a 0x22cc3d989970b02 0x2041a88dc3037e)) (q (w 0xd4289803b0122 0x16f460a41bf8a9a 0x2084033899703af 0xd42a681bf102e) (w 0x3820dfc05d0076 0x2084033839b0b7a 0x38621d8435102e 0x1c4426581950929))) (q (q (w 0x203437d86fd13ae 0x1eec18bc3d30746 0x38404087b308a2 0x6fc2a884190882) (w 0x1f402e8107006a 0x2be452241bf8076 0x1ee43de8a9712ba 0x10ec22080e10102)) (q (w 0xd862e58551086a 0x1ef454b895d00d1 0x23144cb43698b96 0xda415681890c0a) (w 0x24404083511b86 0x1a441243698a9a 0xd841b488171042 0x1740838035037e))))))))) (q (q (q (q (q (q (q (q (w 0x4c00a41bf8076 0x28cc31e4015801e 0xf4c1e086d486c3 0xff423f83610b6a) (w 0xec4c980350832 0x333c36a436189c2 0x181423f85770b6a 0xd427083610bd6)) (q (w 0xd8601d82ad1326 0x1b5422885550319 0xf4c5b7898d02a6 0x16f42da83a300ea) (w 0x181423f85770b06 0xec01a85eb0bd2 0x1b520c6c05d12f6 0x11fc2da831708a2))) (q (q (w 0x10641798607148a 0xeac1568361031a 0x264c048808106a2 0x6fc11d826912f6) (w 0x63602e803b006a 0x2043d841bf9722 0x187422089d5062f 0xc5c03343618b96)) (q (w 0xd421b4cc150b7a 0x2442c08369192a 0x144c6e18819132e 0x3821b0c8b106c2) (w 0xd842a88441062e 0x41c01a818d037e 0x30da070c05d0076 0x18e430d82e918ce)))) (q (q (q (w 0x181c2de85dd0bc2 0x301415c8b1306a2 0x26944d684350876 0x63603b85050aa2) (w 0x17743038a891a05 0x106470482f307ce 0x2dbc67c41bf8232 0x18142c18bcd186e)) (q (w 0x79c1d181bf0bd6 0xa2c3a2847f1722 0x9a411d807714a6 0xd4404083ab055a) (w 0x3840c6897b0122 0xec02e8035020e 0xc5e2c085ea837f 0x6fc28489bb05e6))) (q (q (w 0x2041a883ab055a 0x8ec134897b0122 0x41c01a80e1031a 0x922070c05d0076) (w 0x186c31986c915a6 0xd4403a8d1707fe 0x172c15682af0562 0xe6c2c085eb12d6)) (q (w 0x9a411d850d0a12 0xd4083803b0a0a 0xf2c57583bc831b 0xacc508821b0c36) (w 0xe6c2c085eb12d6 0x9a411d850d0a12 0xd4083803b0a0a 0x14241cd81d7031a))))) (q (q (q (q (w 0xec134823b0a1a 0x1ab20dfc0350a0a 0xa4346828d0eaa 0x11fc2aa8047116a) (w 0x1d42cf89150056 0x6fc15582a7182a 0x25ac2da85eb031a 0x160436a80e100ba)) (q (w 0x8ec28685090736 0x1414083803b04d2 0xe8c02d4029806a 0x25ec3a2847f1722) (w 0x106421f83ab00ba 0x8ec134839b0052 0xec282850d0a12 0x2cdc20b4029806a))) (q (q (w 0x1a4438886ff092a 0x1d1459881190d1e 0xa4070847f0746 0x11e5c8805d12f6) (w 0x2e7c1a8811913f9 0x38461b8cff1c22 0x19c2f08a450832 0x186c255805d10de)) (q (w 0x10d421d8b130bba 0x41c64286070aa2 0xa44d289ad0076 0xc202dc035008e) (w 0x6f41ad804d0a72 0xc1c02d831518fe 0x18e42ee833b0c36 0x10ec22086071626)))) (q (q (q (w 0x15446428419086a 0x26944d6804700fa 0xec08380350052 0x2dda014c0e100ba) (w 0x181c3488a450dfe 0x15446428b310832 0x23ac46088db111a 0x77401480e108fe)) (q (w 0x1740ec8067020e 0x1fc2018c03b006a 0x31fc3a28141036e 0x67c598819d1802) (w 0x764033802901c2 0x11e01d803500ba 0x25ac4c983d30b69 0x306c20b84190aa2))) (q (q (w 0xe8c02386910dfe 0xa40708107006a 0x1542023c03b0b06 0x2e440268c851906) (w 0x17408380351162 0x16e01d858303ba 0xc602d80470061 0x104c6ed8c611325)) (q (w 0x10640cf86910dfe 0xc542f58c5f18fe 0x160c0ee80e10432 0xc402e81d900ce) (w 0x11e01a803b0052 0x16d42f284190655 0x1b545c8847f00f6 0x17f405b862d1326)))))) (q (q (q (q (q (w 0x28cc0ee80470c36 0xec01480310b06 0x2312023c035020e 0x18f41d181191bbe) (w 0x22c445988c11066 0x3c009838d119a 0xc427080470012 0x1740ec80670052)) (q (w 0xc601a803b1466 0x46422883a3135d 0x1b543a28b911662 0x264c02e897b01c2) (w 0x1792023c47f0052 0x16f402385810876 0x1d2a02dc03b006a 0x3c009881716f2))) (q (q (w 0x1d628d89970012 0xd6466e815316e1 0x18ec5db84410186 0x17408380750aa2) (w 0x16f40f0804701c2 0x16c2c3803b006a 0x22c419588c080b7 0x10642fe8607190a)) (q (w 0x16c27085510c6a 0x784023807d020e 0x16e01d80350b7a 0x16f402d81a101cd) (w 0xd401d804703c2 0x1ee59a8c8480eb 0x16f402d81a100ea 0x11c083803503c2)))) (q (q (q (w 0x68403d405b8076 0x1824707861a80eb 0x30e2d885dd19c6 0x154406189ad00e9) (w 0xae4649890880eb 0x25ac48440c39b96 0x30541cd418d8ad2 0x144c0d080c3031a)) (q (w 0x2372061c0750a2e 0x1a344eb84c708a2 0x16c4401814117aa 0x1d4270851b0186) (w 0x54c17787f280eb 0x18b466e81390282 0x15ac64284e10a36 0xba45988b9e8187))) (q (q (w 0x1c0c31c8e110d2a 0x10642ee84130c36 0xf4c30385130aa2 0x16c02e806700ea) (w 0xa4018804700fa 0xd4083803b01c2 0x230422880da831b 0x167c0c680c31162)) (q (w 0x17403380750c3a 0xc4023807d00b6 0x41c01d80e10052 0x138451f40c3806a) (w 0x275c51084c50bea 0x15541d184170df6 0x258206dc45107a6 0x22920c6c1530e42))))) (q (q (q (q (w 0x236a0dfccff13ca 0xf4c0df818d08a2 0x19c014807d00ea 0x384018805b00ba) (w 0x41c01d80470186 0xc64026418d806a 0x1d4061818d01b6 0xc402d805d00ce)) (q (w 0xec023807d0052 0x6fe01a810701c2 0x1bfc2a884190825 0x67466e869109c2) (w 0x36c708421987a6 0x19c03a80c3031a 0xa4018805b00ba 0x38401d804700fa))) (q (q (w 0x1fca06dc035020e 0x36a0c6cd1f13ca 0x8640a0818d0a36 0x19c03a80c3037e) (w 0x174083803500b6 0x1f4018802901c2 0x186a02dc03b008e 0x18e417480759742)) (q (w 0xd42061c6090aa2 0xe8c64a86910412 0x234c0de819f0b3e 0x2214189873d05d6) (w 0x1604476861b0aaa 0x146c4cb8069075a 0x182447580c30a26 0x1f407085cb05a6)))) (q (q (q (w 0x23a4473805d1036 0x11c014805b1166 0x17601a81070076 0x35bc2de88e901cd) (w 0x11c459803100ba 0xa402d80350076 0x1746b785bd00f6 0x11c02d88b311d2)) (q (w 0xd401d80290062 0x199c5b44029820e 0xd622884c68063 0x125201dc9bb0c71) (w 0x26ec5c6404788a2 0x216c3fd405b8736 0xeea02ec029113e 0x324a034c5b112ba))) (q (q (w 0x18ea03dc59707ee 0x16f451e896504c6 0x30e270854680fb 0x1e6a06dc2411a29) (w 0x1c5424a40e18cc2 0x41e14b803081cf 0x2aea0c6cddb0825 0xf6461a41bf97ee)) (q (w 0x275c27784eb0996 0x2aec45e83a5073e 0x1e3a104c3d30fda 0x164a10cc5650abe) (w 0x82211dc1c70396 0x11443f6821906f2 0xf4c55d87550476 0x66420684948413))))))) (q (q (q (q (q (q (w 0xa43c941998996 0x92637f879a8433 0x1e4a134c3cd0826 0x2c1c31f42af852a) (w 0x2064691819c8563 0xbae53e879a85d3 0x18aa177c0870d51 0x2f9431f432b84ba)) (q (w 0xda60488be486c3 0x6721b5c1b50fa9 0x293c3cd438d8122 0xeb66c285468757) (w 0x28a21dec13d0d51 0x6cc3ea87b1061a 0xcec53343c18362 0x220c01483c08797))) (q (q (w 0x109c37043c190d2 0x2aa1ecc29717ce 0x250433881830106 0x1ec4219863f14ce) (w 0x1f540d481af0fee 0x21a414b864707b2 0x235443488830796 0x25f44a440ab8782)) (q (w 0x191c43482971bfe 0x2ac471863f0dca 0x220c1e088d50c8e 0x1fdc186836a8157) (w 0x60e44189350062 0x1384282852d11a9 0xf0607182d086d7 0x22bc41e88d706c1)))) (q (q (q (w 0xa5c01480ab1032 0x2064434809110d2 0xda431f40ab8156 0xda6219854686c3) (w 0x26d2083c649020d 0xf663d883cb8106 0xc0c16b80c70cad 0x1b94365836f05fe)) (q (w 0xc431f82a1053a 0x12d46f888d487cf 0xa433343f9892e 0xffe51985c887fb) (w 0x7645c38267005d 0xffe12083ff03be 0x101602680ab0b96 0x186c46d8a6317e9))) (q (q (w 0x349c0db88d48873 0x175c3fb81d5076e 0xd941a7834d0bb2 0x10e42fe8d8f0c4e) (w 0x23742d087990f0e 0x22bc41e88d7080a 0xc2418583070052 0x1da4441830d0faa)) (q (w 0xfe447183fd0f1a 0x220c18687d50052 0x236a1fcc3fd0e62 0x2cb43b2892b128a) (w 0xec455c85db04ba 0x109c2a483670772 0x20f446b84f709f6 0x18743b48309115e))))) (q (q (q (q (w 0x23841fe873107f2 0x14b40148883061a 0x1fdc1fe873111aa 0xf40bf80ae880b) (w 0x19a457f8579079e 0x18ec0ea88db09c2 0x1e4c2cf825f0676 0x10ac5c182a30bb2)) (q (w 0x2aec4eb879b0dfe 0x17641b58a64807b 0x235c01e842b11a6 0xdc419d82a3107a) (w 0x10140dd87b10546 0x1b74184830b0fee 0x1cc41fc87690cde 0xc343ea88e107fa))) (q (q (w 0x235201ec0291106 0xd5412f81b70212 0x6d43d882a306e2 0xfe430e803d02fa) (w 0x1f541fe86dd0ed2 0x235c186830b0612 0x13418c8883107a 0xb5c32f403d8052)) (q (w 0x96415083550f32 0x199c36e836f06e6 0xc6441e88d702fa 0xbbc0ce40af8c3a) (w 0x22bc41e81731032 0x17cc26541098272 0x234c0bfc3d3177e 0xcc409c82230212)))) (q (q (q (w 0xbfc18182b70666 0x25fc52789d70cc6 0x1e643cd8abb12a6 0xd1c15088dd0caa) (w 0xdcc06d833b04b2 0x20f446b86dd06de 0xf405787f71162 0x220c055802911c2)) (q (w 0x2be0148667009a 0xc0c0da81ab18fd 0xa8c36587f70f62 0x1b74018863f154a) (w 0xf405788e30cce 0x20b201ec8830052 0x2be3fb88e309fa 0x238446d85550d99))) (q (q (w 0x6ec46a80af0c3a 0x1f543d88783036a 0xc2417a82a3165a 0xcec1b78371061a) (w 0x172c441883d11ae 0x1e3436e8587007a 0x4260148799141e 0x31bc46d85fd00e1)) (q (w 0x1a6a177c58703b2 0x17f43bf8c6f04a2 0xdae30e85f70d9a 0x138401885d10a8d) (w 0x167c177863b05ea 0x88c11c858f0d26 0x2ac2e58883170e 0x283c3cd8a4f007a)))))) (q (q (q (q (q (w 0x2384014804d0f32 0x77c3048c6e85df 0xfe453182ee87f3 0x2822177c5cb0b0e) (w 0x12942a443ad875a 0x1cc417744058862 0xa8c6c642ef8212 0xeb420286768873)) (q (w 0x25f470182a1053a 0x1ec40da87d5061a 0x238c05785a10872 0x22bc41e88d705de) (w 0xa401e85cb1106 0x1da439886dd0b0e 0x13c0ad40af8f1a 0x2ad400f80cb10f6))) (q (q (w 0x206463f819f0602 0x1fdc0ea81ad0d06 0xc341b78aa50692 0x22bc41e88d70faa) (w 0xf402683191106 0x18fc36589530cc6 0x2b7414e82a10052 0xa444181bb0faa)) (q (w 0x238c05788d50dba 0x1ec415186408197 0xdaa065c8e30196 0xc2417a88e114c6) (w 0x235c151899f06e6 0xf42e58883107a 0x1e6450786dd0b0e 0x32e06581090052)))) (q (q (q (w 0x56e441830d128d 0x79c05580990515 0x260449d42ef807a 0x220c177881918fe) (w 0x6ec3ea828f009a 0x32c3d8815b0062 0x1b2c08480af11aa 0xa44a9863f0cc6)) (q (w 0x862057c0290cce 0x2dbc5c380cb8676 0x1341208287051e 0x2bc46e803d03ce) (w 0x28cc66641098156 0x79c12082870b96 0x2ac01e80af11ba 0x1344638415b809a))) (q (q (w 0x16746658633175e 0x42451982410b32 0x79c02680ab02b6 0xf605788dd007a) (w 0x2ae1ab876f0c6d 0x179a057c2411479 0x163c2cf89e5044a 0x186a084c2230472)) (q (w 0x8963ea815b895e 0x179c18685bb0c5e 0xbc6ae8d151896 0x220c4588109187e) (w 0x199c36e804d11b2 0x237c014879b149e 0x177c1124109807a 0x2794183830d0b76))))) (q (q (q (q (w 0xa3c69e83730c12 0x155433386dd0212 0x220c458804d11b6 0x237c01488dd11b2) (w 0x13447080af007a 0x310a084c03d11be 0x1f52112c5e71a52 0x186c46a84af12fa)) (q (w 0x31243b785df0dce 0x23644588c170b32 0xbf2177cd3d051e 0x17dc3a8836b85ea) (w 0x1d0c507830b15ca 0x1e6c3cc80310f26 0x20f446b88dd0aaa 0x90417743ad91b6))) (q (q (w 0xeb646f828f075a 0x1dc2ce841904d1 0x35741448c870bd6 0x9a601e88df005e) (w 0x16a416285c503a9 0x163c2fb802703da 0x283c2b782d30ae2 0x15dc3498743149e)) (q (w 0x15543c5879b0f32 0x8e446e8c43190e 0xeb413482230482 0x22bc41e88d70052) (w 0x237c02688e11106 0x236c08488e3007a 0x19741d086f2804f 0x163c0f685a90b4e)))) (q (q (q (w 0x1d0c527856f0ae2 0x310c2aa879b0aee 0x88c120823911ba 0x20f446b804d04d2) (w 0xf446f8883115e 0xa42ff860111b6 0x18842c7426991c6 0x15543cd8793149e)) (q (w 0x236c111824111ba 0x163465e858e875b 0x1e4c527830b0c42 0x23742aa879b0062) (w 0x9a414783ad05de 0x236c01386010052 0x220c46b810911c6 0xf446f804d0632))) (q (q (w 0x9e519826f11c2 0x16c431b86090d25 0x1a4c1ab803d11be 0x4e41744109809a) (w 0x128c5728bfe84d3 0x1fdc0da87d5061a 0x20f446b84f909fa 0x1d2174c883115e)) (q (w 0x238c30386391622 0x21a414982e900eb 0x235446c88b105e6 0x138401e88df0882) (w 0x60c03a42e9892e 0xbcc33386dd05d2 0x250427088d91162 0x110446a8943092e)))))))) (q (q (q (q (q (w 0x9c20c803d11be 0x136c595826880eb 0x88c35988da84d3 0x234c1e988dd0b3a) (w 0x1ec4041854d04d2 0x25f400d4269879a 0x1bcc3358295133e 0x250c23683eb0762)) (q (w 0x105413488d51282 0x1d43d880830826 0x19bc39886950e02 0x199c31f89530dba) (w 0x220c45788d7009a 0x1064519802710d2 0x8f410e81088037 0x13451e860512d6))) (q (q (w 0x1d6519803d11be 0xda084c69904f1 0xc3407e87d5007e 0xb144b882ff060a) (w 0xa443d88bc9017a 0x22404780830526 0xb4c13b857100ee 0x7c4359838103fa)) (q (w 0x160c46d85810d26 0xf446f88830aee 0x18fc36586b711c2 0x9c434879b0e86) (w 0x4260c18108807f 0x8f401f85eb051e 0x237c0268223048a 0x1adc03a88e3007a)))) (q (q (q (w 0x6c01388690c7e 0x9c084886883fb 0x182c29184848213 0x6d425781bb01ea) (w 0x160402586930736 0x17c23180bb0b06 0xc0058a3b07c2 0xa542f587b1007e)) (q (w 0x23644588109051e 0x18fc35b807511c6 0x309c00d802710d2 0x305c2ce803d11be) (w 0xbfa01fca3303fa 0x189431585ef06ca 0x27a420986f107de 0x1b2c333878d04e6))) (q (q (w 0x12e4a987010c7e 0xe84025818307b1 0xb4c2b9857108ce 0x160434981f10736) (w 0x235c2bb858311b6 0x220c45788b1107a 0x238401e88df11b2 0x9c434879b0e86)) (q (w 0x6a440c404b91c6 0xc3404187d517ca 0x24d401887b10fee 0x17e2f5828f0306) (w 0x20f446b803f0096 0x1d44718883115e 0x6c01388690c7e 0x305c01e88df184e))))) (w 0x16642cf859d079a 0x1fca3303fa 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(6,68915929865478614002499726),(8,1026919682631073939),(10,107212048482320),(13,14026801238),(19,1433686),(20,129),(21,8560262142083443523751),(22,96768768532615),(23,96768768688296),(24,8590393392),(26,12765664863547799822362),(28,16617053857904989653505839888341221385),(29,76473561128674390548431036),(30,925782),(31,15771631702),(33,65289410679054060817121425),(35,12618090910408099020822),(38,1523798),(45,626466576730713201534865498259),(46,11806925115755695177784),(47,4828439406235422630731814239464988400322732066),(48,7158129430352400441490),(50,123616354638624696366809105),(51,1139543208419901470),(52,76473450479740094089068732),(55,16616688715103144019930474951534026758),(56,13651113095330943262770),(57,47193029763942231168648880212066566154),(61,1062978719844090065),(62,9335137998015013953709),(69,122406174417886809864421391),(79,1008892084880908347),(82,117570471080877648846643206),(85,1139540460647653546),(86,1139543212648267957),(87,9335137998015013806255),(91,76473598080714282603577538),(96,86448526675474818955157523),(97,1585388573460013136),(101,1548336),(103,916177787583101432530488442964),(105,134700644655253),(108,103366643605651),(109,96722736412686121257926712),(112,3022976),(115,1932092074401251350),(116,3166841946425577600608726120151796729356886022),(117,123615100178952994481725446),(118,2028404386284037923462673126735878),(121,65288783476244755810246792),(123,360328654200455182),(124,9298140877039728304144),(127,2351232),(128,4722803382613115617297),(131,7583760431),(143,53330340937759),(144,118477903405421912725274630),(151,25942769225122153660684405521167855167062856146970),(157,235852828254300),(173,73753035312675459136159897),(176,707150362641645626),(177,4722884429816101527578),(178,576514084724932637),(179,1134987379708313724),(188,986395533261389980),(191,896373164769245056595105497114),(196,1085492869622997168),(198,1504330924509757454),(203,1085497266528444561),(204,7018560560291902968519430714376214),(205,157232243359766),(206,157232243359758),(207,157232243326990),(208,15839289450),(223,576524531696025650),(225,80273610948643),(230,873790146729820294),(231,873792345753075846),(232,5132029044302060292531397067882630),(233,124804368777350),(234,14905419600110310195234),(235,1139543210836172973),(242,107214464712872),(245,2089335797133173826439968242941962),(251,10846928735012546469894),(252,10847144907794660253702),(255,11275657350),(256,11678310534),(260,38690238431659348105814047),(266,10552249241580989767694),(267,6288294709540321106910483858055195),(268,491568),(274,5111763977949877110634360513880234),(281,10994520702001000833034),(282,10994736874783114616842),(283,10994736881380184383498),(285,199018785882147),(291,76473450479738993033724076),(292,2744448),(293,1053937981860438154),(294,1053944578930204810),(295,1053944579064422538),(310,76171182140359338062487722),(340,117570471193471488694116358),(343,70372771094545),(344,8590426168),(348,8892357587952331268290),(352,16616688732437931716369072554770653190),(356,1378133375638200343),(357,282270278373146871828672757766),(359,12483723443),(360,12081062034),(364,112443752373284640605765714),(366,648596970684858415),(370,1135011021960085660),(371,139102986346675),(373,576520133112578090),(376,1819518574713471015),(377,8892357580805304238225),(382,108816532138533191453835302),(395,132505111437488),(400,11437499272096353927190),(405,114852675792873176225423405),(406,851278747542053002),(411,846779546229489707),(424,1425454),(425,557129238521887365984632102943),(426,2515266397298923014271456770277404),(430,68727060521007),(432,38689315873746842340835359),(435,247614909629780805311978291224),(436,12987084350772745043985),(437,7302553856236453104770742550421544),(438,11142099159290017587238),(452,14794739153262386675778),(454,157233317142554),(468,1135037413930541228),(469,2973824),(477,76473265980763713637466300),(478,963137299869344482792659181591),(479,132506990485680),(480,14161445043),(482,8892123369431062618246),(483,1139543212648243401),(484,1049431081818857606),(485,4722830383871055749137),(487,7017998479299053705291418459914246),(493,3813882065300745560858799776979027927192846367),(494,1135036313882026189),(495,9335137989768072790221),(497,121510666264714),(498,128656552321162),(499,2596430713752214895135509665071138),(505,1058448728716075162),(506,15200693639617891115056),(508,1139542662825083061),(510,413),(511,1135039063264813231),(519,8892285521011236274349),(520,183623811153990),(521,183623811153934),(522,183623811121166),(523,183623408467982),(534,1504246260704862239),(539,8412728724089973784721),(540,13577366650333239713809),(542,990912328639144093),(548,2028466291749516060052333485178886),(556,12470404365078758055954),(557,12470512453668838203410),(559,14631469267),(560,14228807826),(561,14631461010),(562,1080994218401956012),(568,1085484071449370769),(571,1053962719663898762),(577,9298140884736309698590),(583,1540279456911474758),(584,1540279456911474710),(585,1540279456911376406),(586,1540278906820018198),(593,123314123386405014953541657),(595,1085466478122246230),(598,8412728726838417309849),(599,1026940025743884441),(601,1026944424662892738),(610,1558296054712647754),(612,1558296054712582170),(613,1558295504352788506),(615,810742502202261534),(645,8412701696994047139994),(647,9297861653862831333457),(650,8412728729037172129949),(652,68917073725758914401157277),(654,9335079443521531822237),(655,1139540462862213293),(656,1026922431410167961),(658,1139539913039519898),(660,2596428233943016878787258321485853),(661,12618009843415447429145),(662,193521630584924),(663,1585335795895246939),(665,576510784042164241),(666,175929444204591),(667,576510782163099662),(669,70371898548246),(673,12618090917005437370455),(674,1585337444088905816),(675,1585337444088905808),(676,1585337444088873040),(683,194620672491619),(684,194621209395299),(685,1139544862318485692),(702,31738066224965565326655522),(703,1621357445551554600),(708,63145347830456800377835441619514777626),(725,13429734148749316948012),(726,307042076882487431396084695084),(727,13429788193594314162220),(732,1139539913509036205),(735,111829881547431942942285874),(736,1139531665762648237),(737,1135039063399416012),(739,175930249535536),(740,9298240006267967209642),(760,940873120095320660024565923891),(769,35365286459720864111280180),(770,1139543212648169648),(774,79172488405073),(786,576529479565672540),(798,9335137998015014060236),(799,3539072),(806,14351864145614343323654),(807,4612194984015327109137),(808,14499438098204019736582),(809,1825580289944514897476308764278790),(810,14315123789751604543522),(812,14942159955973048975366),(813,15089733908562725388294),(814,15089887040847405711394),(816,3481969),(817,3514655),(818,3547451),(819,3383424),(824,3547409),(826,8633913992795529773222),(828,3350807),(830,3547417),(831,3186971),(832,1049437680767467574),(835,3514653),(836,3547421),(837,3383583),(842,3547423),(843,14499591230488700059682),(845,14794739135668052885538),(846,14499591248083033849922),(847,3187043),(848,114852675792881974466011165),(849,3186983),(851,3186987),(852,117570471175457090184601610),(855,4722636725238720970790),(856,14020088509750865256508),(857,4722830383870988599310),(858,2951812344557387202574),(859,3547439),(861,2271877479334687806636249575604240),(863,1288077325875011601),(864,307042983687456028022492430370),(865,4722848401019082522671),(866,986391134678106271),(867,103366643884202),(869,3547447),(870,112443752373284640605503538),(871,576493741612089370),(873,13429788193594314154028),(875,87421510336535),(876,6789090952341407989849),(877,80273610948709),(882,3547457),(885,14647165200672710262850),(886,3285353),(887,3318099),(888,14942313105852063088706),(889,15052993570294320398402),(890,55497419007053436558229601451265015874),(891,1044958823440687288),(892,3383631),(895,3481935),(896,3514703),(898,4722884453457749278807),(900,503638508409663170661393010583121042931746),(901,12507189738243388162054),(902,3383639),(904,3449175),(906,3514711),(909,193528878473313),(910,711649014735487006),(911,3383643),(915,3514715),(917,2515266406971510306941989988876316),(919,80273610948710),(921,3514721),(922,80273610948722),(923,1139540463197847709),(924,1080944184179867760),(928,563012083009781840),(929,3481959),(933,702641815480746012),(934,1053922586415644778),(937,3383659),(938,3416427),(947,130307833077937),(949,990912325216264334),(950,1135030266030686301),(951,134702725243050),(952,123324084749816303177859122),(956,1504255606821888014),(962,1441220604195176496),(963,3449191),(964,1288077325875011610),(965,4722884455657577725994),(967,576524531696156754),(968,576493741612023834),(969,8590426160),(970,132502963200105),(971,13355929156955920621615),(972,3440768),(973,3473536),(974,136128400889713847613745612530154444308486),(975,68725987041368),(980,8855274888140710928435),(997,684627416971264024),(998,2150183023526277184971203076702218),(1014,38688983926947801253593119),(1015,1558304301117038618),(1030,12322906983029065572432),(1031,1135039057962598461),(1034,31133049948863736691679246),(1047,1058448728715944075),(1049,80273610948662),(1051,837749804301860922),(1055,14315123807345938333762),(1057,981864992377716826),(1059,1008886590141939808),(1061,123323641973908741550309414),(1063,1026919683100868776),(1065,104581381609640741120475162),(1067,1558304301049856026),(1069,1441222253462618141),(1071,1135006073687965820),(1073,12618090908207934595091),(1075,5866501515736890392592),(1077,596757225045801650684908077250),(1078,53332287078425),(1079,139104597278893),(1080,5866744739803985289270),(1081,123615100291544634567647238),(1082,1711543788650594357),(1083,14315123789751940145186),(1085,122407096840658888262115334),(1101,59485224696296469153607600217912557602),(1118,576519582350270546),(1127,1099005866924220569),(1174,131953073455153),(1175,12322934004627232448586),(1176,1026942225639678146),(1177,2629919),(1178,8389001245),(1179,157788509012016),(1181,1288059732078313497),(1182,1585320401054597151),(1183,1292603468309823568),(1184,70375254491216),(1185,70375254458448),(1186,4722884455657577693222),(1189,1058448728514674830),(1190,11142297321521979711530),(1192,8855419025868775497821),(1193,3506304),(1194,1360113478899417105),(1195,576491542320398358),(1196,247605539200129040543652315146),(1197,1080949679992578107),(1198,15839617219),(1199,1585329197751664657),(1200,1288079525166702606),(1203,139104596893867),(1204,623994626214584604382704558251),(1205,1139543212648366288),(1206,1139543212648317130),(1207,1139513522008596634),(1208,80273610948694),(1209,5866722219609307922478),(1210,508960090381287471),(1211,1441222253462593561),(1212,1099005867528224921),(1214,53330005327897),(1215,3449143),(1217,9298001285247925452954),(1218,22951780374),(1219,3288653839),(1220,3416379),(1221,2580767),(1223,93469629595694),(1224,123151745228825),(1226,153825742750172195953045889649568328777762),(1227,9335079445721964413122),(1229,70730203939511060128219166),(1230,3481903),(1231,1441222253194059793),(1232,8389091376),(1233,72846451538343741617324062),(1234,14765744323),(1235,13208332681419566800943),(1236,13208337187767973240879),(1237,1932092624492609558),(1238,16980418780),(1241,117269494108169190139822114),(1242,4722830383871055749134),(1243,59822521190289023908253565546727628872),(1245,9335079443522806939842),(1246,38689205292383034577305622),(1247,3416445),(1248,16980418748),(1249,1825580289944514910987658006249487),(1250,986391133402873998),(1251,842260551895662682),(1252,842269348257251467),(1254,576514084456439830),(1255,4722636725238720937998),(1256,12987084341976316436560),(1257,1508776250423607376),(1259,3416411),(1264,1053937981860438171),(1266,139104060137653),(1268,14905419600110645796898),(1269,8633918497494601515146),(1271,981847947531182163),(1272,119853613244499),(1273,138548934582331),(1274,102265051201597),(1275,102265051299901),(1276,131951059804241),(1277,8633787858466026315806),(1279,8634085096041432768608),(1280,8265123215508995563547),(1281,837756402579324955),(1282,70370824732686),(1284,6510313560),(1286,1441222253261217809),(1287,3449203),(1289,9298240005718076661856),(1290,119852807610407),(1291,1135037413930401964),(1292,102816753819802),(1293,1878059874660343834),(1294,2028404384168011861222355525255174),(1295,2170465435547780508135207559380998),(1296,3416435),(1297,131955691233424),(1298,4722636725238720970766),(1300,70372502659089),(1301,9298167940976341516444),(1302,96218677174414),(1303,990912328639144095),(1304,13208332681418425950255),(1305,227),(1306,129207784136843),(1307,83572547854352),(1308,8892393616199057277072),(1310,1139543212648317098),(1312,1058448728581857422),(1313,120960977633482),(1314,1139544862318485724),(1315,13651108582383788974135),(1316,86865042857999),(1317,711652309847171095),(1318,990912328639144083),(1319,3481963),(1321,1139531663749259406),(1322,103915594293390),(1323,96218677321870),(1324,247615514018863101733507317766),(1325,11585073225236054728730),(1327,1053958323832209555),(1328,986403780672577695),(1330,139102986403949),(1331,7583793199),(1332,132505110683753),(1333,14698438810),(1334,130306826453197),(1336,131951059410991),(1337,13577366650333239574576),(1339,13208386729563971436582),(1340,12765628834750780399645),(1341,8412728729038447247554),(1343,1914056233065988110),(1345,5387097863744825712655),(1346,15369699480),(1347,1080983763846643793),(1349,1139543212648112304),(1350,1026919682631098536),(1351,13577366650333239771233),(1352,1139544861244612796),(1353,1053962723422060682),(1354,10551929455767118389273),(1356,70375254491224),(1357,576511335945879578),(1359,563003285842837578),(1360,10551947485560401289245),(1361,38689869460746877603864623),(1362,175930249510941),(1363,986391685037965471),(1364,13356005721448725102666),(1366,1288061931101593622),(1368,1139539913509396685),(1369,102816082509963),(1370,70370824765462),(1371,70370824732689),(1372,1657386792527921249),(1373,3408000),(1374,576529478290440221),(1376,576493191252230170),(1377,2150183021712667094620374800023562),(1378,1139544862318100653),(1379,9298244509318241714380),(1380,130307229155533),(1381,71637267540893067799756994),(1382,129207717552333),(1383,98967590600818),(1384,891425031278863905493223014470),(1386,11437373169657520209951),(1388,8670987639222433071242),(1389,157232243359761),(1391,9335151511563212128460),(1392,846779546229530781),(1393,1012721393541574235948121702410),(1394,15089999657227509891106),(1395,2028456387322249135360833805762570),(1396,12765709907790410276893),(1398,136129065544308750253478729796626371854365),(1399,1657395039200706577),(1400,981886983818403975),(1402,1085463728806281351),(1403,79172487995407),(1407,1504258905759424519),(1408,12618090910408166268998),(1409,626470204061682465020520759490),(1414,576493740806717457),(1415,132505111232621),(1417,76473265980769211464089794),(1418,129207784521837),(1420,1139544860908806301),(1421,1139543211641364653),(1422,127557845844085),(1423,8707709930654252056605),(1424,15906463915),(1426,277331515939597768003812868140),(1428,247606446115881703097323814922),(1429,990912328102273183),(1430,15089945614031377539106),(1431,103366642786331),(1432,1288077325875011598),(1433,6494042136250133119110),(1436,1288114711418036255),(1438,1062978719844114637),(1439,76473450479740094625972418),(1441,8855419025868774957083),(1442,277331515939561726010775109666),(1443,12619077197077225750535),(1444,183624683593798),(1445,1012735900393173226457181380626),(1446,14315231909132372639788),(1447,990912328638914717),(1448,70376328274008),(1449,1085496717980950733),(1450,193521630584920),(1451,1630361895557636173),(1452,13318999609771288756258),(1453,193520556802136),(1454,76473192009122789901680778),(1456,1441222257891827768),(1458,842271548018737298),(1459,102815746965650),(1461,12618090910408166268950),(1462,175933739761724),(1463,139102986395829),(1466,76171182131326297667141807),(1469,123314123386407213708361757),(1470,120960977158219),(1471,8043483056850581823504),(1472,1053963273782329548),(1474,1139544862318362829),(1475,103366643843242),(1476,120960977633355),(1477,10551947485560669921311),(1481,1504264404458881038),(1483,11437373169657520111641),(1484,8412728727938801418434),(1485,576510784042164246),(1486,102816485294234),(1487,98967590600758),(1489,1135035757280059467),(1490,139104060408025),(1491,2066283061724846432270),(1493,1085463728873414798),(1495,1058449279075868826),(1496,986375739837407374),(1498,120960977551507),(1499,1139543211641249949),(1500,1085463728604979342),(1501,120411087610010),(1502,66196437098682903925309578),(1503,1630361895557619754),(1504,1544793502637580330),(1505,842260551895662646),(1506,1058470171877130378),(1508,29922832695026112912244742),(1509,139102986313901),(1511,103366643761299),(1512,1139543210836074669),(1513,8634085116382599127127),(1514,1288079523287638030),(1515,76472970792326687394119834),(1516,1008889887065841751),(1517,16443138194),(1518,1950085030084952078),(1519,896344759033901351275193958474),(1521,873796744135131270),(1522,8782600301256811027701615930105870),(1523,1441214006856900633),(1524,7158124910807975280774),(1525,1441222253462552605),(1526,96768768655499),(1529,11031603344631304355874),(1532,576487143736950822),(1533,11437499272096421175334),(1534,68723436568618),(1535,175928370495544),(1536,119852807479319),(1537,76170997623352613229904026),(1538,8892344068353730928655),(1540,986404327542382734),(1542,10201784459),(1543,14832787602),(1544,123151745146919),(1545,8634058074443668545626),(1546,132506990543049),(1547,129207784546474),(1548,86871082655759),(1549,1504258906229702670),(1550,12322888965331752198158),(1551,1008885488952279121),(1552,1008892086827352125),(1553,1058469622188712090),(1554,8855274911783164182555),(1555,1085496717980573866),(1556,1067478468093370536),(1558,70372703993885),(1560,1080994218401956011),(1561,163425616307353245215308726278),(1563,8412526042313250930856),(1564,1062963873080803382),(1565,1062946274518941713),(1566,3948017612972844777486),(1568,86867257647134),(1569,9298244509318241452204),(1570,842260551761551502),(1571,986399381686542483),(1572,102816753819818),(1573,101716571013289),(1574,1139513522142945450),(1575,480374841093338395980164317318),(1576,788217356300238983),(1577,842269349196808334),(1578,1135026963334570077),(1579,68725986533393),(1580,123159598211216),(1582,6936466715207572832285),(1583,1139543212648366256),(1585,1504261105521393734),(1586,12323478933583933390862),(1590,63229100056630),(1591,9335151511563211866284),(1592,8670987648018593210506),(1593,1058470170803527855),(1594,788223404620783751),(1595,14563418204),(1596,891425031278863905493223137352),(1598,8892141388778314014750),(1599,10604445719),(1600,18777373921608059924081185396179214370),(1602,72846193360509896266252482),(1603,1135039612953428137),(1604,1020139063865796266407922106416),(1605,131947905556534),(1606,716156463526002742),(1607,76473265944722270892425372),(1611,120406858768467),(1612,13208386729564038815782),(1613,1080947480969617497),(1614,702640713217220636),(1615,576514084724908058),(1616,96768767614991),(1617,59487841451501625295229686656497401895),(1618,16175112368),(1619,138546787311687),(1621,8043483056850581823569),(1623,12618581872587074895894),(1624,96723363809133164656787503),(1625,13651113095330339184727),(1626,1139540463198101692),(1627,1062978719843836079),(1628,1026919682631073959),(1631,134154915610729),(1632,8634089657373004750986),(1633,8670843516337842946223),(1634,990912328102273181),(1635,96768432914478),(1636,79167991635984),(1638,9298240006267967250602),(1640,120410617364555),(1641,66195846802871445708161179),(1642,1612345298024849446),(1643,11437499272096421175318),(1644,1139513522210095258),(1645,986391133402144811),(1647,7158178969948368552070),(1648,810742502202212376),(1650,1914086472320417806),(1651,846779546028318867),(1652,2535548817784198423396314847182882),(1653,981870484633411611),(1654,277330306792417224490123542568),(1655,1008926170479853643),(1656,83566574952471),(1657,1053944571010342955),(1658,67707889381477186628796509),(1660,70729023428980979902242951),(1661,10200801303),(1662,810742502202146832),(1663,98967590600806),(1664,563012083009732650),(1665,11437373169657520111647),(1666,3367548648892260790728930442054176270729756678),(1667,10551803352778528759833),(1668,1008893184392421391),(1669,1441222257086529583),(1670,1441222253529718809),(1671,11437247068317056942099),(1672,837719562094108699),(1674,96721223748140282277789752),(1676,16616688715104353277841031299877453839),(1677,123616354661145993307029538),(1678,12618554794363924963350),(1680,1085463728873529489),(1682,1139540462795194525),(1683,122408351372412926619615298),(1685,1630397080600928330),(1686,747805852612901954708832616486),(1687,123315045737123898500644930),(1688,1058470171944280203),(1689,10847144907794660253719),(1690,1914089222441812010),(1692,53330273763357),(1693,594245071879327059109264850984),(1695,1085496717511073962),(1696,9298244509318241558704),(1697,122407096840672632358789126),(1700,96768768655375),(1701,96216797290539),(1702,20771215915288153484462606280588328994),(1703,792729753094307879),(1704,986403780672307293),(1705,990912328102002771),(1707,19109680895795185690677187267669344262),(1708,131948911910951),(1709,626470506071744914045481230512),(1710,128104917229738),(1711,1026919682966642856),(1712,1049464069583937707),(1713,10884029392041627942946),(1714,1099010814726447257),(1715,108203104088588605979025455),(1716,8855491099955487432747),(1717,86447494243346119557873678),(1718,6862891436128740794384),(1720,131948912238663),(1721,9298239962829606887517),(1722,1585399025598472284),(1723,1134990677303369817),(1725,684603224963620951),(1726,846779545692659869),(1727,2891904),(1728,9298140900131283918875),(1729,131949046538321),(1732,1080950778497736734),(1733,8043618117555973234715),(1737,12322934004626560786446),(1738,981870487519322139),(1740,1134993977180651535),(1741,11584825526706189361181),(1742,11585118260681968443421),(1743,1932103070188789786),(1744,8633913992243559088167),(1747,12322934004627232448526),(1748,1360149213027319846),(1750,1080951331475030040),(1751,1585329197751689245),(1752,1139531116342124698),(1753,203417369329699),(1754,76473450479738993235148974),(1755,76473450416684750496833712),(1756,13355960682153648021546),(1757,132506990543017),(1759,130306893635789),(1761,16175112400),(1762,76171219020328988810018988),(1763,11142342383907002245162),(1764,716157013348958347),(1768,14020088508102268911645),(1770,96768164479022),(1772,1540287703248683030),(1774,1504322128349626382),(1776,157232243326993),(1777,1585337444088897613),(1778,138548935016509),(1780,79172488536113),(1781,1288061931101593614),(1782,1012654900665982928595003195398),(1783,263428181360421780635496286637532008961690532195713030),(1785,1062970470955974770),(1786,576477796478664718),(1787,576529479028670524),(1788,770185909051547674),(1789,1058448728514699406),(1790,4722848400468722704410),(1792,123616354679158742884614178),(1794,8634062617628936134794),(1795,4722884447410435317786),(1796,626470506366924344423232323729),(1797,183632468197446),(1798,12765664862997775466522)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577052 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x279420085df02b5 0x236a025cb6f0c12 0x129c3d88083136a 0xc1c18687d50096) (w 0x2364458828f0062 0x359c46d407591be 0x1d42f580bb8aee 0xf446f8883009a)) (q (w 0x1d0c46e801b11c2 0x9c434803f0f36 0x238405d888280eb 0x9c3cd874310d2) (w 0x18fc03a88e300be 0x20f446b803f11ba 0xf446f8883115e 0xa400d802710d2))) (q (q (w 0x9e1e982ea8037 0xf619989e10661 0x18fa01fc4e71281 0xf34209405f8052) (w 0x2ee01483ca80eb 0x215a07ac9690449 0x2214447810988a2 0x20a20c1c89302b7)) (q (w 0x42640d88250212 0x14400e82291439 0x198c55a819d0652 0x7f655d898912a6) (w 0x89624c849d0de5 0x88c116806110c1 0xd046168329051e 0x220443e863f0cca)))) (q (q (q (w 0x11da134c139111e 0x203213bc0050006 0xcc5f142e98492 0x2502175c94b07e6) (w 0x7fa177c64309fa 0x37e41c0c28d14ae 0x21f41a083ad8292 0x12521e5c8850052)) (q (w 0x224c22885551782 0x88c44683a307b3 0xbac19c801b111e 0x2f0c0d380fd17c6) (w 0x2c44088850796 0xa3c61d84108797 0xe8c2ca89a10492 0x1eac43e888d145a))) (q (q (w 0xf340d9889505d6 0x69c282801b1526 0x5b43b58c0909be 0x220400580290796) (w 0x69c0d88c0c8797 0xeb4442440582e2 0xa41e58833080a 0x2aca1d6c87d0682)) (q (w 0xf2c41983ad1786 0x9dc1ec8884875b 0xbac447888d0746 0x6c07e80031102) (w 0x9dc616887c84ef 0xa4146828f0446 0xeb40d38033005a 0xce3f881a3005b))))) (q (q (q (q (w 0x68e01482a30f25 0x323a13bc87d0682 0x9dc44885b1015a 0x9de3f8850514a6) (w 0x22544d08d4b0f21 0x5ec1a0826904ee 0xeb4002800310fa 0x1eac3f8802d0272)) (q (w 0x16420bdc0290366 0x1c7c3a987ef18ba 0x13845b7426987a6 0x164c2aa889284ef) (w 0x88c1e983ab0797 0x22345208289111e 0x265c2a5802a87b3 0x2ac31c87670bbe))) (q (q (w 0x2e7c15a876f06ae 0x2e1a015c8811116 0x9fc01581df14aa 0xdd418880e88057) (w 0x1ca437286890157 0x2254279834f0fde 0x21fc444888f0056 0xa3c01487ab1062)) (q (w 0x3a65198c708057 0xc0fd83d90056 0x1f3c0148139002e 0x9dc6cf402b910a) (w 0x9de1e983cb0eb6 0x2ae279834f0155 0x167c37d8b1f1435 0x10ac2ec839d18c6)))) (q (q (q (w 0xaac10d8891006e 0x225444682771abe 0x1b7434287690156 0xcbc147888f04d2) (w 0xa34145894b0446 0x5ec0b988850056 0x6c43d580290f9e 0xb409c80330366)) (q (w 0x222444583ad002e 0xae3f8883110fe 0xaa016c3410431 0x26ac4a94033834a) (w 0x2b2a055c3a3006f 0x17ac379861508ce 0x30ec20f84250312 0x306c448865d0832))) (q (q (w 0xa8c14d829f12ee 0xb436e8701051e 0x2224445866712a6 0x6c418887f1102) (w 0xa40d887cf111a 0x2efc442417b80ee 0x30e2134c5550437 0x140c44a8a170c9e)) (q (w 0x223c270854d0a0a 0x15441fb8b8084ef 0x8e414082771656 0x2a4c22e80e30672) (w 0x21f404e809b1066 0x2643d5803302f6 0x2a213bc7f10056 0x132c0a381810072)))))) (q (q (q (q (q (w 0x13b4278867113ae 0x104c61e87030df6 0x138445e403987a6 0x114401c84190aa2) (w 0x22244478277110a 0x2f403b883110fe 0x6c01481b10f9e 0x20cc3f880990f56)) (q (w 0xe6015809b013a 0x300a054c4bb01d1 0x136428283631466 0xb3407180a9110a) (w 0xe41208baf07e6 0x2643d5817b10fa 0x27441980330fe2 0x1e7201cc02b0136))) (q (q (w 0x22f45a3839f083e 0xf4c5808c650306 0x21fc44484bb08a2 0x1c5438088931062) (w 0x3a644789530e4e 0xfec20982811875 0x38c5c083cd0672 0x22145498bbb1656)) (q (w 0x2643d5807701d2 0x27404d8833017a 0x254c38084970036 0x2a4517888481d3) (w 0x152c07483f301c6 0x5ec43e88930072 0x20cc3d580330052 0xac04d809d0132)))) (q (q (q (w 0xa8c4d0402b8fe2 0xae0d6802a8067 0x219a01cc0291afd 0xe42a485450852) (w 0x10a40b240a98052 0x6a40d787f10f56 0xa4054886d0f9e 0x223a054c02b110e)) (q (w 0x4741f9802314ee 0x1e1c05e80e3092a 0x1bf404e89730e22 0xf346468411138a) (w 0x28bc5958ab3088e 0x1f3c0c9826f02e6 0x155437a40e98746 0xa8c3c3870115a2))) (q (q (w 0x21f45f5879912a6 0x1a7433c874901d2 0x274427084fb16f6 0x10a433386dd0e62) (w 0x6a40d787f10f56 0x127444687cf0746 0x21fc444886d0932 0x221401588870052)) (q (w 0x10a44a180e98152 0x47601588870052 0x2acc1758e0508ed 0x9320bdc173138a) (w 0x294c690860502e2 0x22441478419034e 0x250c07e889509c2 0x2af454c8b511a72))))) (q (q (q (q (w 0x5ec43e888d0156 0x1eac04c81ab0fe2 0x2a444280e9023a 0xac44380291102) (w 0x2a621489428057 0xae449802b1105 0x6412c82e11439 0xdcc0608131041a)) (q (w 0x37da060c19f0266 0xa3c01840e98686 0x5ee01482b0823b 0x3041b741818676) (w 0x60e0148ab48183 0x2aea106c0291409 0x13cc401424d8052 0xeac2c942779246))) (q (q (w 0xbae0148030851b 0x2d9210ac2151125 0x2b02122c82f048a 0x262c6ce43758586) (w 0xdfc2c688c2873b 0xb040ce439f86f6 0x454184830b067e 0x281401887930d2a)) (q (w 0x1952160c0290c7e 0x6543548327067a 0x255c15489b28757 0x199407683ab156a) (w 0x234076c0290c7e 0xb0419f830b010e 0x199c36e837106e6 0x297c54942c18052)))) (q (q (q (w 0x2e6a1d5c00b02ea 0x8744b543ad820a 0x35c09b421d8c0a 0x12bc18a846101ba) (w 0x1161c98391008a 0x166218ac35b1af9 0x125c30d43cb9466 0x1016155892487b3)) (q (w 0x2b8220fc30d174d 0x24420b442586b6 0x110e04883508877 0x115e26d8a2b09bd) (w 0x119e151893715b5 0x17da23ac2a7109d 0x2f7431f447d941e 0x12964ff88f888ff))) (q (q (w 0x1c4454c8c970921 0xa5c53944a78f32 0x11e1d180468957 0x12c628b83590b81) (w 0x23b2070c0e10bb5 0x130e47884bf80e2 0x254a038c0711005 0x326c47e44c78052)) (q (w 0x134e1cb8b02899b 0x130e2fc84510985 0xdc226bc7151a39 0x120c40e44eb901e) (w 0x13be048882289db 0x13c64fc8c1f11f9 0x2582280c34f0f45 0xedc2be40ff81fe))))))) (q (q (q (q (q (q (w 0x140e04087aa876f 0x143624f810d0925 0x334a1cec39d1559 0x20410a4523865e) (w 0x14e60ef8c4c8a63 0xea232cc3108ca 0x17aa01dc3930c0e 0x3640d345418b06)) (q (w 0x154e2b58c288a97 0x309a2cdc2971ad1 0xe540c445a7847a 0xe563228b608313) (w 0xda22dac6491a15 0xe6401d43698c8e 0xe662008dbe8077 0x38121fac64707e9))) (q (q (w 0x27041dd44018016 0xf7655883dc8777 0x2b0a006c1e50019 0x77402241e5838e) (w 0x119623285c2808b 0x355a2e0c6431579 0x2c12245c386fa 0x13ae01484ea848b)) (q (w 0xdc22e2c6431bdd 0x1a2c36e85dd8052 0xe3c01d45ed833e 0x3a632280e88077) (w 0x2d42022c38b0089 0x904601438f8c8e 0x12e189804a8bdf 0x2cc2189c64b0a51)))) (q (q (q (w 0x3142294c653009e 0x7ec14245f5824a 0x4646ec41fb813a 0x13c00f82ca850b) (w 0x18661478d488c2f 0x3772310c5610ae1 0x364c475418d831a 0x18b646987b311de)) (q (w 0x1efa320cceb1b15 0x9246c946458106 0x250c2878a988c8f 0x288426189f08a1f) (w 0x139c3eb44c3837e 0x15242a3849f1aee 0x17a46b085e48c97 0x1ee60b85b300f6))) (q (q (w 0x221c3ec83ad113d 0x1fc21d6c81d11ca 0x13b44a045b38282 0x193e5d188f289db) (w 0x18f232bc4291281 0x198c1c6465f80f6 0xa8c3d2438d92a6 0x13b440e4669904e)) (q (w 0x19ae048882689db 0x27cc3f9834f1159 0x11d615584748ce3 0x137a33bc3a3091d) (w 0x208a33cc4db181e 0x263a341c88d0232 0x21aa344c1e703e2 0x1f7a23dc47b1262))))) (q (q (q (q (w 0x19dc248888d021a 0x30602780c08d1f 0x1502349c4271151 0xdec37a45418556) (w 0x1ab6208869987d6 0x124424783a30d05 0x1b4649687928d93 0x15142a484211a5d)) (q (w 0x34bc19582a48a8b 0x1952152c421084e 0x82c315887504ba 0x792195c37106de) (w 0xc9c192805504a6 0x4be1da812e86e3 0x1974078825b0315 0x3c61c486f30ce6))) (q (q (w 0x1e4a0c5c0fd12ad 0xa6440a425b8cd2 0xd0440142998106 0x1b561e984128ce7) (w 0x4643318adb0f55 0xb236fcab512a6 0xc343eb46e1852a 0x1ba668888848dcf)) (q (w 0x96a37dc4510509 0x16fc48c425b8052 0x237c49288ef123e 0x1c0e14b85d88dfb) (w 0x151c49e849d16f5 0x5241a087908e1f 0x2a6465589428e27 0x1c8608680aa8e3f)))) (q (q (q (w 0x9041c383830b39 0x1c961d886f28e47 0xc2c43b836d0ca9 0x224359436d8612) (w 0x44c68747298456 0xfa41f8858c8e7b 0x844103857087d3 0x1ee5a9807a8e7f)) (q (w 0x22923a2c6430c49 0x223a3a9c8a70aaa 0x3394348475798da 0x1a466f084290102) (w 0x15fa3acc22d1299 0xa4124475b8ea2 0x181410e82b28ebb 0x1dce35582368ed7))) (q (q (w 0x1dd62d88b3d0c79 0xf223bbc4211281 0x1fc5f2421f843e 0x232c41487c100ff) (w 0x1fe14a807e8793 0x23f447d84a517bd 0x24741a788008ef7 0x243c65988d68f3b)) (q (w 0x1e962b2855f11ce 0x1ef2261c4c31575 0x20923d3c7bb0b7e 0x1ec6411881b0b7e) (w 0x240203fc07f0c7d 0x1ee644f88fd06ba 0x26844a085d101d1 0x176416d8e008ba3)))))) (q (q (q (q (q (w 0x9b42cc47d58c4e 0x166615187bc84db 0x29a23fbcd7b11f1 0x87c30d480f8832) (w 0x72c5df8850843f 0x190c01f4821838e 0x11fe57b847e807f 0x2dd2321c1b91bd1)) (q (w 0x9b6120826d199a 0x20b604e809b0e69 0x2a64417cbd911c1 0x2f1241dc8ff0052) (w 0x1444662483d8446 0xc340f88b9690af 0x1b2c47088931236 0x1f9401488790c7e))) (q (q (w 0x138c21086f290c3 0x378c2518a991286 0xc2433c9530e66 0x1f02434c2930622) (w 0x218443c82950376 0x6ec0d883c890d7 0xa443c890f10b2 0x201a1e4c86b10c2)) (q (w 0x18fa435c34f036e 0x132a1e4c0290792 0xd82436cab50192 0x243c4658859052e) (w 0x21b21b0c02910f2 0x21b64a98727029a 0x1ca457c1b510c1 0x27a433680ef068e)))) (q (q (q (w 0x196432686f316f6 0xebc012841b01d6 0xa44048843b0826 0x3c2039c13d018a) (w 0x21d41a7862908de 0x9f42c5857481df 0x3c40f8889281e3 0x26ec54589211236)) (q (w 0x106c20380ef1252 0x138454c89410eee 0x23c403983cd09b6 0x31445788070282) (w 0x67414782930272 0x1b74048853b17ca 0x1c043c3899d137e 0x199c31f86870cc6))) (q (q (w 0x254c3cc879b1576 0x244448788cb10b2 0x4a40148879119a 0x28c43083c911fe) (w 0x104a039c361124a 0x13641e684e113a6 0x30c26a40a389be 0x3dc34583cd0e62)) (q (w 0x30e0518139033a 0x243c465885900fd 0x1cc3e0802910f2 0x181428f876a80e7) (w 0x8444ca40ef8b62 0x198407087030772 0x6a440340f18f36 0xa44a084e901ef))))) (q (q (q (q (w 0x20a443083c911fe 0x2182094c41900e6 0xd860398829035e 0x22ac10c8cdb08fd) (w 0x1f0414a80290dc2 0x21e409488f106c2 0x1cc41481a9100e 0xd3c07b412990c2)) (q (w 0x1ce039882910c2 0x21e41b082af0f81 0x1ce03980f78052 0xbbc1588687025d) (w 0x4be27e89530b82 0x3bc4b585811375 0x246c14c889281df 0x3bc492843311c2))) (q (q (w 0x244446681291252 0x21e41e488ff00e6 0x24a2077c3610f82 0x3dc19d807314ca) (w 0x11b407842af89c2 0x10cc1fa836912be 0x199c3988a29052a 0x8441dc8cec81e3)) (q (w 0x16ec01d8b8086d3 0xcec4a084e10c76 0x28a416d80f1124a 0x1f04077892101ee) (w 0xa41e488ff06c2 0x2164465890f10f2 0xd8430680731252 0x1b52077c3c911fe)))) (q (q (q (w 0xf2447f860d15ee 0x254c380836111e2 0x248401480ef10f2 0x25ac307855a81df) (w 0x1da4157870281e3 0x249421986671282 0xd843e080ef01e2 0x1cc49480f70676)) (q (w 0xa41e488ff0252 0x199c644407390f2 0xa8c21980291282 0x6c447f40ef8676) (w 0x6bc49287c101de 0x224c186803081e3 0x23fc07787c081ef 0x3be4fb81ad0356))) (q (q (w 0x1cc144828f01ed 0x249432480f10fca 0x3bc1208baf034a 0x3be492833b00e6) (w 0xb8400c831d0595 0x4c40998301009e 0x19f436582150f12 0x224c08c88cb0d2a)) (q (w 0xec52140199052 0x23845c588f10a22 0x224c014863f0d2a 0x1cc63988ab13ee) (w 0x28cc07788290676 0x3c6590863a8077 0x23c418285110d12 0x22ac4fb8b8b063a)))))))) (q (q (q (q (q (q (q (w 0x85409c8077175e 0x238444981190f12 0x18fc34a86cb0076 0x20a419d80730052) (w 0xc0201dc91b01de 0x1b2c0828ab5063a 0x188c3c940ef8c7e 0x67c30b819a81ef)) (q (w 0x262c6f541299196 0x167c0cb41319b3a 0x65e21382ee8267 0x17a2034ca8b00d1) (w 0x14e2157c3bf0776 0x4a418042e18472 0x20a444983e7020a 0x201c1a083470366))) (q (q (w 0x1f040dd86430fca 0x254c151897f0cc6 0x243c42c80310f32 0x182c24241298c92) (w 0x114c088819886c3 0x109c24584148333 0x9c49043bb871e 0x234436865a877f)) (q (w 0x1bfc1e986d5010e 0x1bfc63187250f36 0x216449083c98f36 0x1394236890f1196) (w 0x13a440381ab1052 0xf9e01489431282 0x22ac0a9803b0f21 0x105603982230482)))) (q (q (q (w 0x1dc0ce84c11725 0x20a41f384150512 0x1e6c37f80730356 0x24a42e589530cc6) (w 0x2504274880709ce 0xd6c66143e78052 0x10ce29e882e882b 0x10cc0d485331051)) (q (w 0x1cc46684151156 0x201c27389291286 0x1056014894109d2 0x243c46588590791) (w 0x2504272894308da 0x1f0420a89210052 0x6a441743c987ce 0x13a440383c91052))) (q (q (w 0xa44a189410a7a 0xf9e6f684a28793 0xf34521839309a5 0x244448d88e1125e) (w 0x13843cd86ff119a 0x23c42e580291282 0x2c743ea43c98792 0x4644c38303060e)) (q (w 0x224c0d48829042a 0x243c42c88e117b2 0x1da43cc897f0a7a 0x254c33186670f1a) (w 0x201c0148943092e 0x15dc2d0841585de 0x25044a183b91a5e 0x29cc3a0820f1196))))) (q (q (q (q (w 0xf2449486670ed2 0xf2648780291242 0x199c3b480f70bb1 0x173c20a40f79252) (w 0x34bc2bb80f7041e 0x243c01489411196 0xc2444940f79252 0x15c448d44158562)) (q (w 0x97420a865d040a 0x3dc2ea85db0c46 0x349c697873b0ab2 0x1e1c48788cb10b2) (w 0x250433387690f32 0x24a41e485870052 0x3dc24e88e081ef 0x24ba07bc0291286))) (q (q (w 0xc2432e822507d6 0x1e4c158829d0542 0x1bfc48788cb10b2 0x2384449891b0f36) (w 0xec01489431282 0x3de2e583c901ee 0xf2662f860f1489 0x1d3c2ac8c791235)) (q (w 0xf244948d270e76 0x1e1c48788cb093a 0x250427089430f32 0x161c07b89250052) (w 0x36c1ca88aa8793 0x238206dc073119a 0x181c65f43c98792 0x14840f38a430ae6)))) (q (q (q (w 0xa241458a53079a 0xe8c03b88f10822 0x246c5ec8c1b05d2 0x1e1c29e891111c2) (w 0x125c3cd86ff0f32 0xa44a084e11286 0xa261e4892100e6 0x5c16a82a90595)) (q (w 0x79c0ff8d03060a 0x1e2403b804f0516 0x20fc41482150232 0x2f6424e88930352) (w 0x243c465885911c2 0x25fc643853d00e6 0x11b44a986630f32 0xf2407b89251286))) (q (q (w 0x24a4177880709f2 0x3de01489410512 0x18242ec8405159d 0x18ec5e586390b3e) (w 0x224c1858ce91252 0x232c42c88e1093a 0x13840148073121e 0x1e4c018833b051e)) (q (w 0x250c4a080f7051e 0x3de01486670ed2 0x8940da842f0f81 0x2384449830b15ca) (w 0x243c46588591076 0xd3c40380310a7a 0x14fc01489290f26 0x34ac490428981ee)))))) (q (q (q (q (q (w 0x5a41e68baf066a 0x23c42708623198a 0x22ac144879f1532 0x24a41a785c7100e) (w 0x293c33386dd00e6 0xa43c9833b0f36 0xb2e18588928513 0x2dbc56785411b05)) (q (w 0x9441e4c41900e6 0x21640be82cb06aa 0x1e4c16d80f7121e 0xc6430e80290062) (w 0x9945c342cb8512 0xcec5b783c90c76 0x2a6427082890f26 0x20a2132c0f70052))) (q (q (w 0x25f43f281a90582 0x243c46588591126 0x9941e4c9f71156 0x1e4a132c0290f26) (w 0xefa1e4c0290792 0x23843c48139175e 0x20a412a825f11e2 0xb2c0d483550a22)) (q (w 0x1cc487885902fa 0xb6c19d89530cc6 0xf2418c861d0f26 0xa4018830b0512) (w 0x97e449897d0fca 0x197420d822511c1 0xc2c12f88070696 0x243c46588591126)))) (q (q (q (w 0xc43c982db01ee 0x249212fc2650052 0x26430642658bd6 0x261c14588e1042a) (w 0x1644203857303ce 0x248448d802f0446 0x15042f486050b3e 0x293c3cc878700e6)) (q (w 0xa44a986630f36 0x360c14780f70832 0x174c132421581ee 0x3dc20c82150aee) (w 0x238210ac25f051e 0xa92132c91b0746 0x193432d82590d72 0x281402b80231792))) (q (q (w 0x1cd441480bd033a 0x154c04b809905a6 0xa1c5f6828b082e 0x15bc0f38205130e) (w 0x183421482650ae6 0x17a42f5891b0aee 0x243c46588590a82 0x1e343cc878704de)) (q (w 0x198c3cd86ff0cce 0x3dc20c802912a6 0x854494825f051e 0x8e07b8d8300e6) (w 0x255a034c0690c09 0xa455a82b1063a 0x265c28a8de481ef 0x8c47f88cd1222))))) (q (q (q (q (w 0x201c1a78df2842b 0xc343f28215036e 0xa43c980310676 0x1d9c12fc02311fe) (w 0x1c844704265851e 0x1f04151825e850f 0x24441cd84371592 0x288c01188ff119a)) (q (w 0x8c47f854f124a 0x22ac19d8b2e84bf 0xc346838d0d12ae 0x201c3f281051276) (w 0x6cc0dc81bb1052 0x199c36e802311fe 0x23c2144c63f0d2a 0x27dc41683e5188e))) (q (q (w 0x6b41458bed0daa 0xc0c41481e7130e 0x8c47f8073156e 0x1c0431f86cb1242) (w 0xac419d803112a6 0x1cc08688e080e7 0x23c2039c7e5061a 0x2f54209813916fa)) (q (w 0x201c414808115b6 0x10d403981b70362 0x153414487c104be 0x18fc4a986950e02) (w 0x23fc20c82650052 0x46447040738046 0x97e3e08029156e 0x8542f586150aa1)))) (q (q (q (w 0xc3401882b1051e 0x23fc03981b10fca 0x97c41480290046 0x18ac5b68b0e84bf) (w 0x13844cb82151252 0x8c47f88cd1222 0x12d43f242158052 0x8c47f8031061a)) (q (w 0x6ec12f42658052 0x1f9212fc02311fe 0x154424b825f050e 0x199c36e878d042a) (w 0x23fc039891b0052 0x1e346e842158046 0x201c49480290cce 0x154428c84e1132e))) (q (q (w 0x8c47f88cd1222 0x85449280731242 0x67c18680c080e7 0x20a43f281051276) (w 0xa8c3e081b30376 0x99436e867b0d2a 0x125c01486670c7e 0x243c465885900e6)) (q (w 0x854492802311fe 0xc3409482b080e7 0x8c47f81bb0fca 0x8c43588fe8183) (w 0x2a840d888288253 0x18ec470850511e2 0x6dc40389f708ca 0xc343f281291252))))))) (q (q (q (q (q (q (w 0xa8c3c980310676 0x23fc2e580c10f82 0x1a5403983910046 0x29e447840c18c7e) (w 0x321441484e10a0a 0xe4449084ad0362 0x233401188ff0726 0xa3c0c441299222)) (q (w 0x4a43f2830d0062 0x24944a98727100e 0x8c47f80730182 0x125c00c88e08253) (w 0x1f942a8830d1a1a 0x4a40db81ad0a36 0xae433386dd0c7e 0x1cc1c980c1124a))) (q (q (w 0x2444466802311fe 0x642c08ac68033 0x244406089250572 0xe4401188ff119a) (w 0x6601480730726 0x6c43e085311051 0x238401188ff0376 0x18fc34a830d0fca)) (q (w 0x1a401d40238052 0x36c19d828f1252 0x1b7401182b10062 0x6448880290cce) (w 0x8e2ef8d5c8033 0x17ea00cc0191125 0x193437582bf089e 0x16bc360875f0ec2)))) (q (q (q (w 0x8412e820f0b9e 0x9f45fc83b300a6 0x1d0c31f86b71932 0xfb455d8a210f36) (w 0x66a018c555051a 0x924631403b8a52 0x30601488bc80e7 0x20fa06dc2a30f41)) (q (w 0xc92094c4e309ca 0x6261618bfb04e2 0x23f447c84f10531 0x224210ac8870f6a) (w 0x26f2124c7e3021a 0x32ba12fc3a30852 0x2f6a132c7d9021a 0x123400d40df81be))) (q (q (w 0xa2628284d8850f 0x86e44787570435 0x62145c5051349 0x9bc56c42998be6) (w 0xac608c801a854b 0x164a15fc7890035 0x2aa118c23107ae 0x187c3c740ab8052)) (q (w 0x1e6c527858d117a 0x69a165c02907a6 0x19a417543bf8132 0x22a44ad87928793) (w 0x1e342f844058052 0xa433386cf1536 0xe36014838c882b 0x2ada070c02901c1))))) (q (q (q (q (w 0x5340cc442f8052 0xb0c18483708333 0x24fc6f043718416 0x62a219c0290852) (w 0x20c664418b8052 0x10ee0488816886f 0x15221b9c02906e5 0xa42ec444f8052)) (q (w 0x11fe014862a88a7 0x189a269c0290bad 0xa42a344e58052 0xdbe014836e8a2b) (w 0x255a28cc0290bb5 0xa43f6451f8052 0x14c601487988a53 0x1c12299c0290f35))) (q (q (w 0xa44bb45478052 0x153e0148a248a93 0x25122a9c0291285 0xa43c745598052) (w 0x16ee01489408b17 0x1b3a2e7c0290c49 0xa468645d38052 0x162601485888bab)) (q (w 0x5922ebc0290d85 0xa43c541658052 0x176e0148bf88bb3 0x26d22efc0291419) (w 0xa429d45f18052 0x17ce0148c9e8a77 0x267a306c0290f21 0xa458646178052)))) (q (q (q (w 0x189601489cc8c3f 0x273a313c0291545 0xa40b146298052 0x18ae01486a082c7) (w 0x1aba31cc0291451 0xa45cd463f8052 0x40601481008c87 0x3452324c0290d65)) (q (w 0xa44cd46618052 0xd4e01483528ccf 0x2f92336c0291bc5 0xa4703467b8052) (w 0x1a86014885a8cfb 0x7f21bac02906e9 0xa410441fd8052 0x14de01485368413))) (q (q (w 0x9a146c0290519 0xa417440278052 0x129e01484a685d3 0xda357c0291be9) (w 0xa432540378052 0x143e014850e8c97 0x191a0dfc029037d 0xa423346478052)) (q (w 0x1ace0148cb088cf 0x1b7a35cc0290e3d 0xa436846c38052 0x1b4601487128d9f) (w 0x37f236fc02915dd 0xa407f46e18052 0x1516014854481ff 0x13b2375c0290e1d)))))) (q (q (q (q (q (w 0xa41d644ed8052 0xcae014832a875b 0x472381c0290e51 0xa4434411d8052) (w 0x1fe014807e8e0b 0x195a2e8c0290ba1 0xa426146578052 0x1c3e01488668987)) (q (w 0x2a2051c0290145 0xa409740a98052 0x3be01480ee825f 0x21b2061c0290185) (w 0xa401847138052 0x1ce01480728063 0x1772014c02904bd 0x195419f832304a6))) (q (q (w 0x1b94185830905ee 0x256c454425f8cca 0x10e25b80428647 0xc1425bc97f0a61) (w 0x9de1e982768e3f 0x2402390ccef0ef5 0xc340bd47258b76 0x1f0c3bc89008e53)) (q (w 0x162419447358c9e 0xca60a484f3068a 0xc04d82430701 0x90e20c85148137) (w 0x147a1a2c4b70605 0x155469a43818586 0xff436e44b78a66 0x229c2ac88a48b13)))) (q (q (q (w 0x114c1db84d28e77 0x134e5968770876f 0x229c4528d6710f9 0x10c62188c808e83) (w 0x1d86454838f113d 0x221a3b3c77f0d99 0xe023b5c891071e 0xe063f18891061a)) (q (w 0x31e23b8c2c30dc1 0x14c43c3888d0eae 0x2cfa3bbc01b1112 0x1d3c3bb43df87be) (w 0x21fc44484210de2 0x22441ef84f709f6 0x1fc424b844f0832 0x2d54445888109c2))) (q (q (w 0xf7e63b8039092e 0x13ee1ef84b5110d 0x2e143ab85fd0b15 0x10d628b8435043a) (w 0x14c1db85d9111d 0x19642cf85b70446 0x754053863b170e 0x4b419d834b00de)) (q (w 0xa8c1758219061e 0x2e7c10184351122 0x12cc28b84b116de 0x222c43f88311112) (w 0x1da433784511102 0x221c580802507fa 0x1f3c08187f107be 0x131c38a8b6b09f6))))) (q (q (q (q (w 0x29e00d8497110a 0xc44095806f0309 0xd040a486a10a92 0x20c444480a710fa) (w 0xff434286dd10fe 0x40c3f88b01004a 0x1c545b584fb0f9e 0x6c24b8885098e)) (q (w 0x1bc0d987aa80df 0x1c545b584fb18fe 0x221400d8497098e 0x2e92037c3df110e) (w 0x220444584b30732 0xf7c443806f0a0a 0x125c055888c80df 0x170444340a78036))) (q (q (w 0x4ae44a87f1092e 0x22343ab81f705f9 0x195434b86a30e92 0xa7c14a829b061e) (w 0x1eac49a8aa50546 0x20c44448acd0366 0x1e1c1fe86dd0fe2 0xd3c195412d8a62)) (q (w 0x13cc33e81470c9a 0x40c085812d110a 0x12cc25a87cf18fe 0x20c444480a70256) (w 0x1fc4440888b10fe 0x22541fe878d0dba 0x1eaa037c01b00de 0x131c33181b91bc2)))) (q (q (q (w 0x204403784b519f6 0x40e3888530814f 0x29e03781ad014d 0x190a085c2ad062d) (w 0x832095c81118fe 0x6dc408850318fe 0x2052096c1b9035a 0x1d0c2994147852a)) (q (w 0x99c0f08d5a830b 0x4e454941f7958a 0xe14007889902c6 0xd645198a3d03ee) (w 0x644b38ac50676 0x1d244db80ce83ef 0x11a41c4869d0e0e 0x283c527858b07d2))) (q (q (w 0x155450483b50f0e 0x23042dd85310a66 0xddc45d81a1116e 0x106460a40cf8b96) (w 0x2ec1a843118b76 0xabc05dc28f054e 0x23e40eb82f30f6a 0x26ec31885090622)) (q (w 0x14140fb85fd019e 0x16f40f084bb09c2 0x4e40b140cf8032 0xe141c1889909ba) (w 0x5ec17a85f683ef 0x229445387531932 0xc462988a0f0f0e 0x58c2fc81391aa5))))))))) (q (q (q (q (q (q (q (q (w 0x2f441fb83110586 0x15dc2988a0f0bfa 0x28f40fb85811626 0x18ec19d82631466) (w 0x78400c8b1b0b7a 0x99c2f380cf10de 0x33e2de80cf0c76 0x14144dd8515116d)) (q (w 0xb0c23e41f789c2 0x230444c85550a62 0x1cda133c5bd0342 0xa32188c35f0b7a) (w 0x1fbc2aa8139066e 0x230413382d107a6 0x147400988b30342 0x275c31b85fd03ae))) (q (q (w 0x640f081df049a 0x1384067835f0b7a 0x203400d41a1976e 0x1bfc47288fb11f2) (w 0x28cc3ba85330b76 0x33c0d0841909c2 0x58a0d0cbb70622 0xdac36641d78682)) (q (w 0x1a6c32e877f0ea2 0xaba133c3090616 0x99c08e817b0676 0x172c44c88a1106a) (w 0x1e1c2de82510c3a 0x226a188c531141e 0xcde0f883178526 0x7660ec8239005d)))) (q (q (q (w 0xd440f88621066d 0x172c175811d03b2 0xcde298878704a2 0xcdc13382f50c41) (w 0x17f42fb81c90576 0x172c18883590c6e 0x1e1c2de82510c3a 0x18f217ac531141e)) (q (w 0x2ec3de407d80fa 0x23142de82af08e2 0x1d4c1ac86370c0e 0x1f42de82f50aaa) (w 0x236a05dc0cf1466 0x138447580c113de 0x229448b83590c76 0x33c2de807d0176))) (q (q (w 0x75c40040bb9466 0x304c13341d79b2a 0x71c11188e7147a 0x1a8452d83250292) (w 0x94430e85cb0682 0x199437282c31466 0x14c4507878700be 0x33c0d080bb03ae)) (q (w 0xbd62aa8802855f 0x18dc2fe807d00e1 0xbd413340718b7a 0xcec131817b147a) (w 0xabc3f587fd00e2 0x14c43c38a0f03ae 0x172c51980bb0586 0x33c0d082510c3a))))) (q (q (q (q (w 0xa3c10c40718032 0xc0469982fe80fb 0x33e3198a4c8177 0x2ac2238b4f18fd) (w 0x1e7c442888d0d1e 0x125c50484e100de 0x14c438880a7110e 0x220444584af0036)) (q (w 0x150c225872a8343 0x21fc444888d0d1e 0x1bc0be84970842 0x12bc1f780a7110e) (w 0x75e44588810036 0x98e22584730b15 0x154c50481a103ad 0x1c440538887092e))) (q (q (w 0x29c25c41a18a62 0x6860d083970722 0x29c44384970151 0x1bc0d081b50f56) (w 0x29e0ab837480df 0x221c44f810d19ad 0x68624e8a5882af 0x2aca0ebca0f0a61)) (q (w 0x1b942ee42af82de 0x6dc55287fe85eb 0x15a430d8307150a 0x17c372885f0ada) (w 0xc060f081dd03c6 0xc1c18081810c6d 0x15ac2b4856d0c36 0x1f7408680aa8303)))) (q (q (q (w 0x222c0c08497096a 0x7740f18cff0036 0x370c6ba418183c2 0xff42dd87310832) (w 0x26b4270818111ee 0xc4618383d88603 0x2d6c2a984f50861 0x186c6528497121a)) (q (w 0x1cc41838309051e 0x15b41fe817b0432 0x22e442485690aba 0xc0442f818111ee) (w 0x222c0f081dd03c6 0x154c18882ea866f 0x17946528419051e 0x23dc2b585690ada))) (q (q (w 0x168425b41818302 0x32dc6e383508623 0x60448683111212 0xd0c4518b870446) (w 0x17c19b86b70676 0x6442f856b0ace 0x7740f08cff0602 0x10f20c0c88b03c6)) (q (w 0x41c45441dd8a0e 0x39e07384c683c3 0x15620f1c92d0bb9 0x20cc397874d03e2) (w 0x1ee0c0807a8603 0x176c02f843717b9 0xd7e0c0839a866f 0x26ea1b5c181132d)))))) (q (q (q (q (q (w 0x60415c43778302 0xe260c084b28573 0x421cdc1810959 0x60400340118302) (w 0xf660c08b12800f 0x12ba1efc1811605 0x6045cc43ef8302 0x10c60c0884e87ef)) (q (w 0x321221ac18117ad 0x60461b44378302 0x112e0c08a8c887b 0x29ea238c1810a15) (w 0x60470444738302 0x12b60c0852088fb 0x32179c18105e5 0x60405b400d8302))) (q (q (w 0x16e0c0805a816f 0x12a257c1811abd 0x60465c404b8302 0x11ee0c0847a8963) (w 0x197a23ac18108e9 0x60403444b38302 0x6060c081f680d3 0x116a0fbc4471525)) (q (w 0x39c23480cd0e16 0x13c04683a30156 0x177222dc20d0306 0xbbc41544698cd2) (w 0x12e617c82ea85df 0xd0c1ca83710b8d 0xdf41bf8a4689bb 0x1d7420841d783ae)))) (q (q (q (w 0x75e0eb801886fb 0x32dc011811d0bd5 0x28cc0eb88970482 0xdec1bc837c823b) (w 0x15d208ec11d0832 0x47443281f1030a 0x47645f837f06f2 0x1e1c2ba82f91309)) (q (w 0x22fc1bf83790a62 0x163208ec11d0206 0x293c2b78411101e 0x14c429987870dfe) (w 0x22fc1bf837b06f2 0x28c208ec11d1186 0x1e1c45f837f06f2 0x1f321bec8650a62))) (q (q (w 0x75c44b44f384aa 0x17344a5839e83af 0x105c20881e700ee 0x1bfc527856f0aea) (w 0xde429885330f0e 0x22fc1be837f06f6 0x4760eb811d118e 0xe4c28283c7086d)) (q (w 0xde628483de83af 0x67a1bdc3411b35 0x1b9434a83730c32 0xdfe3ae841686fb) (w 0x67208ec11d10fd 0x17a21cfc08702a2 0xa8c17542f385e6 0x25604a81a6878f))))) (q (q (q (q (w 0x1c740e6894b0885 0xb9c16841cd80ee 0x314c5ce800c85cf 0x18ea1efc2411bf6) (w 0xa4c360444389a2 0x19ea27ac25d052e 0x9ec0e284b91112 0x267402f853b0122)) (q (w 0x193225cc11d0a66 0x13ee08e808f0112 0x47438787050cb9 0x2b63ba80ac8a0f) (w 0x1c62207c2a7081d 0x12a420b84cb014a 0x2132052c11d14b2 0x12a60e281cb19aa))) (q (q (w 0x113a265c7f711b5 0x1aa4094444f893e 0xec40394509873e 0x142e08e853f0252) (w 0x2b9a056c0ad0965 0x4e41ef44b3823a 0x145e598878900ee 0x306c12481b109e1)) (q (w 0x10b63ae842c8a3b 0xd44322892d04f1 0x14fe191817a8a43 0x94c1058d191bd5) (w 0x14fc2028663057a 0x131c0c185d30c1a 0x22a4413890b10aa 0xc8e08e8323100a)))) (q (q (q (w 0x131c331878911bd 0x22440b688270272 0x1016612818282db 0x102e01b840b0aa5) (w 0x1dc47e84f10145 0x402051c1b1034e 0xa2426c88fd09c2 0x30940408131124e)) (q (w 0x22a440280a3104e 0xa7c6a640a38f7e 0x17b431284330536 0x23f408c80810686) (w 0x36c40db8827124e 0x21543df80a30352 0x2244454816d1216 0xe7440240a3823a))) (q (q (w 0x40641382b7036a 0x40449380430869 0x28c0d788270232 0x2f8c06a82b702da) (w 0x38c002800b0026 0xb8c16988911152 0x1efa021c8df059e 0x28e47e84cd0152)) (q (w 0x2a647e84cd16b5 0x6445482490701 0x1452021c04311be 0x7d432c40d589e2) (w 0x46456a830505e2 0xef44024101823a 0x22c0c7819d041a 0xcec10c832b13d2))))))) (q (q (q (q (q (q (w 0x21d44858855017a 0x13841fe86dd0f1a 0x4641064131823a 0x36b2167c8270cd6) (w 0x78c0bd8827061a 0x22445c3833b0262 0x198c1fe86dd06a2 0xb3452683ff098e)) (q (w 0x38c02189271526 0x2a2098c16d0016 0x148416781af0366 0x131c2998733133a) (w 0x4c4111824106a2 0x2a4c4488a4d09c2 0x10c0b680e30016 0x6bc266413191be))) (q (q (w 0xd441678a09189e 0x293427080050026 0x5b4071800b1122 0xf2a0f1c8fd11be) (w 0x78c5d782410c66 0x2a4c52681310512 0x10c0b680e30016 0x156417d84948087)) (q (w 0x78e61283228263 0xb3e0b680430665 0x14ec46f81191121 0x6bc07d42e3904e) (w 0xbb424081910142 0x2c00280e5138a 0x1ca43f140a1945e 0xb8c05081231122)))) (q (q (q (w 0x9bc0b682cf0676 0x2845de83508143 0x1252050c16d0016 0x209c44881191ae2) (w 0x1c5405088df088e 0x6b405140fb898e 0x39a051c1ab0352 0x111c48c8d710a3a)) (q (w 0x1dc263870111be 0x64607d80a11812 0xc3c1d787051a75 0x106c24784f70522) (w 0x2a413c8bff089e 0xd443f188fd099a 0x6441df81af0366 0x1dc11180a3100a))) (q (q (w 0x267407d8c090d8a 0x14cc36e87310e2a 0x37446f83fd098e 0xcec0b680a1088e) (w 0x247a021c043059e 0x26241bd40a18aaa 0x209c4028aad0d1a 0x28e02188a9036e)) (q (w 0x6e43df8081083d 0x1f8c20288910586 0x224416181190146 0x209c00c80431152) (w 0x2d242dd40a391be 0x8940fc841b0746 0x102c32c865b0d4a 0x60c106814f011a))))) (q (q (q (q (w 0x47426387010a76 0x25fc182820701f7 0x215405e85310a3e 0xb0c05188fd1216) (w 0x46400c80431152 0x28e448882711be 0x28c02181a90a7d 0x154c576851482db)) (q (w 0x23f42788d390536 0x4743df890b10aa 0x6a40d788050362 0x5b446f83090616) (w 0x10c45483fd0e62 0x237a051c8910146 0x28c1c0816d8492 0x28e00c80431152))) (q (q (w 0x6a447e895101a9 0xe405181b1035e 0x3564a88b5a8073 0x1a820c8c30d0bbd) (w 0x133406a4249861a 0x19438740d591fa 0x23f44be86170a92 0x1b740d581ad0f7e)) (q (w 0x1f8c485885507fa 0x47405188ef0072 0x1b7412440659122 0x201401c87e307fa) (w 0x2242032c89100ca 0x1f8c199833b0e52 0x194454816b0072 0xc340b6851e80cb)))) (q (q (q (w 0x1f8c03282b71122 0x33c421740398072 0x209c0db87bf1122 0x60a032c1b90072) (w 0xe441380651686 0x6ec678416d8146 0xe4413816d059f 0x1efc040853682db)) (q (w 0x19440288ef02da 0x19601c88270146 0x47428440a39122 0xb8e08e8a1e82db) (w 0x1962000c11d0001 0x47432d42f1823a 0xdee08e8ae28647 0x1bc21c0c11d0e55))) (q (q (w 0x47441f439d823a 0xef608e86f2875f 0x19421ffc11d0c99 0x4745a54405823a) (w 0x10be08e8602883f 0x1bd21edc11d07b5 0x47443d4433823a 0x113e08e8872886b)) (q (w 0x7aa240c11d1865 0x47407541eb823a 0x123e08e8b2481d7 0x22a266c11d1a09) (w 0x474354408b823a 0xaa608e82a889ef 0x194a284c11d0b59 0x4744e1451d823a)))))) (q (q (q (q (q (w 0x14de08e8d428a43 0x19ea189c11d0625 0x474251453f823a 0x150e08e85c48947) (w 0x3b20fec11d03f9 0x47416040ed823a 0xd9e08e83668583 0x1512112c11d0449)) (q (w 0x4743754545823a 0x1fe08e807e8abb 0xda22b3c11d0e1d 0x4740974369823a) (w 0xc608e8030825f 0x4a201dc11d0075 0x4741f34129823a 0x47608e845a87cf))) (q (q (w 0x22441a88d590689 0x116e204819c868b 0x19022b4c33b0655 0x15841b4456b82fa) (w 0x75e14581d686d3 0x17ba2b6ccf90ce9 0x99446a45758b72 0x177418f827884cb)) (q (w 0x1b9435b819d063f 0x162e263805f0cc6 0x1fa22d6c13f0c19 0xc12177c81d05de) (w 0x12641c045b7858a 0x16ec49e8b49093a 0xff439885330dfe 0x16f61ff83ae8703)))) (q (q (q (w 0x2efc2c682570901 0xa544aa425787a6 0x6160c28c988b8b 0x17a2e3c1390719) (w 0x35dc01445cd8a7e 0x238c3f3810d11c6 0x20e04181468053 0x6a4404816511e5)) (q (w 0x337c03641478852 0x17d422b840302ce 0x2ec446881731656 0xa7c68d822480db) (w 0xf440bd85530536 0x21744898923005a 0x1c920b2c8ad0852 0x127424c843307d6))) (q (q (w 0xe8c208853d1226 0x5942c3855311c6 0x51c25d806d0ce2 0xe8c29e8411079a) (w 0x20c1a881a91012 0x1d7447184290052 0x1dc3ae8c1a8053 0xa647184290052)) (q (w 0xa441581190d21 0x892014c89511c6 0x44c245841f1692 0x20e205820c80db) (w 0x2ee20a3c1030921 0x218c2904097812e 0xc9a0b2c0470746 0x60a14fc32500aa))))) (q (q (q (q (w 0x99a193c5d305ee 0x155419f8743141e 0x864299853105d6 0x2154485891f1342) (w 0x124464b8b5a87a3 0x1b74371870d0e66 0x102e1ff86548807 0x30a127cad9049d)) (q (w 0xc425b40c3884e 0x1924206828c8063 0x88c3a683010aaa 0xc061a8872f1066) (w 0x11fc30082590a0d 0x1b6c0e184e70e8a 0x6bc3e583fd0f1a 0x298442181b3108e))) (q (q (w 0x19242ed843b1506 0x7c41c2896d02ce 0x74c2cb859f06a2 0xa5c2ed441f8706) (w 0x1ce41a881f106a2 0x88c4198301083e 0x73c1c1824f0e5e 0x6cc541424f83a6)) (q (w 0x93e12780188603 0x127420fc49914b1 0x151c22881990a52 0x1c9c38a86630746) (w 0x4644b84433898e 0xed422480e68923 0xba41d180ab07e2 0x1c8c3a68971004e)))) (q (q (q (w 0x88c0ca81531132 0x93c0e786db0386 0x9e043808d0e5e 0x9c0c184911101) (w 0x1f2a013c843039e 0x7d40d483230ace 0x6b442386d7060a 0x13c0aa81490e96)) (q (w 0x20cc1ba82c30272 0x36e44628241106e 0x14cc2988a4f12fe 0x88c01388170032) (w 0x1dc39786db0386 0x9e0e7824f1086 0xcac0c180bf07fd 0x1e3409c84e1030e))) (q (q (w 0x26941a786870dba 0x1d2c26383fd1526 0x70c14581dd02ce 0x86205fc3850db6) (w 0x1642097c34f025e 0x106420488c90266 0x269427081810a5a 0x1ccc527812f11a2)) (q (w 0xe2c11184c70a66 0x1d3436d81c30e96 0x1ebc39180bf108e 0x234043824f0102) (w 0x2fe0e780270e3a 0x12ec05f816114d5 0x2fe0e780270632 0x9c05f813914d5)))))))) (q (q (q (q (q (q (q (w 0xd0c0b340bf839e 0x5e409c85110c1a 0x73c0138a6b134a 0x2fe05f88370446) (w 0x1832099c1e70ab1 0x4e40af874b0682 0x298441b822314d6 0xe0c1c280bf0293)) (q (w 0x522013c1cf004e 0x2fe0e78383070a 0x5264d2851102f1 0x29ac0aac1390339) (w 0x1c7401384c70cc6 0xdfa05fc1cf017e 0xf4c4b881618746 0x1c8c3a680270e5e))) (q (q (w 0x2fc421824f039e 0x6064b0871c82f3 0x167c36f81ab0f5d 0x74c4b6895d0e72) (w 0x2c5407441878706 0x1d2c0c3816709ce 0x36e446281810da2 0x198c3b48a4f0032)) (q (w 0x20dc26383fd0a66 0xe0c0e9822302f2 0x2fc42180270e5e 0x198c0c04187839e) (w 0x1d2c0d68837098e 0x22dc0bc88370da2 0x9c05f8843030e 0x2242013c223039e)))) (q (q (q (w 0xee42be40bf8f52 0xdcc5aa82db02f3 0x60636e87310bba 0x106c20983eb0b75) (w 0x23aa0c3c4c70e02 0xf3a0e1c8ed096e 0xdba0e9c19d011a 0x5b40e9424f85ae)) (q (w 0xffc094416d8306 0x104420980210762 0x4a61cf814d0982 0x5b2090c4050241) (w 0x131c39386630842 0x74e608871e82db 0x29c216bc67102c5 0xd421bfc28f0bd2))) (q (q (w 0x19439c438b9a42 0xee632e83bc80cb 0x10ba1e7c2ad06a1 0x105443a842108de) (w 0x139c01f879f0d62 0x9344df85f30686 0x209a1f8c3fd0dba 0x1ca45f381e101de)) (q (w 0x10161fe86dd061a 0x2c72209c2970b99 0x129a0dfc1bf0aee 0x23422744158272) (w 0x1dc6d08304885f 0x11be02f820d0d96 0x8600f80210ab1 0x124602a80570519))))) (q (q (q (q (w 0x132a11cc23906a1 0x314c1a844c18746 0x14a61a187288a0f 0x7c44d382990609) (w 0x22142a3888c8533 0x165e19f85dc8afb 0xd422e6c5110ff5 0x19841a845178a2e)) (q (w 0xf7e1ef83508bcb 0x4b444285b30305 0x17b6248819c8b67 0x17be055808311f1) (w 0xde2f78c41006d 0x14c408687111a39 0x15041a8457d8afa 0x67402b81608bdf))) (q (q (w 0x108433b85c3010e 0x1a5438886ff1692 0x14cc5048553022e 0xe8c055805f0a62) (w 0x7e417886a48157 0xdc61b2837083f3 0x46419045f399ae 0xe8c5a483da8643)) (q (w 0x1eea1edc52d084e 0x30722fcc88d0d7e 0x3ea281c7ab0a06 0xc8434881ed0f6e) (w 0x12a42fc85030232 0x198c38086cb0f0e 0x131c02f85310296 0x127434c45038d86)))) (q (q (q (w 0xe8c29684270932 0x22944508761125e 0x17cc16046039152 0x227c44386078232) (w 0x9344c4884511ea 0x1672306c05f0d96 0x18660098383004e 0x222408c88310155)) (q (w 0xa9c0ec46218232 0xa9e1c7891883b3 0x18c62fe82b70985 0xeba31ec621006d) (w 0x2342b783ff0ac2 0x218c1eb8c1b0aaa 0x24bc21383db1692 0xebe254852d0746))) (q (q (w 0x93451080bf0df9 0x19161ff87468c83 0x188601b8621054d 0x20ac41284510595) (w 0xb2e40c89fb1036 0x26241fe86dd09b9 0x2e2c45644dd849a 0x1372326c8f3112a)) (q (w 0x71413e465186ba 0x4b43f84653838e 0x196e3c4815a8cb3 0xbca32fc5c301cd) (w 0x362417742f3855a 0x2ee6b180ba8cc3 0x9ea334c1190a75 0x11222cdc27d0b36)))))) (q (q (q (q (q (w 0x1024264466f82a2 0x6ec3d644098b76 0x19ee27b86548993 0x60621381810a31) (w 0x13e620d84f90a29 0xc3c32e84a30a89 0xbc4355430f89f2 0x1da40c04235846a)) (q (w 0x128e27c82248303 0x60c0468731089e 0x20e106808307fa 0xa84043808d01d9) (w 0x1a16160820d053a 0x60636e85970301 0x7960f280871bd5 0x165e2b085631571))) (q (q (w 0x1a82343c2290649 0x1b7409f8341064e 0x4540cf432787fa 0x105620a81828d1b) (w 0x1a460e28da910a9 0x10be106842f0305 0x10bc08a810f0645 0x194c15488768d2f)) (q (w 0x383218fc19d063e 0x1a6647d88e519de 0xd422d6c3410b59 0x21c0ce469d9a9e) (w 0x1a9601487c28d47 0x2212354c2a90ca9 0x194647388ef0ca2 0x162c3af82910b5d)))) (q (q (q (w 0x162e1c680910552 0x16be11485a90b1d 0xc6c2c786d30519 0x19743b287830d9a) (w 0x14c4507833d067e 0x8a412e858e8d57 0x83c10281848453 0x15540bd82eb0d56)) (q (w 0x7402982f084bb 0xc6c0c1819d051a 0x1e0c36682c7063a 0xcf419f865d03aa) (w 0x14c450784c70cc6 0xb1e0db87de80a7 0x6e43e1431d9002 0x1afe0dd87a28d63))) (q (q (w 0x1322144c4470511 0x7942d644c98546 0x1afa0f2c4c70cc6 0xef235fc8050546) (w 0xaf40fe43b18762 0x7f60c185d3018e 0xaf621381290a59 0x3da2e6c5050b99)) (q (w 0x187c3e146c18232 0x1c9c27484088c3f 0xa740764409898e 0x1b4616080870542) (w 0xf1c03c84f704bd 0x1eea12fc18300be 0x1b4e47c87df0376 0x224447e82cf0f7d))))) (q (q (q (q (w 0x41412f86d2859f 0x60c481884d111a 0x97e2638663033a 0x1392179c2f306a1) (w 0x1f42272c5650ac6 0x14fa369c7ad0376 0x13fa36bc6b70ca6 0x11b40ca872d030e)) (q (w 0x154c2dd86850d2e 0x53c0a9884111ce 0x12e227fc56b0dd2 0xa841b9456b852e) (w 0x227401f88ac86e7 0xdce18583728d2f 0x103a346c08d0d19 0x103e2a08cfd0f5e))) (q (q (w 0x1126211841d0891 0x21f434684330099 0x228441a88a5113a 0xc7a219c4c70cc6) (w 0x1a341ca80910612 0x239c44288f309ba 0x131c33183fd0dba 0x1322a0c05f0d6e)) (q (w 0x15040a983f10c9a 0x28cc2c380ad0866 0x1321f8c4c70cc6 0x21f43b082bd0f12) (w 0x228441a889d1152 0x1c0433183fd0e62 0x13fc0ce4541898e 0x2214477868d0da2)))) (q (q (q (w 0x194442088e7150e 0x68227fc4c70cc6 0x188424c81111b66 0x1343d284511c1a) (w 0x190c07f8153003a 0x283c1f8854109fe 0x64c26385310e4e 0x132088c0190b0e)) (q (w 0x1c9c33181530cb6 0x4020a9c433098e 0x12fc2fd804d08aa 0xb0c2aa82310452) (w 0x239c44288ed0582 0x10cc0a988eb1082 0x1d542988a0f12fe 0x44600c8111049a))) (q (q (w 0x2043fd81b50f69 0x221c1d680ff064e 0x64c088889f11ca 0x91c130806881ff) (w 0x2aa034cdb5147a 0xeec10640ab844a 0x2aa088c4c70e02 0x44408b844f1216)) (q (w 0x198c0c3820d033a 0x106c1c04111898e 0x242c0f180ab02fa 0x1c541d188630326) (w 0x15741c04153898e 0x1cc40a984270b2e 0x54e1d183fd0ed2 0xd0c27c84e50155))))))) (q (q (q (w 0x234043832302a6 0x1cc41d188630222 0x131c38a83fd0f1a 0x16c423e86048157) (w 0x97411482668223 0x106c2ae41538aaa 0x21c0b283230b86 0x1a3424e886301ce)) (q (w 0xe8c08c8b310f12 0x20d4452887d0c7a 0xff439881931142 0x68626387150cc6) (w 0x1e0c07d855f0d99 0x10bc0a582070612 0x4643c4832115aa 0x25fc26386630586))) (q (w 0x156207dc531141e 0x223c3ab83a31946 0xab408880fb111a 0x14c43c384a90a06) (w 0x5260c981490c3a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1805962143481282566),(3,98967590600839),(6,810744151738220686),(8,98967590600851),(10,107212048482320),(12,114),(13,86),(16,517972787932028935),(17,1085497817961980074),(19,94018043199622),(20,1134975282731294737),(21,11745353782),(22,3959816221),(23,96768768688296),(24,20605366676720917908702815054700265506),(25,68727060520977),(26,12765664863547799822362),(27,1008893183855878166),(28,131952066846832),(29,389297983337219435691907687651816637612038),(30,8633923006042299809964),(31,68725987041360),(33,1080984319642722416),(34,116011966996633),(35,12618090917005437362198),(37,76473450295069967499272345),(38,1523798),(41,20605366676720011140506098388642840607),(45,76472638683373868250554515),(46,11806925115755695177784),(47,432),(48,7158129430352400441490),(50,8855450541172038959159),(51,1139543208419901470),(52,9335137998015013798062),(54,55497297305169081291358455222612803607),(55,14563565622),(56,139104395567159),(57,58829979648070),(58,183632065593358),(61,1085496717980836020),(62,1450044),(63,450385803542257681),(65,309515236545895630359257931798),(69,14942074387581001416719),(74,716157013214765191),(75,1085463728604979335),(77,129204361617547),(79,1008892084880908347),(80,8855491060922825105507),(81,131956496031856),(82,258938448018291339841239269359849060228734932324859910),(83,4243160996958571937803),(84,12987588814957597032540),(85,39880612686491097852379328024028659743),(86,1139543212648317146),(87,9335137998015013806255),(91,9335156015711991300290),(93,421967084667289578646179748031015021772834),(95,1080966172868739123),(96,58830046847058),(97,8080619722335448195086),(101,1548336),(103,76473302833720013427794067),(105,134700644655253),(106,106394327572168921727565936),(108,103366643605651),(109,684626315781218328),(111,16443138203),(112,62129386946608),(115,47834259308566),(116,68726725247035),(117,15089589791726120427526),(118,16616546745664767841152857628687286278),(119,2250768520160596975641),(120,1139531665628430507),(121,65288783476244755810246792),(122,623994626214584608231733461167),(123,265743168031678486),(124,9298140877039728304144),(125,307043889939148424670274142239),(127,123159933567007),(128,421969577030705656456758333513648002187274),(129,343),(131,7583760431),(132,104580717454763505706319898),(133,1085481872895893649),(136,76473450479735145279914129),(142,34458186293667913147867158),(143,53330340937759),(144,212942008510136900825406062598),(148,454664764135704246773196207125195944878107),(149,711652310115639350),(150,15100780598),(151,4612136431718720839706),(152,6936868843000473018281953585455155),(153,752164366870962246),(157,235852828254300),(163,48384350765078),(164,42041723969686403247642103319009648671),(169,33801262285463018823721810928462019333130360856610),(170,157240564899854),(171,767590531065540951830738436121),(173,104580717454739866206519322),(176,56630687907854),(177,517946946456313882),(178,465525387689586834457206067663668479442959),(179,1134987379708313724),(182,2332724721747607972706895016484890),(188,31738066301526758991953954),(189,491576),(191,896373164769245056595105497114),(192,124523528843887955618955298),(193,2080587798),(194,517972787999858726),(195,6510190606),(196,6369444173129812637842476311650351),(197,83016886444082),(198,1504330933032583182),(200,1441182120482643985),(203,68727060832285),(204,104584702257691367991140371),(205,157232243359766),(206,157232243359758),(207,157232243326990),(208,67706708605181943037247519),(209,7583793169),(223,7969822165402928169010),(225,8634058074444004016170),(230,581890458266173971299669426191),(231,873792345753075846),(232,5132029044302060292531397067882630),(233,8264573720826032283670),(234,14905419600110310195234),(235,9335137998014946959561),(236,132503701938349),(238,1013430326775996573),(240,1080966169043075119),(242,2150183023828508648882609380909085),(245,255045873156951779398740230154),(251,1053962719663833171),(252,252553672137058329290067755014),(253,6494042137350383067271),(254,2332742053813708535521707353694234),(255,11275657350),(256,11678310534),(260,4612203991214515216415),(262,2080555022),(266,8855446040868396130351),(267,6288294709540321106910483858055195),(268,491568),(269,13356496671533005455402),(270,1139543212648169641),(271,9002983986654507769990),(274,15052993577442018517068),(276,13355924648405873598509),(280,1630361895557357579),(281,10994520702001000833034),(282,262457192598933338477446643718),(283,10994736881380184383498),(284,102815948431406),(285,199018785882147),(289,193528073035868),(290,1058448727440834699),(292,1441184320042803225),(293,1053937981860438154),(294,416),(295,175925618974771),(299,7342497225312351914061631659786246),(301,1080950781651681310),(302,60150082112818358962683669295539879970),(303,4169423580600868266010),(305,517967839459205205),(306,103371422700264104410153015),(307,4126125166682962754164105734556009662746296354),(308,109415829973512865607761962),(310,9298240006267967332527),(315,9298212941230567546955),(322,12618036865013211652127),(323,5570617367),(324,1139534415480963155),(325,139103322202307),(326,58830449360938),(332,886458763679773548573985464342),(335,1414163272303001611),(338,8670987639222432776239),(339,131948241231960),(340,14351832620417824284678),(343,102816082550923),(344,3691241495),(348,1085491219483205826),(350,479173073694554328114105986992263076765723),(351,157233854013466),(352,3689614557359716450335),(355,123705595052056),(356,1378133375638200343),(357,76170960693819721980370974),(359,8854941611317488967696),(360,12081062034),(363,76169189527141825707958298),(364,112443752373284640605765714),(366,648596970684858415),(368,139100771705005),(369,264949393471234821048244518918),(370,1135011021960085660),(371,139102986330258),(372,481941791085092944),(373,458800),(375,9298167906338033238046),(376,1823976541990764550),(377,8892393609601316167726),(378,29058629680),(382,108816532138533191453835302),(384,68007944075539751606018063),(391,7139717695721933749743556954963993),(392,4612203994514123972650),(393,34155844189827211689476125),(394,1139513521471742109),(395,487302960712060675306353483506986502111266),(398,123701903458328),(399,53175245827228865514298211171722969094),(400,93695994163116321102151711),(401,1841990940500246534),(403,32439284260893),(404,940939013525403961419945697309),(405,960756330244797695202607726626),(406,851278747542053002),(411,79168058810410),(418,1080959575597187094),(424,1425454),(425,68008940249245578827325471),(426,2515266397298923014271456770277404),(430,68727060521007),(431,116561924391106),(432,8117540287063797440660),(435,30226429398166602210934808),(436,4132543599405718667321),(437,1139534415615557826),(438,7870322672225898957079418149060642),(439,21475328056),(440,6368961373795883984928796530057262),(441,175929444196393),(442,517946396431958042),(443,1139532216458084546),(444,626470204061641928775583727810),(445,123623216985037856336625674),(446,15975668589030484992022),(447,1062963870932803631),(452,123709622419650),(453,1085460979356147758),(454,3154370586),(455,7584096344),(458,175930249535544),(460,15906595021),(461,1013429226861772953),(462,1824012830304206920),(463,157236269932555),(468,1135037413930541228),(469,1053962721878720659),(471,32705024531995669733905106676272539082715019411487),(472,15052993573043636371527),(475,7464206541237453734074509424951330),(476,247613398103517349159771635746),(477,12322934001328025952270),(478,1837523629186318408),(479,788217356300238993),(480,14161445043),(482,8892123369431062618246),(483,7583760401),(484,1080950781651648542),(485,15839617194),(487,132503030603822),(488,594281945260685584498571010096),(492,9335115471219307643074),(493,3925396716716939097659451161463684616784461855),(494,129207784661197),(495,1058448727105191982),(497,121510666264714),(498,128656552321162),(499,16617317561419300461217300369379508230),(500,1630361895557537869),(503,119310703411353),(505,1058448728716075162),(506,1855545175393804336),(507,1013430327245881538),(508,1139542662825083061),(510,413),(511,1751918947952836614),(512,1053962721878532243),(513,97024377391585950889074710),(514,8855274911776385654809),(516,436899193580371983),(517,247603725516224686323537100806),(519,72845602988116350910726160),(520,183623811153990),(521,4169414546461900922894),(522,8080110801832988893206),(523,183623408467982),(527,16617317566374991582825625049872089094),(530,1139513522008613021),(534,43985163116575),(536,98968060395688),(538,14942272545964605792262),(539,8892344074404938547394),(540,13577366650333239713809),(541,107212987293711),(542,810744701695393960),(545,9335115471219240435867),(548,2292159900726768337505959981170694),(549,98967590625448),(551,15089702383366206349318),(553,1657386792527724592),(555,76170591763467142023053466),(556,12470404365078758055954),(557,1288074028682305562),(559,14631469267),(560,14228807826),(561,14631461010),(562,1080994218401956027),(563,508939745322287121),(564,11806997157955764715550),(567,579412159893152001696259629078),(568,986399382491603098),(569,1013431426891710658),(570,1085466478256726191),(571,1053962719663898762),(573,8892375600152152965314),(574,76473450484238745914065041),(575,1711436585126035516),(576,17531121683048928624328710),(577,9298140884736309698590),(583,33853944816845430664527916),(584,58830448975883),(585,1540279456911376406),(586,1540278906820018198),(593,123323420671525002857357399),(594,1053965465825337440),(595,8080367511959618904086),(596,24025686051),(597,13577366650333239574575),(598,101716369694873),(599,98967926169768),(600,98967590600871),(601,247614305093047990154204168202),(603,517973337956999210),(604,3221610527),(608,1008889885388103751),(609,8634058074994229567538),(610,1558296054712647754),(611,428),(612,8301872586820212441137),(613,123155503693913),(614,411077715827796721407849408258558233034758),(615,810742502202261534),(617,61479310108603576808765418594160222242),(619,15828288263189386944534),(622,37783175091530654948974638),(626,208915598712892),(629,11807051246232075632688),(630,9298167939323516289054),(631,86868264083471),(632,131956428898385),(633,2150183024433192946639856491315210),(634,37480722140563735369343010),(635,14351814606019314769930),(636,193522435891277),(637,1751926095852224527),(640,702640715096104976),(643,842268248410013742),(644,37480722275694266527842348),(645,117269752556264099083411545),(646,12618009843414642122777),(647,1134992877668802648),(650,193520556802128),(651,86446866914381592246206495),(652,1657386792259289136),(654,222846737750257574251306500102),(655,30790016974870),(656,222846737750271085600548470799),(657,66195846811884692344004763),(658,1139539913039519898),(660,68723436609561),(661,12618009843415447429145),(662,193521630584924),(663,1585335795895246939),(664,420),(665,424),(666,175929444204591),(667,14942272559708702466054),(668,139100771688618),(669,3154370582),(671,130869909538296972991258638),(673,3925385792954811961981697959866370269437345798),(674,15054128499942016950360),(675,517970588104065111),(676,175925820301337),(677,6936818032266620067982),(679,270242369075757070),(681,6510280784),(683,194620672491619),(684,517972787932479526),(685,1139544862318485692),(691,1837523630058856473),(692,960756330245085939323191918626),(693,7583686687),(694,8633913992795529773191),(698,8670987630975357657242),(702,981847946591658009),(703,1621357445551554600),(708,321),(709,2515296122367639813087104245948422),(715,202317723639905),(716,1053921485226065969),(717,91282754872004453815599118),(723,1085496717980688557),(725,13429734148749316948012),(726,32438411845661),(727,13356005718149585920045),(729,1013429766549921814),(730,175929444237359),(731,11437499269896189689875),(732,1139539913509036205),(733,6510313552),(734,247613398103517339262421909510),(735,111829881547431942942285874),(736,68725987016733),(737,2332724718724998253256490438705158),(738,166029410254865),(739,10402258975),(740,9298240006267967209642),(742,1139532216457232412),(743,68727262249052),(744,563012082338594875),(745,32989308665882),(746,175925887426585),(747,481918149437308975),(748,517972787932512298),(749,26391433527334),(750,21475328048),(751,175925618925585),(754,11806790008317569073198),(758,10552019549200142417931),(759,132505111175214),(760,463901001410535438),(761,52178486666293329288777659023614132246),(762,788217356300263559),(764,1288108665110978591),(769,58492806733622843631236290532436795450),(771,427446162770274953534699618407271750713375),(774,554653356893691014707526615071),(779,175925551767569),(780,1058470170333364358),(783,9297807599669703204906),(784,594278924532570045766949330975),(786,53332153016342),(787,4243233078744013266991),(788,270242369075724302),(789,14020088505352482938909),(790,12323506025004981239822),(792,9039958558289265844311),(796,3758481425),(798,554644894412940202054244818975),(799,270242369075757094),(800,8855491117552640090224),(802,1625818158386462726),(803,508963388580306958),(804,463901001343385614),(805,106394770266968805148909648),(807,1135035763588563019),(809,166029410197518),(810,14315123789751604543522),(811,6510313489),(812,15099936796),(813,856740954015643670658779701274),(814,15089887040847405711394),(815,19109680895793069922909884284691103750),(816,76171182081770207010627614),(817,3514655),(818,3547451),(819,8634058098082430205982),(820,47832447180831),(821,1080950779504091151),(822,193520556793933),(823,16617195862012035563948715911994892294),(824,138550948626493),(825,1053928081825701947),(826,8633913992795529773222),(827,1540287703315832914),(828,120410080493714),(829,2028377149487147582856308617043978),(830,517964540790104090),(831,3186971),(832,1049437680767467574),(833,86868264411159),(834,34155844018670632962351126),(835,11585037196439035723821),(836,765690008891220007),(837,3383583),(838,157233854013447),(839,1540314641350713426),(840,1360219032015683619),(841,1080966171660525626),(842,3547423),(843,9298140900129472380986),(844,856725237611053799005921927194),(845,14794739135668052885538),(846,792727002435403815),(847,3187043),(848,175925820325917),(849,157232243359755),(850,1134986279256907873),(851,3186987),(852,2028387053007461865898507810070534),(853,492749472668207996622193929398520897667106),(854,6774587281134563412350251209130054),(855,17044175241230),(856,1135030811692597264),(857,11807051246232075173935),(858,2951812344557387202574),(859,3547439),(860,981870490338205784),(861,2271877479334687806636249575604240),(863,8855450551068918161436),(864,391845606932799519),(865,79170675925018),(866,986391134678106271),(867,103366643884202),(868,1540317939885596754),(869,3547447),(870,112443752373284640605503538),(871,131953073455164),(873,1013412174632255504),(874,1504261105521393678),(875,15975330754186642186254),(876,6789090952341407989849),(880,481917599077490714),(882,3547457),(883,981868287690743863),(884,981886976972283931),(886,3285353),(887,3318099),(891,1044958823440687288),(892,3383631),(893,103367400792108542871396383),(895,3481935),(896,3514703),(897,463903200903553035),(898,3154452505),(900,503638508409663170661393010583121042931746),(905,50032745373715),(906,3514711),(909,193528878473313),(910,711649014735487006),(912,7342856270845887787157871693488224),(913,129205704024239),(915,3514715),(916,4026982425),(921,3514721),(922,827020117203354897939654737934),(924,1080944184179867760),(925,8633913959253377761318),(926,11437373171306787553299),(927,1612345298024603689),(928,108207494769468566795665455),(929,3481959),(930,563013732344275036),(937,1053944575104409658),(938,3416427),(939,128650578780214),(940,91277847448039477437923375),(941,1837530227665338408),(944,1080987068354199610),(947,120906233110587044828446770),(949,131956428439606),(950,1135030266030686301),(951,134702725243050),(952,4243233054552609906714),(953,14905446625006609326090),(957,896344759624742161511382515786),(962,1441220604195176496),(963,3449191),(964,1288077325875011610),(970,132502963200105),(971,13355929156955920621615),(974,138548934918205),(975,68725987041368),(978,24832065637),(979,916146356544809116451188654096),(984,916146359275120907338318757918),(988,9298240000217968279599),(997,684627416971264024),(1015,1558304301117038618),(1040,199027308847139),(1049,80273610948662),(1054,1058470171876868139),(1057,981864992377716826),(1059,1008886590141939808),(1061,123323641973908741550309414),(1065,104581381609640741120475162),(1067,1139531115805499549),(1073,12618090908207934595091),(1080,5866744739803985289270),(1082,1711543788650594357),(1083,14315123789751940145186),(1101,59485224696296469153607600217912557602),(1127,1099005866924220569),(1175,12322934004627232448586),(1177,2629919),(1178,8389001245),(1190,11142297321521979711530),(1192,8855419025868775497821),(1196,247605539200129040543652315146),(1206,1139543212648317130),(1207,1139513522008596634),(1210,508960090381287471),(1212,1099005867528224921),(1215,3449143),(1217,9298001285247925452954),(1219,3288653839),(1223,93469629595694),(1224,123151745228825),(1230,3481903),(1232,8389091376),(1233,72846451538343741617324062),(1234,14765744323),(1236,13208337187767973240879),(1247,3416445),(1250,986391133402873998),(1251,842260551895662682),(1252,842269348257251467),(1259,3416411),(1266,139104060137653),(1268,14905419600110645796898),(1269,8633918497494601515146),(1274,102265051201597),(1277,8633787858466026315806),(1280,8265123215508995563547),(1281,837756402579324955),(1284,6510313560),(1287,3449203),(1289,9298240005718076661856),(1290,119852807610407),(1292,102816753819802),(1296,3416435),(1303,990912328639144095),(1304,13208332681418425950255),(1305,227),(1306,129207784136843),(1307,83572547854352),(1308,8892393616199057277072),(1310,1139543212648317098),(1313,120960977633482),(1316,86865042857999),(1317,711652309847171095),(1318,990912328639144083),(1319,3481963),(1323,96218677321870),(1325,11585073225236054728730),(1328,986403780672577695),(1331,7583793199),(1334,130306826453197),(1336,131951059410991),(1343,1914056233065988110),(1345,5387097863744825712655),(1347,1080983763846643793),(1349,1139543212648112304),(1351,13577366650333239771233),(1352,1139544861244612796),(1353,1053962723422060682),(1354,10551929455767118389273),(1359,563003285842837578),(1360,10551947485560401289245),(1362,175930249510941),(1363,986391685037965471),(1364,13356005721448725102666),(1369,102816082509963),(1380,130307229155533),(1384,891425031278863905493223014470),(1386,11437373169657520209951),(1389,157232243359761),(1391,9335151511563212128460),(1394,15089999657227509891106),(1396,12765709907790410276893),(1400,981886983818403975),(1402,1085463728806281351),(1407,1504258905759424519),(1418,129207784521837),(1420,1139544860908806301),(1424,15906463915),(1428,247606446115881703097323814922),(1430,15089945614031377539106),(1432,1288077325875011598),(1433,6494042136250133119110),(1436,1288114711418036255),(1441,8855419025868774957083),(1442,277331515939561726010775109666),(1444,183624683593798),(1446,14315231909132372639788),(1449,1085496717980950733),(1450,193521630584920),(1451,1630361895557636173),(1452,13318999609771288756258),(1454,76473192009122789901680778),(1459,102815746965650),(1463,139102986395829),(1471,8043483056850581823504),(1472,1053963273782329548),(1474,1139544862318362829),(1475,103366643843242),(1476,120960977633355),(1481,1504264404458881038),(1486,102816485294234),(1487,98967590600758),(1493,1085463728873414798),(1495,1058449279075868826),(1496,986375739837407374),(1498,120960977551507),(1506,1058470171877130378),(1508,29922832695026112912244742),(1511,103366643761299),(1513,8634085116382599127127),(1517,16443138194),(1521,873796744135131270),(1523,1441214006856900633),(1524,7158124910807975280774),(1529,11031603344631304355874),(1533,11437499272096421175334),(1534,68723436568618),(1536,119852807479319),(1538,8892344068353730928655),(1540,986404327542382734),(1542,10201784459),(1544,123151745146919),(1546,132506990543049),(1547,129207784546474),(1548,86871082655759),(1550,12322888965331752198158),(1552,1008892086827352125),(1553,1058469622188712090),(1568,86867257647134),(1569,9298244509318241452204),(1570,842260551761551502),(1572,102816753819818),(1573,101716571013289),(1578,1135026963334570077),(1579,68725986533393),(1580,123159598211216),(1591,9335151511563211866284),(1592,8670987648018593210506),(1594,788223404620783751),(1598,8892141388778314014750),(1599,10604445719),(1603,1135039612953428137),(1605,131947905556534),(1612,13208386729564038815782),(1613,1080947480969617497),(1614,702640713217220636),(1616,96768767614991),(1619,138546787311687),(1626,1139540463198101692),(1627,1062978719843836079),(1632,8634089657373004750986),(1634,990912328102273181),(1635,96768432914478),(1636,79167991635984),(1640,120410617364555),(1641,66195846802871445708161179),(1643,11437499272096421175318),(1644,1139513522210095258),(1647,7158178969948368552070),(1648,810742502202212376),(1651,846779546028318867),(1655,1008926170479853643),(1656,83566574952471),(1657,1053944571010342955),(1658,67707889381477186628796509),(1661,10200801303),(1664,563012083009732650),(1665,11437373169657520111647),(1668,1008893184392421391),(1682,1139540462795194525),(1686,747805852612901954708832616486),(1688,1058470171944280203),(1692,53330273763357),(1693,594245071879327059109264850984),(1695,1085496717511073962),(1696,9298244509318241558704),(1704,986403780672307293),(1708,131948911910951),(1714,1099010814726447257),(1715,108203104088588605979025455),(1717,86447494243346119557873678),(1718,6862891436128740794384),(1720,131948912238663),(1721,9298239962829606887517),(1728,9298140900131283918875),(1732,1080950778497736734),(1740,1134993977180651535),(1747,12322934004627232448526),(1748,1360149213027319846),(1751,1585329197751689245),(1753,203417369329699),(1755,76473450416684750496833712),(1756,13355960682153648021546),(1757,132506990543017),(1762,76171219020328988810018988),(1764,716157013348958347),(1768,14020088508102268911645),(1770,96768164479022),(1776,157232243326993),(1797,183632468197446),(1798,12765664862997775466522)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577052 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x61c3cb81170b15 0x292444787570a76 0x52407d835100d2 0x187402681a10952) (w 0x1d5429887870b96 0x64c07f8a33049a 0x241c26e89228293 0x91e5fe891c83c7)) (q (w 0x3ec1a184e50105 0x3ee1fe878d0232 0x45c22786a30645 0x13e4041822510c6) (w 0x222444a863d0746 0x64c25480fb111a 0x1c5433183fd0e62 0x6842988787098e))) (q (q (w 0x3ea041c149009a 0xf4208bc321038a 0x29b431a414982a6 0x17ec2fe844715be) (w 0x20c405541538bee 0x1340d08117111a 0x3fc25d853112fe 0x340442e40ab8106)) (q (w 0x45e0e381cb10a2 0xc2c18482530d51 0xd0c1ca8bfd02c6 0x215448589270582) (w 0x198c34683fd0dba 0x620d0c2c3098e 0x7140fc42618156 0x4fc1c641f9840e)))) (q (q (q (w 0x7e418242078fe2 0x7e61618cd70296 0x1162156c4471aa1 0xe062fd85f708d6) (w 0x17ec223871b09b1 0xff439882c30aaa 0x17621d6c531141e 0x95411a43f1879a)) (q (w 0xdd408781c700a2 0x48211ac01d02c6 0x3284182412187ce 0xf9e298897f041a) (w 0x1dca20dc2350339 0x17c402a825305e2 0x43c08a81950c92 0x67402b8b92885f))) (q (q (w 0x3c30c4433810e 0x22721c3c3870012 0x40c227c8a5008e 0x60c6f08d6c8207) (w 0x16ea22cc4c70cc6 0x165c35644bf89c2 0x1264213852d0746 0x44c20f44e5893a)) (q (w 0x10843cf8a9f0236 0x1c5434b88ad089e 0x283c2288db3098e 0x10a401f44ff8a62) (w 0x5c41f086788a07 0x842e141718016 0x17ec0268da7093a 0x14b44fd823116ae))))) (q (q (q (q (w 0x208c41382c3071e 0x1c0440f880b1026 0x14c450784c70e66 0x197a1f0c24d0eaa) (w 0x1b45a483d70042 0x24bc6d3852d093a 0x22a43b086930746 0x1ccc38088a1114a)) (q (w 0x14c43c384a9098e 0x1576272838e8a83 0x1c041d1850d0fc6 0x1da426387330e2a) (w 0xa3c19b458b87fa 0x249c19488048c0b 0x16ec2968693150e 0x131c399872718aa))) (q (q (w 0xff43c6805f0cca 0x13f627e862a8653 0x17ec2238cd10519 0x1fca30cc531141e) (w 0x18ae45687ad18ae 0x113a31ac2c302a5 0x80231ec7d1021a 0x9041a8420184de)) (q (w 0x27604e83508483 0x92a155c2ab06a1 0x9bc159424b84de 0x8fe11f83508567) (w 0xd4204cc09906a1 0xa041a842838506 0x9fe13f83508503 0xd42196c26f0659)))) (q (q (q (w 0x2acc1a8464397d2 0x19461378b5c8c9b 0xd4232fcc7506a1 0x312c1a8406180c2) (w 0x1a8e63883508d2f 0xd4221ec43d06a1 0x15b41a846ad9756 0x1b4667383508adb)) (q (w 0xd4236dccd306a1 0x9bc0e846df94ae 0x1a6137806883a3 0xd42375cd3106a1) (w 0x9bc4f546f19392 0x1bd659983508de7 0xd42006c00d06a1 0xfcc1a846fd975e))) (q (q (w 0x15d62ba835087e7 0xd4201ec26f0079 0x32dc1a8402b8056 0x16e62dc83508e0f) (w 0xd42057c0af06a1 0x3d41a8402f805e 0xeae13783aa81eb 0xd42385caf506a1)) (q (w 0x148c1a841fb83f6 0x17d62fa83508a47 0xd42367c26f0d9d 0x9b41a8447588ea) (w 0xb86170835084db 0xd42011c02306a1 0xefc1a8470d8e46 0x1c3e66f8350877f)))))) (q (q (q (q (q (w 0xd420ecc1d906a1 0x26c1a8410b8216 0xabe15783508137 0xd4233ac67506a1) (w 0x9bc1a2437d86fa 0xd16237835084df 0xd4204bc09706a1 0x103c1a843e787ce)) (q (w 0x103e27487ee86a3 0xbac0f3828f1ba9 0x11be02f86cb17f6 0x114c19f85790a11) (w 0x114e1b8821901c2 0x1eb2274c11b05e1 0x2ac44f45098356 0x2ac30645799026))) (q (q (w 0x1c4603680468c1b 0x36241c7852d09ca 0x207c40e8823104e 0x161c00d860d1016) (w 0x1c041fe87690e62 0x64306c4c70e2a 0x4340d787d08e33 0x37543d681e70606)) (q (w 0x1b2c175828f0546 0x1c44296471f80be 0x22a43b086030d26 0x1cc441a88a1114a) (w 0x131c38a870107fa 0x2fec4c383ba8c07 0x17c36582eb19ae 0x15ca1ddc4c70e02)))) (q (q (q (w 0x125c2458489037e 0xbe40d784f10aa6 0x6fe18385310f0e 0x190c1ba81390be9) (w 0xdd63448bb10446 0x1cc40df804709c9 0x1c5438083fd0ed2 0x602245c38f098e)) (q (w 0x165c24584a906e2 0x19941fe87690b0e 0xb0c298878700be 0x122e00c801b0776) (w 0x162c03684bd01cd 0xe3c29683a3125e 0x1f7c3ed87c9084e 0x161c1dd830d0916))) (q (q (w 0xff4398801b0032 0x2bc21ddc4c70e02 0x17d418281a906ea 0x2743f1846f037e) (w 0x24646b887390a1a 0x180c16183bb0072 0x6c00c809b0b0e 0x131c38a805f0d96)) (q (w 0x1740d487d8837f 0x6a404f415782ae 0xc341b887d90432 0x6fc44f88f502ae) (w 0x17c36e86cb0cca 0x641c3858707fa 0x133204fc7190036 0xc1439e81c70236))))) (q (q (q (q (w 0xc6c0abc1f1129a 0x253402884f2837f 0xc6e41a88a50be2 0xcfc0ab884d0e11) (w 0x41c16d831b0586 0x1b7414b8a6706e6 0x17c36586b707fa 0x6a0abc531141e)) (q (w 0x157c2fb406d80da 0x26a448143758aca 0x187400d81570ac2 0xffa1ddc5310f0e) (w 0x6c245c73d0236 0x2fec182836d0e06 0x24644548d59017e 0x1adc1dd88551216))) (q (q (w 0x161c00c805f0d96 0x4e4144409f813e 0x4643c4810301ce 0x22941d1805f0d2a) (w 0xa8c04c87ac817f 0x1f42081c2eb0e3e 0x40e081830d0362 0x27c45480bf1026)) (q (w 0x6ec52542898036 0x1b2c3608cd70792 0x71435443bb80be 0x2cc41908789003e) (w 0x1fa40db87c68793 0x86419f83410792 0xeec186830906e2 0x17c33286cb0d2a)))) (q (q (q (w 0x14c450782c306ea 0x1e840d487a2897b 0x11bc151810d0132 0x1b741758cd70d42) (w 0x133602f86cb07fa 0xd040d881ad0f89 0x133418683710432 0x1b742c38373097a)) (q (w 0xdd402f866507fa 0x13362988a0f0586 0xeee1dd830b0979 0xc3425ec1b10fc5) (w 0x19404e846f09e7 0xa2426683bb0136 0x6404f85870036 0x101403f86d280cb))) (q (q (w 0x26e41a88a11026 0x161c0abc1570035 0x14c450783750c3a 0xc1403f82ce8513) (w 0xa2442a8d59104e 0x14f404d82c306ea 0x283c02f86cb013e 0xc6a04dc0650a62)) (q (w 0xa5c53383730612 0x1b7445088a903c2 0xa2602f86b707fa 0x14c4507837502ad) (w 0x35642798bfa859f 0x26c14482c3059e 0x1b2c04f861d0b0e 0x19600c806500be))))))) (q (q (q (q (q (q (w 0xbac3f982a30a11 0x26e1fe86dd154a 0x1f440cb81a90fe5 0x22a42bc809b061a) (w 0x26e032889f115a 0x45432a82a90835 0xbac07b8259067a 0xdd402f8695023e)) (q (w 0x27e1618531141e 0x1f0a07bc4e50035 0xbac23782a30132 0x14b42368453023f) (w 0x24744938427071e 0x283c1ba84dd1202 0x14c439887690cca 0x1942c383fd00be))) (q (q (w 0x26e306809b0586 0x2ac413835d1055 0x26c14480650f72 0xd740ab42cf8b0e) (w 0xb0c2988a0f06ea 0x13f427381588637 0x19fc5a280c501d2 0x58c14882930612)) (q (w 0xdb418284f90e06 0x35641a189a1072a 0xc6c49388551232 0x283c1ba82cf0326) (w 0x1cc43c686b70d96 0x17c29882c30dba 0x26c3dc828907fa 0x1f4204dc0650b0e)))) (q (q (q (w 0x19c439482190992 0x194454881306a6 0x8d40c141598136 0x13744158d6b1b02) (w 0x14c434a8a0f06ea 0x1ac20c9c2c300be 0xc9c16088090546 0x1374415885d124e)) (q (w 0xb0c2988a0f06ea 0x26c032858702b2 0x22a4081801a82b3 0x1f9a081c1590136) (w 0x249c08f830d0362 0x14c4507837509ba 0x161c0ac81030586 0xffa04dc09b00ca))) (q (q (w 0xc1439e811b053e 0x6c1a1839506da 0xc6c49388551ab2 0x1b2c35b83fd0dba) (w 0xb0c1ba805f0cca 0x161c2988a0f0512 0x19600c809b00ca 0x26e186810506f9)) (q (w 0x46c1ff822b014d 0xc141b6801b0e7a 0x247447981f117f6 0x17c36586b710ba) (w 0x14c450782c306ea 0xb6c18581be814f 0x1adc10c82eb129a 0x204a081c05f0d96))))) (q (q (q (q (w 0x156a041c89f0106 0xaac257833b0c12 0xf641118a8b064a 0xe1c5a985b1147a) (w 0x217407d8900823f 0x47c00d84dd1056 0x14c43328a0f06ea 0xb0c519858700be)) (q (w 0x20a07dc0650106 0x3ec05685870326 0x305207dc0651466 0x25b41ec83cd1c16) (w 0x5661c38b530b62 0x64e0d481af0c55 0x1c5428687d102b2 0x22941d184c70e02))) (q (q (w 0x3ec00d8a33113e 0x6bc3f341bf80ca 0xa465387c30a1a 0xdd426e8901123a) (w 0x199438a8a0f023e 0x161c02f84c70a62 0x6fc161801b1466 0x6a014c0fb00ca)) (q (w 0x227c0dfc89d09fe 0x28cc01480ad1142 0x7b432e423580ca 0x1ca42a48bfb067e) (w 0xff436e8567061a 0x283c1ba805f0d96 0x1a92144c2c30a62 0x23cc14487e7035e)))) (q (q (q (w 0x137442e8901123a 0xb0c2988a0f06ea 0x161c01480ad046a 0x6407d80651466) (w 0xc3407785d48053 0xff436e882b0fce 0xdb4245830481df 0x7c41ca870301f7)) (q (w 0x1b7440588231056 0x17c36586b707fa 0x194034801b0cd2 0x20c1618375046b) (w 0x1945198531141e 0x12641b442cf8052 0x170c147867705d6 0x15dc20c84210bd6))) (q (q (w 0x13e4208808f0112 0x22b41d181611352 0x172c41a88a1114a 0x1c5438083fd0e62) (w 0xc962988787098e 0x2fec39e84fb06d9 0x217448e81f102c2 0x1cf4274830486a7)) (q (w 0x71c115827113d2 0xe545fe89a10612 0x1b74161837506a6 0x17c36586b707fa) (w 0x227a1a9c531141e 0xa941e68353064a 0x28cc034801b02e2 0xb3e167802900ca)))))) (q (q (q (q (q (w 0x6a0dfc8a1037d 0x31417883258236 0x9c40b189e9060a 0x268418481c70456) (w 0xdd41ca8bfd0686 0x1b740df82c3014e 0x283c02f86cb07fa 0xc9429b41bf8a62)) (q (w 0xc14184816313d2 0xb0c1ca83431342 0x23d448088e51822 0xb3c0df889f108a) (w 0x17c36583fd0dba 0xa40328a3300d2 0x47c05640298032 0x5660ac80ac823f))) (q (q (w 0xd3c0dd87290fa1 0x218c6f0803b0f5a 0x17c34a81190d1a 0x12ec41a84c70e2a) (w 0x8ae3388728837f 0xb3e0d881ad0fa2 0x6fe45681bf1026 0x18f408c81b11025)) (q (w 0xe8c0ac81bf089e 0xa403288a50036 0x131c38a87011466 0x1994365860682b3) (w 0x283c161837500be 0x8ac3f341bf8a62 0x6fc41581b1035a 0x47c26e885d0036)))) (q (q (q (w 0x283c0ac82c306ea 0x161c02f85310cca 0xa60328a330052 0xdd411a81710549) (w 0xd4c1e68531141e 0x19403482c30036 0x47e01481591466 0xa7c0e3827101f5)) (q (w 0xd0c4d08bfd072a 0xdd400d811f014e 0x199450781590586 0x14c436e86b70d96) (w 0xa403483fd00be 0xa600c80651466 0xcf410281c50175 0x5ec1758bfb067e))) (q (q (w 0x283c1ba805f0d96 0x1e12032c2c30a62 0x1b9436586650312 0x4641a240a78686) (w 0x3ee1c983788177 0x209205dc0290175 0x47e014881d07c2 0x2c33c806b131d)) (q (w 0x2ec03b813903ce 0x46410687890642 0x6c2bc82c3023e 0x2ee02f86cb0d2a) (w 0x3b42aa85af0d99 0x53c0fc83090efa 0x2cc43c48ad50552 0x17c36586950232))))) (q (q (q (q (w 0xb0c1ba824d0eaa 0x47a076c531141e 0x6a05dc0bb01fe 0x227c01488a70a82) (w 0x14c4507863481ff 0x245c07b8b54823f 0x1da439888fb123e 0x12ec263870107fa)) (q (w 0x122416f8cd681ef 0xe743c0801b0d9a 0x16ec50483e9076a 0x17dc08f846b09c2) (w 0x1d5402f86cb0bf6 0x283c1618375049a 0x1eea0acc61d0a62 0xc3415187df035e))) (q (q (w 0x155448c80650302 0x5661fe81590396 0x174016830909a5 0x129408f85110b9a) (w 0x3dc0ac884511fa 0xb0c1ba83fd0dba 0x18740148531141e 0x102a02ec0bb01fe)) (q (w 0x7d4064829d067a 0x335c175817b038a 0xdd402f86cb17f6 0xdcc2988a0f0586) (w 0x200a07bc3fd0dba 0xc4c3f0811f8352 0x247c48b88ed0512 0xb0c1ba88fb10a2)))) (q (q (q (w 0x13c20acc531141e 0xe743c041898356 0xc2400d86cd093a 0x14b41188b5701ee) (w 0x17ec2fb846b16aa 0x1d541fe87310aaa 0x283c1618375049a 0x138c1d841bf8a62)) (q (w 0x14b4596866d00e6 0x6044758309084e 0x6fc4268065054e 0xb0c1ba83fd0e62) (w 0x6fe0ac8531141e 0x1e1c42a81491231 0xb0c1ba824d0eaa 0x6a0a4c531141e))) (q (q (w 0x6fc47c88e50b7e 0x187402e81590292 0x2ec0148531141e 0xb5a02ec0ff0586) (w 0xab20acc13902be 0x5e20afc5fb079a 0x6041848a8f053a 0xeb403282a7123a)) (q (w 0x78c1fe8769022e 0x15141da8afe82f3 0x33469d86bb07fe 0xc2c32a865d08d6) (w 0x17dc11881630612 0xe5411484f90bf6 0x249c1e885550686 0x1b740bc88551232)))))))) (q (q (q (q (q (q (q (w 0x131c38083fd0e62 0x283c1ba824d0eaa 0x2ec0ac81e30a62 0x3fc014805d0586) (w 0x1dec0af80e8819b 0x3345098901094a 0x1d542988a0f02b2 0xb0c05d8029049a)) (q (w 0x1f9a066c05d01fe 0x23cc19482890352 0x3a601481e3123a 0x174407c81ab0ed9) (w 0x1da408b80e90872 0x3340f180bb07fa 0x3a607f802900ba 0x23bc1948189007d))) (q (q (w 0x78c05d80e9124e 0x3fc014805d019a 0x17406681e30e42 0xa4126875501fe) (w 0x204c05f801a80bb 0x1eb418683c68177 0x2ec0d881b30fa2 0x2ca205dc8a900ba)) (q (w 0xa744ac40bf8692 0x2fc0bd82190612 0x22b41888aa900b2 0x229c45483730176) (w 0x1b7445088a50ea6 0xa4126875507fa 0x16640da8cf08177 0xc9c16086851006)))) (q (q (q (w 0xc3416340bf904a 0x194411825f1406 0xdd429e80bf0aaa 0x72c2988a0f0586) (w 0x28448c40cd8052 0x1f8412488028143 0x19418687de81d3 0x6c40d680e90aaa)) (q (w 0x14140a980a1019a 0x14c450783fd0dba 0x2ec161805d0052 0x1f1c1e4801a819b) (w 0x3bc29485af0c02 0x1d5402f86cb0d2a 0x283c2fb8375049a 0x1a12074c2c30a62))) (q (q (w 0x2842aa88230562 0x283c16183750396 0xd0c23440ef8a62 0x7c07640f99056) (w 0x6c07c8b310642 0x45c1b980e90376 0x1b2c34a83fd0dba 0x3a60f180ef00be)) (q (w 0xa407481a1104d 0x3a606680bb00ba 0xce48e80330f75 0x1f9c118830d01ed) (w 0x15542fd824d0eaa 0x3b61618531141e 0x3b429480db1341 0x6cc0f180330362))))) (q (q (q (q (w 0xa406680e900ba 0x14a425e40ed8176 0x33407480ed124e 0x247a066c05d0176) (w 0x1a1205fc851017e 0x6c3d881190952 0x283c16183750f0e 0x2fc0a480e98a62)) (q (w 0x14c450782c306ea 0xa406680bb0c3a 0x4340d887e0817f 0x245c476801b008e) (w 0x3b601484c70e2a 0xc1c373857712f1 0x8c41d180f70ade 0x17dc2fe801b0b7e))) (q (q (w 0x283c3c385550bf6 0xb0c12687550a62 0xc340d887de81df 0x2ec07680ef00ca) (w 0x2fe05f805d019a 0x187405f8149123d 0x3a205fc0bb0052 0x3a605d8029019a)) (q (w 0x3a407781b30065 0x2fc06681e300ba 0x33432080bb0052 0x10ac3d340338052) (w 0x1d9a02ec18d0c5a 0x2ee171869b058a 0x166c6d482550042 0x7c42bd85b50612)))) (q (q (q (w 0x1d0445388a903c2 0x20d445088a50ea6 0x17c35b83fd0dba 0xa42988a0f0f0e) (w 0x55c48f40bf8066 0x2fc50782c306ea 0x33601485310066 0x7c43ac836517f5)) (q (w 0x2852074c2c30bae 0x7bc2cf85371a4a 0xdcc6d483b703aa 0x24644fa8297020e) (w 0xcec19e833f01d2 0x8b43b885d70d22 0x2fc1618375019a 0x1adc1fe87690dba))) (q (q (w 0x14c4507805f0d96 0x166a05fc61d0066 0x7c45188aa9081a 0x1d4c45388a9115a) (w 0x1e1c02f86b7114a 0xa412687550a62 0x247a066c0bf0066 0x33401980290636)) (q (w 0x8b4074824681db 0x33407680ef8586 0x1adc3658033017e 0x7c0fc403380be) (w 0x4645988789029e 0x71c34840bf8642 0x16841a683b6819b 0xce019801881db)))))) (q (q (q (q (q (w 0x3de0f3828f0ce9 0xd5207cc5790031 0xbfc10180ff8576 0x19d42b681e703fe) (w 0x5ec175828f04b2 0x20d4038861d0052 0x17c36580331142 0x1f441868019022f)) (q (w 0x3e60be80f90352 0xecc0a4cb590afd 0x7fc39d8c990406 0xa3c33a856d03ce) (w 0x5ec175834b068e 0x228441a80710b96 0x14c43c388a5114e 0x54e01980290032))) (q (q (w 0x6bc10c829b0f59 0xc3413387d10696 0x643a9857902a6 0x22942988787141e) (w 0x20d430e85cb0052 0x3e43f980331142 0x96414980fe81f3 0x1b2c0bd82eb05fe)) (q (w 0xa444a640ff80be 0xd1c18b4157844e 0x99c0bd82eb01fe 0x187401985cb0ea6) (w 0x1e1c0f888a1106a 0x1adc0ab8531141e 0xa445388a500be 0x3e607c801902b3)))) (q (q (q (w 0x7b412e809f11f5 0x1b2c5fd8065038a 0xdd4126875500be 0x27e2988a0f0586) (w 0x1c403380ab11f5 0x99a0afc0290066 0x155402981638d0e 0xdd43c3805f0cca)) (q (w 0xc2c2988a0f0586 0x19c05588f880a7 0xbf20bcc03300e2 0x1b340e2877f0dda) (w 0x57c0bc855500a6 0x19c04f83090616 0x1c430e85cb0052 0xcc2988a0f0f0e))) (q (q (w 0xbaa029c0f90586 0x1c40148bfb01ee 0x27e019805f0d96 0xdc43f08d39023d) (w 0x17c332802911f6 0x14c450782c306ea 0x1aac0b140f7861a 0x1e1c02f86650aaa)) (q (w 0xb0c1ba824d0eaa 0x47e1858531141e 0xffc46d811b0609 0x50c33a865503ce) (w 0x296c14f828f0536 0x6a440089f5005a 0x47c3ef81af0f76 0x1c430e85cb0052))))) (q (q (q (q (w 0xdd402f86650d96 0xcc2988a0f0586 0x27c185830d0612 0x15641438304805b) (w 0xb40e28db3109a 0xb0c029809f01ee 0x14c4507805f0d96 0x19a029c01901f2)) (q (w 0xcf413a831f0356 0x7c40f787bb1002 0x18e4350817b05d6 0xff436e807117f6) (w 0x17c36586950d6e 0x14c450782c306ea 0x3de07c803300a6 0x1b2c0f883210035))) (q (q (w 0x2f24355414380be 0x85c19f81ef109a 0x1b842eb814b029e 0x1adc0a18917045a) (w 0x9343aa805f0d96 0x14c450782c306ea 0xffc1b2829e8287 0x6c08d873d0206)) (q (w 0x3a4182885106da 0x199436586b703e2 0x283c161837500be 0x6a44fa40e98a62) (w 0x3a448b87df0bae 0xc34185814300ce 0xa416180f70612 0x3e4038861d0b96)))) (q (q (q (w 0x14e00c80530066 0x3de0ac8153022d 0x6dc10c834b0fe5 0x99c36987d10536) (w 0x1d4c45280f7061a 0x172c01488351142 0x1e1c029861d0066 0x27c07bc531141e)) (q (w 0x1eec0dc89f4813f 0x27c2ef81f102f6 0xff436e805317f6 0x27e07b805f0d96) (w 0x47c19f85f30431 0x46405f83c9038a 0x199436586950642 0x283c161837500be))) (q (q (w 0x2fe18583090a62 0x1f8410c81b70ce5 0xdd402f866506e2 0xc342988a0f0586) (w 0x1564246830481f3 0xb40e28db3109a 0x6c05f806701f2 0x14c01980710b96)) (q (w 0x14c4507805f0d96 0x187407b82c3013e 0xd042eb402d8052 0xb40748917063a) (w 0x3dc161809f061a 0xb600c80530052 0x14e1c8847b1709 0x17c34a80790bd9))))))) (q (q (q (q (q (q (w 0x13dc162851e80f3 0x1d4417e81f505e2 0xd3457281d50caa 0xff436e836f0692) (w 0x24d204fc5310f0e 0x8401d81010536 0x16fc08c8b3108aa 0x1a542fb85fb0036)) (q (w 0x14c4507805f0d96 0x20c019403b80f2 0x188c12185e88107 0xbc11184b70b3e) (w 0xdbc175828f190e 0x2fe1fe87310dba 0x2fc18681930fa1 0x227c45288ad0106))) (q (q (w 0xcc014802d114e 0x217408f891c8107 0xbe643802e81ef 0x26845fe828f0446) (w 0x217412e40f781ee 0xff436e839500ca 0xb0c1ba824d0eaa 0x19607b8531141e)) (q (w 0x172c04182c303c6 0x20e014802d0066 0xdbc1758349062d 0x14c43c383fd0dba) (w 0x3e6185889a81ef 0x7c40ab80f70612 0x229c3a988a5115a 0xcc2e588351142)))) (q (q (q (w 0x14c43c3805f0d6e 0x29a080c029005a 0x3bc491891701d2 0x1b2c04180a78202) (w 0xa4016805f0d6e 0x185c03c809e8107 0xdbc33881b90f5a 0xff436e80330b96)) (q (w 0xa445388a1106a 0xea03cc02d115a 0x6ec3d6845905ee 0x1e418687d1036e) (w 0x229c41a80831026 0x22b445280290ea6 0xb404182cf005a 0xcc2e580648077))) (q (q (w 0xb401d82c303c6 0x1adc05340338052 0xa4016805f0d96 0x7f2014c0190066) (w 0xe5c07d402d8e7e 0xa8416a81e48067 0x8642e9817b04a6 0xee09f83410b5a)) (q (w 0x153a032c2db01d9 0x2ac44340798676 0x20e00c80291022 0x20c04fc0290055) (w 0xcfc1fa83b88107 0x126424e82db0422 0x41c53380e107fa 0x322c14b804d0ed6))))) (q (q (q (q (w 0x21f441888891122 0xa444380830052 0x1d0c2aa802c8107 0xec09f86a10682) (w 0xff43f885330dba 0x2224408812d111a 0x20c014887d1062 0xb604f80291122)) (q (w 0x47436181bb19f5 0x4b43f8804d027e 0xa443e88311022 0x223401680830976) (w 0x6ec095402d8052 0x1fc41a084670f56 0x224409688850dd2 0x20c014887d1022))) (q (q (w 0x299a016c09f005a 0x21f409687f10682 0x20c01680291122 0xa41308886805b) (w 0xb5456d86ba8077 0x174c34a82530416 0x17c2d6817b0432 0x22243f8813f0682)) (q (w 0x172c014887d1062 0x20e01d81b7005a 0x6dc014820710f9 0x1f3a041c0830076) (w 0x21f409687f1152a 0x20c02f86950052 0xc3a01dc04d0076 0x1364d083950522)))) (q (q (q (w 0xee014803b1021 0x20e3d08c1d0fbd 0x29e3eb80470fbd 0xea055c4d7098d) (w 0x6a401d409f813e 0xfb427a821881c3 0x33cc3cb86ab0b26 0x22540348757111e)) (q (w 0x1f3c3828549009a 0x1b743988a4f01c2 0x172c51983fd0a66 0x221c444883110fa) (w 0xa4016803b035a 0x1264247404d813e 0x170427c84fd093a 0x172c2c38069112a))) (q (q (w 0xff43c68731005a 0x21f41a082190522 0x1e542b740698052 0x1d5c4478cf30b1e) (w 0xb444183a300d2 0x293c3a1888d1466 0xd0410c828f0a66 0x1343f8802910fa)) (q (w 0x221a016c029013e 0xa543d5802d0366 0x21f43f883410432 0x27c026803b0052) (w 0x248c65385588053 0xa400c402d923a 0xee352891c8053 0xb9a026c3190051)))))) (q (q (q (q (q (w 0x1a60148b6709a2 0x1a45e780e3019d 0x197c00640698052 0x105c2788077039a) (w 0x27e01482410822 0xe8c62086830335 0x1b7434586f9013e 0x4e40ba828f0bba)) (q (w 0xce419d83570a46 0xf3400d80690662 0x9b4375859d0b72 0xa41208a330e0e) (w 0x33e5ed8c6e813f 0x38647c8a13096d 0x3a618881971001 0x60c16c84f70ef9))) (q (q (w 0x136c26a8139088e 0x1384236828d079a 0xe3c29684330aaa 0x1cc444a885d123a) (w 0x1bfc02f869507fa 0x3b62988a0f0a66 0xf0454940e981d2 0xa45ce83390c9a)) (q (w 0x7c1848d0281df 0x105411280eb0cba 0x168c2d287891662 0x223448188010d06) (w 0x1a542ec85910476 0x14cc527805f0d96 0xfc433c401f8036 0x10e01480431232)))) (q (q (q (w 0x208c07dc3111055 0x38447d4101904e 0x40e166802881c3 0xa208bc3570051) (w 0x904014411d847a 0x4ae0bb8028823f 0xa209fc1750051 0x5cc014414382d2)) (q (w 0x53e0b780288297 0xa20a9c15d0051 0xcc4014415982d6 0x57e19a802882bb) (w 0xa20b1c3330051 0xce4014416986b6 0x5be026823682d7 0xa20b9c04d0465))) (q (q (w 0x8fc01441758472 0x5e61ac802882ef 0xa20c0c32f0051 0x28640144189938e) (w 0x6863b780288327 0xa20dbcb6f0051 0x293401441b9938a 0x7165e78028837f)) (q (w 0xa20e3c64d0051 0x13424041cb8ca2 0x7566228028839b 0xb220f0c6a30051) (w 0x141c01441e3809a 0x7b64f2802883cb 0x25620facc490051 0x13469641f9809a))))) (q (q (q (q (w 0x7fe66c802883fb 0xa2101c6d10051 0x13428e42058db6 0x82e0268520840f) (w 0xa20e8c1d10051 0x179401442178de2 0x8ae4c180288453 0xa2116c6f30051)) (q (w 0x1b1c0144231998a 0x8d65c380288467 0xa211bc6fd0051 0x28bc014423987e6) (w 0x8f62ba80288477 0xa211fc4010051 0xf40144241862a 0x90e3838028807b))) (q (q (w 0xa2057c0af0051 0xeac01440f581ea 0x36606c8028848f 0xa2122c2450051) (w 0x1194014404b8096 0x96653080288493 0xa212ec54b0051 0x1094014425f96ce)) (q (w 0xa1e2d3802884c3 0xa2144caa70051 0x2c64014429b8a72 0x9b61368028853f) (w 0xa2150c2e10051 0x1c3401442a5973a 0xaa63628028854f 0xa2156c70f0051)))) (q (q (q (w 0x77401441d983b2 0xabe157802883bb 0xa2160c8570051 0x145c01442c387be) (w 0x95e0268256858f 0x592014c96f0051 0x1342174165809a 0x13602680fe8593)) (q (w 0x209448b83db11b9 0x12ec47d891f10a2 0x14cc37f83fd0e62 0x3fe04f84c70e2a) (w 0x5a4160851101e1 0xf3438d8a4281e3 0xff43988555051a 0x2e2400f42c18446))) (q (q (w 0x22341b9852d09c2 0xff439886dd0582 0x27c01980ff0446 0x60426d401f81e2) (w 0xa342cf83cd0c76 0x14b42aa84b709c2 0xff4398801f1046 0x10a00fc0ff0446)) (q (w 0x2244413801b1672 0xce111805f0d2a 0xe8c09c81f70929 0x23e400d87890232) (w 0xcc00f8887103a 0x131c38a805f0d2a 0x7e07f8177013e 0x14b41e684e10461))))))))) (q (q (q (q (q (q (q (q (w 0x3a407685a10b22 0x14cc52783fd0e62 0x16ec103845a8067 0x8c430c84e1058a) (w 0x1a3425d817d0286 0xf5c1e6805f0d2a 0xc2c35d4043851a 0x13ac55288750cae)) (q (w 0x16a402188051ae6 0x246449380a1096e 0xcc44888551216 0x4041fe878d0dba) (w 0x27c07f801f01c2 0x68c3d5401f8446 0x12641d740439122 0x1cc43108683093a))) (q (q (w 0x14cc3a186ff07fa 0x3860c184c70e2a 0x3a612982550431 0x31c06487570bf5) (w 0x3a40e640c7821e 0x38400d40c980a2 0x38607781390976 0x17c34a82bf110d)) (q (w 0x38415f889081db 0x4e402f869501da 0x197c12d40e181de 0x6dc11a80070676) (w 0x207438e852d09c2 0x4ac09f80e1104e 0xff4398829b01de 0x248c0cb880281c3)))) (q (q (q (w 0x3c4064803281e3 0x740a180e101da 0x31c02f8695033a 0x283c07781390306) (w 0x4bc402401d8a62 0x215448588fd124e 0x74330881c8067 0x3bc09c81430066)) (q (w 0x6404f801f01c2 0xc1403b869c803b 0x1b2c34a81191662 0x6fc0c78362803f) (w 0x8dc12f82a501c6 0x32608f8239013f 0x31042ee8933058d 0x1bc1f78c7f0926))) (q (q (w 0x7d438b861b092e 0xcec1b182f50342 0x2402037c11f0036 0x31fc01b403b8076) (w 0x2f6c30d849707de 0xa3c037823302ba 0x3240a1813f040a 0x34fc1e580af0046)) (q (w 0x28cc00d81d9023e 0x1fa2011c01d0032 0x240201bc82b025e 0xfec5c0406f9842) (w 0x160c6db85e7176a 0x58c0ff80110556 0xbcc1cc835e815f 0x321c07a86f50b02))))) (q (q (q (q (w 0x38c22e80af000a 0x7640e384771526 0x58c19d807d0193 0x71c549847701c6) (w 0x25a070c023003a 0x223c41983a30266 0x1b0c0c187890d06 0xda04bc05f0d2a)) (q (w 0x202c40f881d00ce 0x50c095813f012e 0x6c0ec80e10272 0x76011801d0032) (w 0x8e44683111129 0x78201bc2691119 0x33c0ae40e1946a 0x71c0f040cf838a))) (q (q (w 0x4a2076ca3301c2 0x109c1c7852d1042 0xff4398805f0d2a 0x14cc52784c70e02) (w 0x3c61fe87690b2e 0x3fe47783af11d5 0xaf448c86fb1121 0x126407f84511b66)) (q (w 0x1e94310865b093a 0x1c9c3a18a0f0036 0x1a5439887010e2a 0xff426385330a62) (w 0x3fe00c80ed00be 0x1b5402880e902e5 0x1c045278db90d4e 0x131c29980190a16)))) (q (q (q (w 0x209440d85530b76 0x3fc40f88231b12 0x95a074c01d01da 0x7407640ff8e26) (w 0x280415b80288203 0x6c3c485bf0272 0xa647288870032 0x1c4c12b84a50031)) (q (w 0x293c677839f0d1a 0x23ec02f85330d2a 0x239440e88870202 0x7e2074c01d01d2) (w 0x158c3a241298b52 0x11341b341338aca 0x68411a417388a2 0xadc0b141778c36))) (q (q (w 0x2b44075875082fb 0xe8c2aa862502ca 0x23b46008b310d1a 0x1c54442884111d6) (w 0x283c3d285330e86 0x1a5400d865b0a62 0x3ae263872700be 0x894191808d06f5)) (q (w 0x54433686c91b66 0x1cc40758451029a 0x283c3d2871507fa 0x1a5400d865b0a62) (w 0x65e263872700be 0x65c47c802911f5 0x1a540ec85cb00ce 0x642988a0f00be)))))) (q (q (q (q (q (w 0x642e580ea8053 0x193c2aa80fe81d7 0x14cc527891d1246 0x65e02f8695073e) (w 0xd342e780c10b55 0xef419585ff089a 0x10d419183ff0ec6 0x4cc210816d029a)) (q (w 0x1a340cb84e7007e 0x172c410839f0cda 0x1cc402f86950dca 0x14cc52783fd0f1a) (w 0x4a201fc0eb0032 0x139c39f858d10ea 0xdc05f83d3073e 0x22344478757112a))) (q (q (w 0x1b94075803f1112 0xff43c6805f0d2a 0x642998a4f0e86 0x10841868172806f) (w 0x2fc3338a0909f2 0x206c241882b09da 0x204440f8823104a 0x641fe8731006e)) (q (w 0x33bc07f40298052 0x23ec252839f0d1a 0xa4443881d11ca 0x17c2998695149e) (w 0x404074801d0032 0x440bc8202803b 0xde09182ac8053 0x149c2e48c590bdd)))) (q (q (q (w 0x13642188633031e 0x2641e0823d0486 0x8dc1528a3307ba 0x52c08f82c30472) (w 0x1d45da403f803a 0xa4278804506ee 0xefc22e8117015e 0x38c144814b047e)) (q (w 0x11600e8c0900ee 0x1241c883e508ad 0x143c0ed8497026e 0x6a425680450456) (w 0x1dc015852b0106 0x38c06b8c09077e 0xab4549823f088e 0x6c07782af02ea))) (q (q (w 0x131c38a87010296 0x129a022c03f003a 0x12600d80e70982 0x2a4c0dc844701fa) (w 0x114001809d0bea 0x11600e814b007e 0x4c205fc7290fb1 0x88c30c8a93088e)) (q (w 0x52c07784a5055e 0x6c1d188fb110e 0x64263871511f2 0xfe022801d007e) (w 0x117c23c821f026d 0xa8c5bf404581ae 0xe427885190a2a 0x4d411085770b06))))) (q (q (q (q (w 0x6a40ff844b01ca 0x359427840d7895a 0x112c072c18d0bfa 0x35c15b81030986) (w 0xa0c14084ad008a 0x26403b8175055a 0x130a022c01d034e 0xa6c15b843101ca)) (q (w 0x125c022816b054a 0x1cc400d81a90d72 0x131c38083fd0ed2 0x26403b803f01da) (w 0x15f2022c01d034e 0x26404140d7893e 0x1c040d3804500ee 0x6c01f80d7098e))) (q (q (w 0xdc0b54045803a 0x11407e8be3014e 0x35c2638715055e 0xde00e801b007e) (w 0x12b422583c501e5 0x24d2022c2ad0502 0x17bc022802f051e 0x10642788c9d03b2)) (q (w 0x143c3b684970b76 0x26439a80830352 0x131c38081a700ee 0x6c01f80ed01ae) (w 0x97a017c037003a 0x3f40538123055a 0x1c5400d80d7005e 0x6400e803f098e)))) (q (q (q (w 0xde06b80a6805f 0x17d40d380fd0032 0x131c0178715013a 0xbe01f801d0036) (w 0xd2022c03f01d9 0x54c09c818919ea 0x1ae201ac159029e 0x6bc25680410db2)) (q (w 0x1f146d787d68083 0x34c020808381aa 0x54c1fc8c6f000e 0x1060c083fd0e62) (w 0x13842cf867d0385 0xda04cc1b703da 0x1a069c0fd024a 0x5d404c80410e16))) (q (q (w 0x27406b81390446 0x1c54393803501a6 0x8d2020c01b098e 0x25440db82a30196) (w 0x13c42dd84e116fe 0x3940d7808281cb 0x12c2041c3fd0e62 0x263c36f81c10096)) (q (w 0xa6c041838b00c2 0x35c0a981590082 0x131c3938035013a 0x6c01f802f008a) (w 0x6bc3d94035803a 0x16ec33e84290fae 0x6c06b80350eda 0xbc0a98139007e))))))) (q (q (q (q (q (q (w 0x29200ec019003a 0x43408983b504c6 0x30438087270236 0x131c25280e700e6) (w 0x3b4228854711f6 0x239442288f5110e 0x7400c88f90746 0x3200ec01b007e)) (q (w 0x794663898f0426 0x330426d402f854a 0xae46e28436806b 0x208c07d8824807f) (w 0x23cc18888ec8083 0x206a022c8ef11d6 0x12e41188251b72 0x1772008c2a50021))) (q (q (w 0x4b43f88895069e 0x30040a0865880e7 0x6c106819d1662 0x2252041c4c70cc6) (w 0x4b444787f115d2 0x8c44840a5910a 0x1044134023911e 0x1ef418887ba8083)) (q (w 0x33c40dd8d990f7e 0x198c0ce818315b6 0x3a60118041098e 0x1b0c0c181bb18fd) (w 0x2a42079c01b01d7 0x1ca06fc15d01be 0xe6c0de40738b12 0x90c26885e10aa2)))) (q (q (q (w 0xf3c69f81430b3a 0x3aa07dc11f040a 0x2472075c01b0272 0xb2c41140ff8412) (w 0x90c034826c8203 0x48e08f82390b3a 0x8c00d82850bf1 0x12d40dd80350a0a)) (q (w 0x111c26387150cc6 0x3bc11181c71526 0x4a600e8a330246 0x4b624b86c90035) (w 0xe8c1058dd1122d 0x125405e80a3194e 0x60c0cf801b08ee 0x26fc25d812919e2))) (q (q (w 0x9345108db30cc6 0x88c282802309c2 0x111c096803501de 0x71c26387151526) (w 0x10400e8a330246 0x88c09680350a0a 0x1c5454980ef088e 0x28cc00e8123098e)) (q (w 0x28f404f4023838e 0x764519811f0472 0x1bdc2c08472806b 0x4b40b18193086e) (w 0x1174071844b0e2a 0x11dc15584c7088e 0xd407780c91526 0x740e3802303b2))))) (q (q (q (q (w 0xad434b861a8047 0x18bc05c84450786 0xe2413580df0aa2 0x90c136806109a2) (w 0x4fc08f859d182e 0x2c841fb8ac8806b 0x32d407440618492 0x4e4111818100c2)) (q (w 0x745198023006a 0x74075802280c3 0x96c32f871c813f 0xcec08b809f099e) (w 0x4ac09f82a1019e 0x745198023006a 0x1640fc406180c2 0x24d45548309053a))) (q (q (w 0x1fa44fd8373154a 0x209402088271056 0x3ac40f88231022 0x17c3aa86e500c2) (w 0x28cc00e8035049a 0x3d201ac0230286 0x24d42b7828f0aee 0x1fa4620874313f6)) (q (w 0x14cc41180671056 0x76407d801b012e 0x50c09f812b006a 0x28cc00e80230272) (w 0xd619d817c8047 0x1060b1863118dd 0xa8c0dd8aa10f65 0x8645a180a70d7e)))) (q (q (q (w 0x10419d81690e52 0x12c00d80f30232 0x9343aa82230436 0x3b426387150cc6) (w 0x10600e82a10046 0xa3c0ca801f0b65 0x1ec410c80f30106 0x57c15b833b0036)) (q (w 0x17c00e804102d6 0x8c076824d1442 0x11c07f89168083 0x1f400f4045808a) (w 0x5ac0af82b70676 0x464022822300be 0x131c38a89d7014a 0x93400e80410036))) (q (q (w 0x104080802301da 0x42200fc02301da 0x275c00e801b01e6 0x4e401180ed049a) (w 0x1844029401f803e 0x6f2020c3890c2a 0xa7c00684411aca 0x6f2022c1b70aa2)) (q (w 0x42c2c08351119e 0x146c1b585130a9a 0x20c03b8081008a 0x740338041016e) (w 0x10600f81d90046 0x118c0b182ed0909 0xf9c3078005056e 0x3d464386f5087a)))))) (q (q (q (q (q (w 0x29422082b903b2 0x3cc0ca824d13ae 0x7c02080ed0106 0x29a022c01d0046) (w 0x3404d860b119e 0x3615585e304fe 0x58c1ff85690059 0xadc16281e709c2)) (q (w 0x375402280170392 0x3464386f507ce 0x13c0ca8077005e 0x7640798083014a) (w 0x131c38a89bf13ae 0x1e9400d805f0dca 0x3b41268a210082 0x7c22082b90046))) (q (q (w 0x24d40b2400d803a 0xf3c6cc85f90952 0x15441d485e9051e 0x1c5433181d9001a) (w 0x125c2998743098e 0x20c07981950156 0x10400d80ed0202 0x4e400e8023003e)) (q (w 0x104076810101e6 0x57a006c01d0046 0x3400c401f8446 0x340d8801c801b) (w 0x6b403482e48047 0x3b411e8239046e 0x74519859d0796 0x382016c11f001a)))) (q (q (q (w 0x34519802d0296 0x177439480da805b 0x28c0b1833b0083 0x2a4c23b802b01c6) (w 0x17c37281b3038e 0x12e6068216808b 0xb401180450039 0x185401f4045801a)) (q (w 0x117405782811886 0x3bc23b80e31812 0x12c549801d03b2 0x114016800d0046) (w 0x1ca401a818a8047 0x69c07e80a7061a 0x88c156821b013a 0x131c38a801b04be))) (q (q (w 0xb40118533149e 0x1ca40214035801a 0x97407e833b014e 0xfe2638715034e) (w 0x88c19d80410435 0x17c372816b02c6 0x172020c533149e 0xfc03b8041056e)) (q (w 0x1c040d980350146 0x6c42988a0f098e 0x3400d802d0046 0x29a01fc019003a) (w 0x97407e833b0e52 0x1062638715034e 0x17bc014810303fd 0x131c380818d0832))))) (q (q (q (q (w 0xbe40c24029805a 0x15dc05387df0fc2 0xcec6a0872906de 0x1c540b581630502) (w 0x10e02f86e5098e 0x40c2188475190d 0x10403b80290086 0x8c00d80350056)) (q (w 0x76401681b10032 0x8e00e800d007e 0x23bc3d986e7078d 0x128424d85bc8053) (w 0x1a3c1f583d50fc2 0x114433e8e0d02fe 0x72416281b30052 0x31bc00b85fd0986))) (q (q (w 0x5641118181055a 0x56c2998a4f0e2a 0x1e9409c84c70e4e 0x6c40a58531141e) (w 0x3400d8023005a 0x7ea00bc01d0542 0x177467087cb051e 0x33c19d81170e52)) (q (w 0xa8400b805f0dca 0x1c9c0ad8159029e 0x6c40a58139098e 0x3400d8023005a) (w 0x9dc7064017803a 0x1b9c55240298cfa 0x1c9c01488f30ff2 0xae02f86e5098e)))) (q (q (q (w 0x88c33e86e70451 0x1c0db809909c2 0x5c0d286430e16 0x56c0d8802b0542) (w 0x54c09c801d0036 0x131c3938159029e 0x8c0a5805f0dca 0x1e00c800d005a)) (q (w 0x5ac14d82a50861 0x9e44a684ee801b 0xb240ce4017852e 0x15ac003401d841a) (w 0x9545f981fc8047 0xd600f894c805b 0xcec01188231022 0x14cc4ce8a67052e))) (q (q (w 0x19ac00e4023800e 0x21542638663007f 0x1c48c8891104e 0xb8a020c5870046) (w 0xa4c0638115068e 0x134175826f02f6 0x1d0c018815704ce 0x14cc2ac8a21133a)) (q (w 0x104050891f049a 0x209c44889191ab2 0x187401188551216 0x267400b4023800e) (w 0x299c19d801f0a66 0x22245248412802f 0x5e00b801f9062 0x195402886a702dd)))))))) (q (q (q (q (q (w 0x36a413d834d0692 0x7c414b8a6706e6 0x207c41188111056 0x1b744ce80171016) (w 0x5e2c383fd0a66 0xd448b80651239 0x299c08380cd0676 0x26741fe8769052e)) (q (w 0x2aa200fc01f0a66 0x27ec2ac84ab080e 0x2044412882b03e2 0x1d543b4801f1046) (w 0x5e00b824d07fa 0x7e15d830905fd 0x209c42a8587007d 0x55c07c80f6806b))) (q (q (w 0x7c01a80a1123e 0x198c4ce874312fe 0x356426385330a62 0x242c4488919124e) (w 0x1c011801710aa 0x12e41478a8a802f 0x16c4056806707b2 0x8e003828700f6)) (q (w 0x2d3201ac2b10a75 0xa340f983ed07fe 0x14cc4ce827d096e 0xbf41d38644807f) (w 0xa4401f82710ab2 0x12e406284910526 0x223c1c6853b0122 0xd4418888d0eae)))) (q (q (q (w 0x14cc3a1861d0b96 0x20440388066807f 0x28cc0038023007e 0x194c00e4023802e) (w 0x14cc4ce84c70cc6 0x5ba01fc091003b 0x212a020c27d00aa 0x454107822f0646)) (q (w 0x8342f88649018e 0x7c42b88531141e 0xfa021c5330e86 0xd4003403f8b0e) (w 0x167420c8074806b 0x192414782231346 0x154a022c8230be2 0x301468485bb00da))) (q (q (w 0x306463e89a30832 0x1c04022881f1016 0x28cc00b8035098e 0x1654238404b800e) (w 0x10fc17784ed02d6 0x268c2f38419180a 0xc1415b8c1918fa 0x1c044bf80450096)) (q (w 0x7c42c184c70a62 0xa1c01a8823099e 0x5c0118a33000e 0x742aa8042806b) (w 0x244299899d0ca6 0x10e003801d8b96 0x131c3318b3111b5 0x10e00380910086))))) (q (q (w 0x192410782270291 0x310400d40458be2 0x208c4fd8a310097 0xd429987430086) (w 0x150a01ac017000e 0x10b444383a1004a 0xa3c2f584190882 0x8340ce80c50dae)) (w 0x1ccc380866300be 0x222403f87ab098e 0xa1c3408a491062 0x21c8110b96)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1805962143481282566),(3,1589294),(6,139099630796954),(8,774712605671637139),(10,107212048482320),(11,1080970573801275507),(12,114),(13,86),(14,72846414225978489534013471),(15,1396179110094872614),(16,517972787932028935),(17,9334926298591393955955),(19,94018043199622),(20,856730678145897723134166622234),(21,5111746641950819742562018633637914),(22,411078713539829818766839114123467594973218),(23,93468824289326),(24,20605366676720917908702815054700265506),(25,9298240000215955144730),(26,7158147435403987017783),(27,103371201042077303591067670),(28,131952066846832),(29,138553498665084),(30,1053945678844493871),(31,1058402540972269599),(32,747805852612852412913304166414),(33,4888642614609467048631041471725615),(34,152464280934932109138712164638867518144526),(35,12618090917005437362198),(36,67707926265961430576152598),(37,10603782174),(45,76472638683373868250554515),(47,432),(51,1139543208419901470),(55,1135030261869445181),(56,139104395567159),(57,138553565036592),(60,851206721006551054),(63,450385803542257681),(69,14942074387581001416719),(74,716157013214765191),(83,103371201042077302919462934),(84,12987588814957597032540),(85,981847946591658006),(86,1139543212648317146),(93,276878198096094069708012885209620697684364234598924294),(95,1008889885857644599),(96,58830046847058),(97,8080619722335448195086),(99,13651644520081872052243),(101,1548336),(105,846816879195113838529146003543),(106,106394327572168921727565936),(107,981847947195637785),(108,12617703571),(114,626470203692702520059043643489),(115,47834259308566),(120,8633585186586384130075),(129,12148170899),(131,7583760431),(136,76473450479735145279914129),(139,16980091061),(142,15772000427),(144,1115169304274302409716920557152235135409668102),(151,4612136431718720839706),(157,235852828254300),(163,48384350765078),(165,14698143899),(167,10671579275),(169,10671595675),(170,157240564899854),(172,10671579283),(173,104580717454739866206519322),(175,12617859226),(176,56630687907854),(177,12617924762),(179,1134987379708313724),(181,11946770586),(184,129207314407563),(187,1044953873423728810),(189,491576),(192,12684976283),(194,517972787999858726),(195,6510190606),(200,1441182120482643985),(204,104584702257691367991140371),(205,157232243359766),(206,157232243359758),(229,9335106441476708581423),(231,873792345753075846),(232,626468389196880210121209200687),(233,8264573720826032283670),(234,87421443268750),(235,9335137998014946959561),(238,123709756686493),(241,168229104672791),(245,255045873156951779398740230154),(246,16980476085),(256,11208278063),(262,2080555022),(266,8855446040868396130351),(269,13356496671533005455402),(270,1139543212648169641),(277,1135006074090520730),(278,1053940179675463727),(281,12617982122),(282,12617941162),(285,120960977617055),(288,139099630723229),(290,129203287834763),(291,128657558495279),(293,1053936882281431087),(294,416),(295,175925618974771),(300,120410617757855),(302,846764151456030862),(303,11409768594),(304,139100167594141),(306,103371422700264104410153015),(323,132506923581613),(325,139103322202307),(332,886458763679773548573985464342),(338,12148097178),(339,15772180526),(340,120408470012063),(345,797231703320035375),(360,12081062034),(366,648596970684858415),(371,139102986330258),(372,481941791085092944),(373,458800),(384,68007944075539751606018063),(401,1841990940500246534),(406,851278747340455983),(411,79168058810410),(432,8117540287063797440660),(439,21475328056),(447,1062963870932803631),(448,916177787546131378791088799762),(451,1925315),(454,3154370586),(455,7584096344),(462,1824012830304206920),(480,14161445043),(492,9335115471219307643074),(494,129207784661197),(497,121510666264714),(508,1139542662825083061),(510,413),(513,97024377391585950889074710),(516,436899193580371983),(519,12765628837499559452698),(521,4169414546461900922894),(523,183623408467982),(527,16617317566374991582825625049872089094),(538,14942272545964605792262),(539,8892344074404938547394),(541,107212987293711),(545,9335115471219240435867),(548,2292159900726768337505959981170694),(549,98967590625448),(555,76170591763467142023053466),(560,14228807826),(571,1053962719663898762),(574,76473450484238745914065041),(575,1711436585126035516),(584,58830448975883),(586,1540278906820018198),(593,123323420671525002857357399),(595,8080367511959618904086),(596,24025686051),(599,98967926169768),(601,247614305093047990154204168202),(604,3221610527),(607,14831853648),(610,1558296054712647754),(611,428),(613,123155503693913),(635,14351814606019314769930),(637,1751926095852224527),(640,702640715096104976),(641,68725987041297),(645,117269752556264099083411545),(658,1139539913039519898),(662,193521630584924),(663,1585335795895246939),(664,420),(665,424),(666,175929444204591),(671,130869909538296972991258638),(674,15054128499942016950360),(675,517970588104065111),(683,194620672491619),(684,517972787932479526),(686,7464798344880947003146503763738711),(691,1837523630058856473),(730,175929444237359),(731,11437499269896189689875),(733,6510313552),(738,166029410254865),(739,10402258975),(749,26391433527334),(750,21475328048),(760,463901001410535438),(770,97316443119658),(783,9297807599669703204906),(787,4243233078744013266991),(788,270242369075724302),(796,3758481425),(799,270242369075757094),(803,508963388580306958),(804,463901001343385614),(805,106394770266968805148909648),(817,3514655),(822,193520556793933),(823,16617195862012035563948715911994892294),(828,120410080493714),(829,2028377149487147582856308617043978),(830,517964540790104090),(844,856725237611053799005921927194),(847,3187043),(851,3186987),(854,1085460978416599086),(855,17044175241230),(857,11807051246232075173935),(858,2951812344557387202574),(859,3547439),(860,981870490338205784),(869,3547447),(871,131951059501103),(874,1504261105521393678),(875,15975330754186642186254),(882,3547457),(883,981868287690743863),(887,3318099),(896,3514703),(905,50032745373715),(906,3514711),(915,3514715),(921,3514721),(924,1080944184179867760),(929,3481959),(938,3416427),(939,128650578780214),(941,1837530227665338408),(950,1135030266030686301),(963,3449191),(974,138548934918205),(978,24832065637),(1054,1058470171876868139),(1057,981864992377716826),(1059,1008886590141939808),(1065,104581381609640741120475162),(1080,5866744739803985289270),(1083,14315123789751940145186),(1101,59485224696296469153607600217912557602),(1175,12322934004627232448586),(1206,1139543212648317130),(1210,508960090381287471),(1215,3449143),(1224,123151745228825),(1230,3481903),(1234,14765744323),(1236,13208337187767973240879),(1247,3416445),(1268,14905419600110645796898),(1277,8633787858466026315806),(1287,3449203),(1290,119852807610407),(1305,227),(1307,83572547854352),(1308,8892393616199057277072),(1310,1139543212648317098),(1316,86865042857999),(1317,711652309847171095),(1331,7583793199),(1336,131951059410991),(1343,1914056233065988110),(1345,5387097863744825712655),(1349,1139543212648112304),(1418,129207784521837),(1424,15906463915),(1432,1288077325875011598),(1449,1085496717980950733),(1487,98967590600758),(1506,1058470171877130378),(1513,8634085116382599127127),(1521,873796744135131270),(1523,1441214006856900633),(1540,986404327542382734),(1544,123151745146919),(1548,86871082655759),(1553,1058469622188712090),(1568,86867257647134),(1603,1135039612953428137),(1613,1080947480969617497),(1636,79167991635984),(1658,67707889381477186628796509),(1715,108203104088588605979025455),(1721,9298239962829606887517),(1748,1360149213027319846),(1757,132506990543017),(1764,716157013348958347),(1768,14020088508102268911645),(1798,12765664862997775466522)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577052 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x18042fb81e3049d 0x1b74444825103d6 0x1af42988a0f07fa 0x641881f30002) (w 0x2e7c643828f0a7d 0x1d6a026c8891062 0x941d9820f0646 0x962ac818504f6)) (q (w 0x124401280010099 0x172c106819d018e 0x198c02f88951062 0x283c299899d098e) (w 0x223c3ab888d0a62 0x204444a80431492 0x1c0118035111a 0x1ad2000c0171466))) (q (q (w 0xf345458419051e 0xf64111844b1b76 0x1c51e85b112da 0xb46d44023850e) (w 0xa5c53385350616 0xd611182a4805b 0x14ca021c1f10bb5 0x12e4003404d94fe)) (q (w 0x10d41c0404f9046 0x2cc40ce810f05f6 0x1bbc0f78275041a 0x14c450784c70cc6) (w 0x22c27b85b680a3 0x25fc028827d010a 0x155c2998531133a 0x13c4f488770d3e)))) (q (q (q (w 0x161c00082d3000e 0xd44118903109a 0x43c2db404f8002 0x1c01f804e80a3) (w 0x1c01a8042807f 0xc14089801a806b 0x88c32484fb058a 0xb4c01a8877054a)) (q (w 0x14c44bf81f10002 0x207c4058007009e 0x292436b4035807e 0x1c02f88111112) (w 0x10e0b0801a807f 0x222400381eb00ae 0x6740628041111a 0x131c3318587041a))) (q (q (w 0x29240038533133a 0xfc43b82910d4e 0x2224418800105a6 0xd600380351022) (w 0x89c11781e90cf5 0x2674026827b041a 0x200201fc0910a66 0x13dc3ef813d036a)) (q (w 0x198c106819d020a 0x22a020c84d098e 0x1eec020827500a2 0x10603f89e910ee) (w 0x240c42682d3007d 0x240c41189170082 0x25fc00082d3109a 0xfe00380350a62))))) (q (q (q (q (w 0x106412804b0ab1 0xfc0f885f10122 0x226a025c035000e 0x207c4fd82930522) (w 0xb4c025801d1016 0x1d0c00b85cb0002 0xfc0f880350a66 0x31c0f5401d800e)) (q (w 0x9ec106822f044e 0x283c299899d009a 0xa440f5403f8a62 0x20c42e582d3004a) (w 0xfc06384911112 0xb4c524820d033a 0x14cc4ce84c70cc6 0x22344448531141e))) (q (q (w 0x7444787571022 0x40038017006a 0x5e1c688108003 0x7600385c70001) (w 0x88c2ce83cd0085 0x1c4118a330c92 0xa6424a4025803a 0x20742518544806b)) (q (w 0x292c08981bb0646 0x310401a881f1016 0x224047801b1046 0x1d0c4bf80251832) (w 0x14cc29887150e66 0x1c00e882b098e 0x409c8007002e 0x25b40c08442804b)))) (q (q (q (w 0xfe0568a3d0b62 0xb4413828700cd 0x1b744ce897f003e 0x161c1fe85330a62) (w 0x208c0f8881f1016 0x945198007003a 0xb6519803e804b 0x400385c71021)) (q (w 0x7c40204025804a 0x1c012801d1046 0x960188558803b 0x9cc17582110175) (w 0x1e1c6b38a0f0042 0x7c01282270a62 0x8602f86cb03e2 0x8413d82970089))) (q (q (w 0x17c36586b7003e 0x14c43c38d670766 0x5a00fc1f10ab2 0x1c0008139003a) (w 0x5e08b83f88003 0x1f6200ec1cf04bd 0x17c372838f17ce 0x1416881ca8043)) (q (w 0x24c6e440258006 0x1c0e88031835e 0xcec1118234807f 0x1dc14b8a67009a) (w 0xe40e58be3034e 0x4003803f0016 0x1f62012c007004a 0x1b9c5e987c5081e)))))) (q (q (q (q (q (w 0x354083802117ce 0x4e40a5815b035e 0x400381ab004a 0x1b9426387330e4e) (w 0xcec367402180be 0x69a012c2d102c6 0xfe00382dd17c6 0x9400581cb000a)) (q (w 0x132012c001000e 0x4ec608404180ee 0x18fc27080438dc6 0xcec11d82230bba) (w 0x2f8c06c80dd0552 0x1e2022c007052e 0x12e15481630446 0x18a418389751821))) (q (q (w 0x3419d85850442 0x882006c297046a 0x112c31b85850c26 0x3408e832d1642) (w 0xf0411d825909c2 0x40c14b804b048a 0x1dc05880b30096 0x16c14b8045034e)) (q (w 0x1c100801d0072 0x362928001048a 0xa5c2da80430c7d 0xc34201836e8087) (w 0x23f43f188911936 0xcec11d84e10086 0xb441c9816308c2 0x88c59081ed07b2)))) (q (q (q (w 0x6bc12f867901fa 0x14940068005012a 0x3600d8001000e 0x34c06a8c111b51) (w 0x741118095035e 0x1c54000800704be 0x17c35b84c70e66 0x97411180408087)) (q (w 0x11619d804182be 0x10c01c82970b6a 0x914006805f0dca 0x40d5801b000e) (w 0x6c00b8020801b 0x34c4c880a68043 0x12e263871501fa 0x285406b84090f89))) (q (q (w 0x1adc6d4804d1822 0x35441e829700be 0x52c2638733035e 0x840068139029e) (w 0x6c00080070356 0x7540e0400d9466 0xfc16e801d04c2 0xcda010c0070002)) (q (w 0x14026c25f0446 0x400382450042 0x8400b80248043 0x5e003800d14e2) (w 0x54c19b822301c9 0x29c410a80170296 0x6c0008007001a 0xb440ef824a801b))))) (q (q (q (q (w 0x8b200bc22d04be 0x299a010c007007e 0x9601c8297008a 0x36a43ce855d1821) (w 0x131c399870114ce 0xff43b4805f0d6e 0x23f46b980a88073 0x12ec26387330072)) (q (w 0x88c00d81ab0086 0x914012825f035e 0x3400080070b0e 0x94018801c8073) (w 0x211a012c0070002 0x210c0b387390a5e 0x11631388fa8087 0x6ac35984770095))) (q (q (w 0x1404a81af0036 0x17c37280250006 0x3400080070072 0x5ac005803e804b) (w 0x419b822304be 0xe6003802514e2 0xe40028a710099 0x1ba012c007004a)) (q (w 0xcc3998a670a5a 0x52c0a9876d098e 0x400380250272 0x88c12f400d801a) (w 0x6bc16e81d4804b 0x1ac33c40338016 0x1ef201cc25f003a 0xcdc14a87bb0c4e)))) (q (q (q (w 0xc4012804b8436 0x9343aa801d048a 0x400380390036 0x7b410e84ae804b) (w 0x4442d88a3d08fa 0x132c01a88708063 0x3f402484a7090e 0x1b2c26387150036)) (q (w 0xe6298878700be 0x17a42c18b210021 0x2d405984570bd6 0x28cc14380310356) (w 0xb740d38007048e 0x460058007034e 0xe419d80bf110d 0x28cc1ee801101b2))) (q (q (w 0x340128033048e 0x1312008c0070002 0x151c22884e7083e 0x1f5c3f3811b0842) (w 0x192c3e487cf0fbe 0x1c9c38a80d7006e 0x11a018c4c70e66 0x23943ec88f9021a)) (q (w 0x28cc0568031110e 0x1f8201bc4c70e2a 0xe63e787df0c4e 0x35c443810d03a5) (w 0x23e2026c01b0072 0x72c0188887008a 0x1e9401b804d056e 0x6c0088531141e))))))) (q (q (q (q (q (q (w 0x9400580bd0066 0x460068001000e 0x7600082450039 0x132c24f82990f9d) (w 0x1b2c00d8049094e 0x96298878700be 0x3f404a86051471 0x2d4c1118007004a)) (q (w 0x3433c85951466 0x4008800504be 0x8c168822a804b 0x69c159807703b6) (w 0x6bc09281a91472 0x19e45a98595004a 0x1412f811d000e 0x40068a330022))) (q (q (w 0x28542818cc88047 0x25403b803b04fa 0x1c5435b80d3034e 0x8c05684c700be) (w 0x340038a330036 0x44002825f0446 0xc00380170002 0xd2011c011000a)) (q (w 0x1b2c3c381a701fa 0x17c29880770e2a 0x23e41d18161098e 0x19e41e68001000e) (w 0x1401188870036 0x11c26540258022 0x2540d780fd04ca 0x1c5435b85c50f6a)))) (q (q (q (w 0x2394263805f0036 0x1c12f8223004a 0x221c00880050002 0x32c02040118046) (w 0x9609787f88047 0x19f4472884111e6 0x283c3d2802d0eda 0x4e4006801b0a62)) (q (w 0x4008814b02a6 0x1f242aa801e805b 0x7e3ed87e10fbe 0x1fc4442840f111d) (w 0x61c1ce4031910e 0x177418489e904e6 0xce02f86e502f6 0x13844d4867d11d5))) (q (q (w 0x8cc0bb82e70aee 0x1264019833b007a 0x12c35c8497093a 0x35c2548039035e) (w 0x9343aa85310f0e 0x283c3d2803100e2 0x6bc02582230a62 0x6c34c80d70072)) (q (w 0x131c393824d0eaa 0x214c01480248063 0x1a6425480310eda 0x1e1c507801b0f4a) (w 0xb426385310e4e 0x54c09c800d000e 0x4008814b02b2 0x5c031825e801b))))) (q (q (q (q (w 0x30240d982dc8023 0x40d9800c804b 0x16541bf80228053 0xa401f816b0a9a) (w 0x7401282590476 0x40b8800d000e 0xcdc0568a708047 0xb600380259466)) (q (w 0x11fa018c361086d 0xc427083e3162a 0x2ac19b849714e2 0x341fe878d1466) (w 0x187c06880dd01fa 0x88c016822b000e 0x69c12e816b0676 0x6c01482dd007e))) (q (q (w 0x4003801d048a 0x3400081ad0046 0x8e6648302803b 0x18e40bd85010f85) (w 0x49c00881a6805b 0x46003801d0002 0x4400580290041 0xcda005c01d0002)) (q (w 0x308c1ec401194e2 0x7605681d70b62 0xcdc0168295146d 0x6b4008801d0043) (w 0x3451981b3000e 0x2c002825f0446 0xc00380170002 0x32001c00b000a)))) (q (q (q (w 0xe00180010362 0x16519883d0049 0x28cc5e282230041 0x52c0a78007000a) (w 0xa4000800302a6 0xc340868022800b 0x6c0ad801f0322 0x1b2c37280290c3a)) (q (w 0x14263872700be 0xc09c80010296 0xac00d400b800e 0xb451b829500e6) (w 0x52c09c800d0016 0x54c0148007000a 0x340d880010006 0x24000c0190002))) (q (q (w 0x161c280008007 0x2003c00f0001 0xe0c00040098026 0x3641c80008017) (w 0x9a007c8bb0001 0x4600380030012 0x400280c3116d 0x4e41c688168027)) (q (w 0x2c002800109be 0x340078412802f 0x3042368146803b 0x10741d284b30cde) (w 0x1b5420b81510846 0x1c0408c83d30d5e 0x1c9c38a86630332 0x7e007800d098e)))))) (q (q (q (q (q (w 0x52010c3870001 0x9645b80238366 0x16ec021824119e9 0x1ce421d801c804f) (w 0xc0038001102e 0x1b54459401d8012 0x445b84270026 0x22dc25f89a48027)) (q (w 0x13dc09040298002 0x3c40cd87130a16 0xba41c785bb0cda 0x23401488b307a6) (w 0x1c043998013010e 0x22dc21384c70cc6 0x231440b88c10e72 0x3c006801d054e))) (q (q (w 0x2400180070002 0x23442708dd08027 0x77414589a50fea 0x1400082a7118a) (w 0x400f88b08053 0xba422480e6803f 0x23400d81190746 0xa9c462801f010e)) (q (w 0x9344df80291166 0x4006800f102e 0x1ce400e80131102 0x1c00480011182) (w 0x96401340138006 0x131c39988b7084e 0x1c00887390026 0x1400080090006)))) (q (q (q (w 0x191c011401d8016 0x22c418080030002 0x4c4608739003a 0x40048003000e) (w 0x24bc2158024803b 0x131c1e982e90e02 0x7415388c51162 0x230400982591166)) (q (w 0x2400080030e72 0x4e002800b000e 0x1dc04086ad0029 0x4400180010026) (w 0x2c0aa84de8027 0x5844604015800a 0x7e45983d3003b 0x231421d801b002e))) (q (q (w 0x7a00bc0010042 0x6c2638663002a 0x231440b80170026 0x6a009c0010042) (w 0x96445983d3003a 0x1401088c50026 0xc8a00ac00b0002 0x1fd42b38409028a)) (q (w 0x22cc0d781ab0fa6 0x3445b801304b2 0x2c0028001001e 0x545418089011e) (w 0x360048003000e 0x4c00683010029 0xe0048003000e 0xbc09c8e0d0031))))) (q (w 0x131c393801500ee 0x22cc1e980031162 0x84462801304b2 0x1400580010022) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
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
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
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
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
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
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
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
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h31 h32 h39 h55 h59 h60 h61 h80 h95 h96 h123 h124 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u121 := (R u127 (R u124 (R u123 Z3045 123) 124) 127)
  have u115 := (R u127 (R u124 (R u123 Z3049 123) 124) 127)
  have u107 := (R u127 (R u124 (R u123 Z3050 123) 124) 127)
  have u91 := (R u127 (R u124 (R u123 Z3051 123) 124) 127)
  have good : Claims4 f s2577052 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z3955 u115 115),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R (R Z969 u91 91) u115 115),(R u98 Z1948 98),Z2972⟩,⟨⟨(R u39 Z309 39),(R Z4037 u91 91),(R u39 Z309 39),(R u39 Z309 39)⟩,Z1158,(R u98 Z2161 98),Z3445⟩,⟨⟨Z515,Z4140,Z515,Z515⟩,(R (R Z1364 u31 31) u59 59),Z2356,Z3686⟩,⟨Z680,(R u98 (R u65 Z1689 65) 98),(R u124 Z2690 124),Z3848⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3974,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1021,(R u39 Z2016 39),Z3195⟩,⟨⟨(R Z349 u103 103),Z4057,(R Z349 u103 103),(R Z349 u103 103)⟩,(R u32 Z1200 32),Z2232,Z3496⟩,⟨⟨Z536,(R Z4159 u121 121),Z536,Z536⟩,Z1464,Z2377,Z3735⟩,⟨(R Z750 u31 31),(R u39 Z1752 39),Z2755,Z3895⟩⟩,⟨⟨⟨Z175,Z3997,Z175,Z175⟩,Z1064,Z2057,(R u63 Z3266 63)⟩,⟨⟨(R u1 Z411 1),(R Z4092 u115 115),(R u1 Z411 1),(R u1 Z411 1)⟩,Z1247,Z2285,Z3572⟩,⟨Z622,(R u32 Z1503 32),Z2452,Z3787⟩,⟨(R (R u80 Z829 80) u96 96),(R u98 Z1836 98),Z2799,(R Z3915 u121 121)⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4017 u91 91),(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1103 82),(R (R Z2114 u107 107) u121 121),Z3335⟩,⟨⟨(R u65 Z450 65),(R (R Z4121 u107 107) u121 121),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u18 Z1305 18),Z2329,Z3617⟩,⟨Z650,(R Z1547 u96 96),(R u34 (R u18 Z2557 18) 34),Z3813⟩,⟨(R u82 Z912 82),Z1898,Z2901,Z3935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3960,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u18 Z974 18),(R u39 Z1962 39),(R u124 Z3004 124)⟩,⟨⟨(R u39 Z316 39),(R Z4042 u91 91),(R u39 Z316 39),(R u39 Z316 39)⟩,(R (R Z1179 u95 95) u119 119),Z2174,Z3458⟩,⟨⟨Z520,Z4144,Z520,Z520⟩,(R u32 Z1395 32),Z2361,Z3704⟩,⟨(R Z695 u16 16),(R u34 (R Z1729 u2 2) 34),Z2710,Z3866⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3978 u121 121),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1032,(R u39 Z2020 39),(R Z3200 u61 61)⟩,⟨⟨(R Z375 u16 16),Z4061,(R Z375 u16 16),(R Z375 u16 16)⟩,Z1214,(R Z2249 u60 60),Z3521⟩,⟨⟨Z565,(R Z4166 u121 121),Z565,Z565⟩,(R (R Z1471 u31 31) u61 61),(R u63 Z2385 63),Z3741⟩,⟨(R u80 Z804 80),(R (R (R Z1793 u103 103) u107 107) u115 115),Z2762,Z3900⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4002,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1071,Z2065,(R u63 (R u32 Z3273 32) 63)⟩,⟨⟨(R u1 Z421 1),Z4096,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1256,(R Z2300 u61 61),Z3578⟩,⟨Z628,(R u32 Z1513 32),(R Z2460 u16 16),Z3794⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1841 98),Z2805,Z3920⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4023 u107 107),(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1114 82),(R u34 Z2119 34),Z3357⟩,⟨⟨Z460,Z4126,Z460,Z460⟩,(R u82 Z1325 82),Z2333,Z3632⟩,⟨Z654,(R u32 Z1624 32),(R u98 (R u82 Z2583 82) 98),Z3826⟩,⟨Z922,(R u34 Z1906 34),(R (R Z2909 u119 119) u128 128),Z3940⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3964 u91 91),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z985 18),(R (R u39 Z1979 39) u55 55),(R u124 (R u123 Z3100 123) 124)⟩,⟨⟨(R u39 Z320 39),(R Z4046 u91 91),(R u39 Z320 39),(R u39 Z320 39)⟩,(R u32 Z1184 32),(R Z2193 u59 59),Z3464⟩,⟨⟨Z525,(R Z4148 u121 121),Z525,Z525⟩,(R u32 Z1411 32),Z2365,Z3719⟩,⟨Z716,(R u98 Z1735 98),(R (R Z2724 u55 55) u61 61),Z3875⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3983 u91 91),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1043,Z2028,Z3222⟩,⟨⟨(R u80 Z384 80),(R Z4082 u107 107),(R u80 Z384 80),(R u80 Z384 80)⟩,Z1227,(R u124 Z2266 124),Z3538⟩,⟨(R Z588 u16 16),(R (R Z1495 u95 95) u125 125),(R u63 Z2394 63),Z3758⟩,⟨(R u80 Z810 80),(R u34 Z1801 34),Z2781,(R Z3907 u107 107)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4007,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1076,Z2076,Z3319⟩,⟨⟨(R u65 Z434 65),Z4102,(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R Z1285 u91 91) u121 121),Z2311,Z3593⟩,⟨Z633,Z1519,(R (R Z2482 u111 111) u128 128),Z3800⟩,⟨(R u82 (R u65 Z864 65) 82),(R u39 Z1855 39),Z2875,Z3924⟩⟩,⟨⟨⟨Z261,Z4027,Z261,Z261⟩,Z1130,(R u34 Z2132 34),Z3399⟩,⟨⟨(R Z483 u2 2),(R Z4130 u121 121),(R Z483 u2 2),(R Z483 u2 2)⟩,(R u82 Z1334 82),Z2338,Z3639⟩,⟨Z659,(R u32 (R (R Z1630 u16 16) u31 31) 32),(R (R Z2616 u55 55) u59 59),Z3833⟩,⟨Z935,(R u34 Z1917 34),Z2922,(R Z3944 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z3970 u107 107),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 Z1007 82),Z2011,(R u124 Z3111 124)⟩,⟨⟨Z334,Z4052,Z334,Z334⟩,Z1192,Z2224,Z3489⟩,⟨⟨Z531,(R Z4154 u115 115),Z531,Z531⟩,Z1447,Z2370,Z3725⟩,⟨(R Z746 u16 16),(R u98 Z1742 98),(R (R Z2748 u119 119) u125 125),Z3883⟩⟩,⟨⟨⟨Z146,Z3990,Z146,Z146⟩,Z1051,Z2053,(R (R Z3226 u125 125) u128 128)⟩,⟨⟨(R u80 Z399 80),Z4088,(R u80 Z399 80),(R u80 Z399 80)⟩,Z1236,(R Z2271 u107 107),Z3545⟩,⟨Z618,(R (R Z1499 u95 95) u125 125),(R u63 Z2401 63),Z3765⟩,⟨(R u80 Z818 80),(R u34 Z1813 34),Z2788,Z3911⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4011 u121 121),(R u1 Z213 1),(R u1 Z213 1)⟩,(R u18 Z1087 18),Z2086,Z3325⟩,⟨⟨(R u65 Z443 65),(R Z4117 u107 107),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u18 Z1297 18),(R (R Z2325 u111 111) u125 125),Z3602⟩,⟨Z640,Z1535,Z2513,Z3806⟩,⟨(R u82 Z906 82),Z1872,(R Z2883 u55 55),Z3931⟩⟩,⟨⟨⟨Z302,(R Z4031 u121 121),Z302,Z302⟩,(R (R Z1153 u31 31) u55 55),(R u98 Z2151 98),Z3430⟩,⟨⟨(R Z510 u66 66),(R Z4135 u115 115),(R Z510 u66 66),(R Z510 u66 66)⟩,Z1349,Z2343,Z3680⟩,⟨Z665,(R u34 (R u1 Z1663 1) 34),Z2653,Z3840⟩,⟨Z940,(R u98 Z1936 98),(R (R Z2935 u59 59) u61 61),Z3951⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3956,(R u65 Z24 65),(R u65 Z24 65)⟩,Z970,(R u98 Z1949 98),(R Z2989 u60 60)⟩,⟨⟨(R u39 Z310 39),(R (R Z4039 u91 91) u107 107),(R u39 Z310 39),(R u39 Z310 39)⟩,Z1167,(R u98 Z2163 98),Z3447⟩,⟨⟨Z516,(R Z4141 u115 115),Z516,Z516⟩,(R (R Z1366 u31 31) u59 59),Z2357,Z3688⟩,⟨Z691,(R u98 (R u65 Z1692 65) 98),(R u124 Z2691 124),Z3849⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z3975 u115 115),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1023,(R u39 Z2017 39),Z3197⟩,⟨⟨Z353,Z4058,Z353,Z353⟩,(R u32 Z1202 32),Z2236,Z3498⟩,⟨⟨Z539,Z4161,Z539,Z539⟩,(R Z1468 u31 31),Z2378,Z3737⟩,⟨(R u80 Z751 80),(R u39 Z1763 39),Z2756,Z3896⟩⟩,⟨⟨⟨Z185,Z3998,Z185,Z185⟩,Z1065,(R Z2059 u103 103),(R u63 Z3267 63)⟩,⟨⟨(R u1 Z415 1),Z4093,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1248,Z2294,Z3574⟩,⟨Z624,(R u32 Z1504 32),Z2456,Z3789⟩,⟨Z830,(R u98 Z1837 98),Z2800,Z3917⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4018,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1107 82),(R Z2115 u121 121),Z3337⟩,⟨⟨(R u65 Z452 65),(R Z4123 u107 107),(R u65 Z452 65),(R u65 Z452 65)⟩,(R u82 Z1316 82),Z2330,Z3618⟩,⟨Z651,(R Z1552 u96 96),(R u34 (R u18 Z2560 18) 34),Z3816⟩,⟨(R u82 Z914 82),(R Z1900 u103 103),Z2904,Z3936⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3961,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z981 18),(R u39 Z1965 39),(R u124 Z3007 124)⟩,⟨⟨Z317,(R Z4043 u91 91),Z317,Z317⟩,(R (R Z1180 u95 95) u119 119),Z2179,Z3460⟩,⟨⟨Z521,Z4145,Z521,Z521⟩,(R u32 Z1399 32),Z2362,Z3706⟩,⟨(R Z697 u16 16),(R u98 Z1730 98),Z2719,Z3868⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3980,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1037,(R u39 Z2021 39),(R Z3201 u61 61)⟩,⟨⟨(R Z377 u16 16),(R Z4062 u121 121),(R Z377 u16 16),(R Z377 u16 16)⟩,Z1215,(R u124 Z2261 124),Z3524⟩,⟨Z568,(R (R Z1473 u31 31) u61 61),(R u63 Z2388 63),Z3745⟩,⟨(R u80 Z805 80),(R (R (R Z1798 u103 103) u107 107) u115 115),Z2776,(R Z3901 u91 91)⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4003,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1072,Z2067,(R u63 (R u32 Z3274 32) 63)⟩,⟨⟨(R u1 Z423 1),(R Z4097 u121 121),(R u1 Z423 1),(R u1 Z423 1)⟩,Z1260,(R Z2302 u61 61),Z3579⟩,⟨Z630,(R u32 Z1514 32),(R u80 Z2474 80),Z3795⟩,⟨(R u18 (R u1 Z840 1) 18),Z1850,Z2859,Z3921⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4024,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1115 82),(R u34 Z2125 34),Z3359⟩,⟨⟨Z471,(R Z4127 u115 115),Z471,Z471⟩,(R u82 Z1329 82),Z2335,Z3633⟩,⟨Z656,(R u32 (R (R Z1627 u16 16) u31 31) 32),(R u98 (R u82 Z2586 82) 98),Z3827⟩,⟨Z924,(R u34 Z1910 34),(R (R Z2910 u119 119) u128 128),Z3941⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3965,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u82 Z997 82),(R (R u39 Z1982 39) u55 55),(R u124 (R u123 Z3101 123) 124)⟩,⟨⟨Z328,(R (R Z4047 u91 91) u121 121),Z328,Z328⟩,(R u32 Z1187 32),(R Z2195 u59 59),Z3465⟩,⟨⟨Z528,Z4151,Z528,Z528⟩,(R u124 Z1436 124),Z2367,Z3721⟩,⟨Z724,(R u98 Z1736 98),(R (R Z2726 u55 55) u61 61),Z3880⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3984 u91 91),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1044,Z2031,Z3223⟩,⟨⟨(R u80 Z387 80),Z4084,(R u80 Z387 80),(R u80 Z387 80)⟩,(R Z1229 u96 96),Z2267,Z3540⟩,⟨(R Z590 u16 16),(R (R Z1496 u95 95) u125 125),(R u63 (R u39 Z2396 39) 63),Z3762⟩,⟨(R u80 Z812 80),(R u34 Z1802 34),Z2782,Z3908⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4008,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z1077 18),Z2077,Z3321⟩,⟨⟨(R u65 Z437 65),(R Z4114 u107 107),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1288,Z2320,Z3594⟩,⟨Z634,Z1520,Z2488,Z3801⟩,⟨(R u82 (R u65 Z866 65) 82),(R u39 Z1866 39),Z2878,Z3927⟩⟩,⟨⟨⟨(R Z270 u2 2),(R Z4028 u115 115),(R Z270 u2 2),(R Z270 u2 2)⟩,Z1132,(R u34 Z2134 34),Z3417⟩,⟨⟨Z488,Z4132,Z488,Z488⟩,Z1337,Z2339,Z3641⟩,⟨Z660,(R u32 (R (R Z1631 u16 16) u31 31) 32),(R (R Z2619 u55 55) u59 59),Z3835⟩,⟨Z936,(R u34 Z1918 34),Z2932,Z3945⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3971,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u82 Z1008 82),(R u39 Z2013 39),(R (R u124 Z3123 124) u128 128)⟩,⟨⟨Z340,(R Z4054 u107 107),Z340,Z340⟩,(R u32 Z1196 32),Z2227,Z3491⟩,⟨⟨Z532,(R (R Z4155 u115 115) u121 121),Z532,Z532⟩,Z1452,Z2371,Z3726⟩,⟨(R (R Z747 u16 16) u31 31),(R u98 (R Z1745 u66 66) 98),(R (R Z2750 u119 119) u125 125),Z3884⟩⟩,⟨⟨⟨Z159,Z3992,Z159,Z159⟩,Z1053,Z2054,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z402,Z4089,Z402,Z402⟩,Z1239,Z2276,Z3546⟩,⟨Z619,Z1500,(R u63 (R u39 Z2402 39) 63),Z3773⟩,⟨(R u80 Z821 80),(R u34 Z1814 34),Z2793,(R Z3912 u115 115)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4012 u121 121),(R u65 Z225 65),(R u65 Z225 65)⟩,(R u18 Z1088 18),Z2089,Z3327⟩,⟨⟨(R u65 Z446 65),(R (R Z4118 u107 107) u115 115),(R u65 Z446 65),(R u65 Z446 65)⟩,(R u18 Z1299 18),(R (R Z2326 u111 111) u125 125),Z3613⟩,⟨Z643,Z1536,(R (R Z2538 u115 115) u121 121),Z3808⟩,⟨(R u82 Z907 82),Z1877,(R Z2884 u55 55),Z3932⟩⟩,⟨⟨⟨(R u39 Z304 39),Z4033,(R u39 Z304 39),(R u39 Z304 39)⟩,(R (R Z1154 u31 31) u55 55),(R u98 Z2154 98),Z3432⟩,⟨⟨(R Z511 u66 66),Z4136,(R Z511 u66 66),(R Z511 u66 66)⟩,Z1355,Z2344,Z3682⟩,⟨Z669,(R u34 (R u1 Z1666 1) 34),Z2654,Z3841⟩,⟨Z949,(R u98 Z1937 98),(R (R Z2938 u59 59) u61 61),Z3952⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3957,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z971 18),Z1955,(R Z2991 u60 60)⟩,⟨⟨Z314,(R Z4040 u91 91),Z314,Z314⟩,(R Z1176 u95 95),Z2166,Z3451⟩,⟨⟨Z518,(R Z4142 u115 115),Z518,Z518⟩,(R (R Z1367 u31 31) u59 59),Z2358,Z3697⟩,⟨(R Z692 u16 16),(R u98 (R u65 Z1694 65) 98),(R u124 Z2693 124),Z3854⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3976,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1025,(R u39 Z2018 39),(R Z3198 u61 61)⟩,⟨⟨Z356,(R Z4059 u115 115),Z356,Z356⟩,Z1205,Z2241,Z3505⟩,⟨⟨Z543,(R Z4162 u121 121),Z543,Z543⟩,(R (R Z1469 u31 31) u61 61),Z2379,Z3738⟩,⟨(R u80 Z752 80),(R u39 Z1764 39),Z2757,Z3897⟩⟩,⟨⟨⟨Z187,Z3999,Z187,Z187⟩,Z1069,(R Z2060 u103 103),(R u63 (R u32 Z3268 32) 63)⟩,⟨⟨(R u1 Z417 1),Z4094,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1251,(R Z2297 u61 61),Z3575⟩,⟨Z625,Z1510,(R Z2458 u16 16),Z3791⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1838 98),Z2802,Z3918⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4020,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1109 82),(R (R Z2116 u107 107) u121 121),Z3339⟩,⟨⟨Z455,Z4124,Z455,Z455⟩,(R u82 Z1319 82),Z2331,Z3619⟩,⟨Z652,(R u32 Z1617 32),(R u34 (R u18 Z2561 18) 34),Z3817⟩,⟨(R u82 (R Z916 u66 66) 82),(R Z1901 u103 103),(R (R Z2906 u119 119) u128 128),(R Z3937 u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3962,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z982 18),(R u39 Z1971 39),(R Z3016 u121 121)⟩,⟨⟨(R u39 Z318 39),(R (R Z4044 u91 91) u115 115),(R u39 Z318 39),(R u39 Z318 39)⟩,(R (R Z1181 u95 95) u119 119),Z2185,Z3462⟩,⟨⟨Z522,Z4146,Z522,Z522⟩,(R u32 Z1400 32),Z2363,Z3716⟩,⟨(R u80 Z699 80),(R u98 Z1731 98),(R (R Z2721 u55 55) u61 61),Z3873⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3981,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1038,Z2025,Z3220⟩,⟨⟨(R Z378 u16 16),Z4064,(R Z378 u16 16),(R Z378 u16 16)⟩,Z1218,Z2262,Z3525⟩,⟨Z573,Z1478,(R u63 (R u39 Z2390 39) 63),Z3749⟩,⟨(R u80 Z807 80),Z1799,Z2778,Z3902⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4005 u115 115),(R u1 Z195 1),(R u1 Z195 1)⟩,Z1074,Z2070,Z3317⟩,⟨⟨(R u1 Z424 1),(R Z4098 u121 121),(R u1 Z424 1),(R u1 Z424 1)⟩,Z1267,Z2307,Z3589⟩,⟨Z631,(R u32 Z1515 32),(R u80 Z2476 80),Z3797⟩,⟨(R u82 (R u65 Z859 65) 82),Z1852,Z2871,Z3922⟩⟩,⟨⟨⟨Z244,Z4025,Z244,Z244⟩,(R u82 Z1120 82),(R u34 Z2128 34),Z3372⟩,⟨⟨Z472,Z4128,Z472,Z472⟩,(R u82 Z1331 82),Z2336,Z3635⟩,⟨Z657,(R u32 (R Z1628 u31 31) 32),(R u98 (R u82 Z2587 82) 98),Z3829⟩,⟨Z926,(R u34 Z1911 34),(R Z2911 u128 128),Z3942⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3967,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u82 Z998 82),(R (R u39 Z1983 39) u55 55),(R u124 (R u123 Z3105 123) 124)⟩,⟨⟨Z331,(R Z4049 u91 91),Z331,Z331⟩,(R u32 Z1190 32),(R Z2196 u59 59),Z3467⟩,⟨⟨Z529,Z4152,Z529,Z529⟩,(R u124 Z1440 124),Z2368,Z3722⟩,⟨Z735,(R u98 Z1737 98),Z2736,Z3881⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3985,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1046,Z2051,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨(R u80 Z388 80),Z4085,(R u80 Z388 80),(R u80 Z388 80)⟩,(R Z1234 u96 96),(R u124 Z2268 124),Z3542⟩,⟨(R u80 Z602 80),(R (R Z1497 u95 95) u125 125),(R u63 Z2398 63),Z3763⟩,⟨(R u80 Z814 80),(R u34 Z1810 34),Z2783,Z3909⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4009,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z1081 18),Z2080,Z3323⟩,⟨⟨(R u65 Z440 65),(R Z4115 u107 107),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u18 Z1290 18),(R (R Z2323 u111 111) u125 125),Z3595⟩,⟨Z637,Z1525,Z2499,Z3803⟩,⟨(R u18 (R Z900 u2 2) 18),(R u39 Z1867 39),(R Z2880 u55 55),(R Z3929 u107 107)⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4029,(R Z294 u66 66),(R Z294 u66 66)⟩,Z1135,(R u98 Z2145 98),Z3422⟩,⟨⟨Z501,Z4133,Z501,Z501⟩,Z1343,Z2341,Z3661⟩,⟨Z663,(R u32 (R Z1632 u16 16) 32),(R (R Z2620 u55 55) u59 59),Z3837⟩,⟨Z937,(R u34 Z1922 34),(R (R Z2933 u59 59) u61 61),Z3948⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3972,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1009 82),(R u39 Z2014 39),Z3177⟩,⟨⟨Z343,Z4055,Z343,Z343⟩,(R u32 Z1197 32),Z2228,Z3493⟩,⟨⟨Z533,(R Z4157 u115 115),Z533,Z533⟩,Z1453,Z2374,Z3730⟩,⟨(R (R Z748 u16 16) u31 31),Z1746,(R (R Z2752 u119 119) u125 125),Z3885⟩⟩,⟨⟨⟨(R Z165 u2 2),(R Z3995 u107 107),(R Z165 u2 2),(R Z165 u2 2)⟩,Z1058,Z2055,(R u63 Z3235 63)⟩,⟨⟨Z406,Z4090,Z406,Z406⟩,Z1242,Z2281,Z3559⟩,⟨Z620,(R u32 Z1501 32),Z2435,Z3784⟩,⟨(R (R u80 Z824 80) u96 96),(R u98 Z1826 98),Z2794,Z3913⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4015,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u18 Z1089 18),Z2097,Z3328⟩,⟨⟨(R u65 Z447 65),(R Z4119 u107 107),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u18 Z1302 18),(R Z2327 u125 125),Z3614⟩,⟨Z647,Z1545,Z2541,Z3809⟩,⟨(R u82 Z909 82),Z1886,Z2897,Z3933⟩⟩,⟨⟨⟨(R u39 Z307 39),(R Z4034 u91 91),(R u39 Z307 39),(R u39 Z307 39)⟩,(R (R Z1155 u31 31) u55 55),(R u98 Z2157 98),Z3439⟩,⟨⟨Z512,Z4137,Z512,Z512⟩,(R Z1362 u31 31),Z2345,Z3683⟩,⟨Z671,(R u34 (R u1 Z1668 1) 34),(R Z2671 u60 60),Z3842⟩,⟨(R (R Z965 u91 91) u115 115),(R u98 Z1942 98),Z2965,Z3953⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),(R Z3958 u121 121),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z972 18),(R u39 Z1959 39),(R u124 Z3003 124)⟩,⟨⟨(R u39 Z315 39),(R Z4041 u91 91),(R u39 Z315 39),(R u39 Z315 39)⟩,(R (R Z1177 u95 95) u119 119),Z2172,Z3456⟩,⟨⟨Z519,Z4143,Z519,Z519⟩,Z1394,Z2359,Z3703⟩,⟨(R Z694 u16 16),(R u98 (R u65 Z1695 65) 98),Z2700,Z3861⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3977,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1027,(R u39 Z2019 39),(R Z3199 u61 61)⟩,⟨⟨(R Z374 u16 16),Z4060,(R Z374 u16 16),(R Z374 u16 16)⟩,Z1212,(R Z2247 u60 60),Z3517⟩,⟨⟨(R (R Z562 u91 91) u107 107),Z4164,(R (R Z562 u91 91) u107 107),(R (R Z562 u91 91) u107 107)⟩,(R (R Z1470 u31 31) u61 61),Z2381,Z3739⟩,⟨(R (R Z776 u95 95) u111 111),(R u39 Z1765 39),Z2761,Z3899⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4000,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1070,Z2064,(R u63 Z3272 63)⟩,⟨⟨(R u1 Z420 1),Z4095,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1254,(R Z2299 u61 61),Z3577⟩,⟨Z627,(R u32 Z1512 32),(R Z2459 u16 16),Z3793⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1839 98),Z2804,Z3919⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4021,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1113 82),Z2117,Z3341⟩,⟨⟨Z459,Z4125,Z459,Z459⟩,(R u82 Z1323 82),Z2332,Z3620⟩,⟨Z653,(R u32 Z1619 32),(R u98 (R u82 Z2577 82) 98),Z3823⟩,⟨Z917,Z1905,(R (R Z2907 u119 119) u128 128),Z3939⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3963,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u18 Z983 18),(R u39 Z1976 39),(R u124 (R u123 Z3099 123) 124)⟩,⟨⟨(R u39 Z319 39),(R Z4045 u91 91),(R u39 Z319 39),(R u39 Z319 39)⟩,Z1182,(R Z2191 u59 59),Z3463⟩,⟨⟨Z524,(R Z4147 u121 121),Z524,Z524⟩,(R u32 Z1406 32),Z2364,Z3718⟩,⟨(R u80 Z713 80),(R u98 Z1732 98),(R (R Z2722 u55 55) u61 61),Z3874⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3982,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1039,Z2026,Z3221⟩,⟨⟨(R Z379 u16 16),(R Z4081 u107 107),(R Z379 u16 16),(R Z379 u16 16)⟩,Z1224,(R u124 Z2265 124),Z3536⟩,⟨Z581,Z1481,(R u63 Z2392 63),Z3756⟩,⟨(R u80 Z808 80),(R u34 Z1800 34),Z2779,Z3905⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4006 u115 115),(R u1 Z205 1),(R u1 Z205 1)⟩,Z1075,Z2074,Z3318⟩,⟨⟨(R u1 Z426 1),Z4101,(R u1 Z426 1),(R u1 Z426 1)⟩,(R (R Z1283 u91 91) u121 121),Z2309,Z3591⟩,⟨Z632,(R u32 Z1516 32),(R u80 Z2479 80),Z3799⟩,⟨(R u82 (R u65 Z862 65) 82),(R u39 Z1854 39),Z2872,(R Z3923 u91 91)⟩⟩,⟨⟨⟨Z249,Z4026,Z249,Z249⟩,Z1129,(R u34 Z2131 34),Z3392⟩,⟨⟨Z478,Z4129,Z478,Z478⟩,(R u82 Z1332 82),Z2337,Z3637⟩,⟨Z658,(R u32 (R (R Z1629 u16 16) u31 31) 32),(R (R Z2615 u55 55) u59 59),Z3830⟩,⟨Z934,(R u34 Z1916 34),Z2921,Z3943⟩⟩⟩,⟨⟨⟨⟨Z88,Z3968,Z88,Z88⟩,(R u82 Z1000 82),(R (R u39 Z1984 39) u55 55),(R u124 (R u123 Z3106 123) 124)⟩,⟨⟨Z332,Z4051,Z332,Z332⟩,(R u32 Z1191 32),Z2223,Z3488⟩,⟨⟨Z530,(R Z4153 u115 115),Z530,Z530⟩,(R (R Z1441 u91 91) u96 96),Z2369,Z3724⟩,⟨Z737,(R u98 Z1739 98),(R (R Z2747 u119 119) u125 125),Z3882⟩⟩,⟨⟨⟨Z139,Z3986,Z139,Z139⟩,Z1048,Z2052,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨(R u80 Z393 80),Z4086,(R u80 Z393 80),(R u80 Z393 80)⟩,Z1235,(R u124 Z2269 124),Z3543⟩,⟨Z615,(R Z1498 u125 125),(R u63 (R u39 Z2399 39) 63),Z3764⟩,⟨(R u80 Z816 80),(R u34 Z1811 34),Z2787,Z3910⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4010,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z1083 18),Z2083,Z3324⟩,⟨⟨(R u65 Z441 65),(R Z4116 u107 107),(R u65 Z441 65),(R u65 Z441 65)⟩,(R u18 Z1293 18),(R Z2324 u111 111),Z3596⟩,⟨Z638,Z1533,Z2511,Z3805⟩,⟨(R u82 Z903 82),(R u39 Z1868 39),(R Z2881 u55 55),Z3930⟩⟩,⟨⟨⟨Z300,Z4030,Z300,Z300⟩,(R (R Z1151 u31 31) u55 55),(R u98 Z2148 98),Z3424⟩,⟨⟨(R Z506 u66 66),Z4134,(R Z506 u66 66),(R Z506 u66 66)⟩,Z1344,Z2342,Z3670⟩,⟨Z664,Z1659,Z2647,Z3839⟩,⟨Z938,(R u98 Z1932 98),(R (R Z2934 u59 59) u61 61),(R Z3950 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3973,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1012 82),(R u39 Z2015 39),Z3194⟩,⟨⟨(R Z348 u103 103),Z4056,(R Z348 u103 103),(R Z348 u103 103)⟩,(R u32 Z1199 32),Z2230,Z3495⟩,⟨⟨Z534,Z4158,Z534,Z534⟩,Z1455,Z2375,Z3733⟩,⟨(R (R Z749 u16 16) u31 31),(R u39 Z1751 39),Z2753,Z3886⟩⟩,⟨⟨⟨Z172,(R Z3996 u107 107),Z172,Z172⟩,Z1063,Z2056,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨(R u1 Z408 1),(R Z4091 u115 115),(R u1 Z408 1),(R u1 Z408 1)⟩,Z1245,Z2283,Z3560⟩,⟨Z621,(R u32 Z1502 32),Z2446,Z3786⟩,⟨(R (R u80 Z827 80) u96 96),(R u98 Z1828 98),Z2795,Z3914⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4016,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u18 Z1094 18),(R (R Z2111 u107 107) u121 121),Z3333⟩,⟨⟨(R u65 Z449 65),(R Z4120 u107 107),(R u65 Z449 65),(R u65 Z449 65)⟩,(R u18 Z1303 18),(R (R Z2328 u111 111) u125 125),Z3615⟩,⟨Z648,Z1546,(R u34 (R u18 Z2551 18) 34),Z3810⟩,⟨(R u82 Z910 82),Z1887,Z2898,(R Z3934 u115 115)⟩⟩,⟨⟨⟨Z308,(R Z4036 u91 91),Z308,Z308⟩,Z1156,(R u98 Z2160 98),Z3441⟩,⟨⟨Z513,(R Z4138 u121 121),Z513,Z513⟩,(R (R Z1363 u31 31) u59 59),Z2354,Z3684⟩,⟨Z679,(R u34 (R u1 Z1669 1) 34),(R Z2673 u60 60),Z3847⟩,⟨(R (R Z967 u91 91) u115 115),(R u98 Z1943 98),Z2971,Z3954⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
