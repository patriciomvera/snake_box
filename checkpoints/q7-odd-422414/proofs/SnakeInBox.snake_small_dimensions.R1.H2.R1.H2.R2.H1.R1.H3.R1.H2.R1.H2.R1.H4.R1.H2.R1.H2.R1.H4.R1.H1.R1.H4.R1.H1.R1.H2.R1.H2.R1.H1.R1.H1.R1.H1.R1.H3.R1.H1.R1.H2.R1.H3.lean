import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2568235 : Store4 := (node (node (node (node (node (lf 155659) (lf 4094074931) (lf 3326211) (lf 155659)) (node (lf 7674566190327676371080) (lf 12953452704) (lf 3514795) (lf 7674566190327676371080)) (node (lf 1269787) (lf 16443416787) (lf 10469621788) (lf 1269787)) (node (lf 100066833784994) (lf 1941733) (lf 1523790) (lf 100066833784994))) (node (node (lf 13355786375) (lf 101167352135830) (lf 3522847) (lf 13355786375)) (node (lf 14161436819) (lf 13423403142) (lf 3457393) (lf 14161436819)) (node (lf 720662262378037388) (lf 118761685827734) (lf 10604036126) (lf 720662262378037388)) (node (lf 8560118009301034123400) (lf 1859755) (lf 12885819456) (lf 8560118009301034123400))) (node (node (lf 2885804043) (lf 106115288719529) (lf 3359031) (lf 2885804043)) (node (lf 87421443301523) (lf 13691871370) (lf 86871082516496) (lf 87421443301523)) (node (lf 88521357631633) (lf 136903761928345) (lf 1335398) (lf 88521357631633)) (node (lf 1360113478899417126) (lf 134156727894194) (lf 1982542) (lf 1360113478899417126))) (node (node (lf 25840603750411) (lf 9150449853405299277976) (lf 3342661) (lf 25840603750411)) (node (lf 6715326495144419672198) (lf 62127843434513) (lf 100065759117336) (lf 6715326495144419672198)) (node (lf 1368227) (lf 121510263619740) (lf 835630) (lf 1368227)) (node (lf 105564995944592) (lf 1693419987324829752) (lf 1982565) (lf 105564995944592)))) (node (node (node (lf 1335431) (lf 12416622771) (lf 3514795) (lf 1335431)) (node (lf 1204243) (lf 811075) (lf 3309923) (lf 1204243)) (node (lf 87421711769739) (lf 16443482325) (lf 10469900316) (lf 87421711769739)) (node (lf 3825606697) (lf 1612345848116068390) (lf 1876154) (lf 3825606697))) (node (node (lf 11208417415) (lf 1515577) (lf 3309861) (lf 11208417415)) (node (lf 954862087519248530) (lf 7047028745) (lf 3178869) (lf 954862087519248530)) (node (lf 1302559) (lf 53332287348761) (lf 376867) (lf 1302559)) (node (lf 12550774955) (lf 1941709) (lf 14362001475) (lf 12550774955))) (node (node (lf 11476787339) (lf 136901614297257) (lf 3522871) (lf 11476787339)) (node (lf 100615985504407) (lf 14832771277) (lf 105562780467216) (lf 100615985504407)) (node (lf 106113677910161) (lf 761939) (lf 1982627) (lf 106113677910161)) (node (lf 1450033) (lf 1675403389523623988) (lf 15369683030) (lf 1450033))) (node (node (lf 43433863667727) (lf 12550750362) (lf 3490127) (lf 43433863667727)) (node (lf 1253401) (lf 14027391120) (lf 117657945423896) (lf 1253401)) (node (lf 10773348927599370633250) (lf 193520556802128) (lf 12483739702) (lf 10773348927599370633250)) (node (lf 102816619602099) (lf 136905573990584) (lf 917606) (lf 102816619602099)))) (node (node (node (lf 89070240874630) (lf 1499191) (lf 3490065) (lf 89070240874630)) (node (lf 3422773267) (lf 1745097) (lf 3506535) (lf 3422773267)) (node (lf 102815008776339) (lf 1540279456911474710) (lf 10603577374) (lf 102815008776339)) (node (lf 11879653543) (lf 62129454243913) (lf 16644522104) (lf 11879653543))) (node (node (lf 1122313) (lf 66524816023607) (lf 3359023) (lf 1122313)) (node (lf 17044108140551) (lf 14564335817) (lf 3375481) (lf 17044108140551)) (node (lf 1288046537603203086) (lf 66526963769417) (lf 1523747) (lf 1288046537603203086)) (node (lf 7315234859) (lf 1657386792527921200) (lf 1982531) (lf 7315234859))) (node (node (lf 95118293082253) (lf 136901614280857) (lf 3440961) (lf 95118293082253)) (node (lf 118209782161559) (lf 15906480269) (lf 9664512016) (lf 118209782161559)) (node (lf 106113677861009) (lf 679963) (lf 1523758) (lf 106113677861009)) (node (lf 35737416622097) (lf 16443662517) (lf 136353804124246) (lf 35737416622097))) (node (node (lf 79174434898054) (lf 35738221912093) (lf 3473751) (lf 79174434898054)) (node (lf 10330573028832560988168) (lf 133605092925651) (lf 10201464856) (lf 10330573028832560988168)) (node (lf 1482921) (lf 1594329250314862626) (lf 12214599734) (lf 1482921)) (node (lf 102816619585683) (lf 1999068) (lf 16643981424) (lf 102816619585683)))) (node (node (node (lf 2617368583) (lf 1396146124410372118) (lf 3359007) (lf 2617368583)) (node (lf 12013723795) (lf 125358554317000) (lf 3342701) (lf 12013723795)) (node (lf 121506840682651) (lf 119311441748119) (lf 10603839518) (lf 121506840682651)) (node (lf 12416589993) (lf 128108407095464) (lf 12885688384) (lf 12416589993))) (node (node (lf 92919001391241) (lf 66524816023577) (lf 3522863) (lf 92919001391241)) (node (lf 47832447000599) (lf 8560262142083443769480) (lf 3187075) (lf 47832447000599)) (node (lf 87971601793166) (lf 119311441764505) (lf 1335374) (lf 87971601793166)) (node (lf 7315234829) (lf 134706483716275) (lf 827470) (lf 7315234829))) (node (node (lf 1171471) (lf 136901614182553) (lf 3547567) (lf 1171471)) (node (lf 100615985488007) (lf 1712209) (lf 85772107743256) (lf 100615985488007)) (node (lf 319523) (lf 6510321741) (lf 14362001454) (lf 319523)) (node (lf 106114751766673) (lf 66527500640313) (lf 16643981408) (lf 106114751766673))) (node (node (lf 10035389090457605750796) (lf 175926223011888) (lf 3375457) (lf 10035389090457605750796)) (node (lf 7969714099905612644488) (lf 6241853525) (lf 10469359644) (lf 7969714099905612644488)) (node (lf 1026919682631073954) (lf 893029) (lf 16241836086) (lf 1026919682631073954)) (node (lf 8929043885775664726162) (lf 3187075) (lf 8929043885775664726162) (lf 8929043885775664726162))))) (node (node (node (node (lf 9518817198302440800262) (lf 7852171315) (lf 3350935) (lf 9518817198302440800262)) (node (lf 7674638247921714299016) (lf 106115221553312) (lf 3539297) (lf 7674638247921714299016)) (node (lf 17044376608779) (lf 14295916693) (lf 117658213859356) (lf 17044376608779)) (node (lf 92370185240710) (lf 2007269) (lf 14362820694) (lf 92370185240710))) (node (node (lf 10134610055) (lf 828762948696850582) (lf 3178789) (lf 10134610055)) (node (lf 86321931657363) (lf 1646665) (lf 3482023) (lf 86321931657363)) (node (lf 990879889489084564) (lf 118211594469526) (lf 10604118046) (lf 990879889489084564)) (node (lf 1400875) (lf 129757540335786) (lf 16241918016) (lf 1400875))) (node (node (lf 2885902347) (lf 106115288719513) (lf 3424567) (lf 2885902347)) (node (lf 100615582834835) (lf 1679437) (lf 9664053264) (lf 100615582834835)) (node (lf 106113677910173) (lf 1117012018962530504) (lf 917539) (lf 106113677910173)) (node (lf 1360113478899417102) (lf 134156727763122) (lf 16643981390) (lf 1360113478899417102))) (node (node (lf 43433863536651) (lf 102816351084699) (lf 3359055) (lf 43433863536651)) (node (lf 7895918115861830975622) (lf 62128917192781) (lf 12483493912) (lf 7895918115861830975622)) (node (lf 1400995) (lf 1585320401323098192) (lf 917550) (lf 1400995)) (node (lf 105564995911824) (lf 136905641107641) (lf 1982693) (lf 105564995911824)))) (node (node (node (lf 1204363) (lf 12148170901) (lf 3547567) (lf 1204363)) (node (lf 3422724115) (lf 696397) (lf 3359079) (lf 3422724115)) (node (lf 102815008792731) (lf 14832803989) (lf 16241623068) (lf 102815008792731)) (node (lf 7046832169) (lf 1612345298024710182) (lf 1523814) (lf 7046832169))) (node (node (lf 13355901063) (lf 35737953558581) (lf 3326245) (lf 13355901063)) (node (lf 1237015) (lf 14027399367) (lf 3309941) (lf 1237015)) (node (lf 157232243359766) (lf 66526426882073) (lf 1335342) (lf 157232243359766)) (node (lf 12550758539) (lf 1941677) (lf 786499) (lf 12550758539))) (node (node (lf 11476885643) (lf 136901614297241) (lf 3277117) (lf 11476885643)) (node (lf 118208171548823) (lf 15906513101) (lf 9664315408) (lf 118208171548823)) (node (lf 88521223381137) (lf 761931) (lf 16643981347) (lf 88521223381137)) (node (lf 35737416622125) (lf 16712114419) (lf 14362132566) (lf 35737416622125))) (node (node (lf 81605370651179753903570950) (lf 102816283967642) (lf 3539279) (lf 81605370651179753903570950)) (node (lf 48929945346057) (lf 1728595) (lf 10201333784) (lf 48929945346057)) (node (lf 1384611) (lf 193520556769360) (lf 105565330604086) (lf 1384611)) (node (lf 133602945179827) (lf 136904768684216) (lf 1982566) (lf 133602945179827)))) (node (node (node (lf 1105927) (lf 1396146674501828646) (lf 3522833) (lf 1105927)) (node (lf 10403094675) (lf 1876169) (lf 3178861) (lf 10403094675)) (node (lf 102815008776331) (lf 1540279456911376406) (lf 100066161770526) (lf 102815008776331)) (node (lf 12416524455) (lf 66527500755017) (lf 12885450816) (lf 12416524455))) (node (node (lf 9740205152083657170950) (lf 66524279136281) (lf 3440943) (lf 9740205152083657170950)) (node (lf 30238650343447) (lf 15638077641) (lf 3424633) (lf 30238650343447)) (node (lf 88521357615255) (lf 53332287234073) (lf 1523875) (lf 88521357615255)) (node (lf 4094042157) (lf 1657386792527724592) (lf 16643981379) (lf 4094042157))) (node (node (lf 112710479126669) (lf 106115288604825) (lf 3473729) (lf 112710479126669)) (node (lf 100615985488019) (lf 1504246261309063238) (lf 9664593936) (lf 100615985488019)) (node (lf 725166411895472272) (lf 614427) (lf 12885426222) (lf 725166411895472272)) (node (lf 62126769446959) (lf 16712114389) (lf 835680) (lf 62126769446959))) (node (node (lf 86871083442314) (lf 1423171020843745308) (lf 3490135) (lf 86871083442314)) (node (lf 101715094462613) (lf 133605092909203) (lf 16241590296) (lf 101715094462613)) (node (lf 1876137) (lf 133056209641634) (lf 12214640694) (lf 1876137)) (node (lf 133603213631667) (lf 1933532) (lf 16644980856) (lf 133603213631667)))) (node (node (node (lf 2617434119) (lf 101717107957911) (lf 3440927) (lf 2617434119)) (node (lf 14161207443) (lf 1630279) (lf 3285391) (lf 14161207443)) (node (lf 86322065875085) (lf 118211661586583) (lf 117658348077086) (lf 86322065875085)) (node (lf 11879653513) (lf 1941731) (lf 12885729344) (lf 11879653513))) (node (node (lf 110512261177481) (lf 106115288719541) (lf 3277107) (lf 110512261177481)) (node (lf 30238650327059) (lf 5302231115) (lf 3383707) (lf 30238650327059)) (node (lf 87971601760398) (lf 136903762043081) (lf 14362001443) (lf 87971601760398)) (node (lf 11879686315) (lf 134706483585203) (lf 1876046) (lf 11879686315))) (node (node (lf 17043571204107) (lf 7084382990303170461848) (lf 3178821) (lf 17043571204107)) (node (lf 118208171532423) (lf 53331750412361) (lf 86871619387416) (lf 118208171532423)) (node (lf 352291) (lf 6510321693) (lf 786478) (lf 352291)) (node (lf 106114751733905) (lf 1693419988130267224) (lf 1876070) (lf 106114751733905))) (node (node (lf 10035389090457605750792) (lf 175926222979120) (lf 3440993) (lf 10035389090457605750792)) (node (lf 7969822186296669536392) (lf 7852433429) (lf 100066027552796) (lf 7969822186296669536392)) (node (lf 1368103) (lf 958565) (lf 136351656640566) (lf 1368103)) (node (lf 8929061900174174208146) (lf 3227907) (lf 8929061900174174208146) (lf 8929061900174174208146))))) (node (node (node (node (lf 1138823) (lf 4094107701) (lf 3449251) (lf 1138823)) (node (lf 7674638256168252850312) (lf 581699) (lf 3162467) (lf 7674638256168252850312)) (node (lf 2080612379) (lf 14832836821) (lf 10469769244) (lf 2080612379)) (node (lf 1384489) (lf 1612345848116297798) (lf 1523808) (lf 1384489))) (node (node (lf 11208351879) (lf 101167352037526) (lf 3227941) (lf 11208351879)) (node (lf 99516339658901) (lf 5436416071) (lf 3506545) (lf 99516339658901)) (node (lf 990879889489084556) (lf 1777753) (lf 16241639454) (lf 990879889489084556)) (node (lf 1342096881098178570) (lf 1941613) (lf 136352327729216) (lf 1342096881098178570))) (node (node (lf 10403029131) (lf 136902151184567) (lf 3473719) (lf 10403029131)) (node (lf 118207768879251) (lf 7315628109) (lf 100065222246416) (lf 118207768879251)) (node (lf 88521357598865) (lf 977398781112287384) (lf 1335408) (lf 88521357598865)) (node (lf 1360113478899384334) (lf 133605831098546) (lf 14362083414) (lf 1360113478899384334))) (node (node (lf 25840603750407) (lf 12550815914) (lf 3440975) (lf 25840603750407)) (node (lf 7896026202252887867526) (lf 62128917192721) (lf 105563317338136) (lf 7896026202252887867526)) (node (lf 1466531) (lf 1585320401323098192) (lf 1982510) (lf 1466531)) (node (lf 1466419) (lf 136905574121688) (lf 16643981413) (lf 1466419)))) (node (node (node (lf 1335435) (lf 16443154611) (lf 3326217) (lf 1335435)) (node (lf 1812127763) (lf 11953940565911115726914) (lf 3424615) (lf 1812127763)) (node (lf 102814874558611) (lf 1761367) (lf 136349911810076) (lf 102814874558611)) (node (lf 7046897705) (lf 1908841) (lf 1523824) (lf 7046897705))) (node (node (lf 13356032135) (lf 35737953558569) (lf 3162411) (lf 13356032135)) (node (lf 17044108140563) (lf 14564270279) (lf 3342709) (lf 17044108140563)) (node (lf 157232243359758) (lf 66526963769429) (lf 12214255651) (lf 157232243359758)) (node (lf 3288703019) (lf 15906480301) (lf 835651) (lf 3288703019))) (node (node (lf 13624369291) (lf 106115288703129) (lf 3350935) (lf 13624369291)) (node (lf 100615582834823) (lf 15906611405) (lf 117657408552976) (lf 100615582834823)) (node (lf 106113677893785) (lf 761883) (lf 16644333688) (lf 106113677893785)) (node (lf 62125695688749) (lf 136905641320629) (lf 14362214486) (lf 62125695688749))) (node (node (lf 87420906365067) (lf 102816283967642) (lf 3359063) (lf 87420906365067)) (node (lf 48932092846089) (lf 5839167571) (lf 15369175064) (lf 48932092846089)) (node (lf 1482915) (lf 1585320401323098192) (lf 12214452278) (lf 1482915)) (node (lf 102816485367955) (lf 16376496348) (lf 16643981414) (lf 102816485367955)))) (node (node (node (lf 1543577607) (lf 1396146674501828630) (lf 3424537) (lf 1543577607)) (node (lf 12013707411) (lf 1745101) (lf 3244397) (lf 12013707411)) (node (lf 711654513434574986) (lf 1540278906820018198) (lf 12483543070) (lf 711654513434574986)) (node (lf 11342766217) (lf 136904835670185) (lf 12885540928) (lf 11342766217))) (node (node (lf 84122371432583) (lf 66524816023605) (lf 3457327) (lf 84122371432583)) (node (lf 47830836387863) (lf 15638143177) (lf 3449251) (lf 47830836387863)) (node (lf 88521357615247) (lf 66526963769369) (lf 12885426211) (lf 88521357615247)) (node (lf 7315267629) (lf 1657386792259289136) (lf 14362001486) (lf 7315267629))) (node (node (lf 918828891648401546) (lf 136902151184553) (lf 3506497) (lf 918828891648401546)) (node (lf 118208171532435) (lf 1504246261309063182) (lf 16241524752) (lf 118208171532435)) (node (lf 864779649745649808) (lf 1810525) (lf 548910) (lf 864779649745649808)) (node (lf 62125695688721) (lf 16712114357) (lf 917600) (lf 62125695688721))) (node (node (lf 86871083442310) (lf 1581121) (lf 3539287) (lf 86871083442310)) (node (lf 119307817394327) (lf 117661972979858) (lf 136349643374616) (lf 119307817394327)) (node (lf 1482925) (lf 827491) (lf 12214648886) (lf 1482925)) (node (lf 133602945163411) (lf 16376496348) (lf 133602945163411) (lf 133602945163411)))) (node (node (node (lf 9597689991) (lf 828762948696850582) (lf 3473695) (lf 9597689991)) (node (lf 12013756563) (lf 56630687948871) (lf 3375473) (lf 12013756563)) (node (lf 121506572230805) (lf 118761685926086) (lf 10603986974) (lf 121506572230805)) (node (lf 15637815465) (lf 1941675) (lf 15369502784) (lf 15637815465))) (node (node (lf 1138699) (lf 101717107974297) (lf 3309875) (lf 1138699)) (node (lf 30238650327047) (lf 5302214667) (lf 83572547584016) (lf 30238650327047)) (node (lf 87421510402190) (lf 119311441666201) (lf 14362632278) (lf 87421510402190)) (node (lf 15906218155) (lf 133605898215603) (lf 835662) (lf 15906218155))) (node (node (lf 25840603766799) (lf 9150449853405433594024) (lf 3227973) (lf 25840603766799)) (node (lf 118209782210711) (lf 62128917192783) (lf 10939990040) (lf 118209782210711)) (node (lf 417827) (lf 14832803997) (lf 827438) (lf 417827)) (node (lf 105564995944616) (lf 1693419988130267192) (lf 917605) (lf 105564995944616))) (node (node (lf 79724190736521) (lf 12953518256) (lf 3473761) (lf 79724190736521)) (node (lf 7969822190145161576584) (lf 14564368595) (lf 12483526684) (lf 7969822190145161576584)) (node (lf 56628540203047) (lf 1876195) (lf 12886425664) (lf 56628540203047)) (node (lf 1482805) (lf 3285391) (lf 1482805) (lf 1482805))))) (node (node (node (node (lf 1204359) (lf 7852204085) (lf 3482023) (lf 1204359)) (node (lf 7674638256168252833928) (lf 614467) (lf 3228003) (lf 7674638256168252833928)) (node (lf 2080595979) (lf 16443449557) (lf 10469818396) (lf 2080595979)) (node (lf 3825541159) (lf 1612345848116297766) (lf 1523813) (lf 3825541159))) (node (node (lf 13355835527) (lf 100617260679318) (lf 3260709) (lf 13355835527)) (node (lf 117108525703317) (lf 7047159881) (lf 3539313) (lf 117108525703317)) (node (lf 990879889489035404) (lf 66526963769431) (lf 136350046027806) (lf 990879889489035404)) (node (lf 102815948431499) (lf 1639370194458083372) (lf 639043) (lf 102815948431499))) (node (node (lf 10403045515) (lf 101717107875993) (lf 3506487) (lf 10403045515)) (node (lf 87421443301511) (lf 14832738507) (lf 12483428368) (lf 87421443301511)) (node (lf 106113677910169) (lf 1117012018828214424) (lf 1982499) (lf 106113677910169)) (node (lf 1360112928808026126) (lf 2007157) (lf 14362124374) (lf 1360112928808026126))) (node (node (lf 43433863536647) (lf 12550815898) (lf 3457359) (lf 43433863536647)) (node (lf 7896026205551422750854) (lf 14027423888) (lf 10201186328) (lf 7896026205551422750854)) (node (lf 1859747) (lf 193520556802136) (lf 16643981358) (lf 1859747)) (node (lf 1378130076700524562) (lf 136905574121656) (lf 16644874360) (lf 1378130076700524562)))) (node (node (node (lf 1335443) (lf 16443187381) (lf 3244303) (lf 1335443)) (node (lf 3422740499) (lf 1679561) (lf 3457383) (lf 3422740499)) (node (lf 102814874558603) (lf 1540279456911474758) (lf 10940039198) (lf 102814874558603)) (node (lf 7046766601) (lf 66528037642343) (lf 1982650) (lf 7046766601))) (node (node (lf 7305658333200028598407) (lf 35737953558553) (lf 3309867) (lf 7305658333200028598407)) (node (lf 30238247673875) (lf 13490512009) (lf 3252619) (lf 30238247673875)) (node (lf 157232243326990) (lf 53332287332377) (lf 12215148598) (lf 157232243326990)) (node (lf 4094009387) (lf 1657386792527921232) (lf 917571) (lf 4094009387))) (node (node (lf 86321394720907) (lf 136902151184565) (lf 3375425) (lf 86321394720907)) (node (lf 118207768879239) (lf 14832738445) (lf 9664462864) (lf 118207768879239)) (node (lf 106113677893777) (lf 680011) (lf 12214255662) (lf 106113677893777)) (node (lf 35737416622121) (lf 16443662549) (lf 16242098262) (lf 35737416622121))) (node (node (lf 87420906365063) (lf 35738221977629) (lf 3424599) (lf 87420906365063)) (node (lf 10330573028832560988180) (lf 5839151123) (lf 10201382936) (lf 10330573028832560988180)) (node (lf 1417385) (lf 1859683) (lf 117659958689846) (lf 1417385)) (node (lf 133603213615283) (lf 1999084) (lf 1982576) (lf 133603213615283)))) (node (node (node (lf 1543626759) (lf 1396146674501730326) (lf 3522841) (lf 1543626759)) (node (lf 10403111059) (lf 1876173) (lf 3309933) (lf 10403111059)) (node (lf 1286173) (lf 119311441748167) (lf 105563719991326) (lf 1286173)) (node (lf 15637749927) (lf 136355080077480) (lf 117660629778496) (lf 15637749927))) (node (node (lf 92919001325703) (lf 66524816023593) (lf 3506479) (lf 92919001325703)) (node (lf 30238247673863) (lf 14564270217) (lf 3539321) (lf 30238247673863)) (node (lf 87971601793174) (lf 136903762043093) (lf 12886237248) (lf 87971601793174)) (node (lf 7315365933) (lf 134706483716307) (lf 786510) (lf 7315365933))) (node (node (lf 918828892453707914) (lf 136902151184537) (lf 3522881) (lf 918828892453707914)) (node (lf 118209782145171) (lf 1504246261309030414) (lf 136349106503696) (lf 118209782145171)) (node (lf 864779649611399312) (lf 6510321749) (lf 639022) (lf 864779649611399312)) (node (lf 62126769446929) (lf 9150688575524852891828) (lf 1982560) (lf 62126769446929))) (node (node (lf 1187857) (lf 175926223011896) (lf 3318163) (lf 1187857)) (node (lf 6789122479188201341064) (lf 133055135768722) (lf 10940022812) (lf 6789122479188201341064)) (node (lf 1876149) (lf 860261) (lf 12214730806) (lf 1876149)) (node (lf 133603213598867) (lf 3162371) (lf 133603213598867) (lf 133603213598867)))) (node (node (node (lf 11208302727) (lf 101167352135846) (lf 3490079) (lf 11208302727)) (node (lf 14161240211) (lf 118210990497927) (lf 3441009) (lf 14161240211)) (node (lf 121506572230797) (lf 118761685926038) (lf 15369224222) (lf 121506572230797)) (node (lf 15637881001) (lf 15906660523) (lf 12885737536) (lf 15637881001))) (node (node (lf 1812062219) (lf 136901614297269) (lf 3326259) (lf 1812062219)) (node (lf 47832447049751) (lf 13758980235) (lf 85771570872336) (lf 47832447049751)) (node (lf 88521357631641) (lf 136903762026649) (lf 1335392) (lf 88521357631641)) (node (lf 15906250925) (lf 134156727894226) (lf 917582) (lf 15906250925))) (node (node (lf 43433863553039) (lf 9150418326558640242840) (lf 3293509) (lf 43433863553039)) (node (lf 118209782145159) (lf 53331750412305) (lf 10200924184) (lf 118209782145159)) (node (lf 811043) (lf 14832738461) (lf 1876014) (lf 811043)) (node (lf 97318323159184) (lf 1693419988130136120) (lf 1876080) (lf 97318323159184))) (node (node (lf 6493974569610265067656) (lf 12953518240) (lf 3490145) (lf 6493974569610265067656)) (node (lf 7969822190145161560200) (lf 14832804051) (lf 105563585773596) (lf 7969822190145161560200)) (node (lf 100616656707719) (lf 1908965) (lf 1523779) (lf 100616656707719)) (node (lf 3825639475) (lf 3293443) (lf 3825639475) (lf 3825639475))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17d626781d50ab5 0x154a2fbc379074d 0x13222fcc1d503ae 0x130e2fc84c303a6) (w 0xa622fcc2dd05a5 0x130c1da45fb8562 0x17fe02e81c28bfb 0x1062300c4bb0915)) (q (w 0x4ac22784198976 0x181625a84328c07 0x181e2e9838f0bb1 0xe3c304c33509dd) (w 0x175419a84f08c17 0x25c133460d8be2 0x115e20584568c1f 0x18242e9461184f6))) (q (q (w 0x102422a46098bda 0x12ca309c41f04f6 0x185e2288615896a 0x186625984b5093d) (w 0x10c230dc33d0531 0x12d423d44318976 0x187e1b5861d8966 0xe3c1ed462187be)) (q (w 0x189620c84788c47 0x12ec2584627825e 0x101425983de8c53 0xe1430084b08c57) (w 0x1302316c38f0c46 0x10a2317c52305ca 0xa340b4845f08ee 0x18a631484408c63)))) (q (q (q (w 0x1082319c4bb0939 0x18de09686358816 0x109431cc4af0929 0x1172212c169074e) (w 0x117614683a70c72 0x702208c4810821 0x7cc132463982fa 0x18f60e9827a8c77)) (q (w 0x107231fc35b0a11 0x99a320c4350946 0xdaa321c1f70222 0x33c190464585ca) (w 0x17f61c785fc8c8f 0x9ec1b583d90769 0xf662278479093a 0x19260b281f70021))) (q (q (w 0x84a325c0dd0279 0x18cc245464d8462 0x1904096464f875e 0x194e0de83ee8ca3) (w 0x5e232ac3cb0785 0x14f40084657849a 0x196e240847e8cb3 0x128c233465d88aa)) (q (w 0x11a6240846888cf 0x101422144a3886e 0x197e3128368880b 0x4229bc5370021) (w 0x14cc008453f8a7e 0xfcc0df82808a67 0x195e12986568cc3 0x9e230dc3390c35))))) (q (q (q (q (w 0x101c21a46638cba 0x199622981c5086b 0x199e1c0838307dd 0x113c220c4bb0881) (w 0x111a335c2170cd3 0x107c10b866d8812 0xe041c183ec8cdf 0x11be25a846e8ce3)) (q (w 0x19d618986738836 0x12c433bc4bb08d9 0x19ee202841a8cf3 0x19f61da840b094d) (w 0x19b620f866d0431 0x10e233fc52f0021 0x8c42e8440b8816 0x11e2340c5970ade))) (q (q (w 0x102420f46838cee 0x166411885d88813 0x44c008441f8ae2 0x79c1fe843a8d0b) (w 0x14f40bc43fd884e 0x594132443b8b92 0x199c32b468782c6 0x100c21546578d0e)) (q (w 0x30409b440382d2 0xf2c1f4442b8222 0x14f629e86848d0f 0x1a1613e81bb04c9) (w 0x1a26133804b04c9 0x1a2e0e2843108f1 0x15a4297842b0021 0x5840b282268a5f)))) (q (q (q (w 0x1a3e33282788d1b 0x11e4348c4bb08c5 0x107234ac2d70d27 0x1814221469788ce) (w 0x181633a812e8887 0xe2234cc4b508c9 0x184c0974389871e 0x1a7629580108d37)) (q (w 0x2a2346c68d0021 0x24e049830b023a 0x2a2185c5390021 0xe0c1df420b8416) (w 0x1904097453986fa 0x5840c1469f838a 0xdfc1c183e68d43 0x30c0f882208d47))) (q (q (w 0x1a9e20384a08d4b 0x1aa62ac83270acd 0x97a355c1990501 0x4da356c16f02ea) (w 0x602357c0cb027e 0x79413246b18326 0x18741b646b38346 0x1ade10482668d6b)) (q (w 0xfda221c443038d 0xc21186b98972 0xcd41ef46bb82d2 0xfe41fb80028d7b) (w 0x85c31483e087ef 0x8bc11884f487f3 0x6060b081808c53 0x1af235fc23307bd)))))) (q (q (q (q (q (w 0x1ad619a86b50466 0xdce0b3837d06e5 0x1932222c4070889 0xf82334c27b0cd2) (w 0xed21b6c36d0c3a 0x118a35ec2e503aa 0x101c22946338c66 0x1b061e383ec880f)) (q (w 0x9ec203c4070941 0x1b0e11885168943 0x123a362c20d07e1 0xf1c1f74445888a) (w 0xe941f9448f874a 0x1b2618483f28d8f 0xdb6172838f06d9 0x7462b181d109a5))) (q (q (w 0x130c0e846cb83a6 0x1b3633b849c83a3 0x1232367c2330b49 0xb419146d1896a) (w 0xc1414c46d38052 0x78c0b781e08dab 0x78e0f2826c83c3 0xf941f4819f0731)) (q (w 0x1b661e383dc8daf 0x1a8221cc67d0871 0x1b6e110867d8326 0x137400846dd844e) (w 0x1b7e24f83b489bb 0xa3400186b908b5 0x5ae0b580108d73 0xa0413f819904bd)))) (q (q (q (w 0xace15982988dc3 0xf02371c06d0271 0x7cc11346e586de 0x1ba60f9826c8dcf) (w 0x5c411d8183043d 0x1bae18383ec8307 0xee0b9803b0531 0x1292331c66306cd)) (q (w 0x7cc13346ed8902 0x191e30d86468ddf 0x1bc61ca833b07c9 0x1bce1f2819f07d1) (w 0x1bd619182ad063d 0x1bde2a7805d0989 0x80c1fec3fd02d1 0xb2416780828df3))) (q (q (w 0x4ac33983108df7 0x6e60dc86308ce7 0x1bf6095862506cd 0x4ba37fc1f30789) (w 0xf5a380c2150cf6 0xdaa381c20d0776 0x9fa382c3130d06 0xbb435c4707829a)) (q (w 0x834132470985de 0x1896312836a8e17 0x187c1f0470d825a 0x4ea30fc38f066a) (w 0x1bb423f470f828a 0x1c460f983c08ddb 0xb4a389c1ab04d1 0x85238ac36b0d26))))) (q (q (q (q (w 0xd44188467b8cf6 0x12ec210846d0256 0x1086241847908b2 0xeba312c6250255) (w 0x19d4095471785ba 0x6ac3744675817e 0x12241b883848e33 0x1c76121827e8e37)) (q (w 0x1c7e0bf82470449 0xeba390c35507e1 0xa32391c3670dda 0x193c1c2446188c2) (w 0x11ca327c38f05ba 0x6ac32444738902 0x188c30c83ae8e4b 0x18662b08563071e))) (q (q (w 0xc7a224c4590891 0xefa393c31d0056 0x1862394c3cf0736 0x3e230cc56305ba) (w 0x76063813b003a 0x1cae39382a10639 0x1a82396c2dd0765 0x1cbe10f82210052)) (q (w 0x157c39483a90531 0xebc366830e8e53 0x4aa366c2dd053a 0x12e422d4731817e) (w 0x12aa22dc28d090a 0xa341e4845f08ee 0xc0417f83f08e67 0x1ca42af83a90532)))) (q (q (q (w 0x1cd61c783848e53 0x1ca439bc3cb07dd 0x1cee1e583ec8e73 0xffc1c884770e35) (w 0xbbc00b80030e12 0xb5c1878313057a 0x1244231846d0bf2 0x11fc23c84810976)) (q (w 0x5e16e829d06c6 0xd8a15ec1970731 0xa32177c3130d06 0xd2c2fc428d88be) (w 0x12d423c846506c6 0xb74245848d0976 0x117e0da86de8723 0x124c25983a7096a))) (q (q (w 0xf1c25c83db0c32 0xdbc1b883bf090a 0xe3c2ae85290aaa 0xdbe2b182dd0ac2) (w 0x11e41b1835507d9 0x18b424583c70976 0xb742b0838f070a 0xd5436043a78ac6)) (q (w 0x11e425883630c46 0xfbc1dc826488c7 0x15440d583a308cb 0x33c0628011057e) (w 0xdbc1d3829b0646 0x155c3958325068e 0xb0c394852b0ab6 0x1ce42b3855f0532))))))) (q (q (q (q (q (q (w 0xa741b783a6857f 0x158439486a90aae 0x156c2ac85670586 0x1ce42af8299057e) (w 0xdbe0da845c857f 0xebc1da8331065a 0x15742aa849d08c6 0x31426f43a7871e)) (q (w 0x118e1928335063e 0x158a236c34b05a9 0x123223fc5610e6a 0xf3c1f744818d32) (w 0x17e215fc729057e 0x11c09d448b853a 0x19e4187448d826e 0x12ce14d82d68927))) (q (q (w 0x87a25dc22f04f5 0x82a295c2210052 0x5940fd4095812a 0x82e1c183d683f7) (w 0xe5a0fcc16503f1 0xdfc1cc439786fe 0x74613a81d08733 0x1c0a1ebc1610d61)) (q (w 0xdec1e446198706 0x6960ad81a48793 0xdc20f3c15d03cd 0x33438f415f82be) (w 0x60e0b68182819b 0xa1b8c37b0df1 0x1004001437b87fe 0xe1fd800287ff)))) (q (q (q (w 0x5a21fdc42302d1 0x10a40b44401884e 0x105625a841482d3 0x105a209c4590825) (w 0x12e4242441788b2 0x109e25c842c8847 0xa214c4af090d 0x126c2004003895e)) (q (w 0xdee23b837a8803 0x1032146c4770519 0x113421f440d889a 0xffe22683fe885b) (w 0x420b0c1610021 0x59c008416d82da 0x58e0b1801082cf 0x420b2c1650021))) (q (q (w 0x1504008443f8a1e 0x11662a48010889b 0x4223bc5450021 0x1534008448589ee) (w 0x2600481788023 0x5e2006c00d02f1 0xa240af400f801e 0xc0430c415f86ea)) (q (w 0xdc60ae837082f3 0x5921bac4930c45 0x1b72243c00d0012 0x99a249c0070136) (w 0x27c133449b822a 0x10f61bd843c895f 0xc061e083010789 0x12d606c80d302cd))))) (q (q (q (q (w 0xbd225cc6a70765 0x28417a44f78136 0x9ec30b83e08a1f 0x15160f286e48a83) (w 0x15261d7863305a5 0x14422a6c65704fd 0x1bc09d46178256 0x9ec20383b48c33)) (q (w 0x18b612081de880f 0x1c1a249c0a10925 0x9c19146338486 0x1a661aa83f28cf3) (w 0xd761ae835f0531 0xc82358c3050dd5 0x81c1e446c18196 0xbc41df46df87c2))) (q (q (w 0x1b7c1ed46e5879e 0x7ac1e883c08dbf 0x2ac06586168dd7 0xed4162836e8c2f) (w 0xd9a1b7c38f075e 0x195c38346f98cba 0x1c261d283ec8e07 0xbb41b1861d0dbd)) (q (w 0xf1c38442ed8692 0x12a417683750d9a 0xe441c2815f0846 0xb742b0829d071e) (w 0xd2c1b142ed8ac6 0x11bc233847b05a6 0x159a169c30f08e2 0xbb6354855905da)))) (q (q (q (w 0x158400b82bb0915 0xb741b184790d22 0x14a42aa855d0ac6 0xbb41aa86a90ab2) (w 0xbb616e8562802f 0x12b42fb828b0dbd 0x62410384030932 0xed431183e1036a)) (q (w 0x11f423d86a70c2a 0x6d61c783630e46 0x6d2103c65f0255 0x158416e85290aba) (w 0x185436f428b8ac6 0xdbc146849f0956 0xe3c0da835906ae 0x57c15d845a86df))) (q (q (w 0xb741c7864f0a92 0xc7414d86c70577 0xb741b78325065a 0xafc15185610ac6) (w 0x159429485550aba 0x17dc368845e86eb 0x1ca41f9438588fe 0x7bc1e043918aca)) (q (w 0xd3430b440387a2 0x129431a865b06d2 0xfcc1d283af094e 0xcd426f83250642) (w 0xe8c026826c8847 0xfb40d583b70776 0xa7c15d869d074a 0xdbc19684230536)))))) (q (q (q (q (q (w 0xe441518561071e 0xdd4179856305ba 0x159c29485550aba 0xa8e2b28551002e) (w 0xe9c08284190c2d 0xc8426f80cb0a22 0xd7c192833509f2 0x158414c81b50586)) (q (w 0x157c15f872905e2 0x15942b385290aba 0x9a21b7c56306aa 0x1a741bac1ab021e) (w 0xc7426f82f30c8e 0x15840da8325066a 0xdbc147829106c2 0x159c294855d0abe))) (q (q (w 0x6d62b2856306aa 0x122424b815f0709 0xcb416182bb051a 0xa2c14c838f0662) (w 0x157c15f82f10ac2 0x15942b385550aba 0x118a146c56305ba 0xa2c1ba869d05e6)) (q (w 0xa3c148829f06c2 0xb740da829b051a 0x15942a885670ac6 0x5e1518355002e) (w 0xc3a0dac09d0441 0x6a4134428b853a 0xa8e0f9821e851b 0x9f200bc0170ab5)))) (q (q (q (w 0x8240fd42bb848a 0x12ca187c227044a 0xdbe09e832100b2 0xcde19d83370531) (w 0xcee1a0833f0531 0x17ea19fc2570505 0xfca164c3050592 0x2740fc43858756)) (q (w 0x89a1c8c26504d2 0x8fc1f443a783e2 0xfb605c854e876f 0x9921dbc3cd076d) (w 0x1bb41b444238352 0x117e059812a88b7 0xf0a231c65b06d5 0xfba1e6c3cd03de))) (q (q (w 0x157c19b84678752 0x11be2b280170796 0xd0426f81f307d9 0xbbc17582bf0786) (w 0xc9416985510692 0x156c1768561053a 0x15642b280170796 0x116c1d742bf88de)) (q (w 0xe342ad8737074a 0x156c16e83cb07ca 0x158c00b8565057e 0x5c2b283cb0e42) (w 0xefc28783c0802f 0xb4e0f9872e857f 0xfba175c19d0731 0x26413342ed8756))))) (q (q (q (q (w 0xe6637683b285df 0xd821f6c61d06cd 0x54413f445b8522 0x11c6080812c88df) (w 0x9fa23fc0bf025d 0x91413f448b829e 0xa040ec8656892f 0x35c18f449984fe)) (q (w 0x2441fb44a985e6 0x50c14044ab87f6 0x13e6376836a89bf 0xbf417b43af875e) (w 0xb2e16582988a1f 0xed200bc0170aad 0xb9432285118dda 0x152630d86c08a53))) (q (q (w 0xfc22a7c0d3026d 0xe64322455187a2 0x107c1ee439985ca 0xa404d81608aab) (w 0x155e06d813c8137 0xc822aec2390af5 0x58a259c6910966 0x6ac136455f8096)) (q (w 0xc1c17e83be8ac3 0x187617e82f48c2f 0x13da302c0b50c09 0x7bc13242fd85fa) (w 0x188e34982d489ef 0xa02327c24d04fd 0x7dc133469d83b2 0x74c1c785408d53)))) (q (q (q (w 0x9a404e82648a83 0x1b36082812c8d83 0xc820fcc20d03f1 0x59204dc31d0136) (w 0xe2a18ec0990046 0x102c0e1438b888a 0x10e621c81c4888b 0xc82335c66b04f5)) (q (w 0x2640b2450f8a1e 0xc7c15682a08dbf 0x6bc35d47098646 0xdb619a836c835f) (w 0x1752335c22f0cd5 0x35409b46bb8c0e 0x64c0fd822081ab 0x1c6e18786a102e2))) (q (q (w 0xfc41f782cd06c1 0x1c860ea84c68e3f 0x12ea1b6c23306d9 0x9418744bb83a6) (w 0x5e41f7430f8e36 0x1c6e1348267073a 0x1c8e06c80d30cb1 0x396002800b01c9)) (q (w 0x89410f80d90dbd 0x1ce60be85d28e53 0xafa388c3cb0e21 0x185c1e58467066e) (w 0xafc1c08736857f 0xdfc1768486857f 0xfa437983e50412 0xf041df80a1057e)))))))) (q (q (q (q (q (q (q (w 0x1a426042bf8796 0x174265438180be 0xb5a1c0c3810a32 0xb841da4467853a) (w 0xebe16e83ae8c2f 0xdaa39cc7390ae1 0xc42311c2dd0c46 0x2fc3804311817e)) (q (w 0xb5616e82d48e7b 0x1cfe2ca80690a2d 0x178c006800908b1 0x1a661d286988e83) (w 0x162400680090a65 0x12ce25984788e87 0x9a23a1c00f0e85 0xbfc17b47458226))) (q (q (w 0x24006843e8e8f 0x10fe28f800f0a3e 0x147e1f783090415 0x44409e474987e6) (w 0xfb41ef40c18182 0x444089853687db 0x167c14e85968e97 0xeac28f83848e9b)) (q (w 0x1d3e0a286188a3f 0xbd2349c69306d5 0x1b24105475185fe 0x1b2604e82268417) (w 0x16fa3a9c20904c9 0x14fa3aac2df05ca 0x1d5e2c281130222 0x13f23acc2e50c3d)))) (q (q (q (w 0x1c223adc58506b6 0x44406a475d85e6 0x1b4c016850e81ab 0x1b4037868c8a1f) (w 0x1c409e46d381ba 0x69c13440718dbe 0x1d7e0248268834f 0x99a3b0c1130272)) (q (w 0xc763b08139063a 0x1d8e354809f0785 0x1c9e18f872701c1 0xf9c1f482b50579) (w 0xb9c14782e8857b 0xba616e836885cf 0x74c1d8c38f0761 0x1d9e1dc83728ecb))) (q (q (w 0x1a9c3b4c6c70765 0xfba3b5c36b08fa 0x95413e476d87aa 0x1dc60e486108edf) (w 0x71230ec3370c39 0xfac29344a38946 0xfaa3b9c325064e 0xcac2754775848a)) (q (w 0xca42ec4777864e 0x13a23bbc77709ea 0xa0a3bcc5c5066a 0x1b242a7477b8482) (w 0x2840fd46c981a6 0x1742050c20d0776 0x5823bbc7770ef2 0x2640fd4779801a))))) (q (q (q (q (w 0x1523bec225043e 0x49c1f9804505a2 0x44434640458246 0x15606e864b0226) (w 0x1da20f6c1ed04cd 0xea41f9464b86aa 0x15dc16e856c8eff 0x1e0e18383f08f03)) (q (w 0x15b23c2c0a501fd 0x9443c2478780d2 0xa541a242518676 0xc6417e4295851e) (w 0x1d1e04f874685fb 0x193a391c0dd0e45 0x3c2434789829a 0x1d3e063874e890f))) (q (q (w 0xaf23c5c1750a3d 0x5dc12842bd8d46 0x1cc002807482ef 0x1d60fb876280e7) (w 0xa7416f805f05ad 0x1a8e356827c84a3 0x19e2356c5890e85 0x8ec13e46798046)) (q (w 0x1d8e1e583e68e87 0x153a15ec3cb0579 0x4da2a7c0d3036a 0x50c13f478d8192) (w 0x133c17085b68f1f 0x3400780108f23 0x6d22f3c5e70012 0x25c07041b581a6)))) (q (q (q (w 0x25c350821c81c3 0x3441104793800e 0xb4c0c882a28f2b 0x34007816685a7) (w 0x121a1bec37d0012 0x1004225479783d2 0x9a402681148803 0x11cc18a444b8d82)) (q (w 0xdce1b983a2862b 0x11ce0ec81db0f2d 0x7cc15180290441 0x5fc3cb82208f33) (w 0xab436a479b8052 0x1e2a36ac31f0646 0xfa23cec1a90c76 0x8921e9c3d3060a))) (q (q (w 0x9923cfc0250046 0x75426047a183e2 0x1e960c8827c8f47 0x8cc19580b907f1) (w 0x8fc124837c87f3 0x3400784dc8f4f 0x13b6276800909da 0x1ea6007800902c5)) (q (w 0x3c00680090615 0x5f42b645bb8b76 0x17c2e047ab8b7a 0x2fc05984e88f5b) (w 0x12141ad853e8f5f 0x138405a856e890b 0x3c3a047af8f5e 0x1ec60be869e8e83)))))) (q (q (q (q (q (w 0x1ece2bd817d0bd9 0x1ed617480690c4d 0xa023dbc0bf042d 0x12843b247b98292) (w 0xf1c2a244a183a6 0x1b441ee864d070e 0x18ea2a2c615080a 0x33c0b146d18352)) (q (w 0x1a434f47bb818a 0x10b621684ac8f7b 0xdfe1c1837f07c9 0x12b636584c30b41) (w 0xf0a365c19903b9 0x26418f47bf83e6 0x1f0e02e851a8f83 0x42c18ec31d026d))) (q (q (w 0x1f1e0e985588f8b 0x9ea3e4c10d0cb1 0xb1422e47cb8d02 0x42608486e288bb) (w 0x1f361e2830105e9 0xda21fbc0bd07ed 0x1a9c32d83b30d32 0xfc234cc45308aa)) (q (w 0xb7430f47cf8796 0x1f4e1d587368fa3 0xd8a1fbc0bb07ed 0x1ee426647d58662) (w 0x1f660e481c48faf 0x1f6e032806106f5 0x1d923eec78f0a05 0x146a3b2c431093a)))) (q (q (q (w 0x19040e147df8f5e 0x1f8e10783ee8fc3 0xbaa3f2c0c30cb1 0xbae3438763056a) (w 0x1d8c3e782b506b9 0xe343b147e78d0e 0x10f621e81e68ec7 0x9a2313c62706d5)) (q (w 0x19040e347e98376 0x24421e4641825e 0x19ec398415d82ba 0x1004139443d817e) (w 0x10061a4867284e7 0x3ea33dc20104e5 0xef415f40fb8072 0x1fae19384d6877b))) (q (q (w 0x1d5426582dd09a5 0x1fa63f4827c8eab 0xd1237ec1050df9 0xfa41f38305056a) (w 0xf9e0298298856b 0x13823c3c7870a25 0x13922aec6290aba 0x136a314c6290d9e)) (q (w 0x1b3e18687af0172 0x1ea23f6c069025d 0x4641c247a9801a 0x11623f7c1a904d2) (w 0xd6c37e47f186ea 0x1d062f187408dfb 0x1dae0e982dd0ed5 0x1cb23f9c3b30bdd))))) (q (q (q (q (w 0x58410f472d83a6 0x1cb437682e88feb 0xba437687168fef 0xb7428882e88ddb) (w 0x18f23fcc1d30a23 0x4b232ec2e90cba 0x11b23fdc419069a 0x128c233446d88d6)) (q (w 0x8a411244a382fa 0x1ffe36880088ffb 0xd9a200c34d0801 0x10041b348018692) (w 0x43c3e444018842 0x200e3c587968f93 0x201600280070229 0x8923fac1650fe9))) (q (q (w 0x18dc2364807832a 0x8f40f587948c6f 0x110e22182189013 0x1f52405c2510bd9) (w 0x8c42e142db85b6 0xd543b547d58ada 0x8a432e476b8cba 0x240078476901b)) (q (w 0x16bc318400d801a 0x1fa007c5430bba 0x201c07e4631837e 0xc5618a8446900f) (w 0x12be1e284af0f99 0x203e13281e50431 0x1ea2408c36107e5 0x197c36648138376)))) (q (q (q (w 0x1e8c291465f86b6 0x18d40e2812d0f47 0x5d40ef48158816 0x1a428a481782e2) (w 0x1c842c648198b02 0x206e16e865e8e43 0x87c29580c302c1 0x197c25f452b8442)) (q (w 0x207e32f8508903b 0x10dc32d875b06d1 0x207440f81d5038a 0x20761c087550a2a) (w 0x146c29383270a51 0x207e3d185230982 0x1a2613386890229 0xfc2410c0f50449))) (q (q (w 0xad43e74823856a 0xca420042b58796 0x20962cb8401816a 0x3205ac0b50b95) (w 0xa742f4400d8bbe 0x139c19a85c28bbf 0x206e034881a904f 0x10fa414c63f06cd)) (q (w 0x1ea4132482b8f3a 0x1a72417c487105b 0xcd42c84831829e 0x4641f9483389c6) (w 0x135c19a84bc906b 0xd9c1b4882705be 0x20de1c7852885bf 0x1ee241cc6e70af9))))))) (q (q (q (q (q (q (w 0x1e5c416483b83b2 0x209c16e860c905b 0x174241ec36706d2 0x189a405c4d71016) (w 0x1b9a41fc3810eaa 0x11cc39748418046 0xc8c01687089087 0x1a42c04845844a)) (q (w 0x1c840e24847825e 0x1d541b584830816 0x1f442ed48498702 0x121c2dd800d0bce) (w 0x16ee0348622801b 0x16d403482dd0c4d 0x11cc13e45db8b9a 0x87c34287788bcf))) (q (q (w 0x1f6413e45e78bce 0x1d541b584830816 0x2436e46238702 0x1b140fd4627890e) (w 0xb7437e85008d8b 0x11e41b3836b0c7e 0x20fc24588470832 0x206409747798156)) (q (w 0x211e37e85068fb3 0xa62425c39b07e5 0xc6c15c877f8efe 0x212c1e283010632) (w 0xc41aa82d90ce2 0x11e4078836706d6 0x1f6420d8419082a 0x86c1cb80ab0bb6)))) (q (q (q (w 0x1de411482450482 0x206c28640318802 0x1ab2078c5c30be2 0x211405082ed0f4a) (w 0x7ac11284010b06 0xd1a10dc0310442 0xc0618f8323055a 0x17342da87d10ba1)) (q (w 0x20c440843198b96 0xa3c14986270756 0xb4424809b068e 0x89c36e817b000a) (w 0x3405082ec8137 0xc407482f10136 0x91418c82410476 0x36200821b0452))) (q (q (w 0xab41d586b1068d 0x14e418f83230c4e 0x10040748319001a 0x91411d82290062) (w 0x20ca006c21b0482 0x20ca018c3250d0e 0x3a40068031048a 0x102c40c81c4801b)) (q (w 0xd540e483670906 0x124c0fd86c50e86 0x884112884502f6 0x147c3a040318ef2) (w 0xc411d82450482 0x1c0fd40318b06 0x1df40cb86a10e5e 0x9143ba83e907aa))))) (q (q (q (q (w 0x3a401883251066 0x142a006c00d0802 0x1e640b140318dfa 0x1bfc3d484930482) (w 0x199c36883a10dd6 0x18ec0f982670096 0x9a2050c00d0137 0x5ec3114197906a)) (q (w 0x86e110822508e6 0x76c23981830bcd 0x176c41f80df01ae 0x91415d821b0156) (w 0x76c42141838cce 0x9f410d80ab107e 0x904416421b8cce 0x199c3c5821b0476))) (q (q (w 0x1fbc0a941838306 0x67439784730f2e 0x91415d84970eea 0x6443cb421b8cce) (w 0x199c13e8221044a 0xc6612086268577 0xc9419a821b0be5 0x3420080e90306)) (q (w 0x28628a800d8142 0x99411080970abd 0x60e0f9879904ce 0x1e4c08a421b8a4a) (w 0x3410d80a08637 0x914120882a8437 0x34050821b0476 0x2860df81de801b)))) (q (q (q (w 0x1a8210dc38f0d79 0x18cc2714397805a 0x3427143d5801a 0xaf4410833e87d3) (w 0x3c4121868705d6 0x1a4a19fc3e907aa 0xd43504415864e 0x54414180f703b6)) (q (w 0x5ec1788095103a 0x3443ca8225108a 0x105423340958486 0x20642c5858305ba) (w 0xf5404a858d0b02 0x14a204ac33f07d2 0x2542c7433f83aa 0x19440e140958a2a))) (q (q (w 0xb4e169827c87ab 0x77c05081bb032d 0x54e13f815304fa 0x644151800d09e5) (w 0x54e04a827d02a6 0x2840dd844b06e5 0x9f416981df032f 0xb4e04a81530e0e)) (q (w 0x4b420e84b90c7d 0x1d541c08101040e 0x1d241d2839d04d2 0xaec05580f50eea) (w 0x5c4383827f0392 0x644151819d02de 0x25413e82d302a6 0x99c0d5831a82a7)))))) (q (q (q (q (q (w 0x122c0ed847304ca 0x254333827d02a6 0x9043ce84ec82a7 0x54c11d8243048a) (w 0x11ba0a9c095001a 0x65c21f42a38486 0x3d415d4197902e 0xb4e121827f0eea)) (q (w 0xe3c40f80d10575 0x5bc0ce82d30a4e 0x1c1c2918521032e 0x90c0c182a304fa) (w 0x3404a815309b6 0x13c419485cc801b 0x1c35086c8812b 0x54c187813a82a7))) (q (q (w 0x17c2e1418381ba 0x1eb426a419789ae 0xa8e10886ce8487 0x183a084c1410211) (w 0x2743c940998132 0xc6e1bc845c85a7 0x170a1f4c7f10b1d 0x34c0b144159016)) (q (w 0x143c02a40d981b2 0x1d2202ac0dd026a 0x99c0f48135873a 0x1e7415d41e984d2) (w 0x7a600681e90266 0x1ea40c881ab0e51 0x9f433382690fd2 0xd841638372887f)))) (q (q (q (w 0x6fc0dd83f307a6 0x205c21f81330576 0x5240a1827d03d2 0x6f43d441e9801a) (w 0xf4c401826487a7 0x90411d82450e92 0x20ba0f4c66703d2 0x125c120823b0f3a)) (q (w 0x7a633381e904fe 0x164426381d5106d 0x163a1e9c58d0b16 0x205c3a141e983d2) (w 0x4441d087cc887f 0x11760f9863b04ce 0x51c0a4877707a5 0x117600681e908ba))) (q (q (w 0x51c22e82450569 0x1dda15ac1e9001a 0x76c3bd445d8e3a 0x8ee11d827e88cf) (w 0x1a4430a83df0829 0xf1c1b1847908f6 0x77c1c282ed06aa 0x9fc11482410502)) (q (w 0xd8e15a845d0eaa 0xd8c41d84670d59 0x8ec0f4800d0136 0xbac1414363856a) (w 0x7a415a8363048a 0x1e7418c82ba83d3 0x20cc1e942838cce 0x7a406e843f0506))))) (q (q (q (q (w 0xa0e00681470292 0xaec0f880550fd1 0x15606e82250442 0x1c005809d00e1) (w 0x914110805503f6 0xaf40a4843f01ba 0x3741418245044a 0x18b202ac00d03d2)) (q (w 0x9fc14081bf0da6 0x27611d874901aa 0x60c18782410a9d 0x4ec04e80dd0276) (w 0x1e7c346409d81ba 0x4dc09d80470a9e 0x284140418381ba 0x9411383bb07de))) (q (q (w 0x11c369868d0cf2 0x90406e81370276 0x90404e81530306 0x1540c182450306) (w 0x175c006c00d03d2 0x3404d858480ab 0x43c0b2405580aa 0x26e13482650d82)) (q (w 0x27610e80c30935 0x54e2c183270b09 0x60e0a485f50ba9 0x1ec1ee80ed07b5) (w 0x129c24f84130c2a 0x1342076c2e10c2e 0x3b20f4c5e903aa 0x15400b40ed871e)))) (q (q (q (w 0x1304076851880ab 0x148c293852109b6 0xffa0fdc3810f46 0x20dc260405b80b6) (w 0x175210ec5270a3a 0x8ee2f885cd064e 0x16e05880ad00b5 0x35c1e183070601)) (q (w 0x2b617984a903ea 0x1374058c2390a81 0x906226853708ee 0x1b9a0cac1950d41) (w 0x1b72122c1f30db6 0xe9a141c1f101ae 0xad606186a50cfa 0x1a3215dc1450855))) (q (q (w 0x1b6c1d342bd81a2 0x1c642d1430f83e2 0x1d2c06985370633 0x43c37e84fe81a7) (w 0xcd418cc5370632 0xd8e28b80ab09ca 0x145c1b180d71049 0x168a069c4e501a6)) (q (w 0x34e0698363848a 0x1a442cb836f0b29 0xcfc24e8325064e 0x51426482e50436) (w 0xe3c3a580c90f1a 0x30c18c436f8b3e 0xdbc28b83630156 0x91c07d4319802e))))))))) (q (q (q (q (q (q (q (q (w 0x165c068836281f7 0x1540698319064e 0x150411c84f281a7 0x5c38c83198bd6) (w 0x1064097436381a6 0x74c16e806907b2 0x9040f8826686df 0xd8e00b805506c6)) (q (w 0xe9e26d86fd09b1 0x8e42a088470a41 0x91418c43a7874e 0x44c08783a70156) (w 0x2d42904319802e 0xe9c27982390a82 0x25c0868111048a 0xd8c18c82410506))) (q (q (w 0x2d6069801700aa 0x90619a871909e5 0x904025863b09e5 0x1a441ec4241866a) (w 0xb74034831985ae 0xa0c12084dc86c7 0x2d605a83350eee 0x30c0b186df04d9)) (q (w 0x99c0f884588483 0x58a120c241048a 0xe9e134826703e2 0x90605a87130481) (w 0x2ac31d80310a49 0xe941d785c08063 0x12c026838f06e6 0x12c01882450bd6)))) (q (q (q (w 0xc61208113021e 0x4541f481f30f99 0x34406480c302ce 0xebe0888458809b) (w 0x1d240e083a50ec9 0x2740d1817102f6 0x4540f887a105a6 0x4341f4409d83a6)) (q (w 0x5c2a08229013a 0xebc2f5804d048a 0x904018804d048a 0x18f2018c0b501a6) (w 0x3ec0aa404d8ffa 0x1f9204ec247100e 0x1c4c1d340fb81a2 0x146c1b785b482ab))) (q (q (w 0x12820f8c0ab01a2 0x2741d286a10ffa 0x1d1c0bc830307ea 0x173c36e831f05ee) (w 0x43c0f882450bd6 0x5c02a800b0226 0x1a3414185ce8017 0x55400580fb048a)) (q (w 0x34c0188325064e 0x1c642f7400b816a 0x27612285ee8063 0xc61d3800b0061) (w 0x1bf430680d10475 0x14242f782450156 0x2d6089810f0a46 0x2d423b80970139))))) (q (q (q (q (w 0x138a005c00b0062 0x20cc018c5410472 0x5c02a857d0b16 0xdbc2c0409d8016) (w 0x274064857d0a2a 0x2c00b80550156 0x129c22b804c813b 0x5ec2c580170bfa)) (q (w 0x15f41ec8431038a 0x1d542618059002e 0x13602a813d00da 0x160205ac4f90769) (w 0xe3c0e980b505ba 0x14541b1858081a7 0xc9c2c183210536 0x3ee0e980d3064a))) (q (q (w 0x5c02a857d0b16 0x136005809d009a 0x27600580550af9 0x160c39184a90d19) (w 0x1e320aac325064e 0xcfc01884c7028a 0xc61c7858f02aa 0x5a420587db0389)) (q (w 0xd9c33182710906 0x15fc2c3875b09fa 0x52c07b41558a62 0x5ec0ca81550146) (w 0x2240fa80c30446 0x163c26384e30a66 0x8d4044c0170a2a 0xcfc1148239046e)))) (q (q (q (w 0xc41c781d30a82 0x12a42994031802e 0xc9419385830b1e 0x134005858b0062) (w 0x17c18c4031813a 0x5142c084c70eaa 0x3ec190813b0536 0xcd42c184e301a2)) (q (w 0x162c0698325064e 0x15f400b804703a6 0x11e02a800b0062 0xc94193831f0b05) (w 0x8d40da8088809b 0x15041148239046e 0x27c1c7804d067e 0x74c299858b012e))) (q (q (w 0xc42be8047002e 0x1632018c0550016 0x1372005c0310016 0x3a41304031857a) (w 0xc43fa816b02da 0x11e1d385908063 0x11c2c887190be5 0x44c00840478016)) (q (w 0x3c42b3404d8222 0xad40084089821e 0x174420084f50112 0x2c023804d0a4e) (w 0x2241418010812f 0x11c0268527012e 0x2e00585910016 0x1652008c35908c1)))))) (q (q (q (q (q (w 0x1dc424140478e9a 0x25e025863a8113 0x982016c02d0641 0x5943fa82270192) (w 0x2760b6816b02c2 0x30e31e81d30cc9 0x1932069c2a30fbd 0x36c30c40e982fa)) (q (w 0x15dc07485e881f7 0x11da0aac56301d3 0x15aa0b4c1110226 0x8c190416d8c52) (w 0x36c36f4179804e 0x6d61bf86d6832b 0x191a0f8c0b30f69 0x19bc09541f5853e))) (q (q (w 0x8d6147845a8447 0x4dc157811d01f1 0x50c37080cb0a92 0xf0211bc35d06be) (w 0xf443f182090736 0x1c7a120c78f0dc2 0xb412242a3860a 0x41422f402d8dce)) (q (w 0x13440be84c4855f 0xaf63e08726856b 0x1bbc025810d02c5 0x42c357404b8c76) (w 0xbde0a187c485a7 0x12ea086c10d02cd 0x16fc2b684e70df2 0x432181c5b70b2a)))) (q (q (q (w 0x42c2ab410d821e 0xcfe11885448633 0xc1617f83050e55 0xd8e17f83090f7d) (w 0x4f41b7c09902c5 0x15da1bfc10b0632 0x127a1d3c5e902fa 0xe3c0e983b5067e)) (q (w 0x5c0be858d05ba 0x162c2be85910b02 0x1c821d7c5850ad2 0x163428881c90f72) (w 0x145440c865e87a7 0x163416e838f07a6 0x16442c08355002e 0xebc2c584fd0b0a))) (q (q (w 0x93419e823687a7 0xd740a1878f0482 0xba405584b2846f 0xcf4120c2dd0f6a) (w 0x145440c81f109c6 0xd5400b858d046e 0xd742c285690b02 0x8de1d783d30b12)) (q (w 0xf2c11a82a30369 0xe94376858c8547 0x1a1c1f287e3071a 0x1f4c19b86f106fa) (w 0xd54151835f06ba 0xafc1e585850b12 0x1fb211bc581046e 0xcb435c42a38cde))))) (q (q (q (q (w 0xd9c0338063011e 0x71432682170726 0x10c4220833f0cb6 0x9ec227845108aa) (w 0x1142031c23102fa 0x15b43d5863d067e 0x10e2033c5bd071e 0x132425682e100be)) (q (w 0x2cc15143938b42 0x1f5403385be875f 0xcb400740678b86 0x9dc1b382db04de) (w 0x1bea007c45108f6 0xc84150802102f2 0xc941b883de8043 0x85c055808f0042))) (q (q (w 0x3c30a840501d2 0x72425681cf0396 0x1754118817d00c6 0x150c2d785090bd2) (w 0xb0c1aa85f10bba 0x5f419f400f80ce 0x18f42e9860708a2 0x1c3a010c2310cba)) (q (w 0x3c429340638196 0x71402c819700c6 0xba431484830816 0x842ec87b30cba) (w 0x8d41aa800f03a6 0xe3c3fc400f80ce 0x15c42ba8577011f 0x19c007857b01e3)))) (q (q (q (w 0xd541828361002e 0x10a424a400f846a 0xe1c38b815f0bee 0x11f40e686010d4e) (w 0xe3c174851108f2 0x5c161817d0b42 0x8d41aa830506c2 0x16642d2859f0b2a)) (q (w 0x1442007c00f0ad6 0x19e41bf4179871e 0x99c1ba87250e36 0x3a20e5c10b04d2) (w 0x12240f2815f0716 0x6ac087837b04d6 0xc8423b829b007a 0x13c4179833d03ea))) (q (q (w 0x2cc05e80bb0daa 0x148c0be82a30156 0x842a185af0bd2 0x1a2a010c3550462) (w 0x149c0e982e900d2 0xf62f885d90f66 0x72c01e802101e1 0xd7c1aa801700ce)) (q (w 0x3c11b866706ba 0x90419e84e48043 0x168428b873f03e2 0x16642ca83550396) (w 0x8dc00b859d06ba 0x3e00780210ad6 0x861d0839b08c9 0x16fc273836d0995))))))) (q (q (q (q (q (q (w 0x16dc2e1856d0b7a 0x60c07684ce807b 0x5242e985d509d6 0x20f43aa869480cf) (w 0x2f403385d8817b 0x1ad426240678292 0x65c26784bd0eaa 0xa6c01e806700be)) (q (w 0x1cac38d81330642 0x19e37083470292 0x19e03381470a99 0x2f617983bb0d11) (w 0xd9c28286cd0a39 0x70c21b84090cb6 0x9f40e481db0702 0x1cac19283470cae))) (q (q (w 0x6a43d48067017a 0xb1c1e383a30346 0x8d41b0871f059a 0x5c01084030dca) (w 0x3c11b866706aa 0x195c0dd809a80cf 0x53438381f50502 0xf6c16f86ba8137)) (q (w 0x106c20c861508f2 0x7ec32087ed0f66 0x1b5419283c70156 0xe040d182bd077e) (w 0x9a4133871b007a 0x100c3708119029e 0xd7404d8021002e 0xd54033835f05ee)))) (q (q (q (w 0x3e11b800f0cce 0x1c7a010c19905d5 0x3c1e5803d860a 0x8d401e4067846a) (w 0x8d40da403d8796 0xe7c3a9837c8137 0x1f9c37882bf0756 0x1cdc333835d0796)) (q (w 0x3e11b800f00ce 0x1632033c0970ddd 0x5c2c2858b011e 0x15f42c8858106aa) (w 0x37c0338030811f 0xc60568347005a 0x1e5412380090489 0xa5c01880d11012))) (q (q (w 0xd8c0f9823506c2 0xc6007808f0da2 0xf54290821d0a45 0xc9403f8381095a) (w 0xb4365801f004a 0x1e640d180170dce 0x42c08c811f01be 0x1bbc025863b0202)) (q (w 0x3c04786d10062 0xf400fc00f00aa 0x1bc41db86ac805b 0xd7c3e9835d066e) (w 0x3c01685890796 0xbf4110402d803e 0x1efc36887a70d0e 0xb41e5871103e6))))) (q (q (q (q (w 0x144a007c00f003e 0x110a00fc7af01a6 0x1a4302402d82fa 0x148439e85748063) (w 0x1ec42e5403d8b96 0x1332025c51b0ade 0x93c1c8408f8f86 0xccc230409784fa)) (q (w 0xb141d940ad865e 0xb8c23c849d06d2 0x1ee172807a817b 0x9ea068c69705a9) (w 0x1f8409740d38d32 0x49a076c05d01d3 0xa6407a82d1059a 0x61c0d740f1868a))) (q (q (w 0x70c04680430036 0x102c097812d038a 0x1c2200dc2050c6a 0x9e2021c0070926) (w 0x6e22b827b0036 0x236129824d0e81 0x158207ac10702b9 0xe7413441078226)) (q (w 0xf2421681e6821f 0x60e0e985ee82bf 0x61e20d84050f6d 0x16620cbc1d50bfd) (w 0x8f411041af84a2 0x72e16382c0836b 0x15aa0e6c7530721 0x5b20e7c4e50172)))) (q (q (q (w 0x199c417416d8aba 0x7c60e9840683cf 0x7ee28d808f0259 0x7b632c87c903d9) (w 0x1d3c08482bb0cb1 0x8de08585828213 0x4e4063875f0cb1 0x4fc2c1842b026e)) (q (w 0xcec3e540c7846e 0x11404280530392 0xd9c16c8355024e 0x3fc19285c50c4a) (w 0x8c01b816f0b92 0x106423c844f0f92 0x31c28d80ab0256 0x160c38385970202))) (q (q (w 0x172c0eb83b0808b 0x49e1ca85cd0ba2 0x133409381e10341 0x1732093c3a50b2e) (w 0x2040e482d90766 0xdc1d2812700fe 0xfcc08d87070f92 0x1a9c3e480230052)) (q (w 0x146c055812b083a 0x4743bf811d0202 0x160c2e48045014e 0x6cc33d4045818e) (w 0x9dc13d8215024f 0x11411482530b2e 0x106c20c8405089e 0x14ec2e380ab0256)))))) (q (q (q (q (q (w 0x404063851b022e 0x1c1a022c1850ade 0x1e0c1a141e184a6 0x5a11bc2ad06ba) (w 0x46c07c41fb83f6 0xbc0fd807f046e 0x146c2e4812d00b2 0x1f2401b80c70202)) (q (w 0x9640c981990b06 0x156431e85cc846f 0x8a411b8419089e 0x8de0f08597008a) (w 0x15642da872d0b99 0x19142e6423d8b8a 0x8f2120c3250b8a 0x164096841d0d4e))) (q (q (w 0xe942cb81010a36 0x8dc07b811d07e6 0x7843e48037008a 0x90211ec583018e) (w 0x10640fd424188f2 0x3f408084cd0482 0x1f2401b8045046e 0xb2a0fdc583018e)) (q (w 0x8f40fd80810562 0x29c08d811d07e6 0x11411b80f701fa 0x160c3e485c9006e) (w 0x46c318843a808b 0x83c12e41fb814a 0x17ec043423787c6 0x46c21d81bf075a)))) (q (q (q (w 0x18aa08dc5c9014a 0xd0420d85d10d02 0x3dc05580f10256 0xf1c18382370236) (w 0x3c619281010b92 0x120c0e486810c21 0xd7c1b380870676 0xfc41aa82c9023e)) (q (w 0x1f2401a85c901e2 0x146c19285970b8a 0x3c62c18045018e 0x16405581fb01f1) (w 0x46e080812d0256 0x165c11ec7c70b99 0x3fc01181fa8483 0x90413d822901fa))) (q (q (w 0x3c408d8419089e 0xd402280c70a36 0x3c62cb85830f92 0x9ea08dc11d07e5) (w 0x3e411480ab0c06 0xd4080811b01fe 0x8dc1f7411d8f92 0x20408f83f283f7)) (q (w 0x2ac011862505b2 0xd406381010a36 0x3c42e285830f92 0x46c07b411f864a) (w 0x146c08e81fb023e 0x1f2401a8045018e 0x8f407885970b06 0x1e2421d40f18b2e))))) (q (q (q (q (w 0x11602280f11062 0x112078c6130259 0x49c13b411b8296 0x1c0434d8419089e) (w 0x3e411480ab025e 0x15bc29d85c701fe 0x7842cb8185022e 0xf6208ec0590a36)) (q (w 0x17340e9865d0ff6 0x15642e8811f85b2 0x9640cc80870b6a 0x5ac07e804f0452) (w 0x146c0f0859701ce 0xe408e80a300b2 0xf9a093c14b0b8a 0x174408f80870572))) (q (q (w 0x8a412c8199033e 0x9c2ac85b501fa 0x47405381270046 0xe42e2814b0b92) (w 0x16428d81e10b2e 0x47616e85cc810f 0x171c00d848306d6 0x165c2e285a90a76)) (q (w 0x173208fc32503c2 0x16d408f812783a6 0x1640f085970ab2 0x16d2043c51b010e) (w 0x47e2e2836b05ba 0x6c0cfc0690b69 0x14ec2e3811f0906 0x146c0f085970b52)))) (q (q (q (w 0x1a0208fc5590392 0x7ee2cb863d07d6 0x18f41da8229071a 0x115c00b859703a6) (w 0xdac23e86a70906 0x48a11bc1e105b2 0xb241588299014e 0x21403f8053046e)) (q (w 0x17140a585c9023e 0x1734043811b0072 0xfc10084aa823f 0x4bc10a82170032) (w 0x81c24186350892 0x6cc091835506d2 0x42100c27b04ee 0x6401f809107fe))) (q (q (w 0x4ac10a821706d2 0x1064220865b025e 0xb64100844f08aa 0x17440428331065a) (w 0x8a412c81990156 0x14ec2e380ff01f2 0x17140a5856f0b52 0x7842cb8039030a)) (q (w 0xc94043851b0236 0xaac0174011823e 0x13c029816b0532 0x3cc0cc819300fe) (w 0x28c05380390296 0x68402982b28033 0x10643f6409180fe 0x15640fd85b5089e)))))))) (q (q (q (q (q (q (q (w 0x39c0148091033a 0x173400c80fd0156 0xe40f0814b0b92 0x47c19280870a36) (w 0x6600880a3014e 0x5ac14c802b0571 0x674027805301fa 0x6404280810332)) (q (w 0xc9400880a70146 0x52c2e48087023e 0x1962008c0c70072 0x14409080a3034e) (w 0x660a580450b06 0xb241b380890109 0x7b2014c355064a 0x10ec0528121009e))) (q (q (w 0x160c008814b008a 0x1adc21d40198032 0x52c022812100a2 0xa2015c5830022) (w 0x1e1438385970d02 0x14421d81770056 0x17240918121059e 0x52c02280110b8a)) (q (w 0x16d2015c019006a 0x4941aa85cd0f6a 0xac052843b00a2 0x42428d85c50156) (w 0x1142ac85830022 0x20342cb402b8296 0x76407e85cd0b6a 0x20403f83550592)))) (q (q (q (w 0x29421d8051024a 0x165a01cc14b0b92 0x8a421d824d0052 0x48407b80f900a2) (w 0xd401580390246 0x442e285c90032 0x660a580450ab2 0x8c3e482ef01cd)) (q (w 0xa600c85830212 0xf840d9818b04e5 0x115c30a827b04ee 0x165c1b3848308f6) (w 0x93419282290ba2 0x3e407b81fd02ee 0xb3c028807d0876 0x171c091812106aa))) (q (q (w 0x17140a581170a76 0xa601480190022 0xda424181270035 0x171c2ac85b5023a) (w 0x165c02c85a90a76 0x14409283551062 0x46c01480a50876 0x44084851b0032)) (q (w 0x462c1814b0b8a 0x660b8817503b9 0x9fa014c09f05e9 0x1974035402b8292) (w 0x1dc001835b081e 0x42c0ab80410a06 0x10c409e813b0382 0x113c05580b7015e))))) (q (q (q (q (w 0x13a425d822f0cd6 0x4a402c85a90a76 0x4e2001c1d304ea 0x3040a2874f0a7a) (w 0x133402f85b4806b 0x15bc0be8003006a 0xe2c180590ab2 0xb941b4835b0fb9)) (q (w 0x173c3b185d0806b 0x11f4353821b076a 0xd60ea82e5006a 0x165c01a802b0999) (w 0x146a001c5590006 0x17142ac8003033e 0x4b408183f68007 0x16a429d851b0096))) (q (q (w 0x1d8432c402b8ade 0xac0a2842b0e9e 0x44281827107f6 0x8ac21b84e90812) (w 0x714347822f045a 0x160c2cb81d30186 0x15bc0be853b0b8e 0x72413e40118ab2)) (q (w 0x5240a8801f0096 0xc2ac801104fe 0x63c15480328023 0x1044172807b0872) (w 0xae0ea81c5086e 0xbe4015840d08c1 0xda400a82a901d6 0x2f403d86450872)))) (q (q (q (w 0x16a42e385c505ca 0x10c421b865b0822 0x5f426681d5038a 0xbe40dc40158ab2) (w 0xda403c818f0552 0x1ec32284390766 0x196c20882e5017a 0x714218849d086e)) (q (w 0x8640ff85c503aa 0x10cc2028015042e 0x4426681d5038a 0x14ec2e3817d0006) (w 0x172c2ac856f0b52 0x4617283688007 0x5f40e086b30425 0x10c40e9856f0b96))) (q (q (w 0x8a431e844f0882 0x562c185590006 0x140c3d4814f0d55 0x41413486b7051a) (w 0x1a72015c5c90202 0x88a019c65702a2 0x15bc2e5817d0056 0xcc00f82290ab2)) (q (w 0x160c00180150b2e 0x23c025402b8252 0x156426681d50252 0x185436c82ec8067) (w 0x5f41c781c50866 0x95c32b85d10b96 0x23c0ea8033003e 0x15642b7802b099a)))))) (q (q (q (q (q (w 0x542cb80030452 0xe8a015c1290b06 0x9941f787670396 0x19843b081bb037e) (w 0xc32b81470502 0x146c2c180150b2e 0x1d6426640338056 0xf0201ac1490b8a)) (q (w 0x1f8c3a9820f073e 0x172c01a86e10412 0x174427485830452 0x7240ea87d6806b) (w 0xc01a85ce8073 0x165c015851b0066 0x1cdc0e64033802a 0x73201ac1bb037e))) (q (q (w 0x10ec2c187370352 0x26a020c255049e 0x25c19287cf0796 0x1041d281bd0732) (w 0x133401a84df0b8a 0x954127843b1076 0xac28d80390066 0x15642c180150b2e)) (q (w 0xb741b540038006 0xae0ba8390802b 0xce172864b0021 0x1d4201cc70b07dd) (w 0x1061f883c300ea 0x1732022c1ef07a2 0xbfc01440038006 0x9fc0cc88128053)))) (q (q (q (w 0x37c23b404b8502 0x8c42be404f81ae 0x8c431e40518b22 0x1ae2bc85a30be6) (w 0x20a03bc1d30381 0xee14c803b0562 0x9fc0cc820f0e81 0x1adc02540798502)) (q (w 0x42c13481430f1e 0x163c085810e80f7 0x9240bf822480fb 0x1fe0b181f901b2) (w 0x82c03f800700e1 0x9a40d4820d0f52 0x99c03e81410706 0xc741f7858f0216))) (q (q (w 0x1c62c7810b00fa 0x74c174801b0905 0xd4c16a407d80d2 0x11e431a8691025a) (w 0x1a42f782e90906 0x8c4334407f8b82 0x170436387f68103 0x175c038850b06b6)) (q (w 0x163c0d58525002e 0xb742e040838bde 0x11f43538769010b 0x17bc00b81830bae) (w 0x17bc04285d6810f 0x23e08582688113 0xd6c043808906d1 0x1494041808f0a16))))) (q (q (q (q (w 0x1fca041c5d70b1e 0x2461f98087874a 0x24204bc0850bdd 0x22400b8183094e) (w 0x6c03485c08123 0x5c0c180830122 0x20e2f085b10a8e 0x4b4095805b0159)) (q (w 0x53c29284f309aa 0xd6c285807b029a 0xda41b5834d06b2 0x151c04384a50cb6) (w 0x175c2f185e10b62 0xe141f8807907e6 0x2142c780830b46 0xeca02dc5ef0bae))) (q (q (w 0x16c20e86a7010a 0x17bc1f983a50bae 0x142c0a784d480b7 0xfb4310835b05ca) (w 0x1d043b785f3066a 0x8a4046820f09e6 0x1e402d81c904fa 0xfc41c285ef078e)) (q (w 0x16e2eb80830b46 0x135415787b90a49 0x17bc08c81d50a16 0x724140827d0d6e) (w 0x1d043b781348107 0x6a404684f30106 0x9f40068579039a 0x18d400b81830b46)))) (q (q (q (w 0x72404483690906 0x16c1aa85d70b1e 0x11f435380868107 0x1dbc1b48749010f) (w 0x16c1aa85d70112 0xda2046c1710106 0x16c1aa85d7010e 0xb0c21240878106)) (q (w 0x142c1b0826f04e2 0x149434c807104f2 0x170403f87f705ba 0x151c1f783090bde) (w 0x16c1aa85d70bc2 0x163c0d580170106 0x168c038c39d030a 0x14ac279408d811a))) (q (q (w 0x34c34c823900d6 0x17cc13a80830bae 0x6ac00b85d7010a 0x1f8c10685ef0b1e) (w 0x1ea41ce876d07de 0x178c2c781a9011a 0x22404387e280d7 0x1ea403585a304fa)) (q (w 0x163c0d485e3011a 0x6dc0c6827280d7 0x45c2f783b3076a 0x9e413d8361040a) (w 0x115c35382c70612 0x120c23e837307de 0x151c0448369010e 0x16c1aa85d70bc2))))))) (q (q (q (q (q (q (w 0x732042c06b0106 0x2142d1827d001a 0x175c2c7801700d6 0xe404b808680d7) (w 0xe62c785d70722 0x175c01c800d0ac9 0x90c0e140398b46 0x135400884830816)) (q (w 0x178c3d485ef03b6 0x1ac041805b06aa 0xe400b81a90346 0x20e2d185d70b1e) (w 0x13cc119833507d9 0xf1c03c85f302a2 0x16c1aa83ef0eda 0x5c00685790352))) (q (q (w 0x168c2eb858f0072 0x1ac0ef839d0106 0x5c42c780390352 0x1fc292400d8106) (w 0xc241638361011e 0x6a41d583ef06e6 0x16c1aa85d70b1e 0x1fc2eb4039802e)) (q (w 0x16e00b805b06aa 0x9a41c881130e51 0x163c038805b0a4a 0x7740c886cb0032) (w 0x1ac00682750072 0x660d58744801b 0xc201cc4a70769 0x7cc0064031853a)))) (q (q (q (w 0x1ae04a85d480b7 0x1752038c0690a41 0x6d203cc7550f22 0xb8416b407f83d6) (w 0x21605c83128107 0x17542fa869f0a39 0x1d4c368837c810f 0x23601288408113)) (q (w 0x912048c36f0c75 0x22204ac0070132 0x89c11081930742 0x64c3ff408983e6) (w 0xf041078383044e 0x58204bc1f30442 0x89c04a809700ce 0x12ba044c1f30112))) (q (q (w 0x37c31d81f30742 0x22604480670122 0x6a048c32706cd 0x16c10f401b80d2) (w 0x2660bf8249012f 0xc3a04dc0070505 0xa3c0fa40a3800e 0xee0b9803a814b)) (q (w 0x10a052c2930149 0x934004404381ae 0x22c0af40a784a6 0x3bc10a820305f6) (w 0xcac05c82330d7e 0x12c423a8449082e 0xe3c1fc408b8cee 0xfb2057c17d015b))))) (q (q (q (q (w 0x34409740b7864e 0x3063618512817b 0x1632063c47104d1 0x7dc1e240d185ba) (w 0x181c2aa40d385e6 0x149a06bc5d50bb2 0x1442b440c18182 0x168411885f080a3)) (q (w 0x8e430f40d98aee 0x13943e885a081cf 0x16642ca859f0b4a 0x3be119875881d7) (w 0x149c26d85230982 0x3ce28e85210a26 0x139c2e188270161 0x16fa07cc5bd0b7e))) (q (q (w 0x1f4207ec52300d2 0xeec1f840ff8466 0xa040cc84868207 0xe22084c66104fe) (w 0x862085c2d70902 0x177c2df410f862a 0x341cd82be822f 0x165208dc00d0e6e)) (q (w 0x17a208ec5a105ba 0x170a08fc5bf0946 0xecc16e85bd0762 0x54341828a8243) (w 0x48e08d8590802b 0x37426d82390a4d 0x49e11482210f2a 0x132a09ac7990489)))) (q (q (q (w 0x50e26284d10946 0x57e02f81d50945 0x1b820b0c3cb0de5 0x1c3ae417180aa) (w 0x9a40f7804a82e7 0xce418f417784ce 0x10f428e418385e2 0x12b40e241858ae2)) (q (w 0x6bc0be846b0816 0xea439d418b8992 0x10e41c785a50c3a 0x1684256817d05c2) (w 0x1642be808d0ad6 0x1c2ca859f0b3a 0x3c03784c9002e 0x19e401380230642))) (q (q (w 0x62c41c856a831b 0x165400b818d0b2e 0x167c011805900de 0x11c0874025804a) (w 0x4041a8826b03ca 0x165c046856b017e 0x109c00081a4821f 0x6240d683fb07fa)) (q (w 0x86410b81c503fe 0x106c20e8405086a 0x1640d1810f0262 0x145c05f85350b36) (w 0x15ac0be8597004a 0x3d2000c59f011a 0x102410b813103fe 0xb42198437080a)))))) (q (q (q (w 0x2fc000817d038e 0x1642be808d0ad6 0x9428b80130b26 0x600b859f0b2e) (w 0x191c009c16d01d5 0x94039859d00a6 0x4a016c0270002 0x1f3c01681250296)) (q (w 0x145c080810509fe 0x4007802500e6 0x474386402d811a 0xc94012851700b2) (w 0x42cc80230642 0x62be802d004e 0x13dc24380210edd 0x32010c3cb0082))) (w 0x17429140238112 0x2c4275402589a6 0x4f 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1094480272164970560),(1,14362787926),(4,1026919682631073927),(5,136351723864161),(6,242),(7,16309264599),(8,1585329197751697425),(9,1116998272919208000),(10,34155954870290006558785615),(11,46),(12,12550660235),(13,8782530970267750569991162705494047),(14,7969714103204348854407),(15,963870386419859479),(16,616567590220340139669362933930),(17,1532087),(18,711647913478316047),(19,376370346118227030304310698031),(20,121510397894811),(21,1089973926376087722),(24,31133086873890275574669337),(25,13578388967447981326353),(26,9187320823554715820205),(28,1945617168411000880),(29,537330057645358923178858102924),(30,64684246675850311099629582),(32,1099011914104004786),(33,14429905043),(34,133605025603765),(35,117660629655616),(37,1026926829993549984),(38,9150427321111833264248),(39,968374535333167216),(40,1116998273187889209),(42,1581239),(45,12550856883),(49,968361341327909006),(51,133603213631627),(53,117657945636953),(56,711624821519540239),(58,134156727574675),(59,11142342363015744405542),(60,1179729),(61,1026926830463213725),(62,18777373921610477701906416211834716191),(63,1094475326912929942),(64,4464404830053416173606),(65,12322933991431280402446),(66,12617969311017995788313),(67,47757882969442486052896782),(69,1544801198480482329),(71,102815747006621),(72,1585333595798208599),(73,121508115734677),(74,133603213631635),(75,102816686727334),(76,1121499123834757255),(77,118210050842771),(78,74960485190077466081837190),(80,130304007536784),(81,102816619348115),(82,118210990121095),(83,8412584594056007590023),(86,36574175471421784959795225),(87,36574175471421784959868953),(90,4169432588351825379376),(91,4464634536726975143992),(94,34155733428288628411514894),(96,9150449851754554531870),(97,4169256925423617753102),(99,1288132309173919758),(102,100616656593031),(104,102261091606607),(105,1094498968694907027),(106,968376734960574611),(107,13873068541702501728352),(108,1116998272918880313),(112,6715326496793754263686),(114,963870386017198219),(115,36574175471427284195876889),(116,1771099123350428106766),(117,1116998270905221176),(118,1771099123350428106769),(119,36574175471427282517827601),(120,2398328957551734112270),(121,9150404802563739353118),(124,9150269661034846887983),(125,968361891486376071),(126,86868935172111),(127,36574175471427284128686105),(129,133605428453555),(131,102816283877515),(132,8412706195644530188448),(133,299615645461855750389538013198),(134,1022419930287661190),(139,7516905543),(141,249),(142,105559626489920),(143,33853133042996652334768142),(144,13577920593087473393712),(145,1523832),(147,74961333740315296645193758),(154,1094477526137757846),(161,450653698839478329900655575054),(169,117660227412057),(170,11437801047360073637938),(174,2435204432949642608646),(175,279805581928444819058503049233),(176,136905506881705),(177,94018043199622),(178,98416089710726),(179,124804368777350),(180,842260551895662704),(181,92918531571846),(182,1116998272919207993),(184,1116998822540869784),(185,133605092409491),(187,8966144546653305307290),(188,36574175471427285001297968),(192,12215189671),(193,1094492921246458006),(194,55011954395986316409323546),(195,10588822942266880737311),(202,968372336846889098),(203,11142342353119804121105),(210,163830185680906),(231,7084369463005371957271),(232,9664208945),(241,102815746965555),(243,102816418201768),(244,79171682705455),(248,4169432579004432842799),(269,111225640025575111036100625),(270,614066017368594650819365044254),(282,14832705692),(285,136353804058713),(290,1094477526070378630),(330,119311374590104),(346,819734300173066256),(349,842260551761551505),(351,16712098018),(361,968376734893449369),(371,1712272),(372,1585329197751697487),(384,9150553451042148909206),(385,58035154640942757464096815),(389,80273610948686),(392,12617969311018801094687),(396,7932942212247137140871),(397,4021809089018348453932),(415,1042418959786412277015595376678),(448,86871082655759),(450,1802413),(456,1089973926376145066),(457,58033752472213224987942950),(459,13356040359),(460,4169450602750334599185),(467,100063074705447),(471,23878351220449002249248793),(478,136905506840755),(486,1121529911972421813),(490,1771099123350428139534),(491,12416630951),(492,124523824041332732282282032),(508,4464580488031405129753),(512,53332152672281),(514,3449143),(515,4169432579004432842800),(516,3514655),(524,3383583),(527,1116998272918749241),(528,1589819052812132374),(529,12550815917),(536,3383599),(538,3481903),(542,3209985700644520189978),(544,3383607),(546,1950085030084952078),(548,3547447),(549,914333540103209116),(550,80273610948710),(561,235851754438736),(564,3514703),(566,1945606171684102158),(571,80273610948720),(575,1288077325875011598),(578,702641815480746077),(582,87971601760395),(583,958573),(588,869297543158374545),(593,255041945181199821217651351566),(598,105562780344367),(602,1022417731398590602),(663,55012028466725677159202870),(667,864771402066083904),(671,80273610948704),(680,16309256373),(733,34155733468823776722804767),(764,12322934001327489499206),(771,136347026006112),(772,136349643227225),(773,5608355196092069716057),(774,136349643309145),(778,3449209),(781,1026940026482163865),(782,9187505488733570433170),(784,4464634536726706651192),(786,3579064711049407315990),(791,711647912471961630),(794,3547423),(795,3431454729112956125198),(796,11142297321521979711530),(798,1441214007528063023),(800,1734183115005848895502),(801,133603213435027),(804,1094477525801844870),(807,106115020095641),(809,16375980203),(810,136905506832562),(811,869297544836251801),(813,3514721),(814,34155733486838174628380719),(816,120959232483488),(819,229),(822,1292563332980850710),(825,3247018815222519644182),(826,3247018808627060531226),(831,819735405792378934),(834,869297544769192109),(835,136905506881720),(837,1589797059895279630),(838,824241204979908742),(840,3383631),(845,2398328957551734079502),(847,1771099121151404851214),(849,9150454355355390812312),(851,3481969),(852,133603213394067),(854,102266662387880),(856,15839469781),(857,12549775403),(863,13872496542762075086873),(864,12550750355),(878,100617260548230),(880,9150454355355659141272),(881,720663361889640587),(882,133605831139541),(883,1094477526070509718),(884,1094477526070542490),(887,133603213631642),(890,118211594494102),(891,819734300642762767),(895,1094498968359362743),(896,2066283061724846407694),(897,869297543963713689),(898,3579064714900986707990),(900,118211594076294),(902,3579064711049407315982),(904,1121529913046163639),(906,3579064711052628934726),(907,13577312604388730871887),(915,65289927304997658451706002),(920,1288077325875011610),(921,35364769950886800243834932),(922,13208413754460270772294),(923,16712098028),(924,100062000963623),(925,136905507045596),(926,3209985700644520189966),(927,864777994169081871),(933,7084391984856363483200),(935,87421443252359),(936,121510397894802),(939,87421577379936),(944,102815075917963),(949,34155733468823776118898735),(953,70124486651089690659840030),(955,136353804386393),(960,100062068351030),(963,819741997224288271),(967,106115221414045),(971,8412557571359201657000),(972,1094477526137757831),(973,68915671629080378624761991),(977,711647909250457630),(979,1121521114201645228),(980,1026919682631098536),(981,100060793004071),(985,1116992771199459367),(986,34155733486838173420216342),(987,11437373169657520111647),(989,968367938397724810),(990,2914801762269296582678),(994,102815075917981),(998,1094498968627724434),(999,16712098012),(1001,16712097965),(1005,122406174417886809864421391),(1013,9150233632238566301712),(1019,34156139337732942140547119),(1024,193520556769363),(1026,86871888846983),(1031,11437823592292419944470),(1034,130872049792955087795208206),(1035,12148154512),(1036,102265184968719),(1041,1121530461996646552),(1044,1585352838258368600),(1054,1585403418477600860)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568235,get4 s2568235 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568235 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x108a016c7990019 0x74c05a405380b6 0x1f3404f86ee80e7 0xc82044c1f30dfe) (w 0xfe42ec408d872e 0xeba04fc57109d6 0x1a2c00840b18466 0xcac042401183aa)) (q (w 0x3d61258220810b 0x10cc20281e30431 0xafc0064105838a 0x127423c8032821f) (w 0x40e01481028067 0xae02a81a90055 0x194c0dd83cb0d45 0xd4370412580aa))) (q (q (w 0x5d402a827f0502 0x1f3c05086a2806b 0x2860b7805507e6 0xf3c1a1801d0c91) (w 0x24c13283ef046a 0x5dc0258257037e 0x198413f82810ec2 0x5d4333814700f6)) (q (w 0x10f4293401d8056 0xf1c0c280b70af6 0xd5413283ef03ca 0x8a412b81bf0202) (w 0xa040bb86610096 0x5d4333800304fe 0x12e00e80550056 0x18d403dc6f70259)))) (q (q (q (w 0xf7c31784b7087a 0x24e0c283270c42 0xc04981e50845 0x8a40258151003a) (w 0x17439e409380aa 0x2dc2b884cf0a3a 0x6f40f283f306aa 0x24c080826904ce)) (q (w 0x54400e80170006 0x24e02a82290096 0x148a03dc43d00f5 0x1e8c26080b78732) (w 0xc9c241863500f6 0x9a408081850122 0x194c1d2835503ca 0xf1c1f783f10082))) (q (q (w 0x5c01580030126 0x12c0a8801d00aa 0x1ecc3db407b8452 0x174097841b080a) (w 0x15ec29384d7017e 0xc114825700f6 0x54400e8055002e 0xee41d1407b8096)) (q (w 0x6fc049c3ef0896 0x1ec342827d0376 0xac00e804b029a 0xd8416383a2803b) (w 0xfbc08c83cf0772 0x9f40ec81bf0142 0x4941328269006a 0x97a01ac02b003a))))) (q (q (q (q (w 0xac00e80350fa6 0x7602a817502de 0x1cdc15f839f0041 0x34010c01d0cce) (w 0x17540af85b68057 0x156c2e98571099e 0x1acc380403580f2 0x2b4268404b81d2)) (q (w 0x17425e84d7056a 0x8cc2774025804a 0x1a7c02587b302fa 0x2bc290404b804a) (w 0x136c28985230a4e 0x101411487b680f7 0x7a420d827d02fa 0x94025812f0392))) (q (q (w 0x203a012c05500f6 0x190420d81a3080a 0x32025c17d025e 0x1b8410782090082) (w 0x106015805504fe 0x170c27387ab0159 0x2862df856d0b7a 0x27a022c0450019)) (q (w 0x1ce42e985d5071e 0x10841b3409f8bb2 0x10f2056c07b013e 0x76c13e8229069a) (w 0x9602a807b004a 0x2b4012840109c1 0x1140f3877703ca 0x1ec00f809f003a)))) (q (q (q (w 0x154001802b002e 0x106423c8800804b 0x99c080812b0ce6 0x1ddc00f807b004a) (w 0xc0158017013e 0x2e42bb402580aa 0x86c277404589e2 0x131203dc4f5097a)) (q (w 0x2e42bd85750436 0x482022c04500f6 0x17b40f486bf091e 0x45c14e807b0aea) (w 0x1a9c30a80450e0a 0x1e41b5847d08f6 0x27c01281490142 0x1ddc02a8003002e))) (q (q (w 0x2da012c02b0082 0xa6415c83250e1a 0xd41df8143079e 0xea403c82e70702) (w 0xc1d280170736 0x872015c1010cce 0x1484291851d0ee6 0x1c0c01580928083)) (q (w 0x66c0ce81470392 0xe44132810303be 0x54413e881700aa 0x9400e865704fe) (w 0x2fc02e80868057 0x1162b88739099e 0x1bdc02e87eb0ce9 0xe9c01982b480bb)))))) (q (q (q (q (q (w 0x107420c8435038a 0x104022805d025a 0x9f40e4801700aa 0xe44010802b0536) (w 0x4040a380550006 0x5440ef819d102e 0x9432b827d04fe 0x1dcc1b24021803a)) (q (w 0x11141aa83d50906 0xfcc03c8381006a 0x67401081a3073a 0x15400b800303be) (w 0x51c0a8827d0392 0x9400e865704fe 0x10c401940218202 0xe04074402b832e))) (q (q (w 0x15c2020c4c5017e 0x3b405f85770056 0x70a015c0550082 0x147401984310702) (w 0x5c01584c10a46 0x8413481a30392 0x9f413f8151028e 0xc00e80250cae)) (q (w 0x17c08f401d80aa 0x32010c57709a6 0x842df402b8caa 0xce170815e8043) (w 0x32020c1ef0019 0xf04006404582e6 0x1ee1e1800c80bb 0x32043c6490019)))) (q (q (q (w 0xf3c00640938796 0x2b6179800c8143 0x32057c3bb0019 0x190c00640b783ee) (w 0x3a639d800c8173 0x32076c6e70019 0x1cdc00641038dca 0x47e388800c8233)) (q (w 0x32092c6a90019 0x1d4006412d879a 0x50e3e7800c80eb 0x320a5c6870019) (w 0x914006415f8f9a 0x3e007800c82df 0x32033c0670019 0xef40064173867e))) (q (q (w 0x616374800c82ef 0x320c4c6ef0019 0x15440064095812a 0x5860b0800c8317) (w 0x32069c0d30019 0x40064135826a 0x60e0c1800c8003 0x32044c0890019)) (q (w 0x6c431c400d80fe 0xc5c15b802e80ff 0x4c2017c301068e 0xb7438a41318cda) (w 0x1b4037867e831b 0x6163a58184831f 0x9b438481770b49 0xe4c082838f0156))))) (q (q (q (q (w 0x167c019817d0b2e 0x132425681850ad6 0x14dc3a5806d0092 0x1642ca85530002) (w 0x98c1cf805c8003 0xde01b80f68067 0x186a024c6670531 0x199c004405d8cce)) (q (w 0x3de333861c8013 0x1e6a082c6670f2d 0x199c3d441778cce 0x29e33380a6830b) (w 0x25a084c6670211 0x25e0ba823f02ee 0x124423485f90b55 0xa1408d85b30e6a))) (q (q (w 0x16bc2d68289050e 0x3c0a141758b4e 0x26604c800882ef 0xfd20c9c3a10111) (w 0x5fc0c2820f0066 0x64c00780df044e 0x6a40b1802d00b6 0xce03887aa805b)) (q (w 0xea41cf81030091 0x26c016818880e3 0xc7c0568162805b 0xa3c02e87bb014a) (w 0x2961d080d28137 0x148c0d180fd0c81 0x37c06d83a7015b 0x2940b180170156)))) (q (q (q (w 0x2cc05640d38356 0x15dc04d84f10a46 0x2b60d58017074e 0x71c03c8463086d) (w 0x1be2ea805900de 0x64413e803b02ad 0xc641eb818100ae 0x2b4037802f0276)) (q (w 0x5c0d481a3074e 0x3dc192809b0522 0xa7c06983230642 0xa3c05281ab02c6) (w 0xfca016c1ab005a 0xb60168071001e 0x5600a834f0319 0x5d41ac83570e65))) (q (q (w 0xee04b8098805f 0x163202bc10504c9 0x15a027c04f00ce 0x1b740bf802d00a6) (w 0x1634027805b01da 0x19e0168264809f 0xfc405580af0e11 0x3f413481010262)) (q (w 0xe9c0f285770a46 0x59400b8019009e 0x19c05b800f005a 0x183441485d480df) (w 0x15dc04081d10e9e 0x111c32d85f1009e 0xe9c016808f02aa 0x1c62f8804f002e))))))) (q (q (q (q (q (q (w 0x2bc05081470601 0x1c42d083f10212 0x79400781950286 0x1bc00280670082) (w 0x53405884f080e3 0x42400b8115074e 0x206291857704d2 0x3f42238409018d)) (q (w 0x794027801702aa 0x50c2f8852300ce 0x50c2f880810b42 0x10400785bf009e) (w 0x19c0378005016e 0x1632002c071005a 0x5a42c6402d824a 0xb6003802d009f))) (q (q (w 0x19e2ea806b1051 0x92035c0050b19 0xba002c58d000a 0x11e41ef83670406) (w 0x106c20c82a50c2a 0x1cc433a8625087a 0x15dc2ee80d9017e 0x5d43ed40258be2)) (q (w 0x1be0ba831a805f 0x1f2038c17502b9 0x5d400d407d82ea 0x20602a809c8037) (w 0x1ea018c3290061 0x14fa03dc20f0412 0x3ec06a87570dc6 0xdc00440978b0a)))) (q (q (q (w 0x2a201bc0cf014e 0x1c01b80a70f1e 0x26637a8048806f 0x11fa022c0c50089) (w 0xde438b409b830e 0x1dc2a1409d86ee 0x1f400b40a582b2 0x163429885870b02)) (q (w 0x242053c585069a 0x18dc03e40a988f2 0x14c42c381291032 0x163400b858105ba) (w 0x75c20340ad8b0a 0x2ce0b984508163 0x29c05640b78c7a 0x3442c040a78afa))) (q (q (w 0x85c0ff8070815b 0xfc0be80650432 0x16ec1a9870c807f 0x1c6190832500cb) (w 0x2b440c810b0536 0x2ac05f85830b02 0x46c2c885850252 0x15a400b817d0b1a)) (q (w 0x4ba056c58b00aa 0x18d4224812b007e 0x1ed41a580bc818b 0x2b42c08819017b) (w 0x5c2c685850252 0x31e02a8568815b 0x5aa056c0ad0a29 0x12340c186ad006e))))) (q (q (q (q (w 0x3c02280cb0cc2 0xa7400a40378c9e 0x138c01b8583064e 0x16042c6858b01fe) (w 0x31c2c28123015a 0x7540be81c4802b 0x142425f850700be 0x3bc2c540378a02)) (q (w 0x51c27184c70b22 0x1400a80ad0292 0x46c00a80ad028e 0x1602a85690b0a) (w 0x5600280a70a29 0x84402880b70af9 0x5f42c8838f000a 0x16002857c808b))) (q (q (w 0x14603c80b1099d 0x163400b80450b15 0x51407240458236 0xd541d287f6814f) (w 0x148c28c81430232 0x15a2056c5170a3a 0x1ddc0134045808a 0x50a013c5d50ba6)) (q (w 0x23411240b18ea2 0x7c406683250452 0x39c1c784e300e6 0x16042c5812305ba) (w 0x11406e800b000a 0x2360bb8017002a 0xe3c3a7807900e5 0x170c07c85bd064e)))) (q (q (q (w 0x162c1c78072816f 0x2dc16e859102a6 0x160c00b800b000a 0x46c00a8045011a) (w 0x104002c5850b1a 0x1060d58004802b 0x12022c0870009 0x44400240738226)) (q (w 0x2361328004810f 0x1205bc2690009 0x16c00240c784d6 0x33632b800480b7) (w 0x12067c0ed0009 0x1b0400240d1823e 0x3563a5800481a7 0x1206dc12d0009))) (q (q (w 0x5bc002407580ea 0x28e051800481bf 0x12072c2bb0009 0x434002404d809a) (w 0x3b6169800481cf 0x12077c1070009 0x64002408f811e 0x8e01180048033)) (q (w 0x1207bc1890009 0x4d400240fb83ce 0x226044800481ff 0x1200ec01d0009) (w 0x1f14002405380a6 0x12e02580048207 0x12082c4990009 0xec00240018002)))))) (q (q (q (q (q (w 0x15e02b80048077 0x1204ac0950009 0x2742dc40058172 0x2160458084813b) (w 0x1dc0e186390065 0x544082403383a6 0x56c05285348117 0x2e621781a4814b)) (q (w 0x1762082c39f018d 0x5040814027804e 0x4741948704820f 0x166402384e5039e) (w 0x29c09c4047861a 0x1682053c06d027a 0x4141f740018002 0x416049810f008a))) (q (q (w 0x1060828041016d 0x19c31e82291045 0x4ac20c844f08f2 0x24c020810101ce) (w 0x11c0878017015a 0x1060bb801f0006 0xf42b8803109c1 0xc9418180690e02)) (q (w 0x8a412d835502c2 0x2b4049882307e2 0x36c001801f002e 0x2c40bb802b03ca) (w 0x1e0bb8041000e 0x5dc01d80e301bd 0x31a00fc053012a 0x5406d839f0052)))) (q (q (q (w 0x5840a1825b07de 0x5608780930296 0x35a003c01f000d 0x114c30a86a70242) (w 0x3ac0e9863d08a2 0xfc41f983c7074a 0x3c035816d002e 0x26a014c007003f)) (q (w 0x148c07e8577074e 0x3ac04f80f90ed6 0xa4001877702da 0x1e0118007002e) (w 0xa009c1770025 0x4e2009c013008e 0x3fa014c00101aa 0x14c06887a7096a))) (q (q (w 0x2c2018c05b01de 0x16c049802b00ea 0x3aa015c1770026 0x37401dc2210452) (w 0xac009805b000e 0x22425a803a807b 0x16c00380ef007a 0xd82009c02b0026)) (q (w 0xa5435880e9011e 0x43c00a839b0742 0x15ea00ac00702ee 0xa9c305806f00fe) (w 0x484203860905f2 0x74c41e82dd0ed6 0x114c353844f0862 0xae31e84550cb6))))) (q (q (q (q (w 0x174c2ec860702e5 0xee00b85710e72 0x17c200fc015003d 0x15dc2788117010a) (w 0x5c04f80f90056 0xc00a816d0026 0x68c03b4015803e 0x5fc22780570862)) (q (w 0x1a34067863d02f6 0x374093804300d6 0x16c0778129002e 0xfd200fc03100a6) (w 0x83c03d839f0ea2 0x28c0bf826100ae 0x12d400580cf0442 0xc400f8089004e))) (q (q (w 0x1c00b80ef00a6 0x1e00a805b0026 0x1e4386804b0ba5 0x20140a780f30702) (w 0x26419280ab01c2 0x34c08080af0e4e 0x2840b880b7011a 0xfc40c583a9073a)) (q (w 0x5dc00b800f07e6 0x2e0038055003a 0x15c43c0833500c9 0x1e1c2b684e10af6) (w 0x15400b800b0a26 0x1c00e817700d6 0x4602f80108017 0x4e00381770039)))) (q (q (q (w 0xa7c09980af0645 0x12405b808d02d6 0xe74050817101f6 0xfc40c583850752) (w 0x3c00283f30032 0x740058013000e 0xfc3984005800e 0x2fc00b84190882)) (q (w 0x2f40558070800f 0x165408e810b0536 0x5c2cf817d0e7e 0xc441a480908017) (w 0xc9c06284750906 0x167c0058003017e 0x5c2b585990b4a 0x1ef42e1400b8236))) (q (q (w 0x1eac10b40138f66 0x1a6c22780690882 0x74c00982310c7a 0x11b403e4013802e) (w 0x170c03482dd0036 0x74c2f2854b0bb2 0x1eac1a6807c802b 0x2740e980c301e2)) (q (w 0x6631e84530d4e 0x64030802f0171 0x29401981210362 0x114c218803b0d4e) (w 0x8c431e844f08a2 0x2ec00b81d3002a 0x4e005811b0026 0x15b43c0801b0071)))))))) (q (q (q (q (q (w 0xe3c2b9852d03a6 0x4c2b885750af6 0x2e08d80170016 0x18f40be838f0165) (w 0x144c06085210a4e 0x5c08d800b0a2e 0xd3400380a88017 0xe9c00180250136)) (q (w 0x8ec2ea80d90bd2 0x148c03585770be2 0x8c08d800b002e 0x16841c78392800f) (w 0x13c05384768017 0x1972009c02d0e9e 0x134118830b090a 0x4dc000806d031e))) (q (q (w 0x32c035809700c6 0x3943a78145002e 0x128a000c005000e 0xc2c297805905ba) (w 0x5c0538139089a 0x14072874f028a 0x59c0af40158006 0x14fa00cc073008a)) (q (w 0x74c00c80a7002a 0x39400080130052 0x5c0a2874f020e 0x608d8007000a) (w 0x16942ca817d0015 0x142005c56b0b3e 0x42009c41f0c0e 0x170c28684d706b6)))) (q (q (q (w 0xba42de40118f66 0x11541c7835b0cb6 0x8c431e8407006e 0x5e200ac3d90862) (w 0x15b427d857506b6 0x1ac0098011002a 0x12b4003800501da 0x4e00b800b00f2)) (q (w 0x2d41c780150ae9 0x1e42568011064e 0x4c00180350016 0x2e00080170236) (w 0x46002813f0205 0x4c001800b0041 0x5c00084ad00f2 0x600380110236))) (q (q (w 0x91c04080530011 0x3d40068073010e 0x16c06480f70442 0x600280070002) (w 0x1413f86610199 0x20c15a40038002 0x127440a86910f56 0xae41d9829b094e)) (q (w 0x6740cd81010392 0x17402480b704fa 0xea41ce80cd01f6 0xe140c580a1074a) (w 0x1ac00783f107e6 0x7402a807905ce 0x404580170702 0x3c0014007800a))))) (w 0x740028007028e 0x2 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h16 h45 h55 h59 h61 h94 h95 h97 h109 h112 h117 h119 h123 h125 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u53 := (R u117 Z2700 117)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u120 := (R u127 (R u119 (R u117 Z2834 117) 119) 127)
  have u115 := (R u127 (R u119 (R u117 Z2843 117) 119) 127)
  have u103 := (R u127 (R u119 (R u117 Z2846 117) 119) 127)
  have u87 := (R u127 (R u119 (R u117 Z2847 117) 119) 127)
  have u57 := (R u63 (R u61 (R u45 Z3136 45) 61) 63)
  have u29 := (R u63 (R u61 (R u45 Z3140 45) 61) 63)
  have good : Claims4 f s2568235 := ⟨⟨⟨⟨⟨(R u1 Z12 1),(R u18 Z1293 18),Z3327,(R u1 Z12 1)⟩,⟨Z401,(R (R (R Z1656 u94 94) u95 95) u128 128),Z3763,Z401⟩,⟨Z618,(R u98 Z2151 98),(R Z3949 u103 103),Z618⟩,⟨(R (R Z965 u87 87) u115 115),(R u98 (R u82 Z2586 82) 98),(R (R Z4053 u29 29) u103 103),(R (R Z965 u87 87) u115 115)⟩⟩,⟨⟨(R u65 Z118 65),(R (R Z1390 u95 95) u123 123),Z3467,(R u65 Z118 65)⟩,⟨(R u65 Z452 65),(R (R (R Z1795 u97 97) u103 103) u115 115),Z3829,(R u65 Z452 65)⟩,⟨(R Z718 u94 94),(R (R Z2221 u111 111) u123 123),(R Z3975 u115 115),(R Z718 u94 94)⟩,⟨Z1021,(R u119 (R u117 Z2739 117) 119),(R Z4075 u120 120),Z1021⟩⟩,⟨⟨(R u1 Z206 1),Z1425,Z3572,(R u1 Z206 1)⟩,⟨Z539,(R (R (R Z1900 u97 97) u103 103) u109 109),Z3897,Z539⟩,⟨Z805,Z2269,(R Z4006 u115 115),Z805⟩,⟨(R (R Z1151 u31 31) u55 55),(R (R Z2960 u123 123) u125 125),(R (R Z4111 u57 57) u103 103),(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨Z314,Z1446,Z3641,Z314⟩,⟨Z559,Z2021,Z3923,Z559⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R Z2377 u109 109) u112 112),(R (R Z4028 u87 87) u115 115),(R u82 (R u65 Z859 65) 82)⟩,⟨(R (R Z1232 u87 87) u120 120),(R (R Z3096 u59 59) u64 64),(R Z4147 u57 57),(R (R Z1232 u87 87) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u82 Z1316 82),Z3337,(R u65 Z26 65)⟩,⟨Z406,(R u34 (R u1 Z1669 1) 34),Z3773,Z406⟩,⟨Z646,(R u98 Z2160 98),(R Z3957 u120 120),Z646⟩,⟨(R u18 Z981 18),(R (R Z2619 u55 55) u59 59),(R Z4058 u29 29),(R u18 Z981 18)⟩⟩,⟨⟨(R u65 Z128 65),Z1394,Z3495,(R u65 Z128 65)⟩,⟨(R Z510 u66 66),(R u34 Z1815 34),Z3842,(R Z510 u66 66)⟩,⟨Z724,Z2230,(R Z3981 u87 87),Z724⟩,⟨(R u117 Z1058 117),(R u126 (R u117 Z2787 117) 126),Z4081,(R u117 Z1058 117)⟩⟩,⟨⟨(R u65 Z232 65),Z1429,Z3579,(R u65 Z232 65)⟩,⟨Z544,(R u98 Z1942 98),Z3903,Z544⟩,⟨Z811,(R u61 (R u45 Z2282 45) 61),(R Z4012 u57 57),Z811⟩,⟨Z1182,(R (R Z2990 u57 57) u62 62),Z4117,Z1182⟩⟩,⟨⟨Z320,(R (R (R Z1497 u94 94) u95 95) u125 125),Z3686,Z320⟩,⟨Z565,(R (R (R Z2062 u103 103) u112 112) u120 120),Z3929,Z565⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R (R Z2459 u16 16) u47 47) u64 64),(R Z4034 u29 29),(R u18 (R Z900 u2 2) 18)⟩,⟨Z1262,(R (R Z3120 u123 123) u128 128),(R (R Z4154 u115 115) u120 120),Z1262⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1341,Z3397,(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨(R u1 Z423 1),(R u98 Z1736 98),Z3791,(R u1 Z423 1)⟩,⟨Z656,(R (R Z2193 u47 47) u59 59),(R Z3963 u87 87),Z656⟩,⟨(R u82 Z997 82),Z2653,(R Z4063 u29 29),(R u82 Z997 82)⟩⟩,⟨⟨Z141,Z1401,Z3536,Z141⟩,⟨Z517,(R u98 Z1836 98),Z3858,Z517⟩,⟨(R (R Z750 u31 31) u47 47),Z2240,(R Z3985 u29 29),(R (R Z750 u31 31) u47 47)⟩,⟨(R u18 Z1083 18),(R (R Z2881 u55 55) u64 64),(R Z4097 u57 57),(R u18 Z1083 18)⟩⟩,⟨⟨Z287,Z1436,Z3616,Z287⟩,⟨Z548,(R u98 Z1950 98),(R Z3912 u115 115),Z548⟩,⟨Z820,(R u61 (R u45 Z2295 45) 61),(R (R Z4018 u29 29) u87 87),Z820⟩,⟨Z1190,(R u126 Z2998 126),Z4122,Z1190⟩⟩,⟨⟨(R (R Z349 u87 87) u103 103),Z1514,Z3721,(R (R Z349 u87 87) u103 103)⟩,⟨(R Z590 u16 16),Z2093,(R Z3936 u120 120),(R Z590 u16 16)⟩,⟨(R u82 Z907 82),(R (R Z2513 u53 53) u57 57),(R Z4041 u112 112),(R u82 Z907 82)⟩,⟨Z1273,(R (R u126 (R (R Z3226 u94 94) u125 125) 126) u128 128),(R Z4163 u120 120),Z1273⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z1367 u31 31) u59 59),Z3460,(R u1 Z100 1)⟩,⟨(R u65 Z446 65),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z3817,(R u65 Z446 65)⟩,⟨Z701,Z2200,(R Z3969 u103 103),Z701⟩,⟨(R u82 Z1007 82),(R (R Z2696 u115 115) u120 120),(R Z4070 u112 112),(R u82 Z1007 82)⟩⟩,⟨⟨Z184,Z1413,Z3543,Z184⟩,⟨Z522,Z1850,Z3866,Z522⟩,⟨(R (R Z774 u95 95) u111 111),Z2253,(R Z3994 u103 103),(R (R Z774 u95 95) u111 111)⟩,⟨(R u18 Z1095 18),Z2947,(R Z4106 u103 103),(R u18 Z1095 18)⟩⟩,⟨⟨Z300,Z1440,Z3620,Z300⟩,⟨Z555,Z2011,Z3918,Z555⟩,⟨(R u18 (R u1 Z833 1) 18),(R u45 Z2331 45),(R Z4023 u87 87),(R u18 (R u1 Z833 1) 18)⟩,⟨Z1222,Z3091,(R Z4139 u112 112),Z1222⟩⟩,⟨⟨(R Z377 u16 16),(R (R (R Z1630 u16 16) u31 31) u64 64),Z3758,(R Z377 u16 16)⟩,⟨Z613,(R u34 Z2128 34),(R Z3943 u87 87),Z613⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 (R u18 Z2560 18) 34),(R Z4047 u57 57),(R u82 (R Z916 u66 66) 82)⟩,⟨Z1285,Z3318,Z1285,Z1285⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u18 Z1297 18),Z3328,(R (R u1 Z18 1) u2 2)⟩,⟨Z402,(R (R Z1657 u95 95) u128 128),Z3764,Z402⟩,⟨Z620,(R u98 Z2152 98),Z3950,Z620⟩,⟨(R (R Z966 u87 87) u115 115),(R u98 (R u82 Z2587 82) 98),(R Z4054 u29 29),(R (R Z966 u87 87) u115 115)⟩⟩,⟨⟨(R u65 Z125 65),(R Z1391 u123 123),Z3488,(R u65 Z125 65)⟩,⟨Z486,Z1799,Z3830,Z486⟩,⟨(R Z720 u94 94),(R (R Z2222 u111 111) u123 123),(R Z3977 u120 120),(R Z720 u94 94)⟩,⟨Z1023,(R (R u117 Z2751 117) u125 125),(R Z4076 u57 57),Z1023⟩⟩,⟨⟨(R u1 Z211 1),Z1426,Z3575,(R u1 Z211 1)⟩,⟨Z541,Z1905,(R Z3900 u87 87),Z541⟩,⟨Z806,(R Z2270 u112 112),(R Z4009 u120 120),Z806⟩,⟨(R (R Z1153 u31 31) u55 55),(R (R Z2961 u123 123) u125 125),(R Z4112 u103 103),(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨Z316,Z1490,Z3680,Z316⟩,⟨Z560,Z2025,(R Z3924 u29 29),Z560⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R Z2456 u47 47) u64 64),(R (R Z4030 u87 87) u120 120),(R u82 (R u65 Z862 65) 82)⟩,⟨(R (R Z1233 u87 87) u120 120),Z3113,(R Z4148 u57 57),(R (R Z1233 u87 87) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u82 Z1322 82),Z3339,(R u65 Z28 65)⟩,⟨(R u1 Z414 1),(R u34 Z1723 34),Z3784,(R u1 Z414 1)⟩,⟨Z647,(R u98 Z2161 98),(R Z3958 u57 57),Z647⟩,⟨(R u18 Z983 18),(R (R Z2620 u55 55) u59 59),(R (R Z4059 u29 29) u115 115),(R u18 Z983 18)⟩⟩,⟨⟨(R u65 Z129 65),Z1395,Z3496,(R u65 Z129 65)⟩,⟨Z512,(R u98 Z1826 98),Z3848,Z512⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),Z2233,(R Z3982 u87 87),(R (R (R Z747 u16 16) u31 31) u47 47)⟩,⟨(R u117 Z1069 117),(R u126 (R u117 Z2788 117) 126),(R Z4085 u112 112),(R u117 Z1069 117)⟩⟩,⟨⟨(R u65 Z237 65),Z1430,Z3602,(R u65 Z237 65)⟩,⟨Z545,(R u98 Z1943 98),(R Z3906 u103 103),Z545⟩,⟨Z814,(R u61 (R u45 Z2284 45) 61),Z4013,Z814⟩,⟨Z1184,(R u126 Z2992 126),(R Z4118 u115 115),Z1184⟩⟩,⟨⟨Z322,(R (R Z1498 u94 94) u125 125),Z3688,Z322⟩,⟨Z574,Z2064,(R Z3931 u112 112),Z574⟩,⟨(R u82 Z901 82),(R (R (R Z2460 u16 16) u47 47) u64 64),Z4035,(R u82 Z901 82)⟩,⟨Z1265,(R (R Z3122 u123 123) u128 128),(R (R Z4155 u57 57) u115 115),Z1265⟩⟩⟩,⟨⟨⟨Z88,(R (R Z1363 u31 31) u59 59),Z3399,Z88⟩,⟨(R u65 Z437 65),(R u98 Z1737 98),Z3810,(R u65 Z437 65)⟩,⟨Z658,(R (R Z2195 u47 47) u59 59),Z3964,Z658⟩,⟨(R u82 Z998 82),Z2655,Z4065,(R u82 Z998 82)⟩⟩,⟨⟨(R Z165 u2 2),Z1404,Z3539,(R Z165 u2 2)⟩,⟨Z518,(R u98 Z1837 98),Z3860,Z518⟩,⟨Z751,Z2241,(R Z3986 u29 29),Z751⟩,⟨(R u18 Z1087 18),(R (R Z2883 u55 55) u64 64),Z4099,(R u18 Z1087 18)⟩⟩,⟨⟨Z288,Z1437,Z3617,Z288⟩,⟨Z550,(R (R Z1979 u47 47) u55 55),(R Z3914 u120 120),Z550⟩,⟨(R Z825 u112 112),(R u61 (R u45 Z2296 45) 61),(R Z4019 u87 87),(R Z825 u112 112)⟩,⟨Z1191,(R u126 Z3003 126),(R (R Z4135 u112 112) u115 115),Z1191⟩⟩,⟨⟨(R (R Z350 u87 87) u103 103),(R (R Z1525 u29 29) u62 62),Z3722,(R (R Z350 u87 87) u103 103)⟩,⟨Z594,Z2106,(R Z3937 u57 57),Z594⟩,⟨(R u82 Z909 82),(R (R Z2538 u97 97) u115 115),Z4042,(R u82 Z909 82)⟩,⟨Z1274,(R (R u126 (R (R Z3227 u94 94) u125 125) 126) u128 128),(R Z4165 u57 57),Z1274⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1370,Z3463,(R u1 Z102 1)⟩,⟨(R u65 Z447 65),Z1746,Z3823,(R u65 Z447 65)⟩,⟨Z702,Z2211,Z3970,Z702⟩,⟨(R u82 Z1008 82),(R u119 (R u117 Z2727 117) 119),Z4071,(R u82 Z1008 82)⟩⟩,⟨⟨Z186,Z1421,Z3559,Z186⟩,⟨Z524,(R u45 Z1854 45),Z3881,Z524⟩,⟨(R (R Z775 u95 95) u111 111),Z2257,Z3995,(R (R Z775 u95 95) u111 111)⟩,⟨(R u82 Z1103 82),Z2948,(R Z4107 u103 103),(R u82 Z1103 82)⟩⟩,⟨⟨Z302,Z1441,Z3632,Z302⟩,⟨Z556,Z2016,Z3919,Z556⟩,⟨(R u18 (R u1 Z836 1) 18),(R u45 Z2333 45),(R (R Z4025 u87 87) u112 112),(R u18 (R u1 Z836 1) 18)⟩,⟨Z1225,(R (R Z3092 u59 59) u64 64),(R Z4142 u115 115),Z1225⟩⟩,⟨⟨(R Z378 u16 16),(R (R (R Z1631 u16 16) u31 31) u64 64),Z3760,(R Z378 u16 16)⟩,⟨Z615,(R u34 Z2137 34),Z3944,Z615⟩,⟨Z917,(R u34 (R u18 Z2561 18) 34),Z4048,Z917⟩,⟨Z1286,Z3321,Z1286,Z1286⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u18 Z1299 18),Z3333,(R u65 Z24 65)⟩,⟨Z404,(R u34 (R u1 Z1663 1) 34),Z3765,Z404⟩,⟨(R u45 Z622 45),(R u98 Z2154 98),(R Z3952 u112 112),(R u45 Z622 45)⟩,⟨Z970,(R (R Z2615 u55 55) u59 59),(R (R Z4056 u29 29) u112 112),Z970⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z1392 u95 95) u123 123),Z3491,(R u65 Z126 65)⟩,⟨Z497,(R u34 Z1800 34),Z3831,Z497⟩,⟨(R Z721 u94 94),Z2223,(R Z3978 u57 57),(R Z721 u94 94)⟩,⟨(R (R Z1048 u29 29) u53 53),Z2753,Z4077,(R (R Z1048 u29 29) u53 53)⟩⟩,⟨⟨(R u65 Z225 65),Z1427,Z3577,(R u65 Z225 65)⟩,⟨Z542,(R u34 Z1922 34),Z3901,Z542⟩,⟨Z808,(R Z2271 u112 112),(R Z4010 u120 120),Z808⟩,⟨(R (R Z1154 u31 31) u55 55),(R (R Z2964 u123 123) u125 125),(R Z4115 u112 112),(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨Z317,(R (R (R Z1495 u94 94) u95 95) u125 125),Z3683,Z317⟩,⟨Z562,Z2031,Z3925,Z562⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z2457 u16 16) u47 47),(R (R Z4031 u57 57) u87 87),(R u82 (R u65 Z864 65) 82)⟩,⟨Z1235,(R (R Z3118 u123 123) u128 128),Z4149,Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u82 Z1323 82),Z3359,(R u65 Z29 65)⟩,⟨(R u1 Z417 1),(R u34 (R Z1729 u2 2) 34),Z3787,(R u1 Z417 1)⟩,⟨Z650,Z2170,Z3959,Z650⟩,⟨(R u18 Z985 18),Z2647,(R (R Z4061 u29 29) u120 120),(R u18 Z985 18)⟩⟩,⟨⟨(R u65 Z130 65),Z1399,Z3517,(R u65 Z130 65)⟩,⟨Z513,(R u98 Z1827 98),Z3849,Z513⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),Z2235,Z3983,(R (R (R Z748 u16 16) u31 31) u47 47)⟩,⟨(R u18 Z1077 18),(R u126 Z2799 126),(R Z4091 u115 115),(R u18 Z1077 18)⟩⟩,⟨⟨(R u65 Z238 65),Z1432,Z3613,(R u65 Z238 65)⟩,⟨Z546,(R u98 Z1948 98),Z3907,Z546⟩,⟨Z815,(R u61 (R u45 Z2286 45) 61),Z4014,Z815⟩,⟨Z1186,Z2995,(R Z4120 u120 120),Z1186⟩⟩,⟨⟨Z328,(R (R Z1499 u95 95) u125 125),Z3716,Z328⟩,⟨Z585,(R u45 Z2065 45),Z3933,Z585⟩,⟨(R u82 Z903 82),(R (R Z2461 u16 16) u64 64),(R Z4038 u103 103),(R u82 Z903 82)⟩,⟨Z1267,(R (R u126 (R Z3224 u125 125) 126) u128 128),(R Z4156 u115 115),Z1267⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z1364 u31 31) u59 59),Z3434,(R u1 Z90 1)⟩,⟨(R u65 Z440 65),(R u98 Z1739 98),Z3813,(R u65 Z440 65)⟩,⟨(R Z666 u109 109),(R (R Z2196 u47 47) u59 59),(R Z3965 u29 29),(R Z666 u109 109)⟩,⟨(R u82 Z999 82),Z2693,(R Z4067 u103 103),(R u82 Z999 82)⟩⟩,⟨⟨Z172,Z1407,Z3540,Z172⟩,⟨Z519,(R u98 Z1839 98),Z3861,Z519⟩,⟨Z752,Z2242,Z3987,Z752⟩,⟨(R u18 Z1089 18),(R (R Z2884 u55 55) u64 64),(R Z4103 u103 103),(R u18 Z1089 18)⟩⟩,⟨⟨(R Z296 u66 66),Z1438,Z3618,(R Z296 u66 66)⟩,⟨Z551,(R (R Z1982 u47 47) u55 55),(R Z3915 u57 57),Z551⟩,⟨(R Z827 u112 112),Z2329,(R Z4020 u87 87),(R Z827 u112 112)⟩,⟨Z1192,(R u126 Z3004 126),(R (R Z4137 u112 112) u120 120),Z1192⟩⟩,⟨⟨(R (R Z351 u87 87) u103 103),Z1606,Z3724,(R (R Z351 u87 87) u103 103)⟩,⟨Z598,(R (R Z2112 u97 97) u109 109),Z3938,Z598⟩,⟨(R u82 Z910 82),(R u34 (R u18 Z2551 18) 34),(R Z4044 u115 115),(R u82 Z910 82)⟩,⟨Z1277,(R u126 (R (R Z3228 u94 94) u125 125) 126),Z1277,Z1277⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z1388 u95 95),Z3464,(R u65 Z115 65)⟩,⟨(R u65 Z449 65),Z1763,Z3826,(R u65 Z449 65)⟩,⟨Z704,(R (R Z2217 u111 111) u123 123),(R Z3972 u112 112),Z704⟩,⟨(R u82 Z1009 82),(R u119 (R u117 Z2730 117) 119),Z4072,(R u82 Z1009 82)⟩⟩,⟨⟨Z194,Z1423,Z3560,Z194⟩,⟨Z529,(R u45 Z1867 45),Z3895,Z529⟩,⟨(R (R Z776 u95 95) u111 111),Z2258,Z3996,(R (R Z776 u95 95) u111 111)⟩,⟨(R u82 Z1109 82),Z2958,(R (R Z4108 u103 103) u115 115),(R u82 Z1109 82)⟩⟩,⟨⟨Z308,Z1442,Z3635,Z308⟩,⟨Z557,Z2019,Z3921,Z557⟩,⟨(R u18 (R u1 Z838 1) 18),(R u126 Z2374 126),(R Z4026 u87 87),(R u18 (R u1 Z838 1) 18)⟩,⟨(R (R Z1230 u87 87) u120 120),(R (R Z3093 u59 59) u64 64),(R Z4145 u120 120),(R (R Z1230 u87 87) u120 120)⟩⟩,⟨⟨Z380,(R (R (R Z1654 u94 94) u95 95) u128 128),Z3761,Z380⟩,⟨Z616,(R u98 Z2145 98),(R Z3945 u29 29),Z616⟩,⟨Z935,(R u98 (R u82 Z2577 82) 98),(R Z4050 u29 29),Z935⟩,⟨Z1288,Z3324,Z1288,Z1288⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u18 Z1303 18),Z3335,(R u65 Z25 65)⟩,⟨Z405,(R u34 (R u1 Z1666 1) 34),Z3769,Z405⟩,⟨(R u45 Z633 45),(R u98 Z2157 98),(R Z3955 u115 115),(R u45 Z633 45)⟩,⟨(R u18 Z972 18),(R (R Z2616 u55 55) u59 59),(R Z4057 u29 29),(R u18 Z972 18)⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1393 u95 95) u123 123),Z3493,(R u65 Z127 65)⟩,⟨Z498,(R u34 Z1813 34),Z3832,Z498⟩,⟨(R Z723 u94 94),Z2229,Z3979,(R Z723 u94 94)⟩,⟨Z1057,(R (R Z2778 u53 53) u62 62),(R Z4079 u103 103),Z1057⟩⟩,⟨⟨(R u65 Z231 65),Z1428,Z3578,(R u65 Z231 65)⟩,⟨Z543,(R u98 Z1936 98),(R Z3902 u29 29),Z543⟩,⟨Z809,(R Z2275 u112 112),(R Z4011 u57 57),Z809⟩,⟨(R (R Z1155 u31 31) u55 55),Z2965,Z4116,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨Z319,(R (R (R Z1496 u94 94) u95 95) u125 125),Z3684,Z319⟩,⟨Z564,(R (R (R Z2061 u103 103) u112 112) u120 120),(R Z3928 u103 103),Z564⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R (R Z2458 u16 16) u47 47) u64 64),(R Z4032 u87 87),(R u82 (R u65 Z866 65) 82)⟩,⟨(R (R Z1260 u29 29) u57 57),(R (R Z3119 u123 123) u128 128),Z4150,(R (R Z1260 u29 29) u57 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u82 Z1329 82),Z3385,(R u65 Z31 65)⟩,⟨(R u1 Z420 1),(R u98 Z1735 98),Z3789,(R u1 Z420 1)⟩,⟨Z652,(R (R Z2191 u47 47) u59 59),Z3962,Z652⟩,⟨(R u18 Z986 18),Z2652,(R (R Z4062 u29 29) u57 57),(R u18 Z986 18)⟩⟩,⟨⟨Z139,Z1400,Z3524,Z139⟩,⟨Z515,(R u98 Z1829 98),Z3854,Z515⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),Z2236,Z3984,(R (R (R Z749 u16 16) u31 31) u47 47)⟩,⟨(R u18 Z1081 18),(R (R Z2880 u55 55) u64 64),(R Z4095 u120 120),(R u18 Z1081 18)⟩⟩,⟨⟨Z275,Z1433,Z3614,Z275⟩,⟨Z547,(R u98 Z1949 98),(R Z3909 u112 112),Z547⟩,⟨Z817,(R u61 (R u45 Z2293 45) 61),(R Z4017 u87 87),Z817⟩,⟨Z1187,(R u126 Z2997 126),(R Z4121 u57 57),Z1187⟩⟩,⟨⟨Z331,Z1512,Z3719,Z331⟩,⟨(R Z588 u16 16),(R u45 Z2077 45),(R Z3934 u115 115),(R Z588 u16 16)⟩,⟨(R u82 Z906 82),Z2488,Z4039,(R u82 Z906 82)⟩,⟨Z1268,(R (R u126 (R (R Z3225 u94 94) u125 125) 126) u128 128),(R (R Z4162 u57 57) u120 120),Z1268⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z1366 u31 31) u59 59),Z3439,(R u1 Z99 1)⟩,⟨(R u65 Z443 65),(R u98 Z1740 98),Z3816,(R u65 Z443 65)⟩,⟨Z671,Z2198,Z3966,Z671⟩,⟨(R u82 Z1000 82),(R (R Z2695 u115 115) u120 120),Z4068,(R u82 Z1000 82)⟩⟩,⟨⟨Z175,Z1412,Z3542,Z175⟩,⟨Z520,(R u98 Z1840 98),Z3864,Z520⟩,⟨(R (R Z773 u95 95) u111 111),Z2252,Z3988,(R (R Z773 u95 95) u111 111)⟩,⟨(R u18 Z1094 18),Z2946,(R (R Z4105 u103 103) u112 112),(R u18 Z1094 18)⟩⟩,⟨⟨(R Z298 u66 66),Z1439,Z3619,(R Z298 u66 66)⟩,⟨Z554,(R (R Z1983 u47 47) u55 55),Z3916,Z554⟩,⟨(R Z829 u112 112),(R u45 Z2330 45),(R (R Z4022 u87 87) u103 103),(R Z829 u112 112)⟩,⟨Z1202,Z3015,(R (R Z4138 u57 57) u112 112),Z1202⟩⟩,⟨⟨Z353,(R (R (R Z1629 u16 16) u31 31) u64 64),Z3756,Z353⟩,⟨Z612,(R (R Z2115 u97 97) u109 109),Z3942,Z612⟩,⟨(R u82 Z914 82),(R u34 (R u18 Z2557 18) 34),(R Z4046 u120 120),(R u82 Z914 82)⟩,⟨Z1280,Z3317,Z1280,Z1280⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z1389 u95 95) u123 123),Z3465,(R u65 Z117 65)⟩,⟨(R u65 Z450 65),Z1781,Z3828,(R u65 Z450 65)⟩,⟨Z706,(R (R Z2219 u111 111) u123 123),Z3974,Z706⟩,⟨(R u82 Z1011 82),(R u117 Z2733 117),(R Z4073 u115 115),(R u82 Z1011 82)⟩⟩,⟨⟨(R u1 Z205 1),Z1424,Z3561,(R u1 Z205 1)⟩,⟨Z531,(R u117 Z1888 117),Z3896,Z531⟩,⟨Z804,Z2265,(R Z4000 u112 112),Z804⟩,⟨(R u82 Z1115 82),(R (R Z2959 u123 123) u125 125),(R (R Z4110 u103 103) u120 120),(R u82 Z1115 82)⟩⟩,⟨⟨Z310,Z1444,Z3639,Z310⟩,⟨Z558,Z2020,(R Z3922 u87 87),Z558⟩,⟨(R u18 (R u1 Z840 1) 18),(R u126 Z2375 126),(R Z4027 u87 87),(R u18 (R u1 Z840 1) 18)⟩,⟨(R (R Z1231 u87 87) u120 120),(R (R Z3094 u59 59) u64 64),(R Z4146 u120 120),(R (R Z1231 u87 87) u120 120)⟩⟩,⟨⟨Z400,(R (R (R Z1655 u94 94) u95 95) u128 128),Z3762,Z400⟩,⟨Z617,(R u98 Z2148 98),Z3946,Z617⟩,⟨Z951,(R u98 (R u82 Z2583 82) 98),(R Z4051 u29 29),Z951⟩,⟨(R u18 Z1290 18),Z3325,(R u18 Z1290 18),(R u18 Z1290 18)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
