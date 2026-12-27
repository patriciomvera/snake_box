import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1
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
private def s2568002 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 16107044899) (lf 90119) (lf 90119)) (lf 7046832169) (lf 1504253957890424846) (lf 2039991)) (node (node (lf 43432789794827) (lf 15369683030) (lf 43432789794827) (lf 43432789794827)) (lf 96218677297294) (lf 66526426865689) (lf 3490079)) (node (lf 47832447049751) (lf 12282388647) (lf 1089997568963535010) (lf 3473751)) (node (lf 120958896783500) (lf 11953940565911115726914) (lf 110016824881924623227781164) (lf 95667175669776))) (node (node (node (lf 4764917767) (lf 126455514972206) (lf 4764917767) (lf 4764917767)) (lf 58827831894059) (lf 63227757748243) (lf 68727329366109)) (node (node (lf 26940249612303) (lf 15436914790) (lf 26940249612303) (lf 26940249612303)) (lf 132503030849681) (lf 51133398212635) (lf 3408175)) (node (lf 118208171532423) (lf 33539064487979) (lf 1612345848116297766) (lf 3342697)) (node (lf 10671538318) (lf 118210990497927) (lf 13577380161132188991536) (lf 10939990040))) (node (node (node (lf 110512261243017) (lf 133053121708086) (lf 110512261243017) (lf 110512261243017)) (lf 8633913990596238000266) (lf 7852433491) (lf 25636634718)) (node (node (lf 10403094675) (lf 131957099724906) (lf 10403094675) (lf 10403094675)) (lf 102816485367955) (lf 68725718605909) (lf 3391803)) (node (lf 32437673615379) (lf 846779546229620890) (lf 108807456308923179341512744) (lf 3359091)) (node (lf 10773348927599370633250) (lf 14564270217) (lf 16443662515) (lf 95668115193886))) (node (node (node (lf 11476885643) (lf 1876035) (lf 11476885643) (lf 11476885643)) (lf 26941189349415) (lf 48934106587159) (lf 3449251)) (node (lf 954862087250813074) (lf 12685090997) (lf 16980353237) (lf 3293509)) (node (lf 12550627467) (lf 16980091061) (lf 1630361895557480490) (lf 3375485)) (node (lf 56628540203047) (lf 6241755211) (lf 112434528969722038816768052) (lf 11678277678)))) (node (node (node (node (lf 1204359) (lf 16643981347) (lf 1204359) (lf 1204359)) (lf 15637749927) (lf 16174915729) (lf 1892567)) (node (node (lf 43433863536647) (lf 133055269191766) (lf 43433863536647) (lf 43433863536647)) (lf 3288719377) (lf 16711885015) (lf 3195173)) (node (lf 87421443301523) (lf 101717107974297) (lf 860261) (lf 3490139)) (node (lf 18144022454295) (lf 1876173) (lf 139104127639757) (lf 9664315408))) (node (node (node (lf 13355786375) (lf 136351119769646) (lf 13355786375) (lf 13355786375)) (lf 90068884478223274941366282) (lf 120410953392339) (lf 14020102025498824900668)) (node (node (lf 11879456911) (lf 16108003440) (lf 11879456911) (lf 11879456911)) (lf 1466419) (lf 12765570287955625000986) (lf 3522863)) (node (lf 1253401) (lf 1414163272303001642) (lf 15638257831) (lf 3457387)) (node (lf 2214846481) (lf 126457260597382) (lf 16175177905) (lf 10201186328))) (node (node (node (lf 1812062219) (lf 117660227125306) (lf 1812062219) (lf 1812062219)) (lf 7315234859) (lf 14564368595) (lf 8658034801)) (node (node (lf 12013723795) (lf 133057014022256) (lf 12013723795) (lf 12013723795)) (lf 133603213598867) (lf 14832853197) (lf 3277117)) (node (lf 50031738740763) (lf 4094124077) (lf 132506789404841) (lf 3539315)) (node (lf 1417385) (lf 58829979623499) (lf 16309313715) (lf 10603839518))) (node (node (node (lf 11611021453) (lf 14362001486) (lf 11611021453) (lf 11611021453)) (lf 1360113478899417126) (lf 12617996333166656897046) (lf 3383707)) (node (lf 47830433718291) (lf 16443220149) (lf 6376054863) (lf 3342663)) (node (lf 120407194820755) (lf 8657444897) (lf 129758144512202) (lf 3539325)) (node (lf 88859811120682653817520134) (lf 14832738507) (lf 139104664576213) (lf 12483584058)))) (node (node (node (node (lf 1335443) (lf 100067235512366) (lf 1335443) (lf 1335443)) (lf 12416524425) (lf 1974417) (lf 2039929)) (node (node (lf 87420906365063) (lf 15369715802) (lf 87420906365063) (lf 87420906365063)) (lf 3288670225) (lf 14564368537) (lf 3326245)) (node (lf 100615985504407) (lf 136901614280857) (lf 1908965) (lf 3162467)) (node (lf 52228882882575) (lf 47834058006599) (lf 139104127393965) (lf 15369109520))) (node (node (node (lf 11208417415) (lf 12214452278) (lf 11208417415) (lf 11208417415)) (lf 129204361732267) (lf 133605361344659) (lf 139104127525053)) (node (node (lf 1812111379) (lf 16644874360) (lf 1812111379) (lf 1812111379)) (lf 63225475784723) (lf 121510733373595) (lf 3309875)) (node (lf 119307280507029) (lf 103916399648939) (lf 66528037642343) (lf 3309933)) (node (lf 352291) (lf 7047159881) (lf 64329148555347) (lf 126454038577176))) (node (node (node (lf 5033385995) (lf 126456320278586) (lf 5033385995) (lf 5033385995)) (lf 12684992683) (lf 14832836821) (lf 3187075)) (node (node (lf 14161436819) (lf 138554706460786) (lf 14161436819) (lf 14161436819)) (lf 1482805) (lf 14832853205) (lf 3440961)) (node (lf 10404368998033136959498) (lf 8389107765) (lf 1925227) (lf 3252619)) (node (lf 1876141) (lf 58829979607051) (lf 2007157) (lf 15369224222))) (node (node (node (lf 17043571204107) (lf 15435874382) (lf 17043571204107) (lf 17043571204107)) (lf 97318524510375) (lf 119311441748119) (lf 3490073)) (node (lf 30238247673863) (lf 30239992635415) (lf 1802456) (lf 3457359)) (node (lf 120409073868947) (lf 1441222253529661472) (lf 1941613) (lf 3441023)) (node (lf 100617059360903) (lf 1941709) (lf 136905641074869) (lf 14362632278)))) (node (node (node (node (lf 1543626759) (lf 117659421818926) (lf 1543626759) (lf 1543626759)) (lf 32438747504683) (lf 63227757764691) (lf 1693423836756508760)) (node (node (lf 96217938911367) (lf 133055537627226) (lf 96217938911367) (lf 96217938911367)) (lf 97318524526737) (lf 9150562459341049888920) (lf 3162411)) (node (lf 118209782161559) (lf 1116994424628740248) (lf 57731273482279) (lf 3424615)) (node (lf 10551960965571011592206) (lf 56630151012359) (lf 9298240007367613317292) (lf 133050571571216))) (node (node (node (lf 84122371432583) (lf 15369420854) (lf 84122371432583) (lf 84122371432583)) (lf 129204361715851) (lf 1089990970819895442) (lf 139104060407996)) (node (node (lf 3422773267) (lf 131956831289446) (lf 3422773267) (lf 3422773267)) (lf 63225878437907) (lf 120960977551514) (lf 3473719)) (node (lf 7969822186296669536392) (lf 846779546229620890) (lf 66527500754985) (lf 3441009)) (node (lf 1400995) (lf 13490512009) (lf 1666395641519816754) (lf 136349643374616))) (node (node (node (lf 13624254603) (lf 136351925076026) (lf 13624254603) (lf 13624254603)) (lf 12684992653) (lf 14832803989) (lf 3285391)) (node (lf 99516071190675) (lf 12416622771) (lf 1810645) (lf 3547567)) (node (lf 12550660251) (lf 139100906021045) (lf 58830516477995) (lf 3449251)) (node (lf 30239724216359) (lf 119860459298954) (lf 68727329415221) (lf 133051511095326))) (node (node (node (lf 25840603766799) (lf 16643981390) (lf 25840603766799) (lf 25840603766799)) (lf 792729753094504590) (lf 66526426882133) (lf 3359007)) (node (lf 47830836371475) (lf 1396146124410372118) (lf 106994141352965631956762658) (lf 3342675)) (node (lf 14832328853) (lf 680003) (lf 68726792478765) (lf 83572547584016)) (node (lf 1384489) (lf 43435743043599) (lf 9298276040562678857908) (lf 15435874339))))) (node (node (node (node (node (lf 155655) (lf 16107462768) (lf 155655) (lf 155655)) (lf 11879653543) (lf 12322848423038629232654) (lf 1990887)) (node (node (lf 43433863536651) (lf 126458199326806) (lf 43433863536651) (lf 43433863536651)) (lf 1450033) (lf 66526426767385) (lf 3522847)) (node (lf 47832446984199) (lf 12282388631) (lf 1089999767986790562) (lf 3490135)) (node (lf 990895282450497676) (lf 1679561) (lf 139104396091627) (lf 100065222246416))) (node (node (node (lf 4765048839) (lf 128654538260526) (lf 4765048839) (lf 4765048839)) (lf 58827026554891) (lf 63228026183699) (lf 68727329366077)) (node (node (lf 79724190736521) (lf 15704342629) (lf 79724190736521) (lf 79724190736521)) (lf 132503030800529) (lf 52232909905947) (lf 3440943)) (node (lf 118209782210711) (lf 33539064487963) (lf 1612345848116068390) (lf 3359083)) (node (lf 87421510402190) (lf 127007083520135) (lf 1657395039200706608) (lf 95667712540696))) (node (node (node (lf 900812294115631238) (lf 136351656640566) (lf 900812294115631238) (lf 900812294115631238)) (lf 1417261) (lf 6241853525) (lf 8658067577)) (node (node (lf 12013707411) (lf 133056611369066) (lf 12013707411) (lf 12013707411)) (lf 133603213615283) (lf 68725718605901) (lf 3440955)) (node (lf 50029859659795) (lf 102816283967642) (lf 108807751456828358694338600) (lf 3391859)) (node (lf 1384611) (lf 1663051) (lf 134706483716307) (lf 100066161770526))) (node (node (node (lf 13624369291) (lf 16107044931) (lf 13624369291) (lf 13624369291)) (lf 26941189349391) (lf 48934106488855) (lf 3482023)) (node (lf 1237015) (lf 12416622741) (lf 6376087639) (lf 3342661)) (node (lf 14698111115) (lf 16980091053) (lf 130307900334283) (lf 3391869)) (node (lf 56628003266567) (lf 7315497035) (lf 112434676543674628493180980) (lf 12214255651)))) (node (node (node (node (lf 1335431) (lf 16644333688) (lf 1335431) (lf 1335431)) (lf 12416589993) (lf 1974473) (lf 1892535)) (node (node (lf 43433863667727) (lf 136353804124246) (lf 43433863667727) (lf 43433863667727)) (lf 7583703087) (lf 14564384921) (lf 3227941)) (node (lf 100615582834835) (lf 136901614297269) (lf 893029) (lf 3244381)) (node (lf 18144022454287) (lf 1876181) (lf 139104127639725) (lf 117657408552976))) (node (node (node (lf 10134610055) (lf 138550143057966) (lf 10134610055) (lf 10134610055)) (lf 90068884532266470469812234) (lf 133605361361107) (lf 14020102025498824769596)) (node (node (lf 9731940489) (lf 16241279077) (lf 9731940489) (lf 9731940489)) (lf 32439284441139) (lf 12765570287955624935450) (lf 3211569)) (node (lf 48930482233367) (lf 1414163272303001626) (lf 15504007335) (lf 3506539)) (node (lf 2214797329) (lf 1646665) (lf 16175145137) (lf 117657945423896))) (node (node (node (lf 2885804043) (lf 119859250413626) (lf 2885804043) (lf 2885804043)) (lf 4094042157) (lf 14832804051) (lf 1056889)) (node (node (lf 14161207443) (lf 136355548954736) (lf 14161207443) (lf 14161207443)) (lf 6863008549520194945170) (lf 16980353243) (lf 3350935)) (node (lf 50031738707987) (lf 8389107771) (lf 136905372803241) (lf 3277173)) (node (lf 1482921) (lf 58829979639883) (lf 16309182643) (lf 117658348077086))) (node (node (node (lf 13758505101) (lf 14630469710) (lf 13758505101) (lf 13758505101)) (lf 1360113478899417102) (lf 12617996333166656798742) (lf 3277079)) (node (lf 17044108140551) (lf 16443154581) (lf 6376054815) (lf 3342667)) (node (lf 102815008776331) (lf 175925887369248) (lf 129758144512170) (lf 3359103)) (node (lf 100617059377319) (lf 15906480331) (lf 139104664576181) (lf 639011)))) (node (node (node (node (lf 89070240874630) (lf 102266258800686) (lf 89070240874630) (lf 89070240874630)) (lf 15637881001) (lf 131955087179920) (lf 13872528070710125199448)) (node (node (lf 96216999387271) (lf 126458467762266) (lf 96216999387271) (lf 96216999387271)) (lf 7583703081) (lf 16711885001) (lf 3162407)) (node (lf 118208171548823) (lf 136901614182553) (lf 1941733) (lf 3309923)) (node (lf 10551960966121102983190) (lf 56630151028807) (lf 9298240007368016167116) (lf 126453501706256))) (node (node (node (lf 7305658333200028598407) (lf 117659958689846) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 129205167038635) (lf 1089990970954121427) (lf 139104597410012)) (node (node (lf 1812127763) (lf 16912449637) (lf 1812127763) (lf 1812127763)) (lf 32439284424723) (lf 120960977617098) (lf 3359031)) (node (lf 828746454143238280) (lf 103916399648923) (lf 62129454243913) (lf 3342701)) (node (lf 417827) (lf 7047028745) (lf 64329148555315) (lf 128653061865496))) (node (node (node (lf 5033517067) (lf 128655343566906) (lf 5033517067) (lf 5033517067)) (lf 15906218155) (lf 16443449557) (lf 3195139)) (node (node (lf 7748434236364146507923) (lf 138555109113976) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 4094074931) (lf 139103053766861) (lf 3473729)) (node (lf 10404369013426299748362) (lf 8389107757) (lf 59930565173323) (lf 3375481)) (node (lf 1876149) (lf 99739700883462732043010058) (lf 68727597867123) (lf 126454441230366))) (node (node (node (lf 43431850270731) (lf 15704342606) (lf 43431850270731) (lf 43431850270731)) (lf 97318524510351) (lf 14430134423) (lf 3244315)) (node (lf 47830433718279) (lf 170427993702438) (lf 1859683) (lf 3490127)) (node (lf 120409073868939) (lf 175930450772000) (lf 68727060930667) (lf 3473791)) (node (lf 127005875364007) (lf 1679501) (lf 139104664330421) (lf 14630469667)))) (node (node (node (node (lf 2617368583) (lf 119858445107246) (lf 2617368583) (lf 2617368583)) (lf 58827026571307) (lf 63227623530515) (lf 16712114393)) (node (node (lf 711647915559436422) (lf 136354072559706) (lf 711647915559436422) (lf 711647915559436422)) (lf 132503030849709) (lf 1794139) (lf 3309867)) (node (lf 100615985488019) (lf 1116994424628641944) (lf 57731273252903) (lf 3457383)) (node (lf 87421510402190) (lf 56630687883271) (lf 1974385) (lf 136349106503696))) (node (node (node (lf 92919001325703) (lf 126456051843126) (lf 92919001325703) (lf 92919001325703)) (lf 129205167022219) (lf 1744981) (lf 1139544861982818492)) (node (node (lf 5570256915) (lf 133056342933606) (lf 5570256915) (lf 5570256915)) (lf 92484965266054652776169490) (lf 990912328639266970) (lf 3506487)) (node (lf 972878684850667656) (lf 103366643826858) (lf 57731273269289) (lf 3457393)) (node (lf 1466531) (lf 1777865) (lf 1666395641519685682) (lf 138548666662936))) (node (node (node (lf 10403045515) (lf 138550948364346) (lf 10403045515) (lf 10403045515)) (lf 15906349229) (lf 9003002018649834406036) (lf 3293443)) (node (lf 12147957909) (lf 12685058227) (lf 16980353229) (lf 3178821)) (node (lf 14698143899) (lf 12685107373) (lf 1630362445917470794) (lf 3539321)) (node (lf 56628003282983) (lf 128656552321162) (lf 64329148440629) (lf 136350046027806))) (node (node (node (lf 43432789811215) (lf 16912449614) (lf 43432789811215) (lf 43432789811215)) (lf 96768768688294) (lf 48934106603545) (lf 3408159)) (node (lf 47832446984211) (lf 12416639155) (lf 106994141370980030466244642) (lf 3359063)) (node (lf 14832607387) (lf 811075) (lf 68727060930637) (lf 86871082516496)) (node (lf 3288670247) (lf 52232104501263) (lf 2040051) (lf 15436374118))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 16241279011) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 12416524455) (lf 1974477) (lf 1990871)) (node (node (lf 25840603750407) (lf 128657222615126) (lf 25840603750407) (lf 25840603750407)) (lf 3288719405) (lf 14564384981) (lf 3293473)) (node (lf 84022336846697872777953286) (lf 12282290327) (lf 1876069) (lf 3539287)) (node (lf 120958896734348) (lf 1745097) (lf 132507057873101) (lf 102264245534736))) (node (node (node (lf 9597689991) (lf 131953073193006) (lf 9597689991) (lf 9597689991)) (lf 58827831861259) (lf 102157552558725185994768402) (lf 68727329235005)) (node (node (lf 9731956877) (lf 15705350250) (lf 9731956877) (lf 9731956877)) (lf 797232803100295312) (lf 50033349713947) (lf 3457327)) (node (lf 7896026202252887867526) (lf 33539064422427) (lf 1612345298024710182) (lf 3391851)) (node (lf 18144022437905) (lf 126458200129735) (lf 1657395039200673840) (lf 100065759117336))) (node (node (node (lf 900812294652559497) (lf 138550679928886) (lf 900812294652559497) (lf 900812294652559497)) (lf 3288703019) (lf 7852466261) (lf 8658067569)) (node (node (lf 14161191059) (lf 136355146301546) (lf 14161191059) (lf 14161191059)) (lf 102816619585683) (lf 1567303803656110156) (lf 3506491)) (node (lf 32437673615371) (lf 1548349) (lf 108807751488355205353373736) (lf 3424627)) (node (lf 1417379) (lf 50033081294923) (lf 134706483716275) (lf 102265185058846))) (node (node (node (lf 13624500363) (lf 16241279043) (lf 13624500363) (lf 13624500363)) (lf 26941189316623) (lf 47834326425623) (lf 3514795)) (node (lf 17044108140563) (lf 16443187381) (lf 6376087631) (lf 3162439)) (node (lf 14698373275) (lf 1135011022429913260) (lf 130307900137643) (lf 3416479)) (node (lf 56628540137479) (lf 7315628109) (lf 112434676557187076642734132) (lf 12215148598)))) (node (node (node (node (lf 1204363) (lf 16912449571) (lf 1204363) (lf 1204363)) (lf 11879653513) (lf 1646737) (lf 1761463)) (node (node (lf 87420906365067) (lf 138552827412566) (lf 87420906365067) (lf 87420906365067)) (lf 62125695688721) (lf 136903762043033) (lf 3260709)) (node (lf 118207768879251) (lf 101717107875993) (lf 958565) (lf 3318163)) (node (lf 18144022421519) (lf 125358554317000) (lf 139104396091597) (lf 119856431841296))) (node (node (node (lf 11208351879) (lf 102266795671606) (lf 11208351879) (lf 11208351879)) (lf 102816082665643) (lf 133605361377491) (lf 14020102025498287898684)) (node (node (lf 11879456909) (lf 16242221170) (lf 11879456909) (lf 11879456909)) (lf 63225610018867) (lf 12765570287405265141786) (lf 3162419)) (node (lf 10330573015638421454868) (lf 1414163272302936090) (lf 1044962122311188646) (lf 3178861)) (node (lf 1297054836638023696) (lf 5973286983) (lf 132506990739632) (lf 119856968712216))) (node (node (node (lf 5033287691) (lf 12483076154) (lf 5033287691) (lf 5033287691)) (lf 7315267629) (lf 16443416787) (lf 1056881)) (node (node (lf 12013756563) (lf 138554572243056) (lf 12013756563) (lf 12013756563)) (lf 8929043885775664726162) (lf 1810651) (lf 3375425)) (node (lf 50031738707979) (lf 68723570860085) (lf 9150634525732254580904) (lf 3309941)) (node (lf 1876137) (lf 50033081278475) (lf 133605898215603) (lf 119857371365406))) (node (node (node (lf 918828891648401546) (lf 827470) (lf 918828891648401546) (lf 918828891648401546)) (lf 1360113478899384334) (lf 12617996332616565440534) (lf 3293463)) (node (lf 30238650343447) (lf 9002857885867424759956) (lf 6375989279) (lf 3359055)) (node (lf 120407194820747) (lf 175930450870320) (lf 129758144315562) (lf 3383707)) (node (lf 96218610196615) (lf 13758980237) (lf 139104933028053) (lf 1335374)))) (node (node (node (node (lf 1105927) (lf 11677491246) (lf 1105927) (lf 1105927)) (lf 8560118009301034123400) (lf 1728595) (lf 1693423836756607080)) (node (node (lf 96217938927759) (lf 128657491050586) (lf 96217938927759) (lf 96217938927759)) (lf 7583703057) (lf 14564270233) (lf 3211559)) (node (lf 100615582834823) (lf 833265998702641304) (lf 2007269) (lf 3342691)) (node (lf 10551960966121102983182) (lf 56630687948871) (lf 8855504637150434525356) (lf 128652524994576))) (node (node (node (lf 13745036271623) (lf 119858981978166) (lf 13745036271623) (lf 13745036271623)) (lf 102816082649227) (lf 981902380739747986) (lf 139104597409980)) (node (node (lf 3422740499) (lf 16913309820) (lf 3422740499) (lf 3422740499)) (lf 63225878470707) (lf 990912328639266970) (lf 3408183)) (node (lf 972861642219094152) (lf 103916399583387) (lf 62129454243881) (lf 3285391)) (node (lf 811043) (lf 1646791) (lf 64329148424243) (lf 131951596797976))) (node (node (node (lf 9597722763) (lf 131953878499386) (lf 9597722763) (lf 9597722763)) (lf 12685025453) (lf 14564368533) (lf 3227907)) (node (lf 1220629) (lf 7852171315) (lf 16980353243) (lf 3506497)) (node (lf 10671579283) (lf 11658900734477227950124) (lf 59930565173291) (lf 3408249)) (node (lf 1026919682631073954) (lf 129207314784459) (lf 66528306159669) (lf 128653464518686))) (node (node (node (lf 17043571204103) (lf 16107044942) (lf 17043571204103) (lf 17043571204103)) (lf 97318524477583) (lf 972895731106496662) (lf 3277083)) (node (lf 47832447000599) (lf 170427993702422) (lf 63229100089443) (lf 3162451)) (node (lf 8043618172539877081226) (lf 581699) (lf 62129722712109) (lf 3506559)) (node (lf 127005338427527) (lf 15906611405) (lf 9298276040563618513076) (lf 14631067738)))) (node (node (node (node (lf 4764852231) (lf 11677769774) (lf 4764852231) (lf 4764852231)) (lf 58827831877675) (lf 63228026216531) (lf 1121530463204868280)) (node (node (lf 783705509597364358) (lf 138553095848026) (lf 783705509597364358) (lf 783705509597364358)) (lf 97318524493969) (lf 52233044189267) (lf 3326251)) (node (lf 118208171532435) (lf 1116994424494424216) (lf 56631493189671) (lf 3539303)) (node (lf 10671571094) (lf 98530627489893313900199942) (lf 62129722695729) (lf 138548129792016))) (node (node (node (lf 92919001391241) (lf 128655075131446) (lf 92919001391241) (lf 92919001391241)) (lf 6862972516324592599178) (lf 5973385299) (lf 1139544861982818492)) (node (node (lf 5570453523) (lf 136354877866086) (lf 5570453523) (lf 5570453523)) (lf 92487031319405306755432466) (lf 120410617757850) (lf 3522871)) (node (lf 972878684850651272) (lf 103366643826842) (lf 66528037642313) (lf 3482023)) (node (lf 1859747) (lf 1908937) (lf 1666395090623021106) (lf 10603487262))) (node (node (node (lf 11476787339) (lf 639043) (lf 11476787339) (lf 11476787339)) (lf 15906218125) (lf 1761367) (lf 3326211)) (node (lf 14295441557) (lf 12148170901) (lf 1810637) (lf 3227973)) (node (lf 12550627475) (lf 139100906021037) (lf 1630362445917470762) (lf 3187075)) (node (lf 56628540153895) (lf 128657491845258) (lf 68727597867093) (lf 138549069316126))) (node (node (node (lf 43433863553039) (lf 119861129461846) (lf 43433863553039) (lf 43433863553039)) (lf 96768768688270) (lf 66526426882121) (lf 3440927)) (node (lf 30238650327047) (lf 12416639143) (lf 133606435250403) (lf 3408215)) (node (lf 120956615032972) (lf 630857) (lf 68727060930605) (lf 9663963152)) (node (lf 7046766631) (lf 1504253957890457670) (lf 2040039) (lf 15704342563))))) (node (node (node (node (node (lf 1138823) (lf 16241680498) (lf 1138823) (lf 1138823)) (lf 11342766217) (lf 1679505) (lf 1990839)) (node (node (lf 43432789794823) (lf 131955757547606) (lf 43432789794823) (lf 43432789794823)) (lf 3288719401) (lf 14564384969) (lf 3178789)) (node (lf 84023517438318590189256710) (lf 828762948696850582) (lf 827491) (lf 3391835)) (node (lf 1302559) (lf 1745101) (lf 132507057873069) (lf 9664225296))) (node (node (node (lf 11208302727) (lf 133052584837166) (lf 11208302727) (lf 11208302727)) (lf 90067113590792198824411146) (lf 102158438020455122562727954) (lf 14020102025498824900700)) (node (node (lf 9731956873) (lf 16107044965) (lf 9731956873) (lf 9731956873)) (lf 1080961228892078224) (lf 12765570287955625001034) (lf 3506479)) (node (lf 7896026205551422750854) (lf 32439015923739) (lf 128108608643239) (lf 3441003)) (node (lf 2214846489) (lf 117661167575174) (lf 16175177961) (lf 102264782405656))) (node (node (node (lf 1138699) (lf 12482887738) (lf 1138699) (lf 1138699)) (lf 4094009387) (lf 7852499029) (lf 1056893)) (node (node (lf 10403111059) (lf 138554169589866) (lf 10403111059) (lf 10403111059)) (lf 133603213631667) (lf 14832853205) (lf 3522875)) (node (lf 50029859659787) (lf 4094124085) (lf 132506789404873) (lf 3506547)) (node (lf 1482915) (lf 58829174317131) (lf 16309313747) (lf 10603749406))) (node (node (node (lf 9731940491) (lf 16643981379) (lf 9731940491) (lf 9731940491)) (lf 25841409253391) (lf 12617996333166656897094) (lf 3547567)) (node (lf 30238247673875) (lf 12685058197) (lf 6376087583) (lf 3211591)) (node (lf 102815008776339) (lf 4094042145) (lf 129207851638955) (lf 3473789)) (node (lf 88859811084653856798556166) (lf 1679563) (lf 139104933028083) (lf 12482723875)))) (node (node (node (node (lf 1335435) (lf 16912769148) (lf 1335435) (lf 1335435)) (lf 15637815465) (lf 16174882961) (lf 1117025763931635894)) (node (node (lf 96216999387275) (lf 14630559834) (lf 96216999387275) (lf 96216999387275)) (lf 7583703085) (lf 16711885013) (lf 3309861)) (node (lf 87421443301511) (lf 136901614297257) (lf 1876195) (lf 3514795)) (node (lf 17044242358287) (lf 1630279) (lf 139104396091565) (lf 9664503824))) (node (node (node (lf 13355835527) (lf 12214362166) (lf 13355835527) (lf 13355835527)) (lf 96218878664843) (lf 120410953375891) (lf 139104664395965)) (node (node (lf 1204243) (lf 16643981413) (lf 1204243) (lf 1204243)) (lf 63225878454323) (lf 121510733439131) (lf 3277107)) (node (lf 10330573015638421454856) (lf 1414162721943142426) (lf 1908841) (lf 3244397)) (node (lf 319523) (lf 7047028807) (lf 1990771) (lf 15369175064))) (node (node (node (lf 2885902347) (lf 15369453626) (lf 2885902347) (lf 2885902347)) (lf 11879686315) (lf 14295916693) (lf 3162371)) (node (node (lf 14161240211) (lf 136355683172466) (lf 14161240211) (lf 14161240211)) (lf 8929061900174174208146) (lf 139103053766869) (lf 3408193)) (node (lf 10404224882845061103626) (lf 68723570860077) (lf 9150666052578913616040) (lf 3342709)) (node (lf 1482925) (lf 58829174300683) (lf 1099011914909499570) (lf 10604027934))) (node (node (node (lf 1171471) (lf 1876046) (lf 1171471) (lf 1171471)) (lf 1360112928808026126) (lf 14564384979) (lf 3424537)) (node (lf 47830836387863) (lf 1499191) (lf 1810649) (lf 3440975)) (node (lf 120409073901723) (lf 175930450870304) (lf 129207784521898) (lf 3408255)) (node (lf 127005338443943) (lf 1810637) (lf 139104933028021) (lf 14362001443)))) (node (node (node (node (lf 1006706695) (lf 11677581358) (lf 1006706695) (lf 1006706695)) (lf 1400875) (lf 50033618231379) (lf 1693423836756607064)) (node (node (lf 96217938911371) (lf 131956025983066) (lf 96217938911371) (lf 96217938911371)) (lf 91882494582086001678942224) (lf 16711884953) (lf 3309863)) (node (lf 118207768879239) (lf 1116994424628740264) (lf 1892455) (lf 3359079)) (node (lf 10551960966121102950414) (lf 47834057990151) (lf 9298226494919463764140) (lf 131951059927056))) (node (node (node (lf 22541666230281) (lf 12214640694) (lf 22541666230281) (lf 22541666230281)) (lf 129205167055019) (lf 1089988771796639890) (lf 139104597278908)) (node (node (lf 5570224147) (lf 128658296356966) (lf 5570224147) (lf 5570224147)) (lf 63225610002451) (lf 120960977617050) (lf 3424567)) (node (lf 972878684850667668) (lf 102816351084699) (lf 66527500755017) (lf 3375473)) (node (lf 1368227) (lf 14564270279) (lf 1666395641519816786) (lf 133051108442136))) (node (node (node (lf 10403029131) (lf 133053390143546) (lf 10403029131) (lf 10403029131)) (lf 15906250925) (lf 16443482325) (lf 3260675)) (node (lf 10268876947) (lf 4094074901) (lf 16980353237) (lf 3522881)) (node (lf 10671579275) (lf 12685107381) (lf 59930564976683) (lf 3424633)) (node (lf 1368103) (lf 129207314768011) (lf 68727329415253) (lf 131951999451166))) (node (node (node (lf 43431850270727) (lf 16241279054) (lf 43431850270727) (lf 43431850270727)) (lf 96218744414351) (lf 1777753) (lf 3293467)) (node (lf 30238650327059) (lf 170427993604118) (lf 106993846205060452603936802) (lf 3293523)) (node (lf 12684845205) (lf 614467) (lf 68726792478797) (lf 3539327)) (node (lf 8486322021408760414342) (lf 15906480269) (lf 9150688575524852891828) (lf 1876003)))) (node (node (node (node (lf 2617434119) (lf 15369355310) (lf 2617434119) (lf 2617434119)) (lf 32438747488267) (lf 50033618214931) (lf 2072701)) (node (node (lf 1187857) (lf 15435874405) (lf 1187857) (lf 1187857)) (lf 132503030849705) (lf 51133398278219) (lf 3359023)) (node (lf 100615985488007) (lf 1531963) (lf 1612345848116297798) (lf 3178857)) (node (lf 10671571086) (lf 98531217821732469624815622) (lf 1657395039200706664) (lf 86871619387416))) (node (node (node (lf 110511187435657) (lf 131953610063926) (lf 110511187435657) (lf 110511187435657)) (lf 8633859947400709554314) (lf 6241820755) (lf 1056863)) (node (node (lf 10134659219) (lf 138553901154406) (lf 10134659219) (lf 10134659219)) (lf 102816619602099) (lf 1810525) (lf 3359035)) (node (lf 1269787) (lf 103366643761306) (lf 66528037642281) (lf 3539313)) (node (lf 368681) (lf 1646729) (lf 16443662547) (lf 10940039198))) (node (node (node (lf 13624270987) (lf 14362001475) (lf 13624270987) (lf 13624270987)) (lf 1433647) (lf 48934106587207) (lf 3350935)) (node (lf 14295670933) (lf 16443154611) (lf 2072797) (lf 3260741)) (node (lf 14698111123) (lf 16980091067) (lf 1630362445917274154) (lf 3219847)) (node (lf 30239724199943) (lf 1679437) (lf 68727597867061) (lf 11677319203))) (node (node (node (lf 25840603750411) (lf 14362124374) (lf 25840603750411) (lf 25840603750411)) (lf 96768768655502) (lf 66526426882073) (lf 3473695)) (node (lf 47830836371463) (lf 100617327796375) (lf 1053968771944571042) (lf 3424599)) (node (lf 120958896783508) (lf 696397) (lf 110016382146554406048989228) (lf 10939924496)) (node (lf 3288670217) (lf 1504253957890457614) (lf 2040023) (lf 15704809578))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x235614a828b0f01 0x235e0d781b50a41 0x169246cc3bb0719 0x1db438b48db91aa) (w 0x19e63b686788e2f 0x1d6435148dd8d9a 0x23863b686cc91bf 0x64a471c8dd06e1)) (q (w 0x199c36b48e58292 0xdcc33286d48daf 0x4fc19e46d58d02 0x23a63ac875691cf) (w 0x1d6439c48eb8da2 0xa541b947398eae 0x23b63b6869e8eaf 0x184a477c2950b49))) (q (q (w 0x52442848f18a62 0x1dd432048f39126 0x23de340866511eb 0x1dac32048f9832e) (w 0x23f63a988fb8cd2 0x1afa47fc7170ea5 0x1c3434746bf8eda 0x24061c081c10dc2)) (q (w 0x1c6a481c8fd0c2d 0x241e29289058cc6 0x185247ec8fd11e1 0x238434f49098ea6) (w 0x242e1f388d88d3f 0x1dac486c76d0e6d 0x243e29886410b4a 0xa02341c6670d05)))) (q (q (q (w 0x7841344911846e 0x245614583729227 0x1dda48bc155033d 0x1f1248cc6410cce) (w 0x65248dc7c1046e 0x14c446d491d8292 0x247e110826a91b7 0x24860dd82c90025)) (q (w 0x68a356c75d0d59 0xd2c1b649238246 0xa2c134869f124b 0x177c1a68628924f) (w 0x17c2b649298c86 0xd14473492b84fa 0x24b635f86cc91cf 0x12dc27884491215))) (q (q (w 0x1d4436e492f8972 0x131626283810e16 0x65a385c5830ad1 0xcf246ec37111ba) (w 0x44c0d0493186be 0x24d6089819c9267 0x67408881131065 0x24e63f88012926f)) (q (w 0x44c09a493b812e 0xc34099493d8916 0x250639e86f0927f 0x1a9c4a1c70f0de5) (w 0x251633086b68d4f 0x251e3b187650d9d 0x4a4a4c4e30f99 0x1b124a5c15f02c6))))) (q (q (q (q (w 0x1d9436046c58cca 0x1b163628708929b 0x252e3f4894b1095 0x5843fac7f50025) (w 0x252e4a5816502ba 0x4a4a7c80f0025 0x5540ab87e98fd2 0x254e3b8864092a3)) (q (w 0xe3248cc9190d79 0x21f24aac4db09ae 0x21a24abc4e509d2 0x1a924acc4e309ca) (w 0x1b4c136895b8cc6 0x1f24275886892bb 0x13b427487ca92bf 0x5b4009495f92be))) (q (q (w 0x1fc443e896182d2 0x1aca4b1c4e509d2 0x23ac30b49658eda 0x25a64b286cc92cf) (w 0x199435d496b85ee 0x25be34082f712db 0x25c628985150c65 0x25ce26584b31216)) (q (w 0x19f44bac7590dfd 0x1bea4bcc46b12ef 0x25ee3a986fb8eda 0x1cfa4bec9450cf9) (w 0x4a4bfc5a50cce 0x1cf43b947e58fca 0x1a9632086a51303 0x199c354498384da)))) (q (q (q (w 0x261e4ba86ee930b 0x1d8a4c4c4d30719 0x1994340498b8eca 0xaf432c86ae8ccb) (w 0x1fc40ea46598d1a 0x145431a46819102 0x203c0ea47f18a26 0x197c348480f916a)) (q (w 0x25c0cf465f8382 0x2636084819c8d23 0x59c3fa498f82ce 0x9ea4c8c16f02d6) (w 0x25c0d14993846e 0x8dc2b6499582d6 0x26664a686b4932f 0x1db4376499b8656))) (q (q (w 0x267e2058954933b 0x1bf44d0c7650e0d 0x269632187dc9347 0x1f443ee899f0fad) (w 0x26a638c8522934f 0x19fa4d5c64b1115 0x19844d4467f9282 0x237e46f86b69353)) (q (w 0x26b63e084eb1031 0x1f2a4bcc979032d 0x139c43e49499292 0x224a4a4c94909d6) (w 0x26c645d89af883a 0x19041b888e10ed5 0x26ce298852291c3 0x26d63ed84ed10f1)))))) (q (q (q (q (q (w 0x4a36ac6d5032d 0x1fb400949b78fc2 0x26e627a87d48fdb 0x8d413e49bb8fb2) (w 0x16b41de854c937b 0x1dd63878774937f 0x1c8a4e0c6630e75 0x1ce430c47238eda)) (q (w 0x72c18c49c38b3e 0xa241b943198636 0x27162aa86288637 0x1b0c3a2c7590e89) (w 0x1d063b687408d87 0x84c2d683f10b2d 0xfa41ed49c7839a 0xdba4e4c4b7097a))) (q (q (w 0x1ad24a3c62b128e 0x18624e5c7430eca 0x181446449cd8ea6 0x144c2cb49cf910e) (w 0x182430288ba8b2f 0x220c301888893a3 0x14c44e149d193a2 0xcf24e1c63f0ae6)) (q (w 0x1d524e9c2d905c2 0x1d5630a86271316 0x8fa4eac8df04dd 0x275e19e834304a2) (w 0x1a1c4ecc75d0c9d 0x88c4edc1c1000a 0x14bc30a49dd8436 0x27862e987da93bf)))) (q (q (q (w 0x27223a1c7650e85 0x272c17a49e3885e 0x17f444549cb8b72 0x274444688830ba6) (w 0x279e366831a93cb 0x27a645e86091115 0x27a42fe85ff1105 0x27864f087dc93d3)) (q (w 0x27ae2fd85ff1111 0x27ac46786051115 0x27be303888893db 0x181442049f19066) (w 0xdc24f8c9f10c1a 0x124f9c26b0d3e 0x2742327c6510c9e 0x174c2dd4651856a))) (q (q (w 0xca44cc82f893eb 0x27e6127824093ef 0x27ee36087650d41 0x27e614089f904fd) (w 0x27f60db81b90501 0x24b419649f993f2 0x280615a832e93ff 0x18aa333c6670d8d)) (q (w 0x17fc43c46c78ba6 0x1492502c8691407 0x143c2804a0783c2 0xd2c3144a09837a) (w 0x184031856e9417 0x283e2b8856a941b 0x15ba508c2170659 0x2732509c05d00be))))) (q (q (q (q (w 0x14c430c4a158a62 0x28662c1856a942f 0x1694376c90d0dd9 0x286e33186d2921b) (w 0x9f250ec5d10c65 0x286c39d4a1f846e 0x18da510c3731437 0x28962e88a23868a)) (q (w 0x18ca513c6cd06e5 0x17fc4194a298b06 0x17ec2804a2b8c02 0x182c2804a2d8bfa) (w 0x133c4c44a2f8c0e 0x28c6065819c9313 0xbd2519c4530bed 0x28de1b78a3592d2))) (q (q (w 0x16dc50ec5711439 0x28ee0b884b69473 0x18ca394c73d0e51 0x9f251ec63905d2) (w 0x9f251fc25304ae 0x18e4520c25104aa 0x80c13e4a3f947e 0x80c01881f69487)) (q (w 0xa02522c27d0502 0xcaa523c9f900c2 0x27f44db4a49856a 0x1d943924a4b8026) (w 0x133c21584b28e4b 0x293e2268436949b 0x29464f484f513d9 0xca2529c5710c71)))) (q (q (q (w 0x5bc1a14a558cce 0x296622b863894af 0x109436d875d0de9 0x174c43d46f58702) (w 0x205c04c87ec94b7 0x67402d886b02d2 0x6e44eb4a5d8342 0x18fc3ab49d78686)) (q (w 0x2094144879694bf 0x298e12f828b14c3 0x285a530c8d514c1 0x15cc3164a658c7e) (w 0x29a62b985a294cf 0xe32535c7590e31 0x11441c64a6d8992 0x29c626484b294df))) (q (q (w 0x1682539c1cf054d 0x155613485210aaa 0xe3253ac4530719 0x9a253bc485090e) (w 0x124c1c648df91be 0x29ee53b847494f3 0x185a536c4c714d9 0x29fe2e98a7d88fe)) (q (w 0x156a540c99905e9 0x259439b4a399472 0x1a8c38d85549507 0x19a433086630e6e) (w 0xbdc35986b70d72 0xa340f0863f0a62 0x19862e886148aab 0x12f2331c2390501))))))) (q (q (q (q (q (q (w 0x1ca42af466987ae 0x1ade4ad826a8d67 0x4a354c97f0d51 0x139444847a18f42) (w 0xad4540497f90de 0x1cdc2d14a019402 0x144ec86da9503 0xacc4ed46db8702)) (q (w 0xba42fc49d98556 0x139444d45f98c5e 0x112c278462f90f2 0x70e0e18012950b) (w 0x2a1e3fa84e50fd9 0x67a544c40b0719 0x13944184a8b811a 0x13943d64a8d906a))) (q (q (w 0xfbc2784a8f8f52 0xe0c1c384991523 0x21ac27188689527 0x13a4437495792ae) (w 0x13a449c4a959102 0xb1c1a14a978fda 0x2a6e1dd84f09533 0x1e2254ec4530c65)) (q (w 0x206254fc78b09d2 0x21d2550c81709d2 0x206a551c88709d2 0x13fa552c81909c6) (w 0x132c31b44ff8a1e 0x196632c81c0954f 0x2aa625e83e9096d 0x2aae27580ef0325)))) (q (q (q (w 0x240a33dc7650cf5 0x26843b74aad8ba6 0x2ac632084a7155f 0x140201bc037025d) (w 0x1b6a280c6050c12 0x18ca559c3c5079a 0x18c1ed4ab584b6 0x65a031c4b70966)) (q (w 0xdba55bc2f512fa 0x16f24b3c64b12ce 0x156a55cc561064e 0xd2c4224abb8ae6) (w 0x239433d8706957b 0x1b6a33dc1490956 0xe3220bc41f082e 0x29e2383c4950922))) (q (q (w 0x10145444a79891e 0xb7c174833a9513 0x290e5218280957f 0x10a560c76f0c81) (w 0x16242b44ac38422 0x2b1e0ad819e958b 0x1c0a48cc91905e9 0x2b2617a896d92da)) (q (w 0x1cf4565c7730c81 0x100c567c6f1159b 0x2b4e47b819295a3 0x64c56ac97d05e9) (w 0x2b662c1882a95af 0x209256dc07b11f1 0x2b66324864315b2 0x2b762348977032d))))) (q (q (q (q (w 0x1dd632087750e05 0x23dc4724adf88d6 0x2484129823c95c3 0x2b963b28ac095c7) (w 0x2ba63138ae78ec6 0x1d8e3b187650edd 0x612371c6e30701 0x260438d476584ba)) (q (w 0x2094298851f0c82 0x147c47f86188e37 0x1dbe41088250a62 0x17242b7805d15c5) (w 0x1cee566873a91ff 0x209429889818b3e 0x2b8e3878702959b 0x18b256fc10115bd))) (q (q (w 0x24823b1c6410ec6 0x115c2784aeb8476 0x3411e4aed88a6 0x18dc16d83310596) (w 0x15bc129859912aa 0x13cc3b74aef8b9e 0xe1c40f87e115de 0x8f4506819e8edf)) (q (w 0x173c2b788ff15d6 0x14dc55983fc91ff 0x1c6407d81030a3e 0x1bcc381875908d6) (w 0x23d4320870f0ee2 0x10ec40e87df102a 0x1bce27984e5072a 0x161c56f87c111fe)))) (q (q (q (w 0xe542728aed0ede 0x181440c85fb1052 0x2044410881b102e 0x1dda381c7e10c0e) (w 0x1dbe320832f0cce 0x23fe23b84d909e1 0x131c25947038e06 0x167a381c70315d7)) (q (w 0x1b6435e47398e72 0x1b6602f819e8d7b 0xff2577c0f51231 0x1bc440b8af1872a) (w 0xf0c32087730e7a 0x2bd64aa84f095e7 0x1c0c4108aa515e5 0x1f02381c6051032))) (q (q (w 0x25863f0896115be 0x2584579c47709e1 0x2a8440c84d1096e 0x20643818817072a) (w 0x208430386051022 0x20842b88acc89a3 0x181455285fb1052 0x2586071819c8e07)) (q (w 0x15bc15483371232 0x1bcc30388110b9e 0x2b7c3e085fb1052 0x20643038811072a) (w 0x1bcc2b74acd8c0a 0x161c40b8acd047a 0x1c41087e10e06 0x20a440c86071022)))))) (q (q (q (q (q (w 0x206c2688aed0bf6 0x1bce47f8605154a 0x1bca381c76d1399 0x1344003838707b2) (w 0x11aa3b6caeb0de7 0x5bc3e081011592 0x1e8a47fc2a91022 0xb74577845b0922)) (q (w 0x12dc57988ff0596 0x2a841548395098e 0x1db42b185cf102e 0x204440c8aed0de6) (w 0x134400486070c0a 0x116e30187e11042 0x116c56c85fb1051 0x1904381876a88b7))) (q (q (w 0x116c1f8838c89a3 0x4040c9445b903e 0x1c0e298851e8de7 0x1b0236ec6dd0701) (w 0x1dae19686c195ca 0xfc41c684491509 0x18ca22dc45b103e 0x191441589550bce)) (q (w 0x3ec236476d903e 0x29c23f0c4171566 0x38c0d048ff87aa 0x1d6437f846b139b) (w 0x1bc4200806f0ee2 0x29c61ca87730e7a 0x1512370c6e10701 0x7f628f852503fa)))) (q (q (q (w 0x12f2384c70f0e11 0x40417a4a8582e6 0x2b6647e8824959b 0x208238dc71b1041) (w 0x1b041954ad995b2 0x15a403283d88d83 0x135c3194ae58ad6 0x20ac576c5e915d7)) (q (w 0x13cc38d4af78c86 0x2bee09f84a895f3 0x7941e683c50fc1 0x147c29283fd0a6e) (w 0x1cf437f87190de2 0x19043b887730eb2 0x205424d8ae509e6 0x181c408881d0fbe))) (q (q (w 0x10ec1c385fb1052 0x181440c8817072a 0xf0c56783fc8de3 0x1bc440d84c70966) (w 0x20644108817072a 0x12a2378c45b0c0a 0x15a237fc641155e 0xe5457983e915f2)) (q (w 0x1f0238cc821102e 0xe543208adf14e2 0x2554319473d9042 0x204438c873c8ee3) (w 0x181c22d8a89102e 0x17ec41486051032 0x1bc640f86f1071a 0x1bc238cc3950e35))))) (q (q (q (q (w 0x2092378c6051542 0x1bc43248af71512 0x116c40f85fb1052 0x1ec0ca46f18c06) (w 0x1db432488288e37 0x13fe0de84fe8e7b 0x17da167c1bb059d 0x6f428145f78a2a)) (q (w 0xb360dd82cc8a07 0x90211ec1b90479 0x6e411f42418372 0x7de0db81f6847f) (w 0xb2a2fac5150be9 0x144c2ca42cb8376 0x153e288854e8b2b 0x164a2ccc5130b31))) (q (q (w 0x14442a645938a26 0x1db628a8a328a9b 0x28ba3b9c1bd1459 0x115c2fc47e1837a) (w 0x14060de85008bf3 0x23c2114c1b10451 0x14242a048f18c92 0x178e28685e28a83)) (q (w 0xf4a1cfc375073d 0x6c411543d386ee 0x150e28485428457 0x17922a2c5090a89) (w 0x14342f045e58a1a 0xaf60d982bc8bc3 0x160215dc1b30575 0x142c2bf45818a16)))) (q (q (q (w 0x109e1bc84268aff 0x89a212c3790849 0x6bc0f442278362 0x79e0d781e683d3) (w 0x13e21cec3750739 0x6d427b44f9836a 0x13ee0da84fa89ef 0x198a472c4e711c9)) (q (w 0x27f45224663812e 0x249e326892693fb 0x2aca4eec1b113b9 0xde420b4a2d86ee) (w 0x196e32d8004882f 0x1232ec65d0009 0x195400246538ca6 0x1632b80048cab))) (q (q (w 0x70232bc6870381 0x1a2c0e046878d12 0x1a2e34681c08d13 0xe020e0c68f0381) (w 0x1ddc32043818dbe 0x19be3ac866e8c83 0x1c42338c70f0ce1 0x1d74372468d8eba)) (q (w 0x1a4e3ae86928d1f 0x194a34cc75d0d31 0x1d7c34346538ebe 0x19563a886548d0f) (w 0x1b72344c7510d11 0x1cd400246dd8ea2 0x1a2e39a868a800b 0x19b21c0c7350701)))))))) (q (q (q (q (q (q (q (w 0x1c3433b466d8e1a 0x1a1638686848cef 0x196a36fc70d0ded 0x1c34370465b8e1a) (w 0x1a76365869c8dc3 0x4a32ec6cb0cb9 0x71c00941b7836e 0x6f60de8012838f)) (q (w 0x4a0dcc1b90025 0x71400941bb8376 0x1b2e3df8012838b 0x4a372c7fb0025) (w 0x200c00946f7900e 0x1c3e40580128e1b 0x4a388c7ff0025 0x2c0ea40138efe))) (q (q (w 0x3e00781d48017 0x13e2008c01103a9 0xdec27b41d586f6 0x13e61bd84fa89ef) (w 0x13da0eac50703a9 0x141c27c44f78a0e 0x13ee287850289f3 0x2492281c5150bf1)) (q (w 0x13ac37945f98c8e 0x19ee273867a8de7 0x2b9239ac64911b5 0x207c1c6842b0b8e) (w 0x1b823a8c6f108b6 0x20aa3acc47d08f2 0x63c201475d8c8e 0x25d44a084ad08da)))) (q (q (q (w 0x2b044a98acb1342 0x171c1f385688ebf 0x116e378845b0ea2 0x2bc2378c64b1051) (w 0x1dde40b87518796 0x15c42b987711055 0x208c40f85310b3e 0x23ec484477f88b6)) (q (w 0x3c00581ba8f7f 0x10143bf88248ff7 0x14dc29c89008eff 0x200e01581248fff) (w 0x1b32403c061047d 0x239c254480b91f6 0x1cec2d148db8c56 0x2496192855e91cf))) (q (q (w 0x1ac2517ca1b0b45 0x25ec23446b18cb6 0x1cf44124a338c2e 0x208a39ec3f1080a) (w 0x206c40c845b0eee 0x2b2c4a08605154a 0x1dde3028aa51042 0x29162fd88290c96)) (q (w 0x131c215845b00c5 0x116e522881f071a 0x116a522c9870805 0x1cec3bf473d8e7a) (w 0xf9c2598aa10b7e 0x13242fd88290c0a 0x208422d873d0eee 0x100c33f819488b7))))) (q (q (q (q (w 0x1cee4d184ac8cff 0x2b2a39ec13f033d 0x208c4128abb0e52 0x1dfe12d85948eef) (w 0x197a4d1caeb0c6e 0xe4436d4a7186a6 0x1540be4aa1872e 0xdca557c157033e)) (q (w 0xb9c0704ab39016 0x6740be8181017e 0x2bae32e871495bf 0x8fa567cacf07fd) (w 0x23ac30c4af180ba 0x197437c4af786e6 0x4400589b695f3 0x1bc0d049b7801e))) (q (q (w 0x20942b9876295fb 0x15cc47347639046 0xd2c0b2881291cf 0x56c3e04aff86de) (w 0x2bfe57f8b01834e 0x4fc581c415096d 0x2c1e1f384b2960b 0x100222dc60308b5)) (q (w 0xe3203bc0770732 0x2c2e40f8b0989b2 0xdba519c0f51465 0x154c3134b0d9016) (w 0x154e4c584a70b6e 0x2b5a587c44d0c6d 0xd7c31b4ad7856a 0x2c4e12985989623)))) (q (q (q (w 0x2c2c2784b158ade 0x2c6601681b6962f 0x193c1ff80490959 0x3a40798657145a) (w 0xa3c149853d102e 0x17541b6859f08d2 0x1cdc4d0894315c6 0x2b0447a89030d9a)) (q (w 0x1f7c40a881d11f6 0x18cc1a28571083a 0x204258dc82b0c6e 0x2b665198ad90c16) (w 0x10ec56c85d31635 0x11dc41288291616 0x107424887a308a6 0xe3458b84851032))) (q (q (w 0x2b6622d8827103e 0x2c6e31b83451619 0xe5c58ec3911459 0x3bc0d28adc963f) (w 0x2c6c4154add88fe 0x10443c081ab155a 0x11dc24884530f46 0x2c2c40f838d162e)) (q (w 0x2b6422d88271052 0x2c6e2c18ae495b3 0x1d4c1b78a250c2d 0x1bee38286fb0dae) (w 0x1cc62bf86e10e61 0x1c02575caeb09ed 0x13d4233855b0e52 0x2c8620e83cb072a)))))) (q (q (q (q (q (w 0x12e2591c0910341 0x202c57f4b2582de 0x23de47b871a95ff 0x2a9c1a28b011619) (w 0x1e8c25b8aff1056 0x2c5c224849108a6 0x207c1c68ad91036 0x56c25b4ad99616)) (q (w 0x12142248aa5135a 0x207c1c68ad909e2 0x1bc4e649ad9616 0x15f42bd8900939b) (w 0x26b42478b168afb 0x12da480c81f071a 0x4fc25c4aa5827e 0x17b43194ad98786))) (q (q (w 0x2c0624784f095ff 0x2382585c5870b59 0x286c2d24b178696 0xba431c4b2786e6) (w 0xba617485f69653 0xcf2595ca911201 0x5f2596c13f0552 0x382597c19d0262)) (q (w 0x2cc60c281810182 0x240a558c3cb1561 0x209c599c5d308ee 0x18e259ac82908b6) (w 0xfc4174c63305d2 0x116c59a882b09b6 0x2cae5958901070e 0xe7a4dbc81f136d)))) (q (q (q (w 0x13d42ad439f803a 0x15c42c188230796 0x2cde4aa8638966b 0x2ce609f806f0335) (w 0x2a7259dc65f0e65 0x2cf61748a9d88a2 0x189a59fc53f0c29 0x1cbc2bf4b418ae6)) (q (w 0x2d0e1de85ac8aff 0xe7e1ff839f07f9 0xe5c23580190805 0x2d1e27e8568968b) (w 0x18a5a4c6031041 0xff25a5c5830b1a 0x6432e4b4d87c2 0x1be420083fd009a))) (q (q (w 0x119c23580b7084e 0x2d461f583da969f 0x15a25a9c71309ed 0x156a5aac58507aa) (w 0x1c825abc3e507c2 0x174c5a04b598cbe 0x2d6e0b7819c9683 0x2d761a1835d047d)) (q (w 0xcfc5afc2db0599 0xcfa5b1c34316c3 0x2d9e11d8b6582c2 0x2da625c80cf086d) (w 0xe1c26483d511fe 0xe1440f8a8896d7 0x2dbe556882896db 0x197c2bd834f0c51))))) (q (q (q (q (w 0xabc38987150eb2 0x117c2db85bb09ee 0x20741fe8b3f072a 0xd3e2e987df102a) (w 0x23a44c5894316de 0x254c56088f50e8a 0x12cc1e18b6d104a 0x26b42a888291032)) (q (w 0x250c1a78902967f 0x23d43a288e91316 0x2db441289531582 0x10dc06784b90786) (w 0x26b41c284cd167e 0x209c2e9881916d6 0xd3e2a888291056 0x2caa59fc4051201))) (q (q (w 0xc8c3154b6f9536 0x26844c585bb0952 0x12fc4a98ac10e8a 0xd3c40d841d16de) (w 0x20ac41385d31032 0xe1c544434f9052 0x2db44d644a9903e 0x15cc50544a98952)) (q (w 0x209c2e984a9104a 0x208c560898b1052 0xd3e409882b069e 0x116a254c2930bf1) (w 0x2db422d49ad9536 0x20825b7c34f1417 0x13344d647198e32 0x7ec32f49ad869e)))) (q (q (q (w 0x166449485a10486 0x148c38a8ae50ae2 0xe5429884f309f2 0x154430188210e32) (w 0x20ac41487df103a 0xe0c2d788131032 0x29ac4d6834f08b6 0x2704560898b12a6)) (q (w 0x1c665b788251596 0xf2c2b989250955 0x20ac38c88230ec6 0x26844d6881b1026) (w 0x2dbc4128ac10e4a 0x1c6425f8a9a8e33 0x2cfa1a7c34f08b6 0x3fc516471996da))) (q (q (w 0x204e1ca84668ec7 0x236a492c4cd1535 0x16ec1548a9b097e 0x2cac492881b083a) (w 0x254c3a2834f1032 0x174c560898b1342 0xd3e414882b104e 0x20a420687351691)) (q (w 0x209456589c10e6b 0xd3e1a7871908b6 0x17742be829306d9 0x18ae316862b0bbe) (w 0x13c246dc57b0b3d 0x13c2492ca89090a 0x20a441588271666 0x2caa4d6c4cd1253))))))) (q (q (q (q (q (q (w 0x28245724b2b8816 0x208c2b884dd0c12 0x2b044c58b410c4e 0x24a425f8b2b104a) (w 0x20a441385d3135a 0xd3c302834f1056 0xfc41c382e8869f 0xd3c26f8a9b1202)) (q (w 0x24a61ed84b8869f 0x18c21b800d019e 0x282e505834e935b 0x27041a7873508b5) (w 0xd3e50588251596 0x1cd64818a2506dd 0x2c4a505c5fd1041 0x28962b4856f07ea))) (q (q (w 0xd3a589c5ff1031 0x16343194b2b8bfa 0x10541e18a389667 0x11b251cc4b70972) (w 0x236259fc42101f2 0x12ca46cc45107de 0xd2c1b74b4196d2 0x2da61a583709693)) (q (w 0x89c2ec82af0b71 0x1f7c40e869d0cbe 0x2db61ea8ac48d3b 0x2dbe2c5835d0c71) (w 0xcec19f80cd0599 0xe141e18b4096e3 0x2dac1ca890107fa 0x250c2ff8b739032)))) (q (q (q (w 0xd3c595882111ea 0x175c2db4b759036 0x91434e84150dc6 0x157425985330a6a) (w 0xf3c1e385a30b3e 0x1cdc3a287250786 0x23ec4a98ac10eee 0x2074595882109ea)) (q (w 0x208c2b98827102a 0x1c64412882b16ea 0x1a64113469d9036 0x133434e47198cae) (w 0x2dcc505469d9036 0x1a7426588f51286 0xd3c2ff881b069e 0xf9c2ff8b408eef))) (q (q (w 0x1a74265834f070e 0x1d142db481d9036 0x17fc4d64b2b92a6 0x1ddc40e8901070a) (w 0x206c1a7869d0996 0x1dde4858b408d3b 0x20762c583630c71 0xa92480c03d0275)) (q (w 0x12fc57d4b73849e 0x4043e084f1033a 0x2b8c384846d01c6 0x2084408839511ea) (w 0x1a7420e85fd0c02 0xd3c589834f104e 0x1e8c07a88108f83 0x2b02187c30f0626))))) (q (q (q (q (w 0x107440947a38e86 0x282c3bac7751027 0x1f0423b84891032 0x1a761a788270d3a) (w 0x1a723e0c58f0c69 0x8f21a7c34f0bf6 0x1a1c355469d84a6 0xb542f24297852e)) (q (w 0xe32355c5b70b7a 0x16e2505c98915fe 0xba257dc5d9055a 0x197a57fc38d0b12) (w 0x1482589c28f0526 0xbd25bac53903ba 0x4040cb4b778b6a 0x2dee1f48a6e96f3))) (q (q (w 0x160c1dd8a9d0719 0x2dfe08088e496fb 0xd0a5c0c2db0595 0xccc25b4b838592) (w 0x2e1e35782ba970b 0x1d1a5c4c2250ac1 0x1634174474795c6 0xfc43bf4b8b870e)) (q (w 0x16523bfc6370c66 0x10742344b8d870e 0x2e460aa819a971f 0x259a5c9c41d08cd) (w 0x46c0ce4b958ba6 0x285647d8a14972f 0x2bfa362c6c50659 0xd3c40b4aff92aa)))) (q (q (q (w 0x20923aec75d069f 0x18da5ccc34f0c9a 0x250c3954b9b8bd6 0x206459a88230ea2) (w 0x20842ff86331452 0x135c40b85ed0bfa 0x116c413881f1512 0x1d745cc86f10816)) (q (w 0xbda395c34f1036 0x11240314b358d7a 0x2e762c68583071a 0x2cf25cfc0d1086d) (w 0x132c40f845b173a 0x123c1f38b40973b 0x20925d0ca790912 0x2e844148b9d0c92))) (q (q (w 0x20ac26583bb08b6 0x1cac1a7881f0c8e 0x1cc32d874c904b 0x100403b86ab056e) (w 0x1af44a0874305ea 0x11b438287010dfa 0xb8440889b7061e 0x18041ca84f5082a)) (q (w 0x208441180630c3a 0x20642c785a7104e 0x116c2fe8aa71452 0x17b42ff8a0b0f02) (w 0x1014208840b0876 0x187c2658b991512 0x205440f86110eba 0x205c412872b0fbe)))))) (q (q (q (q (q (w 0x682039c34f0de2 0x17742be40778222 0xfb4036430f8bbe 0xfb611a833e869f) (w 0xd0a22dc1550fc9 0x1840dc46ab846e 0x1c1627e856e8de3 0x9f2395c80b0bf1)) (q (w 0x14fc2be474d842e 0x55c22d457d8a7a 0x1d7611d834288b7 0x195a3c0c35106dd) (w 0x2da23efc285050e 0x196a405c34b13fe 0x2c2240ac143028e 0xd1c1b7481f89ba))) (q (q (w 0xa1414381c09043 0x20960b784bc9047 0xcfc414c2db0685 0x4400787e49057) (w 0x9ea4dbc00b1072 0x24c13f4b098a52 0x2e7611b833e9733 0xa025d0c29b04f9)) (q (w 0x18da5d1ca4303ee 0x33c2594ba585b6 0x3bc4bc4ba78972 0x2ea61a58b9492f3) (w 0x183a5d5c159033d 0x204a5d6c4ff0b9e 0x204a522c395148a 0xf6239dc41d0e76)))) (q (q (q (w 0x204e2b7856b07d6 0xcf24dbc839136d 0x14c457b4baf8592 0x3040c24af78516) (w 0x8240fb4bb18302 0x2d1c27e8b149767 0x2ed60f7827a962b 0x2ede19f80cd0675)) (q (w 0x5f40bf825900d9 0x2eee4c484b69773 0xb325dec2b50b71 0xac0dd4bbf85be) (w 0xa6c4df4bc18192 0x75c1404bc38392 0x1484130855c978b 0x270448287290b42))) (q (q (w 0x26141354bc78c7e 0x1aa6354826c9793 0x28da3b3cbc70ecd 0x25ac1b94a378c7e) (w 0x2f1e06481ba92d7 0xa025e5c23516c5 0xcb25e6c1b9036e 0x6ac52f49fb93f6)) (q (w 0x2f3e1fa859894bf 0x1a762b7869d0ad1 0x1e825e8c11d0339 0x67a5e9c7ab023a) (w 0x10542de4bd582da 0x78c0ed89da97af 0x2f6627a85b683b7 0xcaa361c6c30b75))))) (q (q (q (q (w 0xad42dd4bdb8d7e 0x2f7e34c865697bb 0x9a25f0c7430b75 0xad41794be3930a) (w 0x2f9e16f863497cb 0x276a34fc69f04d1 0xbca5f4c37b0a0e 0x16625f5c6cd12ca)) (q (w 0xa245b44bed84b6 0x56c26a84b897df 0x47c08d893897e3 0x2d765ae833c97e7) (w 0x2fd621b844b0971 0x340924bf7950a 0x2c3c5dd4bf9800e 0xca2267c385099e))) (q (q (w 0x1fd21a6c2ab069a 0x2272587c109021e 0xb3a5fdc8990ba6 0x55c0cf4bfd85b6) (w 0xdcc4758a6497ff 0x16e2532c63f08fe 0xfac2b74c0189ea 0x22c3bd4c038ad6)) (q (w 0x1e43c44c0580fa 0x1002603cc050f92 0x1a941374c09872a 0x302e04588f88d4b) (w 0x672606c10108d1 0x161c2b54c0f82b2 0x304e32688cc9823 0x100a60ac6450b3d)))) (q (q (q (w 0x305e43a88b9072a 0x300c2b58bed067d 0x295652a864097db 0x196c34d4c198696) (w 0x2c37b4227844e 0x1fa260dc8ad001e 0x3076427800f0016 0x43c60fc0990341)) (q (w 0x308e0b4898c9843 0x2c0dc81b704f5 0x16c58c4c25801e 0x307258cc27d04f6) (w 0x2edc58c4c1d8022 0x30960088c24984f 0x8b4613cc27067d 0x12bc22584389853))) (q (q (w 0x2c00786ca9857 0x30b63e880110fa2 0x30be31a84570bed 0xbec19d4c318c72) (w 0x16b41f885969867 0x30de04c8a40986b 0xcea61cc7e11025 0x81413d4c3b85c2)) (q (w 0x30bc5b74c3d8416 0x2dc25b7c35d0b16 0x112c21a4c2f86ba 0x296652c85f6886b) (w 0x27e6140823113f1 0x15aa61fc58f1785 0xcfa620c2310b16 0x30ea520c22d1482))))))))) (q (q (q (q (q (q (q (q (w 0x29642fa42d985b2 0x29660f882808beb 0x30ee0e88587137d 0x752621c5830b59) (w 0xff2622c65f0e2a 0x291c0cf4c478796 0x312e1e583fe9893 0x2f42626c06113f9)) (q (w 0xfcc0c24c4f82aa 0x1841204c5189ba 0x2f460b38bd098a7 0x21da62ac16f067d) (w 0x17419f4c5794b6 0xcf262cc16b033e 0x20ea5e0c19f1782 0x1a4c38f4c5b89ea))) (q (q (w 0x2f0662c8bc098bb 0x31661e683c5082d 0x204a62fc3f50b29 0x8dc2b74c61846e) (w 0x31963018bac98c7 0x319e0be83f31771 0x28c60068a311391 0x8dc634c60309fd)) (q (w 0x2ebc0678bb70b9e 0x31b62b987d498d7 0x317e31a8c5f0c6d 0x12fc5794c6f85ca) (w 0x31ce257843498e3 0x2e6263ac5cf0c0a 0x24c13c4c7783da 0xdb263cc29d03da)))) (q (q (q (w 0x125c2784beb97d6 0x101c206838c98f7 0xac018827e98fb 0x32061188c1098ff) (w 0x902641c20b0b59 0x72461e827f00ba 0x1682102c20b040a 0x321e1458c858a62)) (q (w 0xff2644c03f0269 0x28a24c3c467130e 0x2b3a594c5831652 0x9f2567c4e50796) (w 0xd6431a4c8b80de 0x187c4d34c8d8bde 0x323e27889a78b36 0x186c319858d14f1))) (q (q (w 0x269e4d387d1191e 0x1f32647c5830c69 0xf2c2554c918796 0x3256207838c9927) (w 0x260264bc165096d 0x18da4c0c6450ae6 0x1241964c9986c2 0x88447686bf04d6)) (q (w 0x3276110855c9937 0x28ca64fc6a704d9 0x241c5654a3388fe 0x11fc3d3490789ea) (w 0x11fc3d24ca190b2 0x2542094ca39086 0xef61de854e994b 0x153e3d0847f0e1d))))) (q (q (q (q (w 0x329e0e8825b137d 0x32a61c283870825 0x32ae0b4816d036d 0x9ea656c3cb118d) (w 0x165431e4caf80ba 0x10a658c38709ae 0x8e44954cb3877e 0x32be657827e9257)) (q (w 0x1f6265ac411180d 0x1d1c2de4cb78c06 0x9fa3a3c41d171e 0x30d265cc20f0412) (w 0x25c4de4cbb8a96 0xcfc11a8bc6997b 0x13344974cbf867a 0x330e04588309983))) (q (q (w 0x35415485d105d9 0x33162f9838c81ab 0x331e084810f0fc9 0x1f823b9c50f0ee5) (w 0x143c28047e18a1e 0x30ae0678c2a8a03 0x2fca02cc059069d 0x444663434f8246)) (q (w 0x2da63238b6897e7 0x1fea534c64514d1 0x190c36347fb8022 0x299e3228a668d8f) (w 0x2e3a606c4eb1819 0x43c5914b8f89c6 0x30fe0e88c3e998f 0x1d42664c2311741)))) (q (q (q (w 0x13b438d475189ca 0x2476273891c8e37 0x1e0259fc4eb167d 0x13ac5bc47818c86) (w 0x2fa60da8be896f3 0x321a5b7c1cf16dd 0x13943ba4c878c92 0x89e0d882268eeb)) (q (w 0x30ea267c38b099d 0x5a45184c3b8392 0x32ee0e48cba9463 0x2ab247ec64911f9) (w 0x13a45a24aad8c86 0x2b762758adc968b 0x1cea4a3c647128d 0x14242be473b89ca))) (q (q (w 0xc3e285830e8afb 0x1ffa0edc1af03b5 0x13ac4bc47ff8a12 0x25e6274898689d7) (w 0x1efa3afc4ed0ebd 0x192c37d47bf8c86 0x236e32288da8df7 0x31aa4c3c4e31725)) (q (w 0x191c4054b938592 0x2fbe3238bee9017 0x2f2a5e1c1d11785 0x193448a4bcb801a) (w 0x2ac62728ab0922b 0x2c5a522c4e91489 0x191c60c4b178c8e 0x2c862748b209833)))))) (q (q (q (q (q (w 0x165257bc64d15ed 0x17245044c6b84a6 0x213c60e4ccb8a56 0x333627a8520983b) (w 0x9ec65782530481 0x165e1c18596999f 0x9fa668c3950a45 0x13e2669c06f03ae)) (q (w 0x144c2d64cd58e2a 0xe5445f4cd78a22 0x7ac4df4cd990f6 0x181c5fe4cdb83e6) (w 0x2ff6004802b060e 0x2e5a2a6c5970a99 0x18458c459782aa 0x22fc29888d299bb))) (q (q (w 0x3386088819c99bf 0x15ac2b480650479 0x150e5ac8542847b 0x338e08d811f1799) (w 0x1662672c0950341 0x233a673c56b1806 0x2312674c8bb0a62 0x2f32675c8b70a62)) (q (w 0x443874bcd8022 0x33b6458800b001e 0x33be44485d31119 0xea2678c3cb0ac1) (w 0x8dc6134cf3870a 0x33de118827a99eb 0x16da67cc0c70679 0x17d43e04cfb883a)))) (q (q (q (w 0x132c31c47c18b1e 0x1ce639c861499fb 0x22d267fc4dd14ed 0x340645888ad0ba6) (w 0x1c3c4a785d31835 0x3404005800f0022 0x3c00881bc9a03 0x1fea681c50f0016)) (q (w 0x440db4d05857e 0x23342e988c89a0f 0x342e12387189a13 0x210a364c68b0d91) (w 0x31a42e74d0d8ba6 0x343e651883298d3 0x20f2688c5310c29 0x344e2b88573132e))) (q (q (w 0x9f2542c3d71509 0x24c1404d158542 0x34663058a089a2f 0x2e3a637c1cf18dd) (w 0x2e342fb4d1b88fe 0x16825c6cc5f1862 0x95c6184d1d8ae2 0x95c2b54d1f971a)) (q (w 0xa343bd4d2199ce 0x15362a68c349a47 0x1b1a692c3c30979 0x1f22573c64315ce) (w 0xe545a74d27872a 0x14c43b38628969f 0x1d9e2b986450ba6 0x340a694c2b505e9))))) (q (q (q (q (w 0xcf216cc2d9187a 0x1b6425e4d2b86b2 0x29ec0908bd302da 0x67236cc7ab0f5e) (w 0x1e7c36c84af08e6 0x131c1c683b509da 0x1eac54787af0992 0x2f4a239c7a909d2)) (q (w 0xdb2257c45d0242 0x443d044c992ba 0x1ebc00587af001e 0x257655a86368db3) (w 0x4fc20a86c3065d 0x1c42361c4b90966 0x2294008800f0016 0x4400581b894f7))) (q (q (w 0x3c00587ec956b 0x20c25e9c86f0022 0x224a696c87103c2 0x1f443b4d2f89ea) (w 0x40407687aa9a63 0x5fc02b806c9a67 0x90413e4057830a 0x1f2269ac007005a)) (q (w 0x212269bc4e509ce 0x34e63d387c501de 0x34cc3d280ef1065 0x78407687b09a77) (w 0x20f462588309a7b 0x34fe00780129897 0x3c008800b0dc9 0x4460d4d419142)))) (q (q (q (w 0x9ac35383fe9837 0x2f8e5f186408d4f 0x350e42181e11179 0x2b2a33fc4ed0cfd) (w 0x40417b4d458c8a 0xa2c5108c869a8f 0x352634f836c9443 0x19fa68ec2831a39)) (q (w 0xac0ce467f872a 0x353614583709a97 0xbe26a7c1a706dd 0x13c1144d518566) (w 0x1662114c3290656 0xec42a043f787ee 0x2f726a9c6170c2a 0x14645f24bdd883a))) (q (q (w 0x19043a986bd0c2a 0x29c0214d5591f6 0xf2c45b40a7877e 0x355e20083ff072a) (w 0x247c41e81e1116d 0x17e44634d5984da 0x1cae323872a9ab7 0x3576326864b1195)) (q (w 0x122c44084dd0e0d 0x1ec40d387d29abf 0x358e22984989ac3 0x12aa6b2c0951a29) (w 0x34ec56b46c58d8a 0x7b413f4ad79066 0x35a6323862c9acf 0x29c26b5c8811511))))))) (q (q (q (q (q (q (w 0x55c49c4a7186a2 0x67a6b7cc211adb 0x2f040ce4d6d9ada 0x309a6b8c1591783) (w 0x2c4c3a74d7384b6 0x35de025822a9aeb 0x9b26bcc3d70add 0x31126bbc2691aee)) (q (w 0x2eaa622c5d30bbe 0x6fc0f34d7b812a 0xad45f2801f0452 0x6fe35f89651a52) (w 0x24e2114c01f03cd 0x188c2d04d7d82ba 0x5544c64d7f8c2a 0x22246778bbc931b))) (q (q (w 0x127421f86f49b03 0x1bd604a819e893b 0x79a6c1c09512bd 0x9f26c2c6570d26) (w 0x23c4de4d878472 0x3626394855c937b 0x2a2a6c5c1f104fd 0x26449c4d8d82ae)) (q (w 0x173c2b384bc9b1f 0x5143274d918862 0x15fe344857e828b 0x1a262b98d891a89) (w 0x364e14f829b0d01 0x1e2a6cac95f11f5 0x1a6c0df4d978822 0x6fe027865b0d2e)))) (q (q (q (w 0x13c434bc4d918f9 0x366e20387071b33 0x1eac6cec1a90f16 0x23ec3668d4f06de) (w 0xd2c323888112be 0x6241b74d9f8f96 0x23ec36089190d9a 0x367e6cf88489b43)) (q (w 0x69c3d588811b39 0x25240a486c09b3b 0x6fa4a4c7cb10fa 0xcac19480b3003e) (w 0x259435f8d2917ca 0x6fe15a836f0d9a 0x31760f38c5d0a81 0x2a226d1c6cd0bf1))) (q (q (w 0x10c425b8da5898e 0x26404b893912c6 0xdbc36688fb1102 0x4fc50849638c8e) (w 0x28460d0819f13fa 0x255c35f886912c6 0xd2c1b786cd11f6 0x258e4248d9f0c8e)) (q (w 0x23bc3c580951421 0x27044b188870a62 0xdbc36686d30d7e 0x220c424834b0c8e) (w 0x258e2d78d9f13da 0x24e40d5898d0f55 0x25404c80970f16 0x17e41418c7e9b4f))))) (q (q (q (q (w 0x31c36682391272 0x6840cf86bf13fa 0xd2c4b18da71422 0x24e2508cd9f1092) (w 0x27f4018806180c2 0x6840cf80c71892 0x367c50889631b4e 0x28460848b9092c7)) (q (w 0x34824b1c60312c5 0x2e4630f856b0b52 0x22144e484f517ad 0x2f5c5c8827a97af) (w 0x4fc10b81a3012e 0xca44ab80e303ae 0x23ec6948be50656 0x1b344b286bf0e82))) (q (q (w 0xad41a5864706de 0x282444188331112 0x85c5004b919092 0x67c07189fd027e) (w 0x21244198da70342 0x3602500c8891722 0x1d044c58329138a 0xdbc36686cf0d7e)) (q (w 0x191c3f7885f037e 0x279444482b50696 0x34a20dfc9e90c3e 0x67c071813f1336) (w 0x97c0df8da70342 0x145c44482b50696 0x212441989631402 0x31fc03041bf9b3e)))) (q (q (q (w 0x1eaa030c0c704fa 0x67c06381ab1ade 0x1d324b1cda70342 0xcb60ca832d00de) (w 0x9ea3a6c06f04fd 0x199c196499b83ae 0x75c13c432d8d06 0x279617c806f138b)) (q (w 0x9fc10b81d713ed 0x3f432749f784fa 0xd841b186809403 0x2f5e2a48c429723) (w 0x312631c8b4312a9 0x14c44e84d6f8b1e 0x137c3194d9f8c2a 0x367c2e885a30ae2))) (q (q (w 0x1b4436988e91382 0x17ec326888b06de 0xd145c8829f110e 0x18da369c2830b5e) (w 0x1a042f58d9f89be 0x6fc446829b053e 0x36ae4e085a29b53 0x18e42b88a2f06e5)) (q (w 0x221c26f864d0506 0x6fc44686d31b52 0x28be2f48a888da7 0x13c26d4c8810c66) (w 0x36a42c68dad8e0e 0x36a60df888d1102 0x36a44aa86311685 0x36a60df888d1102)))))) (q (q (q (q (q (w 0x36561b78d950d99 0x36a4443864d068a 0x35c0934da98da6 0x10469a813b027a) (w 0x1a0466782050776 0x17ac2c68583071a 0x35bc31b86390bd2 0x137c44081bf111a)) (q (w 0x2742020c1bf111a 0x14c439c41278b5e 0x179c4458571024e 0x18dc44386390ba2) (w 0x221c32681bf111a 0x1b4c6d4804109be 0x2aca020c1bf111a 0x180c44141278c96))) (q (q (w 0xcb61968640827b 0x2eca369cb431311 0x28742d04739805a 0x222a4c4c5310c2a) (w 0xd146ca864b0bf6 0x2b4c1918918943b 0x222c3258d9512be 0x137c50e86370bce)) (q (w 0x1f2c69d8833111a 0x10642481bf0082 0x1c1a4cdc2171335 0x2e6c3404a1d87e2) (w 0x31ec4454b9b9722 0x11042f24bb38c96 0x31ee34986568bcb 0xa0c4af8bb31565)))) (q (q (q (w 0x7c0fd8d849767 0xd2415a82f31a52 0xad46d04d6f868e 0x152c30e4d859112) (w 0x222c44384970626 0xc4e6c2864b0c9a 0xc4e1898b910c6d 0x1d0c09f8b030b75)) (q (w 0xad44a48ac10d82 0x25262e888331112 0x222c44385ed1ad5 0x2524581c64b0c9a) (w 0x22344af87cb0626 0xc4e4248833037e 0x199410b8c8b1239 0x25260a488f50ede))) (q (q (w 0x222c5598d551add 0x190435e87ef10fe 0xad456087430b72 0x2c625c8c8331112) (w 0x12cc25b856502be 0x2944442894910fa 0x16ec20a8b910c22 0x97c56087430b72)) (q (w 0xad431b85d10c72 0x2c0c1a288331112 0x21240df888d0c6e 0x257c5d98313068a) (w 0x2222189c0410f96 0x20cc42482b50082 0xa0c51a836a9293 0x28d641987cb1a76))))) (q (q (q (q (w 0x28d455b806f13ed 0x20cc3e58d3b146e 0x257c5528ad693ef 0x18dc2e885bb082a) (w 0x19943a188e510fa 0x222469486bb0d6a 0x34ec4fb83450082 0x223441988490626)) (q (w 0x137c4a487cb037e 0x2e6a020c1bf111a 0x102189c299053a 0x24e2020c7cb1b3a) (w 0x308c5638c2100be 0x256432048e597e2 0x223402088e510fa 0x1b5c1b748e5837e))) (q (q (w 0x28a444348e591ca 0x17a4224853118d2 0x220c44584990c32 0x2a6c30185fb08ee) (w 0xdbc36888e909e2 0xaa415a888911ca 0x6fc44688331092 0x67c084893a91cb)) (q (w 0x4fc0ce493b833a 0xbd4071832b1293 0x259435f88331092 0x104472836f0d9a) (w 0x25665808a8891cb 0x192c326888b110e 0x1cf45ed49f79102 0x222415a836d0d9a)))) (q (q (q (w 0x2544fb82830626 0x35b2189c9630f16 0x67a51aca111842 0x254672806180c2) (w 0xc4c4b18a378f16 0x223402089f711ca 0xc4e4248833037e 0x24ec04b81551271)) (q (w 0x23960208c21146a 0x179c2f48a930719 0x223444086371536 0x5540ab8d8e8bcf) (w 0x34a4071819d0342 0x1b344b285e71112 0x179e4fb828306e6 0x363a030c0610341))) (q (q (w 0x24ee0ce81a102aa 0x24ec0aa80bf02fd 0x18404c80971272 0x20cc47285e71277) (w 0xc4c1a28041037e 0x11540c245e79092 0x13c463e80ad11cb 0x258c3c5888113ef)) (q (w 0x258c3c5809500c2 0x10418983450bce 0x13c42488c7c8083 0x2f944cd83288627) (w 0x266e54488868bcf 0x1b0251ac5ed1511 0x10344aa4a51856a 0x6fc26f888c954b)))))))) (q (q (q (q (q (q (q (w 0x310c10240418082 0x192468841bf8426 0x2ade1458b16840b 0x151256bc1e113d1) (w 0x2c062908525075e 0x2dd2581c28b0bf1 0x196c32b871309f2 0x87c10c80190c9e)) (q (w 0x259438b826905ee 0xad415582b311da 0x17e45f584c90d9a 0x2e460f0834b0c8e) (w 0xa245cdcd97110d 0x19725edc28b1767 0x77c0598715043e 0x34a452484f70652))) (q (q (w 0x22246c082b517ca 0x1d0409e87ef10be 0x17e436689650d7e 0x21fc3f78bdb1722) (w 0xd2c445855110be 0x20cc0208819111a 0x1a7c2fc413d9092 0x1a7c1448d968d3f)) (q (w 0x22340f08927110e 0x3272493c8850442 0x195c389857903aa 0xad4159864f0cb6) (w 0x1c8c64d8329069a 0x1b340ef81d90d7e 0x8841a585f90d3e 0x4f4442892717b6)))) (q (q (q (w 0x20cc3f7887f10be 0x2124020888d1032 0x14ec1fd839c827b 0x1ba427c85210a4a) (w 0x196c32e86570e26 0x1c5c17b80190c9e 0xad415582b312ca 0x1324366821f0432)) (q (w 0x1cac2fc869f17d6 0xfee0f0834b0c8e 0x253419482b513d5 0xfea264c2690d42) (w 0x22343f7887f10be 0x20cc4f48bdb0aa2 0xd2c26443fb8c22 0x22141108bdb15ae))) (q (q (w 0x20cc09e861107f6 0x212444680411032 0xfee0ec82f2827b 0x512264c3ff10d1) (w 0x51632b81418282 0x295229dc0f71401 0x33545ba469f8442 0x1a8615989d90cba)) (q (w 0x16f2395cc43110d 0x13dc2f2c5b90bca 0x195c32f868d0e9e 0x321c54182f2924f) (w 0x237c17949eb83c2 0x157c26a8a5291bf 0x28060a6805110fa 0xa0c29785310e55))))) (q (q (q (q (w 0x64010826d0a46 0x13dc2ea85b88a47 0x196a395c7130382 0x18da529c08500fe) (w 0x148c17b4a558bd2 0x23b44b287170d42 0x3524366821f0432 0x217c4428bdb06da)) (q (w 0x78432587ef10fe 0x8845ed8d488a47 0x148e0f0864b0a46 0x148a350cbdb17d5) (w 0x78432586a1056a 0x2204145899a8a47 0x1cdc4c4899a9507 0x9a435188ed11d2))) (q (q (w 0x222431b85e91506 0x192c44082b50642 0x148c26f834503c2 0x160c4f588868d47) (w 0x9a24c4c6390ae2 0x2624442822117b6 0x1a8c17986b912b6 0x784291834509be)) (q (w 0x4f444586510a47 0x212441980411032 0x196c39589d08ca3 0xca4059821f0432) (w 0x1afc3a082f50656 0x2f6c1b686cd12ca 0x148c3f7887f10be 0x192c35081d903be)))) (q (q (q (w 0x1b345ed836c8d43 0x1a8411083290d7e 0x4f4445864b0ca2 0x212441980411032) (w 0x1a8e57986168d43 0x64409580b3020d 0xdcc135832f0c2e 0x261433387531396)) (q (w 0x1d243a087a30dae 0x13dc30188890b72 0x70432b866d0d1a 0x21fc46f81df03b2) (w 0x1744441864b0fde 0x6466d586b8820f 0x196c0738dad0f55 0xfec17a81df0382))) (q (q (w 0x41c10f819105e6 0x15c42c18589110e 0x22145ed86390c6e 0x1fbc440887f10be) (w 0x41e26f85230c96 0x196a0c8cbdb11bd 0x1dbc39280b31402 0x1fbc42f8ac11232)) (q (w 0x1c9c47486a2865f 0x18dc2b885d1193a 0x192c2d781d50c72 0x1c9c4748d528cdb) (w 0x15c436183c30abe 0x255c55386390ba2 0x137c31c46a389be 0x1b0e69d87ca8d73)))))) (q (q (q (q (q (w 0x126422a87650b29 0x2a6c27883f10e0e 0x2224351859b0d72 0x148c32588810cda) (w 0x8840c881d90aa2 0xcbc419888b09be 0x195c32f868d0e42 0x6440ef81d90382)) (q (w 0xd1c32881070442 0x192c35083450692 0x20cc42487ef10fe 0x222c09e80411032) (w 0x173c0678c74820f 0x13c450e8b3c8323 0x17b4553432f8996 0x21f426f892e8a47))) (q (q (w 0x17b6440813f0292 0x41a328c1ab1b2d 0x128c212466d8bf6 0x13dc2dc85bd0bb6) (w 0x197449387130df2 0x88410f82190cb6 0x34a452483290166 0x259435f874111f6)) (q (w 0x1b340f081df03b2 0x128e15a836d17d6 0x2ec431e85ef01c1 0x123c62883f307e2) (w 0x137c2788a79092e 0x2bd22edc881068a 0x1a8e24b86a18816 0x1b344b28ad717c9)))) (q (q (q (w 0x1a8c3d5865106d6 0x217c251864d110e 0x187c3f7888110fe 0x20cc40c8bdb0c22) (w 0x212433688890bb6 0x106083813d0082 0x152c34041078c0e 0x93c12b856c827b)) (q (w 0x10262048c9486d7 0x38c1a28be7060d 0x2ca425f867b0d8a 0x10414f82710d02) (w 0x21240a482170b06 0x6fe14f81be8947 0x21f22edc4f50b79 0x364c2518b2909aa))) (q (q (w 0x32e403784c88947 0xf0c2518c43137e 0x22042c18a190ad2 0x128e47a8943187e) (w 0x1326657824104f5 0x182c020465183d6 0x186422285e28cdb 0x2cec2c045e38c2a)) (q (w 0x1a8e1f185808cf7 0x197c1f187330b01 0x220a35ccc9d0ac2 0x247a362c88b121e) (w 0x103c59b472795fa 0x1c9e4c287268e57 0x13d456087250ac1 0x1d963908b008e93))))) (q (q (q (q (w 0x191c58647a38cbe 0x237e424888d0696 0xc1c4df82130b59 0xaa40d1827704e6) (w 0x202c194834f027e 0x15ac10b823912be 0x2824424834b1102 0x16b2109c0410c0e)) (q (w 0x15c4109828313be 0x1afc4c588e90c52 0x191c36686cf0da2 0xdbc44588490696) (w 0x84e424834b0c8e 0x23a43638c7111e1 0x202e36786d11316 0x33bc109888706de))) (q (q (w 0xd2c32386071112 0x1044458849111a 0x184a109c88311be 0x1ffc24e851f075a) (w 0x2f41578b570af2 0x30043638629087e 0x1d044c588e917b2 0x1b3c36887170e46)) (q (w 0xdbc157c4f50d9a 0x217c303888919de 0xd2c32387ef10fe 0x1044458849111a) (w 0x84c442888311be 0x84e020860b1032 0x8f42b5824f1875 0x1b5c5ed8b68893b)))) (q (q (q (w 0x12742b886290ed2 0x97c424834b0c8e 0x202c5b4449d9412 0x220c24e88870516) (w 0x84c424888d0696 0x222c0838cef1112 0x2e6a24ec0410c16 0x13d4157876717de)) (q (w 0x191c3f7887f10be 0x182c44142af8696 0x127444282af0ecf 0x237c083888919de) (w 0x2124446888b0426 0x41e02086010082 0x221a109c64b06e5 0x18dc2c185d11a22))) (q (q (w 0xcb41a284df0c72 0x1b343a982130506 0x41c305888311f6 0x21f40a4888b0c96) (w 0x21a2157c0411092 0x9f410b87490796 0x247403782130506 0x192c44188f50cca)) (q (w 0x181c44488491116 0x23ec366860b0082 0x21f402082af110a 0xf62157c88b0c96) (w 0x160c2b4892b080a 0x221c14a8a36893b 0x84c141849d0ed3 0xabc3e588fb0d9a))))))) (q (q (q (q (q (q (w 0x41c3f0888b0c96 0x6fc4df449d8082 0x192c44085830946 0x17b419641bf9116) (w 0x1984553432d8c96 0x221c298832d068a 0x23ec3a98883037e 0x222c3258849020e)) (q (w 0x2df427841bf8506 0xa0c0df87cb0ed2 0x2db447d86cd0426 0x182c3f0849d0996) (w 0x41c445864b1102 0x137c49d41bf8082 0x84c141836f068a 0x23ec366832d8c96))) (q (q (w 0x222c32582af0f96 0x28fc62942af820e 0x654141806f04fa 0x4fc19687cb0426) (w 0x199439287431472 0x13d436688f51582 0x132c305888311f6 0x22240df8885055e)) (q (w 0x192c08380410c0e 0x192c47d41bf9116 0x1b345ed8212855f 0x6fc40c888b055e) (w 0xabe3008040837f 0x113403141bf837e 0x12764ab81be865b 0x12742658b3d09e1)))) (q (q (q (w 0x128e08380410c0e 0x17b64438a210ecd 0x18c4d6844909e1 0x132c25185830b1a) (w 0x104083849d0c0e 0x321450d8212820f 0x1e2c6c180608427 0xdca030c283052a)) (q (w 0x184109449d8dae 0x220c083888712be 0x6fc31f80410c16 0x18625185711116) (w 0x18440c81070bd9 0x10444584a30ae2 0x10430081bf0c7e 0x41e53c84f080c3))) (q (q (w 0x101c53c41bf880e 0x128e0ad892e8427 0x12442f6c1ab0f55 0x10442788a890f16) (w 0x2b9c4f746619102 0x1d9e02088490696 0x222a3b4c4d91511 0x198425f8767055e)) (q (w 0x247a157c88d00c2 0x1982405c22113f6 0x1841578881133e 0x67c0ab834e855f) (w 0x36743e58da70342 0x193433686c48cc3 0x1e2a336c2af110e 0x22040df84970bda))))) (q (q (q (q (w 0x18433686c589e2 0x10433088190516 0xabe157888700c2 0x180444584bf0ecd) (w 0x19864468041055e 0xabe33084df055d 0x1f2c49b815b12ad 0x56c0ce46619b3a)) (q (w 0x2abc1a789570cdb 0x1b14330849908aa 0x1f2c1778a9b09e2 0x13344ab434f9b3a) (w 0x18402082af069e 0xabe03e826a80c3 0xaf21a7c41d13e9 0x1ec5bc42bd8d62))) (q (q (w 0x1ac61168c348cc3 0x54a362c23516c9 0x1ca3b3c6550ce6 0x1bc0eb826504fe) (w 0x2e415e48df8506 0x2b5437942bd8366 0x1b241aa48f18202 0x1b261ca8a0686ab)) (q (w 0x24ae04080870ecd 0x279a49dc2371a2d 0x330c3e1498991f6 0x34ec07a879e9337) (w 0x22c0cb49cb88ba 0x9fa4f3c0ef13bf 0x2ad24f5c29d03d6 0x7844c149ef801e)))) (q (q (q (w 0x27ee4568c1a9307 0x1596032856516a1 0x28060f08c9f1811 0x286e28685090c25) (w 0x35f250ec1430db5 0x4469f4a2182c2 0x240ba4a378016 0x5244164175800e)) (q (w 0x28fe035817c9473 0x294a541c0db0265 0xc344804ab58172 0x36e06d81369203) (w 0x2ace325828b1565 0xbe256ac57d0b49 0x19cc0a749d593aa 0x784668414f8caa))) (q (q (w 0x114422c81348cab 0x19ce1ca852488a3 0x2b5e1ad83571859 0x2cee439857310e9) (w 0x1a025a8c8d902f9 0xd8460e4b6586ae 0x443864b9186c6 0x16f25cdc00f0016)) (q (w 0x30d25d8c2b5083a 0x196a5edc5ad04b6 0x12ea0a5c14b029a 0x12b20a6c3c3097e) (w 0x33321e8c14707a2 0x344442c44bb83c2 0x1f5a5f3c85110aa 0x8844604beb9a46)))))) (q (q (q (q (q (w 0x24743ee4bef90aa 0xa343c44bf190b6 0x2c3fa4c1b90ea 0x2e6a60ec011001e) (w 0xe5445c4b9b9152 0x30764488c1c9877 0x21ea51bc791146d 0x2cec3164c439676)) (q (w 0x160c11e4b3b90f6 0xcf42678b9e847b 0x133e0b284d5192e 0x22725cfcbf11139) (w 0x23225f8c85b0292 0x231a629c8cd155a 0x232a634c85b0442 0x2c6834c5398a6))) (q (q (w 0x16441964c71801e 0xcb631b86390bee 0x30d22c8c2df059d 0x2b542d14c758a92) (w 0x23046848c0095ab 0x28945a04c879192 0x2f5264ac38707aa 0x47c5914c9b811a)) (q (w 0x330e0b48b96993b 0x33463cd807d10f1 0x29a66acd310f31 0x9741fb40a7804a) (w 0xfde08984ae84bb 0x2e42257c2ef1395 0x13a460449cb86be 0x30261708c6e9723)))) (q (q (q (w 0x23ba623c4e5188d 0x139c1e848ef8c9a 0x139e0168bfc87a3 0x32125fec0c919f1) (w 0x335c4df4c6f8c92 0x268e26b89a2937f 0x1f022a1c5090a85 0x6c438c47c1839e)) (q (w 0x32160d88d0a8e33 0x3112398c50b0e61 0x142c2bf4c45836a 0x279e27489e68aff) (w 0x355a33dc50b0cf5 0x6cc4ec4cf989c6 0x302e2768c0a93b3 0x2b42267c35f099d))) (q (q (w 0x13b447b4ad189ca 0x2b563218ad491ef 0x324a315c64d0c55 0x17a44d14c9389ca) (w 0x31162868c449347 0x1d1a683c64b0635 0x191447344e389c6 0x239e5aa8c948e8f)) (q (w 0x2fda5a7c4e9169d 0x46c0dc4bf780be 0x321c45c4c95823e 0xe1c4944c879196) (w 0x24a64e484370896 0x232c4438d0914f9 0x94c4f74d098f6a 0x2fde0068bf684a7))))) (q (q (q (q (w 0x154a685c2490651 0x1f4a2a9c9a10e86 0x32a42fb4d179a4e 0xaa419c45f7954e) (w 0x349e54984129a47 0x337a424cca11091 0x13c2650c4d1155a 0x31f2472c4d911ca)) (q (w 0x2a22698c313098e 0x224a69fc4f10922 0x11ac5c78d49872a 0x33445c888789aa7) (w 0x7ac4c94d55917a 0x35b616281ba9aaf 0x33a25c3c005170d 0x1ec2650c4d11942))) (q (q (w 0x26fa6b7c88308fe 0x1ec275454d8a9a 0x1e743dd887b19b2 0x314a6bec88d0fba) (w 0x329c2a64ca19942 0x36060298718994f 0x32ba6c1c42d0965 0x23c6c34d8583d6)) (q (w 0x363e0dc8ce69b0f 0x36563728af70e19 0x182134c28b04d1 0x15c431d4d978c1a) (w 0xcf416281b89b43 0x35d42f14da7867e 0x35e611c8d789aeb 0x36a60dd81b90685)))) (q (q (q (w 0x248a6d5c4d5096d 0x5ac3874923812e 0x36343874daf82ce 0x36ce1ca88769b63) (w 0x36d60d981b50b79 0x176a68ac08f1a29 0x36cc45d45db883a 0x36126d9cb8f08d6)) (q (w 0x7ac13d4d85853e 0x161c5e14db7853e 0x23ec36687349787 0x2864128823c8e6b) (w 0xfb61f68da684a3 0x2e92369c6310da5 0xee409c42df85be 0x13d467843b7876e))) (q (q (w 0x1f34276886a8773 0x47c3364ba59a6e 0x369e17083069a6f 0x21ba69bcd3712bd) (w 0x21c26dcc7d109da 0x1ea26ddc7d309da 0x13b443a4dbd834e 0x183469b4dbf8fae)) (q (w 0x13944384d3792ae 0x16243b84dc19126 0x139443a4dc38706 0x13943c64dc5912e) (w 0x315c2728bfa9b8f 0x34de3068d3697f7 0x37263ee84ed10f5 0x1cdc3a98d7f06d9)))))))))) (q (q (q (q (q (q (w 0x1c5e38e87170dae 0x1c7631f8531164d 0x12f2593c2c516b9 0x132c2cc4b5d97ea) (w 0x73c12d832c97eb 0x18c21482e90b2a 0x13b443b432d8996 0x2aec4dd84f51b97)) (q (w 0x15cc2cf87370e46 0x13b443947238c7e 0x372c3ec44ed8faa 0x1d0420a8bd89b97) (w 0x167c1e187370966 0x18fc29885d30e46 0x13b66e584ed0ae6 0x2d02391c60d12bd))) (q (q (w 0x1ea25ecc38707d6 0x13a443c4a6594ca 0x330c3914dcb9116 0x21c453288789b9b) (w 0x2f543914a6589d2 0x2f5669b8dcd152e 0x5b45ea805f16b9 0x181c69b8dcd152e)) (q (w 0x255a391c60d0e46 0xd0a391c7230c1a 0x13944254bd58606 0x139443d4d37908e) (w 0x10bc51d4dcd913a 0x205c272881a9b9f 0x206e6e38788902f 0x122453b83f11679)))) (q (q (q (w 0x18a6e8c4f11b8f 0xfc41964b07960e 0x2a246df432d85d2 0x36e458384ed0852) (w 0x18246dd85ff136a 0x2a2419644ed92be 0x13b46e48b070852 0xcb64af85ff1b72)) (q (w 0x13c453b846f11fd 0x2e944af8db9065a 0x1b0a196c95f0c0a 0x133419644ed895e) (w 0x18fc3aa432d974a 0x1d560b78bc08d87 0x23fe19681211645 0x1ac543815515bd))) (q (q (w 0x297c40d88ff1b1a 0x2fec30b875b0dae 0x121423b832d0c7e 0x25fc53b848b151e) (w 0x21cc27288948eb7 0x257e15682f291ff 0x18a4dacc2b0339 0x1ea252fc3870856)) (q (w 0x6ac3da4b2388fe 0x48423a4ba58f2e 0x363e0e28d8e9b73 0x36e26ddcbc70339) (w 0xcb421c8a870742 0x36e64ab8487070a 0x139643b84e51131 0x1c726dfc3a108e9))))) (q (q (q (q (w 0x6f46c7471d852a 0x284c2e384bc9b1f 0x13a443b43d787ae 0x36445c14dc99112) (w 0x1d563aa832c9b23 0x20c2532ca651105 0x374e391883309d2 0x37563d484e90f55)) (q (w 0x1e526ebc5ff12ad 0x15cc2af4dd991de 0x3776348832c9bb7 0x377e09b8211014d) (w 0xcb40898933127a 0x25fc40f493d89de 0xcb44da84749bc3 0x31346ee49b589de))) (q (q (w 0x31361968723012e 0x36e46268555102d 0x206c4da80e3023a 0x102c20683b51b8a) (w 0x18143048dc11bc2 0x23fc4ab832d0c5e 0x255c2ff8723151a 0x205e24584f08aab)) (q (w 0x13c46e284771385 0x18bc4bf8957124a 0x48454349c39b9a 0x2a1e4ab832d023a) (w 0x18246e08dd11385 0x25fc47f89570c0a 0x15564ab85ff0aaa 0x2c1a47fc4df09e1)))) (q (q (q (w 0x155426684f108de 0xf6e1f383da88df 0x15524e1c92f0aa9 0x22a41c64a8d899a) (w 0xcb40ad89c2960f 0x11bc54a8a8d0aaa 0x144418a861c88df 0xc560e981cd0a2a)) (q (w 0x255a288c4cd09e1 0x1a5c40d45158c0a 0x14545fd89470356 0x25fc6e684bf0696) (w 0x11cc266862f1a6e 0x11cc2668dd688e7 0x31f40d5881a88e7 0x255c23b8485172a))) (q (q (w 0x37341a584f112fe 0x2a3c28a84e50c5e 0x255c2ff8d3708e6 0x1394251832c89cb) (w 0x31407044a388e6 0xd940ad817f096e 0x128c0e981d10716 0x11ce23984e5065a)) (q (w 0x2a52083cb6b020d 0x24846c844a38bfe 0xac3028bf9024a 0x1d540ce819f0a06) (w 0x11bc196816f0e46 0x180c38e8a6489cb 0x2a8c54f81ab052a 0x372c2158a8918fa)))))) (w 0x181425b8a951baa 0xcb428a816f09ca 0x4e588e6 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(27,84628054184646193696653329),(32,117660227911766),(43,8117486230121823240336),(44,111611974123661),(48,14362820694),(49,1053963273782313164),(57,11677712430),(59,100615985504398),(83,11275460745),(106,6936804533559882047509),(109,972878686729740438),(131,75264561553613613071818966),(147,66526762106912),(158,75264524651110567131840598),(160,117570471193471488694116358),(162,16616688732437931716369072554770653190),(165,122407096840672632358789126),(166,986403777450582091),(167,163425615864568328255403278342),(186,981886983952621703),(200,9003105606939358675099),(219,91819019944070),(220,94018043199622),(221,98416089710726),(222,124804368777350),(223,136904500281489),(224,14905419600110310195234),(225,92918531571846),(226,95117554827398),(227,99515601338502),(234,194621209362531),(237,2089335797133173826439968242941962),(243,10847144907794660253702),(244,10847144912192706764806),(251,1035927981128999046),(254,7302553858654636807934968194465862),(258,1693419988130340967),(265,136904500256913),(275,163425616307353245215308726278),(276,10847144907794660253719),(277,10994736881380184383498),(286,76473450479738993033724076),(287,1053937981860438154),(288,1053944578930204810),(296,76473450479738993235148974),(297,1067478468093370536),(302,138554573168781),(308,1360149213027319846),(331,2271877479334687806636249575604240),(343,11142189231282564972561),(349,11289668611578937106450),(350,282270278373146871828672757766),(357,837769598330101906),(358,1089971177462849682),(359,1089973376486105234),(364,8375664084311025746090),(367,139102986346675),(372,9335169527061367455956),(391,2535600817311215543840439949131810),(393,125359090770065),(394,1121522215793639576),(396,136351858475160),(397,1441222252657115153),(406,1294431),(407,9335169527060830576793),(422,11585118260682304167978),(423,111830250545370408986271794),(426,307039355139028688265558687778),(437,129206173704365),(448,14794739153262386675778),(462,12027664488512367419398),(463,827042477460491792596377092168),(475,7416487435122425118868),(476,109412029908202684592807978),(478,136355549880488),(488,12765628834200420605963),(489,12175256455500821782538),(491,8966176086142133330059),(493,15705137290),(502,6936818045462168944774),(507,968361341193633816),(509,1396146124410445865),(516,132506453704849),(523,2028466291749516060052333485178886),(530,12470404365078758055954),(531,12470512453668838203410),(538,995415378779332754),(552,995412625906122888),(557,819742553758810166),(567,1917023),(569,138550948593759),(590,238052857741344),(593,16711983199),(596,1441220607819079721),(599,711652309847171095),(605,108203104088588605979025455),(610,30226576990133590396829762),(612,8633913992795529773222),(615,1139543761330290875),(616,576527279736995928),(625,34760233285634986286137366),(626,1135043461847908447),(627,6973707030560253272199),(629,26599578080260235488075790),(630,7896026205551489114135),(635,194620672491619),(636,194621209395299),(637,16242262243),(639,15705358563),(640,1859799),(641,136355885326525),(648,1794264),(650,16309239903),(657,1139547609620979900),(669,117570471175457090184601610),(672,13282160193960348811304),(673,297137347494716228791800496162),(674,13282196226605859799080),(678,623996742093032377854448730280),(679,74959009283906837427200087),(681,69288605738238080202272175032671887442),(690,15906463915),(702,2535600816102142132265419658395682),(703,277331515939561726010775109666),(704,13429788193594314162220),(712,1103514962096447634),(713,1135039063399416012),(714,1080994218401956012),(715,12282224787),(716,1135039063399170220),(749,111829881547431942942285874),(752,13724918087124272185396),(753,931043344366755122988932988980),(754,921139219441970303187357696050),(755,6369444191570174390306302847279154),(758,963853888912629777),(762,9150688575525389566132),(763,626472622208523642102921724048),(764,175930249535536),(789,517282369375258677201055587897399556145186),(791,136354072559711),(800,28992077918),(807,14351864145614343323654),(808,70729023460506727251017897),(809,14499438098204019736582),(810,108202698242195238399959087),(811,14315123789751604543522),(812,2312442300355490579888528234397714),(813,14942159955973048975366),(814,15089733908562725388294),(815,15089887040847405711394),(816,86441406191729420733243409),(817,1058442130840871051),(818,3514655),(819,3547451),(820,1058466323049431179),(822,14698143894),(823,3449113),(824,3514649),(825,13208332681419566997542),(827,3318043),(828,3383583),(829,307042983687456028022492430370),(831,255041945144283802426570653710),(832,963869287847886934),(833,3547423),(834,3318049),(835,14499591230488700059682),(836,4612194984015730294826),(837,14794739135668052885538),(838,3187043),(839,3187015),(840,96217939001483),(841,3186983),(843,15302631569),(844,3186987),(846,8670987639222433071242),(847,38689574254271261716135983),(848,139104396017880),(849,13429788193594314154028),(850,4722789847075960176654),(851,28412671679800195573694478),(852,38689795660229544629288974),(853,1058448728716075162),(854,3186995),(856,623994626214584604382704558251),(857,1914089222441615402),(859,1914056233065988110),(860,33067857343278268256500813882572209388418291269666),(862,3547447),(863,3383611),(864,4722789854223926706202),(865,37783396497499936804036700),(866,103366643802251),(867,14020088512500852293692),(868,108202661326189092844003375),(869,711649014735487006),(873,76473450448211049077776560),(874,38689094431744367366684686),(875,3547457),(876,810742502202212376),(877,2028448957264014187361744988487686),(878,14647165200672710262850),(879,3318099),(880,14942313105852063088706),(881,15052993570294320398402),(882,1035908187906162790),(886,3023183),(888,94018647244934),(889,10551929453568162258970),(890,96217939001489),(891,1089951383434608754),(893,12655605966224877092896),(895,4722789871818260496410),(897,13208413754460270772294),(898,1094503917571096746),(899,125358889861273),(900,3514715),(901,1139543212648317130),(902,1080944184179867760),(903,1116972981198831736),(904,1053922586415644778),(907,108505815239912319534039088),(908,247605539200129040543652315146),(909,10551893412126692425745),(913,1499231),(914,3416427),(915,130872086713497819736834095),(916,3481963),(917,9335137998564903846033),(920,277331515939597768003812868140),(922,76472675234545006568734752),(924,1049465169229701263),(925,284757342233196325944452268058),(926,10671472667),(928,3383667),(929,3416435),(930,3449203),(931,563012083009699888),(932,38689869460746878073782314),(934,96768768655375),(936,12322906983029065572431),(938,120409141239903),(939,1441222257086300177),(940,122408203798455938494070850),(941,5111766449598198907507825234026591),(942,1058448728715903115),(943,316940156329556390618482655263),(945,136128068501605072126751667825461470355474),(946,1010267275345448851108805279782),(947,222849156487367540645478612998),(948,16175104221),(949,4722789854223926640666),(950,1117027414004408500),(951,4722789853673566847002),(952,1139544861982884040),(953,2040035),(954,38689869442725882091987023),(955,73148424792895005734387924),(959,1139544862251368668),(960,1441220608355901472),(976,684627416971264024),(977,487304290122605574901487157182466651111458),(991,563016481660272734),(992,9335169527061702738093),(1007,14315123789751940145186),(1008,1859767),(1010,819735405792378934),(1012,837749804301860922),(1014,80273610948686),(1016,16980418748),(1018,981864992377716826),(1021,1026919683100868776),(1023,2454431560583041301546289728946210),(1025,7896026202252887867535),(1027,1053937981860438171),(1029,32340979549718945017839630),(1031,1135006073687965820),(1033,1058470171877130378),(1034,122407096840658888262115334),(1035,14765711513),(1038,139103993299117),(1039,15302631624),(1040,1441222253462593568),(1041,14905419600110645796898),(1042,986403780672577695),(1044,851283146058317978),(1045,102816485294234),(1060,9150548933144977547322),(1130,95667176218673),(1131,196819561537571),(1132,15302631641),(1133,1657393389933232205),(1134,316941062027643773381307973646),(1135,51680335159311),(1136,576512433376854048),(1137,1292603465826435104),(1138,14295728268),(1139,76171255918323485374070989),(1140,3449209),(1141,3088705),(1142,3383599),(1143,202317723664401),(1144,3209981194294905790490),(1145,8486484160886587252763),(1146,28723642462),(1147,4722722284834474115089),(1148,4722789838828884639758),(1149,27717009502),(1150,4464634545523806421080),(1151,2072792),(1152,7969817691493336531089),(1153,576527280542302296),(1154,3481959),(1155,38689869460746878073749542),(1156,1855553423341944936),(1157,125358889926859),(1158,1508776251497447472),(1159,4722911480553876996144),(1160,1058448728514674830),(1161,11142297321521979711530),(1162,175929444130848),(1163,10671513742),(1164,576512433041326102),(1165,8670739917045080899614),(1166,10551947470165694996494),(1167,11142315338119512449038),(1168,1094477525801844870),(1169,7932924206644854997131),(1170,132506453770455),(1171,4125806661722910743014263376384913609589063714),(1172,73148646149317537614151818),(1173,1825612478804273427332049940922383),(1174,2629947),(1175,125359091310746),(1176,139100771729562),(1177,118208171548814),(1178,118208171557017),(1179,716157013415608374),(1180,963850593868234838),(1181,8670811983992216232071),(1182,995413725417734239),(1183,6752269523437428572296),(1184,3481935),(1185,3514703),(1186,3449143),(1187,563013731270230048),(1188,10671538203),(1189,85221144477754),(1190,3416379),(1191,1134987379708313724),(1192,837756952268292154),(1193,28186771550),(1194,139103523545288),(1195,14631485535),(1196,136905372762332),(1197,3481903),(1198,139104597278893),(1199,1396179110094872614),(1200,10671570967),(1201,7895994680899423969297),(1202,3383607),(1203,544999332492312608),(1204,2629943),(1205,4722614207239980056598),(1206,2810167),(1207,157783609884694),(1208,16980418780),(1209,1139531116812337362),(1210,3449175),(1211,2810143),(1212,3247018815225741262918),(1213,3088727),(1214,2547999),(1215,15369715807),(1216,563012083009781854),(1217,38689426680315922522431502),(1218,3547439),(1219,12618090910408166268998),(1220,576512432504307729),(1221,3416445),(1222,10671562899),(1223,102815008759955),(1224,842260551895662682),(1225,1058448728581857446),(1226,842269348257251467),(1227,1062978718233223343),(1228,2580791),(1229,819741997224288271),(1230,3383631),(1231,139104396017885),(1232,3416411),(1233,9335147007963584700620),(1234,1134993976173994014),(1235,1139547611096924190),(1236,1896072624640409638),(1237,136353804197974),(1238,73148646153823890047664332),(1239,8486484121853924925523),(1240,8929260079443331440723),(1241,13208413754460270542886),(1242,8929219545403860631647),(1243,819754099772031030),(1244,8633787858466026315806),(1245,8929278060856559296542),(1246,842269899086766219),(1247,9150670557827942449320),(1248,3481969),(1250,792729753094307879),(1251,76171219020309195453202601),(1252,1053962723422060682),(1253,139100905865274),(1254,10670497807),(1255,131949046661206),(1256,7651246166),(1257,102816753819802),(1258,16624574905800796888285198),(1259,8633918497494601515146),(1260,2028404386284037923462673126735878),(1261,2028404384168011861222355525255174),(1262,2170465435547780508135207559380998),(1263,86441664446142054620454934),(1264,9298275992726473170974),(1265,8634062633022300250250),(1266,767576023550124882096065527823),(1267,86441406191725022686732313),(1268,8053899350),(1269,824254950418817166),(1270,8053997654),(1271,1026919682631098536),(1272,7651115062),(1273,38687840053155602192662542),(1274,13651153631026661179442),(1275,1026941673937445009),(1276,6862977020473640075402),(1277,1089970077414260850),(1278,8486322025257252348046),(1279,1445688469694529562),(1280,255044061059638563850640809998),(1281,14429388878),(1282,8053768270),(1283,13208332681418425950255),(1284,16242229475),(1285,76473745632148873740386504),(1286,129207784136843),(1287,129207784259693),(1288,87421443268750),(1289,129207784038539),(1290,4722911480553876996184),(1291,13872528070709923864664),(1292,1139543212648317098),(1293,1693423836756484184),(1294,136128068440738034159215693611858126782470),(1295,1058448728581857422),(1296,963873134997454934),(1297,139104597278781),(1298,9298240006267967611082),(1299,226507985649696),(1300,1139544862318485724),(1301,16710811702),(1302,2028466290842674116885172300431366),(1303,1139545412208566500),(1304,128657558593683),(1305,316949224343168704206558650393),(1306,1139547611366039780),(1307,810742502202146832),(1308,6863008500583537827867),(1309,990912328639144083),(1310,139104060407989),(1311,990904628299333777),(1312,842269349196808334),(1313,96218677321870),(1314,284757342233196325944452268046),(1315,8633913992245169840270),(1316,11585073225236054728730),(1317,657603620183785518),(1318,1139544311086096586),(1319,1103514963975757970),(1320,38689869402176441069002778),(1321,122406174417886809864421391),(1322,1139544311153205436),(1323,986391134678106271),(1324,824254950485901447),(1325,1134973634403524686),(1326,716154810164428846),(1327,1094503367077224661),(1328,131953073455153),(1329,131951059410991),(1331,14020088508102268911676),(1332,1657393389933256752),(1333,3449191),(1334,125359158419656),(1335,1026942225639637192),(1336,15089999657227509891106),(1337,1080963428250878096),(1338,1103507267595632840),(1339,125358889951436),(1340,136904500256972),(1341,1053941280395296874),(1342,13872528070710125060121),(1343,113643749973274493660618777),(1344,1855553422805008432),(1345,828761847507370120),(1346,1058466323049701515),(1347,119856901996639),(1348,16175104212),(1349,87421510361227),(1352,1769677),(1353,136353804820632),(1354,15369683039),(1355,963850593868234847),(1356,1094477526070542490),(1357,1802441),(1358,139104060383445),(1360,16617114724944771795730637837180223498),(1361,131955757547615),(1362,139103523545233),(1363,139104597270716),(1364,120410617782426),(1365,10551929440923711389721),(1366,563016481593081944),(1367,120956950577291),(1368,4722848418613416312911),(1369,544997683627417632),(1370,1002751380978961247444312219663),(1371,4612194976866287083552),(1372,7505387856700126030729720984199195),(1373,13356005721448725102666),(1374,1135007165749616694),(1375,134702725243050),(1376,27918336094),(1377,900821639964467334),(1378,1139539913509281994),(1379,14698143886),(1380,188569935560726),(1381,28455207006),(1382,1396163716932059167),(1383,576519582283063310),(1384,4722776353871411855374),(1385,4722789838828884672534),(1386,7464236255727811446923160220729378),(1387,851283145185804318),(1388,120960976511003),(1389,38689094571355955815170065),(1390,36573216146123571549315086),(1391,8117522242974715674764),(1392,38689094625413994817773590),(1393,3514711),(1394,1062978719844090060),(1395,4612231017210527318076),(1396,4722929496601989464156),(1397,262474119589653374185372729350),(1398,139104530301141),(1399,4722789869067065245721),(1400,1053937981860438159),(1401,1802329),(1402,139103523504328),(1403,4464621029226359152672),(1404,12507189738243388162054),(1405,13651153627726985224245),(1406,10671538191),(1407,76473708765686172980248776),(1408,891425031574052344718489354278),(1409,1441220607819079727),(1410,120960976576539),(1411,1080980472493310064),(1412,1049465718582927530),(1413,1085496718383251629),(1414,70375052902432),(1415,8043496572600890507354),(1416,139104597278907),(1417,15089945614031377539106),(1418,76171292834334579537576138),(1419,563001634427633696),(1420,792729753094414482),(1421,9335137998015014060236),(1422,16617195862012337906097615151594356742),(1423,2028466291749552967052931537059858),(1424,284758853980834210783664201807),(1425,684613669787197518),(1426,990912328102273183),(1427,626468388938756412872705859722),(1428,1139543212648267957),(1429,4722888963654916227154),(1430,103366642786331),(1431,8117544760972852535436),(1432,8117522258919379107980),(1433,1139544862318362829),(1434,238047958712342),(1435,1139540463399272636),(1436,87421240958991),(1437,940910601039015798629649203260),(1438,9335169527061367455961),(1439,12618090908207934595091),(1440,8929215044004330766538),(1441,132506990485680),(1442,103375480398456633684475911),(1443,1094504467595583690),(1444,1441222257891827744),(1445,9335137999114123043026),(1446,12322848430735546228806),(1447,465561775529117575924051373723523167567906),(1448,1026940022388064396),(1449,222108463186019),(1450,1085496717980950733),(1451,1630361895557636173),(1452,13318999609771288756258),(1453,120409073901718),(1454,8929210537655118545042),(1455,1089975025887764626),(1456,73146911988722182323912850),(1457,8929066404872709161106),(1458,7896057746693142413398),(1459,129205234262155),(1460,1441220604195110944),(1461,1090000317138518221),(1462,1139539913509396685),(1463,9335169527061300076717),(1464,8929070911221921120426),(1465,797232803033186448),(1466,13208413748962376736809),(1467,11437508310083813433366),(1468,10551929453568162258958),(1469,1026942225639629000),(1470,9335137998015148269772),(1471,86441553801713007995387935),(1472,851282596369686674),(1473,1094477525197996179),(1474,8117553796212002873523),(1475,1338782651207984607975840436797446),(1476,13355924648406880313355),(1477,9335169527061703000269),(1478,626472622208523650349258932396),(1479,12618090910408166268950),(1480,1504258906229694478),(1481,9003105586046356021395),(1483,100615985512595),(1484,792729752825897095),(1485,1080962878159519856),(1486,1058449279075868826),(1487,708177872841491411418101317646),(1488,1085463729074946190),(1489,8486322025257252274310),(1490,1080947483117223969),(1491,120960977551507),(1492,4612231017210124394528),(1493,12550660238),(1494,614092012594657280801826586802),(1495,1094478076094660755),(1496,111829881506892948957519927),(1497,963831898680205359),(1498,1040428282691272873),(1499,103366643761299),(1500,8117486211428514922634),(1501,9335079442422691332250),(1502,13651113095330338922551),(1503,1103514961828012178),(1504,103366643671194),(1505,9150670557278186627245),(1506,96218677100583),(1507,98416425255046),(1508,1950085030084952078),(1509,8929066404873044705419),(1510,564555066033151200969620537478),(1511,1135039063399309484),(1512,118210050646163),(1513,98967590600782),(1514,842273747041992855),(1515,9335137998015349260457),(1516,8929291605748087439565),(1517,9298244509318241558704),(1518,111829918476942290041921591),(1519,11031603344631304355874),(1520,1878064824006098994),(1521,4722789847626051567654),(1522,1396179110363324454),(1523,931005871798895159291025457210),(1524,29922832695026112912244742),(1525,8855148803289835233310),(1526,76171182131347188388020378),(1527,8855491099955487432747),(1528,9298140900131283918875),(1529,716156463526002742),(1530,8855504630003004965036),(1531,73148092724462484783751307),(1532,963870386017198219),(1533,9298249004114326233183),(1534,103366643605651),(1535,10671472779),(1536,13651113095330943262770),(1537,129207784546474),(1538,711647911263723535),(1539,86871082655759),(1540,1139542662825058485),(1541,4722722293080878473238),(1542,12617969311018801094687),(1543,12550660246),(1544,1085496717980573866),(1545,138554572284028),(1546,1657393389933265000),(1547,827016490277817630130642173966),(1548,563001634427650090),(1549,1080943080641011759),(1550,981883686357368922),(1551,96217938968711),(1552,96217938993287),(1553,120407194804371),(1554,8412526042313250930856),(1555,846779546095444138),(1556,846779546095444141),(1557,133055739748507),(1558,810742502202261534),(1559,76473487157030168680571050),(1560,9335169527061367193780),(1561,846779546699489450),(1562,9298244509318241452204),(1563,851276548451590279),(1564,8670996655217579475082),(1565,8855473044873370263623),(1566,101716571013289),(1567,9335169526511208620205),(1568,1139539913509036205),(1569,1135039063197065294),(1570,37783396502000237560561704),(1571,1504261105521385542),(1572,9335137998564903846064),(1573,100953939833754847493406734),(1575,14429708435),(1576,13758857364),(1577,76171477310785256680046680),(1578,986391685037899935),(1579,1135040155125456974),(1580,2028466291749516073564784185065478),(1581,8486321992267675230262),(1582,277330306866150141094611181574),(1583,9335151511563211866284),(1584,8670987648018593210506),(1585,1058470170803527855),(1586,614092012926716688527107997874),(1587,990876590350139530),(1588,9298212957725321977899),(1589,1080994218401956011),(1590,8633787863964255625246),(1591,13577348635934797389872),(1592,1026919682631073959),(1593,995413179554291858),(1594,76171219020334484220641449),(1595,792729753027223687),(1596,788223404620783751),(1597,10884029392041627942946),(1598,15302557841),(1599,96768768532615),(1600,1085496717980590253),(1601,1085497268139139241),(1602,247606446115881703097323814922),(1603,7505115550093248009750285254524978),(1604,7969898747490334834833),(1605,96768768688143),(1606,1139547610761617589),(1607,1139544862318485692),(1608,8043492043707663343646),(1609,12765628834750780792858),(1610,824252750724522122),(1611,120960977617083),(1612,139104597278901),(1613,120407194738827),(1614,100615985438855),(1615,1508732266602610702),(1616,5111781311528574055189794104524888),(1617,9150404799260976144438),(1618,8855355999667476488335),(1619,623996742093032377855321178280),(1620,16107872400),(1621,986380138286637190),(1622,9298212923638247186507),(1623,96768768655499),(1624,76473561182725833286451372),(1625,92368641532038),(1626,132501754732559),(1627,127004197142558),(1628,128104850071694),(1629,9298280541963685331113),(1630,842269899086880907),(1631,6936818041062713122950),(1632,15302615194),(1633,120408805466259),(1634,9335156008563756302517),(1635,87421443252359),(1636,1085496714558021774),(1637,15235178663),(1638,13208386729564038815782),(1639,8744810635517526139046),(1640,1116971880478531599),(1641,96768767614991),(1642,1089950282311655439),(1643,16175112368),(1644,1135033558256771143),(1645,614091105974070521880817033383),(1646,792729752087707787),(1647,9298276032309361516649),(1648,100615985512601),(1649,6752296548333794738314),(1650,96217938968721),(1651,9298240006267967209642),(1652,9150675058121249792105),(1653,9150639029324163661929),(1654,1116991675178483832),(1655,9298249001915302977622),(1656,13355924648408021327914),(1657,126458133012614),(1658,1058449279075877039),(1659,1058442681200779430),(1660,100953940049925980071518222),(1661,13651113095330339184727),(1662,139104060399804),(1663,125359158403287),(1664,76171477310752275358351477),(1665,124806650757288),(1666,8412557571359201657000),(1667,1441218404366417937),(1668,7626810007715158032282968411603056),(1669,11585046203638290464813),(1670,9150404784419448447030),(1671,9150548930945954291766),(1672,13872528070710125273191),(1673,500184299868763656465291255862),(1674,1085463728873414795),(1675,1035914781552861214),(1676,16242204855),(1677,103367622207080622914215958),(1678,13577871088677286715496),(1679,626472622208523650349258932401),(1680,9298240006267967250602),(1681,846779545692618803),(1682,120410617364555),(1683,9150666042131673710736),(1684,1396179110363324438),(1685,1139513522210095258),(1686,1035927975088218151),(1687,8486484121854260568154),(1688,125359023661201),(1689,963853886832238615),(1690,70729023428980979902242951),(1692,7896044219949998620695),(1693,963870386016215063),(1694,69518842685763405895426071),(1695,132506453770393),(1696,1035926881885814886),(1697,9150620988537844391975),(1698,233104854622302),(1699,1396163716931960863),(1700,8486484108109022879815),(1701,87421510344839),(1702,11806492730052850343968),(1703,1441222253529522201),(1704,11437247068317056942099),(1705,6937153602757642903437406078885910),(1706,100954456558789183211757615),(1707,8670811988390934077609),(1708,747786514375139103323181146126),(1709,11807051242930184871984),(1710,16644964481),(1711,121510598746198),(1712,1035914785915191329),(1713,9150688561780017922200),(1714,1085463728873529489),(1715,792729753027199111),(1716,1711436585126035516),(1717,132505514180694),(1718,842273747645841542),(1719,8486466127797655748697),(1720,12617998495),(1721,8744598960837414461610),(1722,511805950012342414503751356693258778845218),(1723,747805852612901954708832616486),(1724,1058470171944280203),(1725,102816082550929),(1726,5111736737221653426897430506045472),(1727,7627097173532180577970737516093488),(1728,247610677356250354299502420008),(1729,1094495670428688586),(1730,1085468127255666827),(1731,1058442681200550027),(1732,1914089222441812010),(1733,824255500577259655),(1734,10671497355),(1735,9298240006262598221958),(1737,8892294512816187367510),(1738,4868347801425356497520979045900320),(1739,12483747926),(1740,15302590609),(1741,15302074513),(1742,117653515804703),(1743,16980541628),(1744,1139544860908814445),(1745,226507784413232),(1746,132506453778651),(1747,6973693518111768363158),(1748,842257802512646278),(1749,139102919475354),(1750,125359091187865),(1751,9150427321111833264248),(1752,9150301213174770221176),(1753,846824135369212455401122619414),(1754,203417369329699),(1755,1085468127255675049),(1757,806231754809622662),(1758,83568118472735),(1759,7969961829224621981831),(1760,126458467762271),(1761,1139544861915775181),(1762,131956025983071),(1763,9335142497765948072151),(1764,133055269191775),(1765,136353804124255),(1766,138553095848031),(1767,990912328974688403),(1768,1139543761934319831),(1769,14362075190),(1770,117657945497624),(1771,16711893087),(1772,13577857559735456055400),(1773,13356005721448724906026),(1775,7969682573058819350665)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568002,get4 s2568002 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568002 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15565068a13033d 0x1b0c29887691b89 0x14046e08ae50ae2 0x11bc25f83ef0c12) (w 0x37121f7c97f12ae 0x255c2428a890eb6 0x2fec1f784f112fe 0xfbe2728dcd0c5e)) (q (w 0x2d7c1a1823b0371 0x272317c46f0e46 0x2a541a18c7d046e 0x18bc006811d0192) (w 0x1d540ce819f0056 0x11bc196816f098e 0x13c4238819c8d87 0x11c6196816f096e))) (q (q (w 0x1b0c2388a95125d 0xcb427283ef02de 0x11c62fd83ef88e6 0x375c0b786c3125d) (w 0x11cc1f784a308e2 0x116449e43ef865a 0x2892238ca89124a 0x140440b8a9107b2)) (q (w 0x11bc0d0819d00b6 0x11c419681130916 0x11c61f7895712fe 0x24f2239c81707dd) (w 0xcb4089819d02f2 0x36b2239c3ef08e6 0x128e205840514da 0xcb40b683d7033d)))) (q (q (q (w 0x1bc35443d788de 0x29740d08c1b1a5a 0xf5c3f68cc7021e 0x180c6e588710a62) (w 0x126c391863f0bf6 0x128c551832d1846 0x5b433444e5952a 0x4d231fc46f065a)) (q (w 0x43c0ce866982f2 0x10dc1df863f0fda 0x1c1c27884c714da 0x11bc61184e516d6) (w 0x13a454a832d07de 0x1c8c23884730082 0x18bc1eb8a9689cb 0x1d544c7819d021e))) (q (q (w 0x11c423984e502de 0x2baa1ebc32d07de 0x37441eb437b86f6 0x26d42aa8a8687df) (w 0xfbc4aa8501076a 0x11bc1eb832d0a2a 0x28a2238c97f12ae 0x11bc2658971145e)) (q (w 0x2e042e7447387ae 0x10ac5268563154e 0x17ec24c8aed0bd2 0x13c4497816f02d2) (w 0xcb439186051536 0x11bc23884cb12e2 0x25c41f7416987ae 0x11c40b483d70996))))) (q (q (q (q (w 0x34a44cc8a4887df 0x13a407a8345108e 0x5bc2298041154e 0x13c4497838d027e) (w 0x37546e48b6b1536 0xcb439183ef1ba6 0x11bc23884cb12e2 0x2b12196c16907ae)) (q (w 0x25cc4858dc30b86 0x2a6c2788ca90826 0x25c423981690626 0xf5c23784710996) (w 0x205c083832e82d3 0x132c4b88169065a 0x41e23783d708e2 0x190c466416991f6))) (q (q (w 0x41c586432d8c92 0x190c32288ca87af 0x11be03d879c87df 0x1a92238c107162d) (w 0xbda239c10703c2 0x31b43eb44e583ba 0x1456649879489d3 0x2aea2e1c32d11a5)) (q (w 0x41c60c462f8796 0x1a9629888ee8c7f 0x1aa63e481a90f11 0x226a361c64b10f1) (w 0xa8413f471d8c96 0x35c08681348e47 0x1d6e2c18b428eab 0x1f4a40dc28b06d9)))) (q (q (q (w 0x41c47048fb8e06 0x191c32588d291c3 0x170e1f785c2925f 0x1e0a49ec08b08e5) (w 0x1fea4abc79303c2 0x31d24b9c2c3045a 0x25cc19e497f8392 0x7d45cc4973867e)) (q (w 0x5740dc8b189333 0x24844eb49b582c2 0x28be14f8d669387 0x29360b0815d0379) (w 0x29760b0815d0fd9 0x6e2532c6471825 0xd146134a87846a 0x1f4a546c36f0506))) (q (q (w 0x5ec19d4a8f8352 0x78469e87d282f7 0x2a5e603826a952b 0x2a7e45c81e1107d) (w 0x24f43eb4aa38516 0x1b6a49ec8b9107e 0x41c4a943c98792 0x41c4b789de92a7)) (q (w 0x1ec14a86d492df 0x41c09349df820e 0x2a365468372824f 0x1f5237fc1070dfd) (w 0x315c43c4ac59922 0x64e083819295d7 0x119a0cbc107032d 0x41c0ca4467820e)))))) (q (q (q (q (q (w 0x6660838198832b 0x129a255c1070955 0x41c23544a7820e 0x11b6083846c88d7) (w 0x12b2234c10708d1 0x41c1ff44ad820e 0x1006083840087ff 0x100a1fec10707f9)) (q (w 0x41c46e4403820e 0x23e608388f891bb 0x2ab236ac1070da9 0x41c48c4aad820e) (w 0x2bbe0838aee9233 0x1efa481c1071205 0x41c32047bf820e 0x2b060838ac08c83))) (q (q (w 0x2b2a47ac10711e9 0x41c1cf4acb820e 0x28ce0838a32873f 0x2b4a3b7c1070edd) (w 0x41c5a64ad3820e 0x1ce0838072961b 0x260258bc107182d 0x41c4834981820e)) (q (w 0x2cae0838b2a920f 0x312a47ec10711f9 0x41c3534b4d820e 0x2ba60838ae88d4f) (w 0x1b02573c10715cd 0x41c6a246c1820e 0x1a2608386889703 0x1d1a34fc1070d3d)))) (q (q (q (w 0x41c55b4747820e 0x1d260838748956f 0x260a5cac10717c5 0x41c5004983820e) (w 0x237e08388de9403 0x2b6a3b5c1070ed5 0x41c5594adb820e 0x29460838a509567)) (q (w 0x28525ccc1071941 0x41c6294a15820e 0x2fee0838d5297c7 0x154a268c10709a1) (w 0x41c4c44553820e 0x304e0838db29313 0x2b82487c107121d 0x41c39a4ae1820e))) (q (q (w 0x6ec0158280820f 0x296239ac2c505fe 0x207c4ac4c178056 0x1ca60cc40b115a) (w 0x2b8c2354c4b84fa 0x34ec27687c2989b 0x2b26564846889db 0x2e4245ac6471169)) (q (w 0x17ec60c4c5391be 0x31b61ca846c98af 0x7da564c0f51591 0x9f263ac27d005a) (w 0x221239cc27b0e72 0x65a648c3cb19f2 0x22c2004ca180f6 0x10fc05d86da9a6f))))) (q (q (q (q (w 0x4b405881929a7b 0x55437b40b181ca 0xd1c1b64d45833a 0x86410f865b0382) (w 0x9b413581d903be 0x1bda6a9c6d7130a 0x1bda6c8c091011a 0x6126d6c10f0212)) (q (w 0x1a0c32040ad815a 0x15b26dcc1991b67 0x9ac1e18dc1842e 0x1e641468cd507fe) (w 0x25c5d04dc590ee 0x19a633484f09743 0x15b23aec16b0eb9 0x1d843154dc987e2))) (q (q (w 0xd2c32081690dae 0xaa43ae4dcb8c8e 0x21043a389191186 0x67467080e31b5a) (w 0x22ac6e5885702b2 0x191c25f880510ca 0xeac0d487d911a2 0x102c464829509be)) (q (w 0x28926e6c8ad103e 0x250c46183fd0786 0x22ec47a8747072a 0x233c3b985fd13da) (w 0x234432388771b9a 0x102c464829509be 0x37363cc88ad103e 0x374632086d706d9)))) (q (q (q (w 0x37366e688ad1b35 0x23226e9c1690d99 0x262c5604dd58822 0x37761a5876a9baf) (w 0xc4a66ec00d19b9 0x37426f0cdcd115a 0xfcc5974de3868a 0x37843cc81a90fb2)) (q (w 0x373427888ad0e0e 0x247c6e288c2965f 0x3354565895b1282 0x10141f8864b1192) (w 0x13c424b8707119e 0x56442b8dcd115a 0x1bdc61088270512 0x1f64597815502ae))) (q (q (w 0x2cbe6f087990352 0xc413c82170ed5 0x31c42b813f0dee 0x2546728d7b0dea) (w 0x6ac3cc81a70fb2 0xda41418b2f0f6e 0xa2c6ea427986ce 0x6ac3cc8279104e)) (q (w 0x2a0213ccb2f0f6e 0x85c19c436982d2 0x1bc6c880c904d6 0x215c0ac8bab181e) (w 0x256c1b685f9068a 0x1e640b48acb0d9a 0x1edc0d387d90356 0x3682540c647165e))))))) (q (q (q (q (q (q (w 0x1cdc1b685a3068a 0x114c32681690d9a 0x104427888c918fa 0x22b454088d109be) (w 0x2cbc3db81ab0f32 0x137c1b089f69503 0xd2c4ff85f893ef 0x85c4fd89f711a2)) (q (w 0x31fc14089f9053a 0x215c09f86f70062 0x33946bd86f5018e 0x9e45408073012a) (w 0x1f640d58799115a 0x9e659787b7034e 0x1edc0d586970f31 0x5f24fbc8ad165e))) (q (q (w 0x9e44ffc06702ae 0x36644fb8c7d08aa 0x69c0d587d90f32 0x9e64568b2f0f6e) (w 0x23824fbc2210edd 0x192c0834a81868a 0x2cbe1f383d8820f 0x19f466ac9451a8d)) (q (w 0xb1406383428cfb 0x5c406589c89b23 0x290c520800e9b43 0x1bb41ff4dc5846a) (w 0x161c5f646ed94d2 0x107437f45878ad6 0x160c3ad8b369b9b 0x378620e84ac9bab)))) (q (q (q (w 0x1f6a6f2c2e10c6d 0x13d446249a7934e 0x24bc2028a789bcf 0xf62497ca65116a) (w 0x9b403943e987d2 0x22d43b48a649bd3 0x2f3245ac92f09e2 0x3324497c00f0016)) (q (w 0x2f36325885894cb 0x2c1a664c64b119d 0x19344644b078c9a 0x31d663a827a9bd7) (w 0x21526f6c5fb1bd5 0xc4430e4def856a 0x37ce2498d5c9be3 0x33b26fac64b1189))) (q (q (w 0xa040394df78c96 0x37ee4b88a789bf3 0x33226fec5fb1681 0x28f46fb4dff8c06) (w 0x380e32688969c03 0x1ed2702c64d0fad 0x19344434e078c9a 0x382e39685809c13)) (q (w 0x37d2706c61b0c65 0x29e43614df594f2 0x306660c8cc88d87 0x33263258a791179) (w 0x383e45a8a9d1511 0x210c3dc82b51591 0x335c7074ac98c96 0x13bc70088b49c1f))))) (q (q (q (q (w 0x383c14d829f1bf6 0x37ee20284ef116a 0x10146fd851314f1 0xd645648bcc9c03) (w 0xe3c29681ef1bee 0x182c45a841d12f2 0x2b2432589e89593 0x22d42d784fb0c6e)) (q (w 0x2b2628b84ef08ee 0xb2c066800d1771 0x163c5648dfe8597 0xf2c22987070b4e) (w 0x2a2422480630e3a 0x37d43618e0109de 0x37ec28988b50b06 0xd7c1654ac9880a))) (q (q (w 0x173c31b82df0c0e 0x112422a84530822 0x101428984ef1512 0x37ec2c18ac909fe) (w 0x2c844d54bcd916a 0x2b246648bcd1832 0x29dc22480630e3a 0x1b0c6fa8e011512)) (q (w 0x37ec28985710b06 0x10142778477116a 0xa2464f83fe9593 0x75c325879b19a2) (w 0x169c5908cc90a5a 0x2b2403984110ae2 0x26ac20e8979071e 0x2df46fa86c30796)))) (q (q (q (w 0x2cf423b8405116a 0x2df427d80630e3a 0x22d41c58485091e 0x192e60c840509de) (w 0x192a4bcc9711169 0x13bc4bc8a890892 0x173c3f08c648c97 0x38c0ce84ec9593)) (q (w 0xccc377897508d6 0x332416583950ea2 0x1b0c23b86030c0e 0x1c7456488b505be) (w 0x26ac6fa80630c6e 0x2df4229844908aa 0x315c5448a770e0e 0x10444bc864b0b5e))) (q (q (w 0xb2e45a84ef080a 0x3572325c4db1715 0x3572361c2cb0bf6 0x22e2377c2cb0bfa) (w 0x2e4113471d8c9a 0x158455c82490036 0x2c84292804909c6 0x22e458b84f5072a)) (q (w 0x1ca4482894110c6 0x268425687430e02 0xf2c20e84690dfa 0x97c23b86ef0c9a) (w 0x122470486c31bd6 0x1cea124c2cb1aba 0x1c72271ca451672 0x3bc70284e30bfa)))))) (q (q (q (q (q (w 0x1b0c6f5824901c6 0x381c2448e0908ee 0xf2c1658d5d092e 0x138e0d389e68493) (w 0x1e5c03e8a451bd9 0x1bbc38e864d18fa 0x11dc1e5824900e6 0x2c1c1c484891c12)) (q (w 0xb2c6f98d5d091e 0x136c1f58e0c8493 0x35742478df3160e 0x12246fe82cb116a) (w 0x35742478b0709b6 0xb2c1248e031be6 0x193443a4249916a 0x23042c48e0c87d7))) (q (q (w 0x123c58384db0c9a 0x92445a8df31aba 0x2bd2124c2cb07d6 0x244403942cb881a) (w 0x137c12484f087d7 0xf0c2014249916a 0x1b0e20e89e889b7 0x652377c169144d)) (q (w 0x260c416407980f2 0x23e237ecd5910a2 0x107423647018492 0x1cee12481688e3b) (w 0xd1445ac24907ad 0x152c641861c92f3 0x15a41f38ae48a97 0x26ae14d8c288c3b)))) (q (q (q (w 0x21ac2658b4b0c65 0x105450289e7883a 0xad42dc85bd0ba2 0x20c44a987450c22) (w 0x279a522c2490c02 0x18445028877082a 0x133c42349e78ba2 0x133e2ff8877148a)) (q (w 0x18c41ae854b17a5 0x373409f833d1a56 0x133c4358b11097e 0x17444f385bd0552) (w 0x211c12489530e8a 0x18445028877148a 0x1074267886a8a97 0x1844502854b1656))) (q (q (w 0x21dc27a88770492 0x133e2fe88710bf6 0x19451484cb07d1 0x21cc50c85830ad2) (w 0x1dcc4378a35099e 0x133e1548acc80cb 0x152e2d281690e6d 0x21d24f3c2371519)) (q (w 0x3bc2344a058516 0xa542d14a3588fe 0x2ae614a8126948b 0x2b0257ac2490edd) (w 0x2c864d08b078492 0x21ea59cc743160d 0x92447a4b4b8c8a 0x30661248918979b))))) (q (q (q (q (w 0x69c5554c29856a 0x3196571846c98af 0x18a2641c6bd0c81 0x9245954c9f9bae) (w 0x33465718bcc9993 0xffa6acc28b0ddd 0x2f845604c919922 0x12b41e88a1c97c3)) (q (w 0xe444d084c30982 0x1d7c5608ab1072e 0x141c59543918796 0x6d42b043d18a1a) (w 0xdd41c84a1d8362 0x287420e875f07a2 0xe461e58ac10e4a 0x11b21e8c08b0331))) (q (q (w 0x1d7e256819907f2 0x1bb250ec24911c1 0x250456546ed8796 0x12726f5c3ff1abb) (w 0x3704135449d8492 0x37044768a269b83 0x168c2b889971032 0x184124849d0e7e)) (q (w 0x1cfe1e588850786 0x260c5af87051105 0x43c49c875d0476 0x35c4670819d126e) (w 0x258c0ac898f1032 0x6a40d587cb0f56 0xf0c1e588850e7e 0x1a02382c0610492)))) (q (q (q (w 0x9ec5da85271616 0x1f2a293c2371b26 0x378c5fe473f9b3a 0x2064048828b1272) (w 0x35ec5d58a8b181e 0x1841248411110e 0x1ace3598aca91db 0x1cfa4cbc4dd147d)) (q (w 0x56439f48ed91da 0x18239fc06111da 0x23b6087819d02b2 0x1e2c47681a90f95) (w 0x1cfc3c585ed0e7e 0x23b66548ade8bdb 0x289e205881f1a7d 0x28fe6af8131155d))) (q (q (w 0x133443e87051bd5 0x289c4438a3f09e2 0x1bc40c88690512 0x2eac4b1819d1272) (w 0x1eac3e58a21131e 0x92403081ab0352 0x220439f878b0bda 0xec08a893e8bdb)) (q (w 0x64c3328bcc8077 0x1cfe1ad8b648e0b 0x2d423d5c8811b35 0x35c0be493f814a) (w 0x2886141812692c7 0x2b2a1d3c02f074d 0x191464f4a3f8e52 0x237c17b4aaf8ae6)))))))) (q (q (q (q (q (q (q (w 0x2d461a283d69617 0x2d9612d825719e9 0x17b40d080e312d5 0x1f2c045886892d7) (w 0x1bc124828b12d6 0x25ae40c883303c2 0x20cc124828b1305 0x260a4b5c96b1032)) (q (w 0x2acc4f449838492 0x25ae4b588190bda 0xb3264fc5ed0ddd 0x2a941894d3f81a2) (w 0x357e3268d58954b 0x19626cec0b50cb1 0x374c4f3465985a6 0x38c60784ec9b83))) (q (q (w 0x1e2c17b87ab1bc7 0x1bbc32082950d7a 0x10441985ed0492 0x73c2f78c5e9bdb) (w 0x205402481528bdf 0xbd4569801b0172 0x19dc3e584ed032e 0xdbc1a881c11af6)) (q (w 0x17b442f87ef10fe 0x25ac020831f1066 0x1af447a86651bda 0xa3c14982490c82) (w 0x9242f687ab06e6 0x1e2a0a9c88d0d9a 0x9242f681530eae 0x17b43ab41538d9a)))) (q (q (q (w 0x2a9233bc2490d9a 0x13b448c47579102 0x1d5c1aa8d7b05a6 0x1bbc1b78293051e) (w 0x54c30f86770f16 0x20cc2f687ef10fe 0x9244b58041063e 0x174410241538d9a)) (q (w 0x9240b481528cef 0x1d5e1a28a1c82a7 0x18d24b5c5ed024d 0x286255fc359157e) (w 0x17cc5444d7b846e 0xdbc1a2899f0c6e 0x221c44081690d9a 0xed41d34ded8bda))) (q (q (w 0x15240f7827f0a5a 0xe9c6f68680874f 0x5a43668a8d045a 0x1040a988870bda) (w 0x37b6124896b0506 0x85c2ae85711891 0x1ca41b78a8d068a 0x13d40b48acb0d9a)) (q (w 0x25ac1418ded1106 0x222444085ed0492 0x54c4438d7b110a 0x4f42d6496b8082) (w 0x8b42ae8571191a 0x1042f68a8d042e 0x2b2c39481690d9a 0x4f60a988870492))))) (q (q (q (q (w 0x1b3409e828306e5 0x17b444184f502d2 0x222c2fe8249110a 0x1044448d7b12d6) (w 0x27a209ec153110e 0x12c451d496b8a2e 0x24e41ec86ab019e 0x309c0168a1305b6)) (q (w 0x15bc2d48a1f1326 0x312611b856b1806 0x2e74506816518c1 0x1b3c4c58629068a) (w 0x190c2f6828306e6 0x10411b856b0ae2 0x2ed46248680991b 0x1046408237191a))) (q (q (w 0x30d2624c153110e 0x2882646c5ad1ae6 0x23ac5464a218bda 0x2884646852f0c2a) (w 0x54c44380410bda 0x2234624888d0c86 0x14bc0b4890891d7 0x8b45108909986a)) (q (w 0x190c6778c4911d6 0x54c443804112d6 0x2422475c13d111a 0x221c0208237045a) (w 0x2426446864302a6 0x1ce40e48dc11869 0x1042f6890918ea 0x22343218153110e)))) (q (q (q (w 0x1ce6475813d1442 0x21a24b5c283193d 0x1bc2b783c31bd6 0x221c63a827d1976) (w 0xf3c4344c4982a6 0x15e415b81c10cb6 0x15742dc802303ba 0x1d1428f82d10a42)) (q (w 0x14bc34089050e52 0x13d43a48acb12a6 0x8b44428c351976 0x25ac6248217046e) (w 0x217c3f7887f0492 0x221c02088891066 0x220c09e888d02a6 0x1a0639c888b11d6))) (q (q (w 0x197c371839310d1 0x15740ee85790aee 0x2414394851f0a42 0x30d427a8acb0a5e) (w 0x85c11b822d110a 0x1fbc43f80411892 0x54c443883310be 0x9242eb85d91106)) (q (w 0xe4e44685d31116 0xe4c2bbc2830ddd 0x4f447586810492 0x222a09ec8890bda) (w 0x1cfc61343939442 0x149c2fe81cb0726 0x8dc0a988871412 0x4f6020813d09f6)))))) (q (q (q (q (q (w 0x17b420889890f15 0x4f440c8153110e 0x49c445413d8492 0x25cc6398ac88727) (w 0x149e5c981cb0586 0x21f2340c3cb0d65 0x85c4348681154e 0x22142938d93184e)) (q (w 0x18dc31a85710b06 0x35aa293c2491102 0x4f429386b38bd2 0x17ec0a988870082) (w 0x17b44bc4527827a 0x1e2a293c5270e73 0x221a39fcd070812 0x1ace09e81530d66))) (q (q (w 0x374c44085ed0e7d 0x27b431b84d71032 0x4f41248b510b5e 0x1acc2f68153110e) (w 0x201c19d45278a4e 0x320c17946b3867a 0xf5a3a4c2a90e7f 0x341a403c2490bda)) (q (w 0x17b43d5878b1ba6 0x2ad448c48eb8492 0xdcc4118ad311f2 0x177c15e496b8f02) (w 0xbdc30a80490036 0x23a40c9819705ea 0x1b34368867912ca 0x1fbc43f8d3b12d6)))) (q (q (q (w 0xc7c41985ed10be 0x2234124813d0b5e 0x222c29780410a4e 0x1040ac833c857b) (w 0x38c607496b8e72 0x1f2c4b582a91232 0x1041248833057a 0x26243d5878a857b)) (q (w 0xaf23d5c2490bda 0x65215ec88b11d6 0x180c2a648eb9b66 0x1cc4d58c27046e) (w 0x221c293813d057a 0xaf639c804102a6 0x1f2c56d83cf0a75 0x24c04c88690f16))) (q (q (w 0x1ca449c86570abe 0x2b2c5c983530c46 0x22142e885df100e 0x8dc65c82171212) (w 0x1fbc43f8c27046a 0x4f441985ed10be 0x104293888d0492 0xaf40fc888b0e72)) (q (w 0x1eac6f182f68c47 0x190435e883303c2 0x188c40c80410492 0x54c44385491106) (w 0xaf609e85fb057a 0xaf22a4c159067d 0xaf612485ed0aee 0x4f42f685fb0725))))) (q (q (q (q (w 0x92464f43938506 0x188c0a98bb28c47 0x1ce612486408c47 0xd0a358c6b11919) (w 0x7b4490893902ba 0x9ec3018d8718ea 0x149c15e86b1046e 0x54c4438393027a)) (q (w 0x1eae02086231032 0x337458c81670135 0x172450947ef84fa 0x1eac3f786ab1242) (w 0x8dc13d827d005a 0x4f429382bd0d62 0x20641c98153110e 0x1f6a020c0410c46))) (q (q (w 0xd5c612413d934a 0xf2c256415386b6 0x20c441e82bd883a 0xaf43ec4393906a) (w 0x149e3e487cd0faa 0x20ea311cdd70c59 0x1ac64218649142e 0x210a3a8cd5d0ea1)) (q (w 0x27f23d5c83b0bfa 0x1fbe11a8bcb0c06 0x201e30184fb0a59 0x14b42d58cb90779) (w 0x313447a48198bfa 0xa542384833872a 0x6ac3b4883f10bf 0x1e0c26f88451072)))) (q (q (q (w 0x6745f987a50dea 0x343c41948838d22 0x180c2fd883b0492 0x2fc4418c66910b) (w 0x1bd40ce80990fca 0x220e416819f0d22 0x1eaa442c8850081 0x10742368d1b072a)) (q (w 0x242612489528f57 0x22144208cd10f55 0x1e9407181210082 0x26461088350342) (w 0x20c4441845b02b6 0x21044ba87aa9107 0x1e94020888512a6 0x38c5f9811d106a))) (q (q (w 0x330404c82490fca 0x5645d58691033a 0x47641888391106 0x5c12582d713b5) (w 0xdcc058812d03fe 0x188a00bc197025e 0x174c57440b18696 0x7ac1ab8b9a83ff)) (q (w 0x7c41f642d786b6 0x58438642d785ae 0x7c416b862382ba 0x9240d48a8085af) (w 0xa0c3eb879707da 0x9ec4ca808f00b6 0x8d400382d70502 0x30f412a8b9a87db))))))) (q (q (q (q (q (q (w 0xc1a3d5c2e104f6 0x1d1464348839866 0xcc44a98b8d110b 0x25ae154899304f6) (w 0x221668f888512a5 0x1f5c43a81a90cfd 0x1bc04c813f0786 0x244411b8b9d0ade)) (q (w 0x19fe50488b9110a 0x1f5c4d2c1a911c1 0xd1419882810132 0xa0c14e87970cfe) (w 0x19fe15481c912d6 0x95412b856b1109 0x19fc5cd822d04f6 0x2824300860d110e))) (q (q (w 0xaa416b86070c16 0xfb4162870d057e 0x1eac44142578492 0xfb616b8257060e) (w 0x1d4c186835f1a11 0x92417081691736 0x183430083070c0e 0x95c1f6822d05ae)) (q (w 0xc241868b9a8cff 0x220e6048b8c8f57 0x1eac3da847f17c6 0xfb411b822d0cfe) (w 0x180430688cb110e 0xb5c3038257060e 0x1b3400b836e84af 0x2b4c02486710cca)))) (q (q (q (w 0x69c47c88f502d2 0x229c40088630fae 0x183444340178492 0xfb60d388f885af) (w 0xa0460b805b0e19 0x7c4311467184ae 0x95c6c883430ce2 0x1f5c0d488dc8c47)) (q (w 0xa0c04b87970492 0x9ec39a806f011e 0xd1431182ff0502 0xcea311c25701c6) (w 0x188e12b86230606 0x6a43da8d9b0f2d 0x9fc14188e1034e 0xd143eb88a9060a))) (q (q (w 0x188c11a8c950492 0x9241f6467184ae 0xac386810b0f6a 0x1f5c071867100de) (w 0x188c12b8235192a 0x1ed423f801687db 0x221c063870d022a 0x38c3068303067a)) (q (w 0x95c11a8c951196 0x5e300862307da 0x158212bcb390b71 0x49c3ed4303947e) (w 0x188e12486ee87db 0x21043ec827916f1 0x225c0a488548ce3 0x1d7411d8b608cff))))) (q (q (q (q (w 0xcf428184b68e6b 0x16fe2fd85c10b7e 0x1a7a2e0c2490605 0x163c4df469f8492) (w 0xad43b7475d8392 0xe8e1d1852c8edf 0x2ed2296c64511e9 0x25b469447ab853e)) (q (w 0x34a44b48b4890c7 0x23761248b94910b 0x11ac236843d084d 0x18a422385e092d3) (w 0x5a43b0834b0162 0x24766d9891c8bc3 0x14ec19583470cad 0x199c4ec8919031e))) (q (q (w 0x2b824b5c2490c82 0x80c488496d81da 0x15224d5c23704fa 0xf0453749fd86be) (w 0x2cba1e0c133026e 0xa0c5eb4a1780be 0x124424a8afe9443 0x29be0458402947f)) (q (w 0x9ec55ac29b0ff5 0x2a5a57fc2bf1b6e 0x16943eb4a9794c6 0x21c42ed8868965f) (w 0x2ce6435887710e6 0x302a5a8c2491065 0xa2c5344b618492 0x6fe40f81be94d3)))) (q (q (q (w 0x1f5c3ee84e90b41 0x2ece1ca871c9727 0x1f5a5f1c3e71b91 0x8d457f4c098516) (w 0x226460088949817 0x309e6268bcc982f 0x16ee2dd841d182d 0x10e260bcbfb10d5)) (q (w 0x22c3e94c33889a 0x1f4c4dd82569893 0x8dc2b542578fb2 0x31ce07a846a989b) (w 0x21d2328c6511849 0x358c31b4b4b9696 0x9246e84c838c1a 0x32366de87c8990f))) (q (q (w 0x30ba64fcd591191 0x31ac2ca8c2f839e 0x32e61ae89fa98d7 0x337604c811f0345) (w 0x13c42298dc70eed 0x1dde5fe81a288a7 0x3042129c51304a5 0xe1c4d142338466)) (q (w 0x134e2698b8a9347 0x35325a4c6471691 0x8bc5d04b8b8c9a 0x2e861c48dc2845f) (w 0x29fa5ecc3f517b1 0x346d04a7f8c86 0x2c9e0068b269823 0x2cda5b2cb651899)))))) (q (q (q (q (q (w 0x2db447347f18fe2 0x277e32689de91cf 0x221259bc1cd1511 0x125c51f48858c8e) (w 0x164e6358592947f 0x342259dcb4b1675 0x192448745c38b86 0xde61bc8d3c921f)) (q (w 0xe9a5a5c16b1b89 0x3439a43a7853e 0x2db63248d7e8e6b 0xdc2196c32d1731) (w 0x192450a43718492 0x277e0d489de8c93 0x2c20ffc64303fd 0x5cc5fb40b18c8e))) (q (q (w 0x190e04b8b4a82e7 0x161a277c4ef1b8d 0x18441964587846e 0x191e4718194865b) (w 0x340a2dfc5bf0b9d 0x31b2471c35d06b2 0xa0c3a64a158202 0x2d2e2148a888e9b)) (q (w 0x18a5ccc3c307f9 0x2a24202844916fa 0x237c4d94bf792e2 0x10046a4887c98d7) (w 0x30b2677cc9118db 0x26ca51bca3700f6 0x1f6c3eb87d31a2e 0xd3c3ed4d098f96)))) (q (q (q (w 0x11dc2354d1f8f9a 0x11be23787dc9a7b 0x2e426a4c07d0f2d 0xe5426d4d4d9aba) (w 0x1d0c2dd89b089b7 0x284c4d545bb97c2 0x356616f87fa9363 0x2b924d8c9b118c1)) (q (w 0x161430e4d6b8b32 0x1eb407688348b0b 0x21ac0a488469ae7 0x8c463a4d7b8f92) (w 0x24006809a9aff 0x32b6656889c8137 0x361e3e98d110fb5 0x1dea58dc5851635))) (q (q (w 0x21d26c8c7d7052a 0x32626c9c7d70116 0xa7c55a4c998bd6 0x36861ca8466956b) (w 0x94e2b482530add 0x34626d9c2490edd 0x9c440c4d198b5e 0x30ec43a45678ace)) (q (w 0x20ec08087d29033 0x75c0f08df89877 0x370620a84689b7b 0x25541c6858d0c71) (w 0xa6414e8c2c9b87 0x371e0b28cc09b8b 0x5fa6e4c7d11b35 0x1f4419e80c30d2e))))) (q (q (q (q (w 0x1d24355469782ba 0x9ec3e189b503ae 0x287c48d8d570126 0x15723a4c31f04be) (w 0x18144dd841109d2 0x1f744da8343042e 0x1c940f68dc50faa 0x2b5c0f787d31582)) (q (w 0xaa4276824906ae 0x254c4a282f305ee 0x1d240eb81eb0f86 0x92456b83571b8a) (w 0x1f2c53f8cb683db 0x18243ed81690ea6 0x131250fc7dd0bfa 0x120c2408d5787ca))) (q (q (w 0x2ab4363855d19e2 0x1f3c3e387d91376 0x11fc41947c78faa 0x181c4ddc7cb09da) (w 0x85c3cf87c70c0a 0x13a434087cc8f8f 0x1f1c3ed8cbb1b8e 0x1c944c58a1f0fa6)) (q (w 0x9ec10b87c91582 0x37143a487d503da 0x1f74124835715ae 0x1e7c3e8834506be) (w 0x1d2620681be83db 0x4ac32447c78fa2 0x1f0c20882f70fae 0x251413f81d703e2)))) (q (q (q (w 0x1f1c3ed813d12a6 0x1e7c34b86cb0126 0x4ae0f686c50fa6 0x240c09ec47711fd) (w 0x2c443e385d10fb6 0x4ae095824909be 0x26644de86970d95 0x28f2095c1ed0256)) (q (w 0x15c427487dd09be 0x37143eb824906d2 0x4ae09582830542 0x24ec3e181d70e7d) (w 0x1b2c12482a9057e 0x2d9c6e2815d0676 0x4ac48d8cf5173a 0x37240f6831f04be))) (q (q (w 0x7b60fa82808257 0x29d21b4c9bb0f3d 0x1a5e26f88ff1536 0x1b162038a771b31) (w 0x207a39fccd1171d 0x107451947c78fa2 0x1dec47787d69237 0x14c44868b909377)) (q (w 0x1e4c5008788921b 0x343c3584a1f8f06 0x1f41468a00947b 0x2b5e1248ab094eb) (w 0x2b2a65dc2491b99 0x37464828dc58492 0x1c0a6e9c3cb07fd 0x30526ebc39509ea))))))))) (q (q (q (q (q (q (q (q (w 0x92447b4c158ae6 0x4ec17181349bc7 0x37ae02f83e88277 0x1e0a4bbc9771469) (w 0x40433288310e36 0x1daa6f6cad311ea 0x13dc5954df38442 0x160c5768b369beb)) (q (w 0x37de6ae8cee966f 0x1e326fdc1a90f05 0x14c43c94dfd8352 0x28e651c88349bff) (w 0x1c72700cdd70dc9 0x1c763e687d91a2e 0x1eb2701c29f17ad 0x92443e889b14fa))) (q (q (w 0x3816124836e94fb 0x23ea4b4c39712d1 0x23ee3eb87db1a2e 0x13c249ec2491279) (w 0x73c4ae86010eda 0x23042ed88b89c0f 0x382644388c9112e 0x381a706c28b0b45)) (q (w 0x9246fb4e0789be 0x21f46eb88929bef 0x2f8243ec89b112a 0x2cb620e8dcd165a) (w 0x1e7a6e6c6071c0d 0x3792703c7db08fe 0x3ec6a84de585ca 0x13862708a549aa3)))) (q (q (q (w 0x368a2c2cb550b09 0x13d44284a5582d2 0x316c41e4b5590a6 0x368e110891298b7) (w 0x1bc2707c27b00e5 0x1bd46b28c210212 0x1c842a246f199ca 0x38461248d5c9acb)) (q (w 0x1aaa709c69b0455 0x4fc4754e159242 0x134423182f69c2f 0x12ea231c6410d7a) (w 0x6a43eb4e198a62 0x37ec3e14e1b8f2e 0xd9c6ff8b6c9bf7 0x1d4c3b0862b0c06))) (q (q (w 0x37fe0b486cd0e6e 0x6a43bc8791144d 0xeac6ff4e1d834e 0x1df43cd879d103e) (w 0x6a43c787910f0e 0x12fc70e8e1b0492 0x174c5ee478789be 0x38417381809bff)) (q (w 0x2b1a033c00d00ce 0x22fa070c15b1a96 0x9e437741818ae6 0x352e224813485cf) (w 0x21fa6acc9711ab1 0x141c44788ab19f6 0xd3c3ce4cfb8a1a 0x1f721a7c78d0f36))))) (q (q (q (q (w 0x37f43e64e1f9a3e 0x16ee2dd8ac09c43 0x1f4c3e685db0fa9 0x298653086ee9c47) (w 0x1f6a712c9151171 0x15a2713c7b9034e 0x1ed202cc05904ba 0x9763eb867f18ae)) (q (w 0x2aaa714cae308d1 0x38ae3dd87dd17e2 0xb3a541c3091505 0x113c6a542cf8c0e) (w 0xb3e1678306889f 0x7c4116829b04f5 0x38b614a86ee9a97 0x189a539c1cb14e5))) (q (q (w 0x1b8c2ee89030886 0x1d84366836d14e2 0x1cdc2d0853d02d2 0x1d044fa462782d2) (w 0x38be44286cd08c2 0x38c61b6859d0c51 0x13c4719c4771559 0x2d965b28ce69c6b)) (q (w 0x339e0ab81550e1d 0x32fc32182351051 0x38de03e8dd29053 0x37d271cc2950f29) (w 0x196c51687130bae 0x1022ebc3cd0796 0x1d3c2f04df58bfe 0x18fc58985b30bc3)))) (q (q (q (w 0x1ca42b9834d0aba 0x2abc32086671702 0x2c4c2f045b38696 0x1b040c482f48bc3) (w 0x1af436b82ab1692 0x18271dc34b0c82 0x16c42338e3d8c12 0x6423545b195c6)) (q (w 0xf4c212865b0802 0x16f455d849f0176 0xec429988bd0b62 0x219c40486e3075e) (w 0x23d45718943115e 0x2b043a18b810e52 0x2abc223859b07de 0x8942b980b10696))) (q (q (w 0xf4e37c86eb10b2 0xdf45ab84f50a85 0x2c45c0872907a6 0xfbc2b985e11626) (w 0xa3c0e088590b36 0x260445782931012 0x16cc2f082b51492 0x199c457880914aa)) (q (w 0xd2c2cd83ef0c82 0x2c642c88c50ae6 0x1f6c1bec0e31291 0xaac71d82f50d82) (w 0xfbc32086bd0162 0x2c642c834b0b36 0x65c0c980750281 0x9240d48e2c80eb)))))) (q (q (q (q (q (w 0x23940348cb087a7 0x1a62038c7d0d2e 0x21020a2c8210289 0x8c0f343ef8c02) (w 0x150e11b8b648047 0x2643ec81a911ed 0x24ec43b82810f32 0x8dc468864503ea)) (q (w 0xcfc09f8a09149a 0x59c37b45b1846e 0x26404b86f68b67 0x1a5e6d289588c8b) (w 0x2622375c2870ddd 0x262441348218492 0x1e643db81ab0492 0x252613c862291ef))) (q (q (w 0x209c64f841111ed 0x1e6247bc2790492 0x209c456831b1b36 0x9240b486cd11ee) (w 0x29b40be482784f2 0x35c09a8c890146 0x23de6d68d448147 0x1bdc4c4c57718fd)) (q (w 0x9240d080c71b1a 0x9e441380950dea 0xa5432686ee96cb 0x9e43cc88c90c9b) (w 0x182c4204b6596ca 0x327e23b81069913 0x9e4658c4df11fe 0x49a6a2c5fd119e)))) (q (q (q (w 0x22ac40285311aea 0x369612481690ea6 0x226426a85231681 0x233c4f685ff16fe) (w 0x1a0c30f82791b4a 0x31ba291c2490c82 0x18044678ce91aea 0x15c41a385231082)) (q (w 0x2014631856910ae 0x187c1a288271156 0x22ec5b287d91192 0x1d4c39b8d451412) (w 0x35d2291c24902d2 0xd1c1b988ab100a 0x33d468e8c4c9157 0x209c29888ab10ae))) (q (q (w 0x159431c48ab868a 0x226417c84d51b7a 0x2e7442b8b7f0646 0x1bcc338813f00de) (w 0x18044f688410202 0x1af445588cf0a46 0x1b3439b87530d06 0x209c12481690c82)) (q (w 0x232430f834504f2 0x282445d8b650fb2 0xc8c17a45239a8a 0x190435e80ed15a6) (w 0x2d960ab86909157 0x23de4138c2111ee 0x20a641388ad1051 0x2dfe018802b1221))))) (q (q (q (q (w 0x4fc07182790e09 0x1f6267ac16b0fb2 0x32f43cc88771942 0x210265ec827137a) (w 0x38c15482ff05f2 0x2a0419c4d1d83ae 0x23e403782811a3a 0x32f414188290fb2)) (q (w 0x23d432086650d7a 0x924413823501c6 0x230a19cc27919ea 0xf5a414c877159e) (w 0x32fc1a28a8184f2 0x1bdc0638249104e 0x262441343398672 0xce613c83390492))) (q (q (w 0x23444c4c34b1169 0x14ac6404cbd90ae 0x31ce23f8c729903 0x1bde0af81630ded) (w 0x28a265cc3591971 0x9246ee46d38da6 0x1fc65a187f09453 0x226426a86f70971)) (q (w 0x230c2b888770d02 0x160c2c78ccf1a6a 0x230c2af83c3104e 0xc7c3f885710b06) (w 0x23443b583450aee 0x92456587291452 0x157e67485a489ab 0x30ba37bc2490ed5)))) (q (q (q (w 0x1d7a514c22d1b9a 0x215a20fc41f01f2 0x209c4f3875f9692 0x7d449d49e784f2) (w 0x274628b89d09277 0x32f25a1ce11188d 0x2a6c6934cbd84f2 0x32f66a28cbc997f)) (q (w 0x16c41a282491501 0x232465e8d450a86 0x19140d045b1904e 0x4fc15488f10fb2) (w 0x9e45ce833b176e 0x2a0641382370672 0x26540d080990b65 0x209c09f86f30fb2))) (q (q (w 0x9ea19cc33904f2 0x27ec55a85b39902 0x19e419c86ab1056 0x234412489e70d9a) (w 0x1eac4208a811972 0x209c45682370c16 0x285a19cc5b113a2 0x9ec295856f1982)) (q (w 0x9f641388ad04fa 0x351c07181a30fb1 0x209c0eb827505ee 0xd41d98c5c9503) (w 0x11fc01b812f0c32 0x38c6d682f70f6e 0x19c43318035833a 0x1e64540828100de))))))) (q (q (q (q (q (q (w 0x145c12f827d0542 0x259433c859b13a2 0x1b4433788e90d9a 0x21042fe88cf06de) (w 0x16c41a2824904f2 0x2df43504037904e 0x554322412f8c96 0x2834409427d904e)) (q (w 0xa040fa852b1956 0x4fc37987d904fa 0x1b3433c89d1006e 0x9e4420882706de) (w 0x135201bc3450492 0x215c13c82170e7a 0x524660889884fb 0x4fc456827d0fb2))) (q (q (w 0x16c401b821709aa 0x9f619c885704f2 0x19c404a80350f31 0x135409f827d00de) (w 0x19bc01b82170472 0x1b4433c896511d2 0x17f4467836f0d9a 0x145c13c882704be)) (q (w 0x215c2d8859b13a2 0x210412483450672 0x17f409740358c16 0x15c11885b2806f) (w 0x13c41c384550822 0x209c45687691512 0xbd202bc0350b62 0x19bc096896701aa)))) (q (q (q (w 0x1b4407a847f12ca 0x210418c88cf0d9a 0x182c2fe834b16d2 0xa0c14f829b13f6) (w 0x209c01b88d100ae 0xce442b89d104f2 0x22b451387b7006a 0xc8c48c40358b62)) (q (w 0xde1248ad307ae 0x19c40808b0b024d 0x61c4e882791082 0x92432086bd0d06) (w 0x15e2fe88cf0c16 0xbdc07a88f70f6d 0x27440eb86410d7a 0x35602b87d90492))) (q (q (w 0x19144148a311131 0x209c06a827f00de 0x15c3ec8249006a 0xa0c17340359912) (w 0x207a01ac249006a 0x1e6202bc4f1115a 0x305414a8ce90426 0x35601a88ad0e8e)) (q (w 0x4b63db80f51825 0x10ec2488889169e 0x2324544892510ee 0x15c23b88d901aa) (w 0x22ec4568865100a 0x5a439b88c3006a 0x92447a8ae31286 0x22240968898825f))))) (q (q (q (q (w 0x2a244928bf70922 0x13c423b8035115a 0x233c67484d0825b 0x11dc1248035091e) (w 0x1e6414a89488427 0x4b4464821318fa 0x4bc468895509e2 0x92447a8ae3115a)) (q (w 0x2a6a097c40d025b 0x38b43cc421389be 0x2322097c279025e 0xe14456812f1512) (w 0x148a096c249025a 0xd1414188d11baa 0x1b341eb86ef13ce 0x9e4456824902d2))) (q (q (w 0x1924467412d825a 0xd445d88ad14f2 0x11fc083412f88ee 0x9f403b87b684fb) (w 0x2e44037807b0fb2 0x92413c88f51286 0x27c401a88bb10ee 0x4b44208601119e)) (q (w 0x1e64456840b12aa 0x31ac5c842a18822 0x1cdc4a18a6b0abe 0x23240b488f512a6) (w 0x18041ca88cf0542 0x4b4420824913e2 0xa8601a88bb10ee 0x215a096c12d07dd)))) (q (q (q (w 0xa5446184710a86 0x101c39b879901aa 0x209c464812f02d2 0x92401a8a0904f2) (w 0x215a06ac2a111a2 0x1b345a487d9181e 0x20cc0b480e301de 0x21dc38388890f6e)) (q (w 0x236406a8405124a 0x22ec13c88ad08ee 0xa844688249006a 0x260202bc40b00ae) (w 0x150c461812d19d2 0xa844688a09104e 0x1d7c02b88c9006a 0x1b3415088d104f2))) (q (q (w 0x134201ac24902d2 0x69465040578492 0x4b623f8c2681ab 0x1b74158841b0b79) (w 0x19ec396872f0c9e 0x934100859d0b02 0x2e541d7804d003a 0x19044c28ccd04de)) (q (w 0x2b043a18acb120a 0x4be27a830307c6 0x1eea13cc5d3155d 0x11dc47e85d309de) (w 0x12243dc87b50f5e 0x18243d88605006a 0xa863d784851512 0x1da2158c6050069)))))) (q (q (q (q (q (w 0xb9e15084f10f5e 0x1eea18ccd5d188d 0x23a468885d311fe 0xd412482a112a6) (w 0x1ec42ff87b90c0a 0xa8617387b50c12 0xb9e14a81a908e1 0x18ba19ccab90ef1)) (q (w 0x2a7424c436f89ea 0x179a1d9c5830776 0xfbe15a86bd0cce 0x6e2206c6030069) (w 0x1e8220dc15702aa 0xd9c5ca447182aa 0x1154033448f8ed6 0xd2033c15713fe))) (q (q (w 0x98419444d58bf6 0x2f82291c2b517ca 0x157e15a876f160a 0x16063c1807b1061) (w 0x16c63cd807b10f1 0x16ce3da80f5107d 0x10743d6847f1135 0x1a822f3c46b08da)) (q (w 0x27722fdc4cb17ee 0xa82317c2b7055a 0x19be276864581da 0x4e41db80290085) (w 0x2e44020402988ea 0x4e608080408087 0x1021dbc6451a65 0x191623b8489171e)))) (q (q (q (w 0x1a42338c07b1721 0x574387416d82da 0x19ee4d2879a8cf3 0xa0413d808f0506) (w 0x190c3ed833f068a 0x1b4612488b11056 0xd1412481a907ad 0x20ac32187db067e)) (q (w 0x80c4de879b1162 0x1b4454c800703ee 0x2314567889a8407 0x279447c43d78492) (w 0x190612486410d7a 0x27b2368c28304f5 0x238414186410202 0x1f6c1a282490b5e))) (q (q (w 0xcfc1a182a91086 0x31e467646419532 0x19040d4835b0f36 0x19063ed833f1056) (w 0x26461b8a4319d9 0xcfc10189210c82 0x19ea101c3431056 0x33743ed8a590126)) (q (w 0xd145af81f10da2 0xcfc12480090406 0x19045db870e8c83 0x2b3c55a8c8a8cf7) (w 0x1ca4458836f1196 0x234a368c2491596 0xb0443c86d106be 0x22f433d86410e1e))))) (q (q (q (q (w 0x226a36ec203006a 0x34446286dd1392 0x234a36ec6410e1e 0x373c25f86310c5a) (w 0x1bc20183951116 0x15c412d8ced1356 0x318c6308c4d0786 0x5a44a187610dba)) (q (w 0x282445e887911ea 0x190438782c10406 0x96e124867b068a 0x284c4d88a650a85) (w 0x22c446986d1118a 0x28241af889b10f2 0x22f401a833f1056 0x2aea316c25b0406))) (q (q (w 0x276a0a6ca67029a 0x238401080b70402 0x2b6c4838ccd0486 0x75c61287db0352) (w 0x2ad46c286430f36 0x5344658d151816 0x10546d588d30bb2 0x1d8439485bd0b72)) (q (w 0x5a45658a6b0e8a 0x35e446284f512a6 0xcfc5e583450c5a 0xaa412d80471056) (w 0x22c440488af10ce 0x282401a88bd10f2 0x2caa0a6c2490406 0x1ca42ad8ab10c42)))) (q (q (q (w 0x80e12483cb1596 0xc0c11383990631 0xd0a113c2490796 0xd74676414d829a) (w 0x16f2121c82b067e 0x226c4a987450d86 0xd0c154814d0a2e 0x96e1248035046e)) (q (w 0x13f412d88b11981 0x96e2798237029a 0x20ac4d58a4119d9 0x96c2c34319846e) (w 0x8dc415824319da 0x26c3058b5e8487 0x96c04c8dba84b7 0x180c18c833f0686))) (q (q (w 0x90c0a68bb5053a 0x182c5e54243846e 0x8dc0a686030486 0x9240d488ea8487) (w 0x1e6c3ed8243027e 0x33438780990126 0x336121805b00de 0x2c6414181a90c8d)) (q (w 0x4fc03787db0136 0x33419d83450486 0x336124879b046e 0x19e212dc0991b5d) (w 0x96c02d80cd0126 0x30440ce40cd8486 0x21e412d806f07ae 0x25c04c870f019a)))))))) (q (q (q (q (q (q (q (w 0x265c38380a28487 0xd143668e051c4e 0x344062833d02d2 0x5c404d89c91822) (w 0x33412188b1001a 0x23c38740a38492 0x6a43ed408f8126 0xf3c3b341698f36)) (q (w 0x8d40dc8303002a 0x22f40a684f5042e 0x1c6c09f80b30c12 0xd447a8adb0cca) (w 0x2024433831f0c0a 0x33443c87db118a 0x23c0b4879b0936 0x53612482430146))) (q (q (w 0x4fc0b9c1731251 0x1f6c47a86650e36 0x5a43cd80cd10f2 0x53412180a3011e) (w 0x92470b425b8492 0x40430388428607 0x534445825b15b6 0x28c047879b02d2)) (q (w 0x92443c82430fb6 0x21e403783d6811f 0xd2047c08f019a 0x9e43ce40a39706) (w 0x188a066c2951c72 0x1f1c189414d9b22 0x92429e84d082d3 0x96e124836c8487)))) (q (q (q (w 0x5a218cc6e31626 0xc4b441698816 0x92404588ea8007 0xdb60d4879286bb) (w 0xf5e3ee85f90f89 0x277a268c2491035 0x9242a545d981de 0x180e1248ada8a97)) (q (w 0x18163bd81a70ef1 0x18140d581a90f3d 0xb9e173884a8c0b 0x6c40d981af13a9) (w 0x18b667588c08c43 0x92420e85d31655 0x130c2bd8ae88c83 0xf34256457b8492))) (q (q (w 0x50c20f4643828e 0x191e58f83fe883f 0x34b233cc29b19ed 0x21d233dc95700fa) (w 0x10b401a46c39a92 0x181e3038034885b 0xd2161c2c30069 0x173c01a45eb8bd6)) (q (w 0x13f627e80348b9f 0x13ea368c9210069 0x171401a44fb8b5e 0x17362e680348b8b) (w 0xd22e3c5c70069 0x9241b945c98b92 0xb362d782cc86e7 0xd221cc5af0871))))) (q (q (q (q (w 0x92430b45e98bd2 0x186612486188c2f 0x1852309c2490c25 0x10ac01a46158492) (w 0x10ce2d784328857 0xd221bc5af086d 0x172c01a44318862 0x168e12485a28b97)) (q (w 0x16822cfc2490b3d 0x92431445a18492 0x183e2d7860e8c53 0xd2163c2c70069) (w 0x9242d242c98592 0x1b5612486d48b4b 0x282236ec5af149d 0x16bc3b646ef8b5e))) (q (q (w 0x1cbe1248aee8e5b 0xd23afcaed0069 0x16bc17447679346 0x1dae124890285d3) (w 0xd23b6c2491465 0x16bc4d6476f968e 0x1ede2d78b408f33 0x1dd23e3c5af16d5)) (q (w 0x16bc59e47758492 0x201612489f28fb3 0x2f2a40dcb150069 0x16bc2fa48278b5e) (w 0x20a62d78c2a8beb 0x2b3a0c8c1910069 0x92448348338492 0x215e5d780349083)))) (q (q (q (w 0x1f02432c5af16dd 0x16bc68047c18b5e 0x21de2d78c3090cf 0x1b02444c5af1719) (w 0x9246a746c18492 0x22661248ad09117 0x178a197c5af065d 0x92450d45e38492)) (q (w 0xc6e124831a915b 0x294245dc24917cd 0x16bc2e148c38492 0xcb62d7832c8b87) (w 0x239a2fbc5af0bed 0x9242a948c98b5e 0x233e2d78c128aa7 0x2f62468c24915c1))) (q (q (w 0x16bc26948e18b5e 0x13be2d784ee89a7 0xd2239c24908e5 0x360c01a48e794be) (w 0x23d61248a8c91d7 0x2d7a47bc9730069 0x92437f48f98b5e 0x240e4e180348dff)) (q (w 0x192a483c5af15d5 0x2a6401a464b8b5e 0x24862d789289233 0x354a494c5af16e1) (w 0x92437e49498492 0x254e56480348dfb 0x25b24b3c5af177d 0x9241c849698492)))))) (q (q (q (q (q (w 0x1a0612486808723 0x1cd2293c5af0a4d 0x9243a847358b5e 0x164e2d785928ea3) (w 0x2ce24b6c2491b71 0x92459749738b5e 0x265e1248b929303 0x114a4d1c5af16c5)) (q (w 0x16bc51f44538b5e 0x95e2d78256934b 0xd24d6c24917c1 0x9246a645bf8b7e) (w 0x27462d78c329387 0x2d724eac5af185d 0x16bc70449db8b5e 0x279e1248dec93cb))) (q (q (w 0xd24f6cb370069 0x9241b449f19932 0x2436124890c86d3 0x27da4f9c2491489) (w 0x9246c349f78492 0x2476124891c93f7 0x1c7248dc2491235 0x924596471d8b5e)) (q (w 0x15de124857693ff 0x1baa270c4e10069 0x9246f946eb8492 0x286e1248a609413) (w 0x16ea519c24914a9 0x33ea2ddc5af0492 0x9247184a3f8b5e 0x293e70a8034948b)))) (q (q (q (w 0x189a528c2491c19 0x9240a246278492 0x175e12485d6828b 0x34fa2c8c5af0b21) (w 0x9242f04a558b5e 0xd63c380348bc3 0x118a3c3c2491155 0x92438b44638492)) (q (w 0x22ae2d78a288e2f 0x123a097c249025d 0x9242af448f8492 0x157e2d788828493) (w 0x37a20b9c5af02e5 0x4840d045af91aa 0x7244e348838132 0x215c543833e91ab))) (q (q (w 0x220c0ac8da8938f 0x28a62e986149107 0x1f92441cbd11105 0x25c3f74a598c1a) (w 0x5644418923132a 0x25c11c8ba28fdf 0xb7c19e4239800e 0x3312441c1cf0482)) (q (w 0x74c31c86370b1a 0x248e34088308b1b 0x26566e284f51b11 0x157252fc87110e6) (w 0x371439486811a5e 0x29964c2873894c3 0x20f206fc0df0305 0x210442849239246))))) (q (q (q (q (w 0x14c46664a8190a6 0x214425d882c951b 0xad44fb4a9990a6 0x2ac62e8876a93ef) (w 0x10744bb4ab992a6 0x20a415849779556 0xfc43ec4aab88ea 0x125c24a870712aa)) (q (w 0x355c3144ac19072 0x20c2363c5d30d8e 0x19940df878301aa 0x125c69d87a5179a) (w 0x38cc42184890926 0x1c0206ac7c31072 0x20e40df87c30b02 0x34ec3c181a50926))) (q (q (w 0x20e42448493037e 0x315a0dfc7a50f86 0x105441a84b7027e 0x19945718a35171e) (w 0x11dc0208d3b179a 0x210c3d284df0f86 0x124e06a8845037e 0x6fc42184df193d)) (q (w 0x124c3628783034a 0x1f0c06a88451072 0x374c41a41bf8f4a 0xcbc41e85811286) (w 0x26945528bcd1062 0x35442281bf092e 0xe0206ac8390f86 0x175c33584a70982)))) (q (q (q (w 0x27d401080b5020a 0x20dc20e8b8f130e 0x4a40c3882f0fc6 0x1c1c1ef848b0082) (w 0x1d145e6870915c6 0x14f447e88311212 0x2b044228d0d0c26 0x20fc23b873b0ea6)) (q (w 0x210c41c80d5144e 0x31421b4105892e 0x20d40ad84b502fa 0x207c1f383f3020a) (w 0x122c24a87070922 0x2b7a062c0d51072 0x2ee2082c38d07e6 0x121422a8bf9127e))) (q (q (w 0x67c0ce8105070e 0x6fe0ad84cd1536 0x96402a80a500d9 0x2960be817f0336) (w 0x4fc6f08b1d1061 0x8407180e9014a 0x2b8c384846708d2 0x11540208bcd083a)) (q (w 0x20dc1c3843b090a 0x20d43d284770fc6 0x35441c80c5037e 0x48439f8040814b) (w 0x14042b4425981c6 0x1dd42fe883a865f 0x20f419780410932 0x264039828d1016))))))) (q (q (q (q (q (w 0xfc448581a100de 0x31f43c18a9b071a 0x2944188a89107e 0x9640ac882d027e) (w 0x3140df883508b6 0x96623b80d51072 0x2cc4175863d1579 0x20b412c834518a2)) (q (w 0xfcc1f880c502b2 0x2a6c41c80a5071a 0x2a6c052810501aa 0x236406280d51072) (w 0x2aac49b40a59072 0x20e446c845d076a 0x192441d40c58226 0x294421883f081a))) (q (q (w 0x3563a4841108ee 0x1f0a089c83911fe 0x103441d4259834e 0xa542a58531051b) (w 0x125c052883f1086 0x6ac3d288ff144e 0x44e08987831072 0x96a1c0c76f1075)) (q (w 0x11641e0445b8506 0x37463e43c1870e 0x124e41c8d9a88cf 0x152c41e85310701) (w 0xa541f888430e8e 0x1c1c248890b092e 0x289c278883f014a 0x1e0c08988451072)))) (q (q (q (w 0xd145b343818926 0x1b342fc825b105a 0x1f4376883d0e76 0x20c45f98b651022) (w 0xefc41a8295026a 0x207c266883f092a 0x211441c8dfb144e 0xe0424987830226)) (q (w 0x210c486883a8703 0x122c24b840d0082 0x289c278883f014a 0x20e40ce81790512) (w 0x3084408807d17e6 0x1f9441884930f06 0x27ca0bcc38101ae 0x15b439d85710e6e))) (q (q (w 0x1bb441e805d00be 0x13c441f84cd106a 0x211441c8289144e 0x124c3c1807d0226) (w 0x6740988b651022 0x5e40ab819f0702 0x4c62498dfb1062 0x1ac38384670269)) (q (w 0x5e6645807280d7 0x248c5288b4d042e 0x14fc41d830f1036 0x19243b587371286) (w 0x90c39d8bcd00ae 0x19c0df83d9106a 0x20bc3f181a70f86 0x4c43d28113108a))))) (q (q (q (q (w 0x20fc20380a508ee 0x20e43a488430822 0x9545d5836480cf 0x31f422a80ad0152) (w 0x20e403381a70f86 0x19e09887a50226 0x96c41683451ae1 0x1f0c08988450bf2)) (q (w 0x2a609887a5034e 0x19e41c88d900cd 0x19c056c1ab0f05 0x2b2033c1310f4a) (w 0x4c43d288391b32 0x130c315406780ce 0x104441f853d0632 0x1d842ee80a906ce))) (q (q (w 0x15c39d876b0d9a 0x1b143a48d0f1086 0x1f8c41b81ab0f06 0x4c43d28839105e) (w 0x211441a806705a2 0x56c66040678226 0x96441c80670153 0x1ac2033c1310f4a)) (q (w 0x3662056c73b0ea6 0x358a06ac83901aa 0xd1470241139536 0x96630484ec8263) (w 0x2941c382b10931 0xd9453b804286cb 0x20ec41888391536 0x1bc62c84028087)))) (q (w 0x250c57181a11b42 0x2f3407184ed01e6 0xeac020839516a2 0x1f8c41b881f19fe) (w 0x20d423b87a51072 0x1e7 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,846853145309220564802562342919),(2,14794586003383372562438),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(11,1080966727188471920),(17,10847144921538958262311),(20,4381532852081048213366829793575056),(26,74961554988635502066016287),(27,265742616732360726),(29,824251650810216583),(32,14362787926),(33,6774938895400495642829526541975566),(43,8121024600),(44,76171182131347187381174413),(48,14362820694),(49,1053963273782313164),(50,1139547611097399374),(51,12214255649),(52,9335133493865764847761),(53,8412404430827647246472),(57,1425454),(58,7890565457472423925014783756255249),(59,100615985504398),(60,10551749296938616569873),(71,1116995523670302840),(77,86871284777103),(81,842266599142613106),(82,119309226369078),(83,11275460745),(84,15302615199),(86,9150620988537374965814),(88,74962034730071763123576887),(98,66801084538983548340871222),(102,623992507273486406368644005937),(106,12215001142),(109,972878686729740438),(111,8117526762519073603724),(112,14698143879),(121,547235391828013745487357796406),(130,68916889240299377997856920),(131,1139531660124684320),(137,9150688563429486805144),(142,100067303481398),(147,8120565792),(149,6899870500373311791134),(150,544983388365463574),(151,1382802750310584181911351040286974821047517218),(152,21476384800),(156,963870379506655255),(157,972877035583225992),(158,2072665),(160,117570471193471488694116358),(162,435578046347533668746836626380672779640838),(165,122407096840672632358789126),(166,1080950781651451934),(167,163425615864568328255403278342),(169,8412566580757278351528),(180,8892357551114731790366),(182,120408268595339),(185,579422134970230590950306078835),(186,981886983952621703),(188,96768432128015),(189,995398333932847259),(192,9298194903193631940710),(200,9003029042994028437618),(201,1288047087694594070),(202,1288047087694594062),(203,1288047087694561294),(204,1288046537603203086),(219,91819019944070),(220,94018043199622),(221,98416089710726),(222,124804368777350),(223,8412701705239176405144),(224,14905419600110310195234),(225,92918531571846),(226,95117554827398),(227,99515601338502),(234,194621209362531),(237,2089335797133173826439968242941962),(243,10847144907794660253702),(244,10847144912192706764806),(246,1040427732599685255),(251,1035927981128999046),(254,7302553858654636807934968194465862),(255,563016481593196636),(257,37783175096033157212422223),(258,1693419988130340967),(265,2072777),(275,145657968840508863277921778094286139703306),(276,10847144907794660253719),(277,10994736881380184383498),(279,1085463729074856075),(281,1085496717980688557),(284,8671005642625087955083),(286,76473450479738993033724076),(287,1053937981860438154),(288,1053944578930204810),(289,66528037503049),(292,66499000275189672045895722),(296,76473450479738993235148974),(297,1058470170803470504),(299,70730646661362233630933022),(300,1040431580085157911),(301,21475328048),(302,708174246064032567532456902743),(308,1360149213027319846),(316,4612231017211802509372),(318,9335043359741346840601),(326,100063209373750),(331,2271877479334687806636249575604240),(336,14429650968),(343,11142189231282564972561),(344,1761394),(349,11289668611578937106450),(350,104576326629737570555781146),(353,102816485367922),(355,102816619585650),(356,102816350888050),(357,139103523504273),(358,819754100241612915),(359,56221839838157080735432850),(363,131953677172822),(364,8375664084311025746090),(367,139102986346675),(371,65893319920804791843020817),(372,9335169523761758765171),(385,85214298890254),(391,2535600817311215543840439949131810),(393,125359090770065),(394,1121522215793639576),(396,53171411991295245658427545308035973154),(397,175925014822929),(406,9298240003512141242456),(407,129758144422090),(412,5608458783282082086936),(422,11585118260682304167978),(423,7505115550092362133623752429551632),(426,307039355139028688265558687778),(430,355810211233259546),(436,529893348768790964247219265566),(437,129206173704365),(438,1035907085977788447),(439,896306371617738378730550288463),(440,175925887369248),(441,21475229728),(444,2028471242300489109506482273075206),(445,32040297801453765893636102),(446,10670530583),(456,37783175096029308653264927),(457,856725237389530740534217719834),(462,12027664488512367419398),(463,100957333674372041009610824),(465,8560329705973458714759),(467,8892371099301103132841),(473,76473708761182572614697112),(475,83566574952471),(476,109412029908202684592807978),(478,136355549880488),(480,8412710710239542059158),(484,145657470238016244339653328211612732047366),(488,10551893420373029634070),(489,7583555601),(491,11807051216545395376158),(493,15705137290),(500,121510666264714),(501,1058448727910498350),(502,1116979572227964958),(503,130872714015390714659561527),(507,968361341193633816),(509,1396146124410445865),(510,183623744045126),(511,183623744045070),(512,183623744012302),(513,1504245711217672206),(516,132506453704849),(518,1892466),(523,2028466291749516060052333485178886),(525,94018915754118),(527,856757880895007686586643243027),(530,12470404365078758055954),(531,12470512453668838203410),(533,120410819158130),(534,120410953375858),(536,120410684416114),(537,981902380739747955),(538,995415378779332754),(539,963886882650996851),(540,981901281160478835),(551,959382729375531144),(552,995412625906122888),(553,9335156008564830199923),(557,21476286524),(561,4464580488032479010854),(564,1540279456911474710),(565,1540279456911376406),(566,1540278906820018198),(567,9297870661063897899023),(568,5866762756954025672728),(569,463901001343385614),(583,2176927492972508094490),(590,29058531360),(593,132506453762201),(595,1558296054712647754),(596,1441220607819079721),(597,1558296054712582170),(598,1558295504352788506),(599,711652309847171095),(605,108203104088588605979025455),(610,30226576990133590396829762),(612,8633913992795529773222),(615,1396214296614461471),(616,175929444237359),(617,9335169526510470668403),(618,2039922),(621,12323339328593024638990),(624,139102516641906),(625,10551929466763308425241),(626,1396172513025007638),(627,6973707030560253272199),(628,8855491084563197567006),(629,26599578080260235488075790),(630,963870386419859479),(631,1139536064614686835),(635,194620672491619),(636,194621209395299),(637,15705333875),(638,129208120270962),(639,15705358563),(641,136355885326525),(648,1794264),(650,856725234659007280464064102416),(657,777520040665260331767813251119),(659,856725237389422654143160631322),(662,28723617905),(669,117570471175457090184601610),(672,13282160193960348811304),(673,9298240006267967332527),(674,13282196226605859799080),(676,103366643761311),(678,623996742093032377854448730280),(679,74959009283906837427200087),(681,1032479775976032704315389599826),(682,129207784169611),(687,626472622134709627167687671923),(690,15906463915),(691,581901641420481378008249491598),(699,1450016),(701,563013732679770189),(702,2535600816102142132265419658395682),(703,277331515939561726010775109666),(704,819734300642762767),(706,132506923581645),(707,76170997623352613364146330),(710,9335137989766931775669),(712,1103484175300837491),(713,72544293987523164351414387),(714,1080994218401956012),(715,12282224787),(716,1135039063399170220),(719,202317723697256),(720,1657386792527921200),(721,202317723697200),(722,202317723664432),(727,11142617126028152455182),(728,1116971880478400527),(729,8855256894083166822423),(733,70730646931578211273465906),(735,68312389427989571186147442),(736,58830449360938),(737,931007081019907730490600087664),(738,134705409581170),(739,15235440754),(740,15235178610),(741,14161436786),(742,124808731189362),(743,1099002567986659442),(747,11419263973348417458889450578661860031988794277894),(748,4169356017258729775121),(749,111829881547431942942285874),(752,20771621605576233810990787261303758882),(753,113652751979878864227467316),(754,921139219441970303187357696050),(755,846825948315481241548315213846),(756,139104664330354),(757,139104664068210),(758,14362001441),(759,9335174029561348718773),(762,9150688572223633391731),(763,626472622134642073172941340787),(764,175930249535536),(765,139104396017883),(769,355801964828868625),(770,86871620321313),(771,1499250),(775,1117019165787865203),(777,1693419988130267224),(778,206716307144808),(779,206716307144792),(780,206716307046488),(782,129758144512218),(784,247723820377620494),(785,393248),(787,20771641885508445931559944649900884002),(788,1711436585663037500),(789,517282369375258677201055587897399556145186),(790,9150666053128802877545),(791,19109822904843713564198842739080888326),(799,68723436568618),(800,4612231017210795745367),(801,12765556771658379026443),(802,103372345032980684209872918),(803,55497297290311987246700995496735031310),(804,66528037625944),(805,1139547061341495411),(806,7583563793),(807,14351864145614343323654),(808,579424854020289055635369484460),(809,14499438098204019736582),(810,108202698242195238399959087),(811,14315123789751604543522),(812,2312442301262406305528384630046738),(813,14942159955973048975366),(814,15089733908562725388294),(815,15089887040847405711394),(816,86441406191729420733243409),(817,1058442130840871051),(818,3514655),(819,3547451),(820,972862741932064904),(822,14698143894),(823,6715326495137976279063),(824,12322888959833657303057),(825,13208332681419566997542),(827,1693488158186807399),(828,1085496714558021798),(829,8486322008206566809615),(830,1292580925502439455),(831,8855419042361449373723),(832,486447589735653418),(833,3547423),(834,3318049),(835,14499591230488700059682),(836,563012083009732650),(837,14794739135668052885538),(838,3187043),(839,3187015),(840,96217939001483),(841,3186983),(843,136905372762331),(844,3186987),(846,8670987639222433071242),(847,481918149437308975),(848,139104396017880),(849,13429788193594314154028),(850,1657391190909968401),(851,2914918856409968099342),(852,86871082909729),(853,1058448728716075162),(854,3186995),(857,8633923006042299809964),(859,1914056233065988110),(860,33067857343278268256500813882572209388418291269666),(862,3547447),(863,3383611),(864,32989308665882),(865,1080943082922696719),(866,15302582417),(867,63140865400600210235863960776782397500),(868,108202661326189092844003375),(869,711649014735487006),(872,842271545871089778),(873,626471413245788026278073835696),(874,216190376380383246),(875,3547457),(876,810742502202212376),(877,2028448957264014187361744988487686),(878,1103499570611110003),(879,3318099),(880,14942313105852063088706),(881,15052993570294320398402),(882,1035908187906162790),(885,3154452512),(887,15436898419),(888,1085463728135282833),(889,10551929453568162258970),(890,96217939001489),(891,32989308600346),(893,12655605966224877092896),(894,747786514375157185341655736334),(895,50583642456090),(896,17594266599438),(897,13208413754460270772294),(898,17594266632214),(899,125358889861273),(900,3514715),(901,1139543212648317130),(902,1080944184179867760),(903,1116972981198831736),(904,1053922586415644778),(907,13245325261404917006384),(908,247605539200129040543652315146),(909,10551893412126692425745),(910,846820508149319997314792931350),(913,1085463728604979342),(914,3416427),(915,130872086713497819736834095),(916,3481963),(917,9335137998564903846033),(918,1117027412326383731),(919,47832447205401),(920,277331515939597768003812868140),(922,71031291804385585078034547),(924,432),(925,413),(926,10671472667),(927,517963990832963606),(928,3383667),(929,3416435),(930,3449203),(931,68727060914224),(932,16711975057),(934,96218407903247),(936,481941791085092943),(938,972895727280873608),(939,12683968544),(940,122408203798455938494070850),(941,1139543212648112304),(942,9335169526511208628397),(943,139104060350578),(945,136128068501605072126751667825461470355474),(946,1010267275345448851108805279782),(947,1139542662825287794),(948,16175104221),(949,8121122904),(950,4464634531228745654297),(951,1062978720179503218),(952,1139544861982884040),(953,2040035),(954,4243215057748501389391),(955,6936818032266620067982),(959,1139544862251368668),(960,1441220608355901472),(963,2250768519609297657881),(972,70730278001254219290083443),(976,684627416971264024),(977,487304290122605574901487157182466651111458),(981,1085494515534741673),(987,8117553798412569755763),(991,68727597858920),(992,9335169526508390031475),(995,1058466323318284403),(1004,9335169523761758806131),(1007,14315123789751940145186),(1008,1859767),(1010,819735405792378934),(1012,837749804301860922),(1014,80273610948686),(1015,118210050777247),(1016,1139543212715114672),(1018,981864992377716826),(1021,1026919683100868776),(1023,2454431560583041301546289728946210),(1025,7896026202252887867535),(1026,2213825487468602064910),(1027,1053969871657287846),(1031,1135006073687965820),(1033,1058470171877130378),(1034,122407096840658888262115334),(1035,14765711513),(1036,1080990361923018823),(1038,139103993299117),(1039,15302631624),(1040,3154378769),(1041,14905419600110645796898),(1042,986403780672577695),(1043,6899902034917157068915),(1044,121510196109427),(1045,102816485294234),(1049,58829979639822),(1056,517972787932479526),(1060,9150548933144977547322),(1067,846779544618819698),(1071,563012079787966481),(1073,1544797898066550806),(1074,9335169523209788039283),(1075,76171477031524700146016371),(1083,9335169523759611019379),(1086,59487983428382150590640564383324520527),(1089,626468390156264043585104724106),(1090,4612203964823819780118),(1092,626472622134709627167352127603),(1093,175925887229977),(1100,409871001766641678),(1109,1139513521807401075),(1110,206716307021912),(1114,491552),(1117,113648177709826069249294394),(1121,517946946456313882),(1124,8670987648570161209459),(1127,103371643597288691664085014),(1128,409860003831472150),(1130,9298244509315087335593),(1131,196819561537571),(1132,15302631641),(1133,1657393389933232205),(1134,26391433527334),(1135,3288653839),(1136,1067473522573025395),(1137,1139535512979595432),(1138,14295728268),(1139,1053963273782337650),(1140,3449209),(1141,990912328974811250),(1142,72543666460427196034056332),(1143,202317723664401),(1144,3209981194294905790490),(1145,8486484160886587252763),(1146,1441254696841199648),(1147,68915708536074926610923634),(1148,851280397144834163),(1149,886440030384621453999480692766),(1151,2072792),(1152,7969817691493336531089),(1153,70729060313450380912541810),(1154,3481959),(1155,1135043453391888462),(1156,420),(1159,66528037625904),(1160,1058448728514674830),(1161,11142297321521979711530),(1162,175929444130848),(1163,10671513742),(1164,842273747041992818),(1165,36574286205931623916429337),(1166,409860003831472142),(1167,11142315338119512449038),(1168,70730241085215083955568755),(1169,8633895941007986835498),(1170,132506453770455),(1171,4125806661722910743014263376384913609589063714),(1172,6936818044912748806259),(1173,1825612478804273427332049940922383),(1174,2629947),(1175,8412526041763293757582),(1176,139100771729562),(1177,118208171548814),(1178,118208171557017),(1180,963850593868234838),(1181,8671010148973494280327),(1182,594280738806936846278479700010),(1184,3481935),(1185,3514703),(1186,3449143),(1187,563013731270230048),(1188,71946493676244855658828510660783128590),(1189,85221144477754),(1190,3416379),(1191,1134987379708313724),(1192,837756952268292154),(1193,74962403881174953736159346),(1194,139103523545288),(1195,8486322008206566809616),(1196,136905372762332),(1197,3481903),(1198,139104597278893),(1199,1396179110094872614),(1200,10671570967),(1201,990876590685708428),(1202,3383607),(1203,1103481976277581939),(1204,3357573164031870754841),(1205,136123914096138964260731154650329780404230),(1206,17044175241230),(1207,23878314290927109606203414),(1208,16980418780),(1209,916146359718113035512695078962),(1210,3449175),(1211,299616249482075199291347124249),(1212,1548320),(1213,3088727),(1214,2547999),(1215,9298244509318174343337),(1216,13577884589029197217822),(1217,463901001410535438),(1218,3547439),(1219,12618090910408166268998),(1220,8389091360),(1221,3416445),(1222,10671562899),(1223,102815008759955),(1224,842260551895662682),(1225,1058448728581857446),(1226,517973337956999210),(1227,911200040096166688525549699102),(1228,1040428282691068039),(1229,819741997224288271),(1230,3383631),(1231,139104396017885),(1232,3416411),(1233,6899902032168378056819),(1234,9335110972568354627699),(1235,1139543207480066078),(1236,1896072624640409638),(1237,1058448728514699406),(1238,63779392602162),(1239,8486484121853924925523),(1240,8670987648018593210537),(1241,13208413754460270542886),(1242,842269899086848134),(1243,819754099772031030),(1244,8633787858466026315806),(1245,13577884589031882031134),(1246,842269899086766219),(1247,9150670557827942449320),(1248,3481969),(1249,56630687948814),(1250,792729753094307879),(1251,6936818041062712983666),(1252,1053962723422060682),(1253,139100905865274),(1254,10670497807),(1255,131949046661206),(1256,1103501769634365555),(1257,102816753819802),(1258,9334894774494520754291),(1259,8633918497494601515146),(1260,2028404386284037923462673126735878),(1261,8080637785666051260531),(1262,2170465435547780508135207559380998),(1263,508950190682718225),(1264,9298275992726473170974),(1265,8634062633022300250250),(1266,7505085835300621971024521898885170),(1267,6715263409007521685530),(1268,8053899350),(1269,824254950418817166),(1270,1139543212647850098),(1271,1026919682631098536),(1272,139102986346610),(1273,202317723697169),(1274,13651153631026661179442),(1275,4243233054552609906714),(1276,6862977020473640075402),(1277,113648177664750485859344414),(1278,139100771664031),(1279,56826413126651923451830359),(1280,31133049944360137064308750),(1281,14429388878),(1282,131946630225967),(1283,13208332681418425950255),(1284,481918149437284378),(1285,76473745632148873740386504),(1286,129207784136843),(1287,129207784259693),(1288,87421443268750),(1289,129207784038539),(1290,103366957998188231465033759),(1291,14631395471),(1292,1139543212648317098),(1293,131953073455136),(1294,4026925088),(1295,569507429509121524868411686926),(1296,9335137998015349202993),(1297,139104597278781),(1298,9298240006267967611082),(1299,16175104153),(1300,1693422187489157224),(1301,16710811702),(1302,2028466290842674116885172300431366),(1303,1085463728806281351),(1304,128657558593683),(1305,8389091376),(1306,12618117929806504124441),(1307,54408008319311277428695055),(1308,8043618185727237677083),(1309,990912328639144083),(1310,931005871429888218025383829558),(1311,1666451723256750181),(1312,842269349196808334),(1313,96218677321870),(1314,114859759342610678390005820),(1315,8633913992245169840270),(1316,11585073225236054728730),(1317,657603620183785518),(1318,124807120380038),(1319,71031291772857637833588850),(1320,202317723697199),(1321,122406174417886809864421391),(1322,950359589014364275),(1323,986391134678106271),(1324,968354193495605302),(1325,1134973634403524686),(1326,102814740168782),(1327,8634112117639532363818),(1328,69521277926230652866912298),(1329,131951059410991),(1330,303),(1331,14020088508102268911676),(1332,1657393389933256751),(1333,3449191),(1334,125359158419656),(1335,12322780866295170981919),(1336,15089999657227509891106),(1337,131953543487632),(1338,34155954825249060334985233),(1339,125358889951436),(1340,136904500256972),(1341,1053941280395296874),(1342,113648177610738079072419930),(1343,13872514559911175839769),(1344,70730646787462470421659686),(1345,824258247879999624),(1346,1058466323049701515),(1347,842269349062525062),(1348,16175104212),(1349,87421510361227),(1350,108203325485551235583762470),(1351,1035914782559182865),(1352,1769677),(1353,136353804820632),(1354,69519064483545852848431127),(1355,11142914371302220750890),(1356,7261682063565781206096727329161263),(1357,1802441),(1358,139104060383445),(1359,8855473083357954695207),(1360,16617114724944771795730637837180223498),(1361,8855473083353726836775),(1362,139103522988177),(1363,139104597270716),(1364,120410617782426),(1365,8154433776309922652310),(1366,68727597850712),(1367,563013732679901244),(1368,16442663000),(1369,66528037167136),(1370,8892357563211104788655),(1371,563012079788089376),(1372,614088989542148389490777800792),(1373,13356005721448725102666),(1375,1139540460647653546),(1377,900821639964467334),(1378,8634058098081557733406),(1379,14698143886),(1382,1396163716932059167),(1386,7464236255727811446923160220729378),(1387,481935743771099215),(1388,120960976511003),(1390,36573216146123571549315086),(1391,8117522242974715674764),(1393,3514711),(1394,1062978719844090060),(1395,563016481593065532),(1400,1053937981860438159),(1401,1802329),(1402,32438948806682),(1403,4464621029226359152672),(1404,12507189738243388162054),(1405,13651153627726985224245),(1406,10671538191),(1407,596756014607177867081553363110),(1408,891425031574052344718489354278),(1409,1441220607819079727),(1411,416),(1412,1049465718582927530),(1414,1504253408134668358),(1415,8043496572600890507354),(1416,139104597278907),(1417,15089945614031377539106),(1419,100954161410866409458188302),(1420,792729753094414482),(1421,1139543212648317146),(1424,347),(1425,684613669787197518),(1426,990912328102273183),(1427,76473192009125538680750227),(1428,1139543212648267957),(1433,1139544862318362829),(1434,238047958712342),(1437,114857251103395480815124540),(1439,12618090908207934595091),(1441,58829979639878),(1442,103375480398456633684475911),(1444,175930249535520),(1445,1085492869220458707),(1446,12323478983612450652174),(1448,463919145969901590),(1449,222108463186019),(1450,8634112156672665083962),(1451,1630361895557636173),(1452,13318999609771288756258),(1453,120409073901718),(1456,355810211233259542),(1458,11745353867),(1462,931042135330241528719900909616),(1465,797232803033186448),(1466,13208413748962376736809),(1467,11437508310083813433366),(1468,10551929453568162258958),(1469,1026942225639629000),(1470,9335137998015148269772),(1471,1058448728514551943),(1472,28455182449),(1474,8117553796212002873523),(1475,1338782651207984607975840436797446),(1476,13355924648406880313355),(1477,1441214007192444960),(1479,12618090910408166268950),(1480,1504258906229694478),(1483,100615985512595),(1484,183632065585222),(1485,1080962878159519856),(1487,708177872841491411418101317646),(1488,139104597401805),(1490,1080947483117223969),(1491,120960977551507),(1492,4612231017210124394528),(1493,12550660238),(1494,614092012594657280801826586802),(1496,111829881506892948957519927),(1497,103367400792108542871592982),(1498,1040428282691272873),(1499,103366643761299),(1501,9335079442422691332250),(1502,13651113095330338922551),(1504,103366643671194),(1505,9150670557278186627245),(1506,96218677100583),(1507,98416425255046),(1508,1950085030084952078),(1510,428),(1511,1135039063399309484),(1512,118210050646163),(1513,98967590600782),(1514,842273747041992855),(1515,9335137998015349260457),(1517,9298244509318241558704),(1518,111829918476942290041921591),(1519,11031603344631304355874),(1521,15772262570),(1522,1396179110363324454),(1524,29922832695026112912244742),(1525,8855148803289835233310),(1526,76171182131347188388020378),(1527,8855491099955487432747),(1528,9298140900131283918875),(1530,8855504630003004965036),(1532,963870386017198219),(1533,846820508149126327687409426454),(1534,103366643605651),(1535,10671472779),(1536,13651113095330943262770),(1537,129207784546474),(1538,711647911263723535),(1539,86871082655759),(1540,1080950775276232734),(1542,12617969311018801094687),(1543,12550660246),(1544,1053962721878532243),(1547,846820508149126328786988228630),(1548,3691397142),(1549,1080943080641011759),(1550,981883686357368922),(1551,96217938968711),(1552,96217938993287),(1553,120407194804371),(1555,48384350666774),(1556,63225878470678),(1558,810742502202261534),(1562,9298244509318241452204),(1564,8670996655217579475082),(1565,8486322015906839584791),(1566,101716571013289),(1567,9335169526511208620205),(1568,1139539913509036205),(1569,1135039063197065294),(1570,37783396502000237560561704),(1572,8486213898727913283599),(1573,96768432914478),(1574,1062978719843836079),(1575,14429708435),(1577,12322888959833657450535),(1578,986391685037899935),(1579,1288077324264357913),(1580,2028466291749516073564784185065478),(1581,8634112154473641828406),(1583,9335151511563211866284),(1584,8670987648018593210506),(1586,1932092074401251350),(1587,990876590350139530),(1588,9298212957725321977899),(1590,100953792421997815033094158),(1591,13577348635934797389872),(1592,1026919682631073959),(1593,12618117929805699014681),(1594,8486322025807343861928),(1595,792729753027223687),(1596,788223404620783751),(1597,10884029392041627942946),(1598,15302557841),(1599,96768768532615),(1600,8892389116445774422183),(1601,626472621396763309622911492248),(1602,247606446115881703097323814922),(1603,491568),(1606,86871619780641),(1607,1139544862318485692),(1608,100953940049993600305061902),(1609,12765628834750780792858),(1610,824252750724522122),(1611,120960977617083),(1613,120407194738827),(1614,100615985438855),(1616,10551893412126692392977),(1617,9150404799260976144438),(1618,8855355999667476488335),(1619,623996742093032377855321178280),(1620,16107872400),(1622,9298212975317508284491),(1623,96768768655499),(1624,16979533856),(1625,92368641532038),(1626,132501754732559),(1627,127004197142558),(1629,517964540790104090),(1631,9150666045431148118160),(1632,15302615194),(1633,120408805466259),(1635,87421443252359),(1636,63779392733266),(1637,15235178663),(1638,13208386729564038815782),(1640,343),(1641,96768767614991),(1642,1896063275570085919),(1643,16175112368),(1644,1135033558256771143),(1645,614091105974070521880817033383),(1647,9298276032309361516649),(1648,100615985512601),(1649,6752296548333794738314),(1650,96217938968721),(1651,1116980129165262968),(1654,1116991675178483832),(1655,100953940049995807582707726),(1656,13355924648408021327914),(1657,126458133012614),(1660,100953940049925980071518222),(1662,139104060399804),(1663,125359158403287),(1665,124806650757288),(1666,8412557571359201657000),(1667,1441218404366417937),(1668,886440030384621484789832400926),(1669,11585046203638290464813),(1670,9150404784419448447030),(1671,9150548930945954291766),(1673,500184299868763656465291255862),(1675,1035914781552861214),(1676,15235211379),(1677,103367622207080622914215958),(1679,7505105637502890508614596360028190),(1680,9298240006267967250602),(1681,846779545692618803),(1682,120410617364555),(1683,9150666042131673710736),(1684,1396179110363324438),(1685,1139513522210095258),(1686,1035927975088218151),(1688,125359023661201),(1690,70729023428980979902242951),(1691,1504245710949048351),(1692,7896044219949998620695),(1693,963870386016215063),(1694,1540350375411367958),(1696,1035926881885814886),(1697,9150620988537844391975),(1699,1396163716931960863),(1701,8892172917275381571719),(1704,11437373171306787553299),(1706,100954456558789183211757615),(1708,1139531664017686696),(1709,11807051242930184871984),(1711,7583686688),(1712,1035914785915191329),(1713,9150688561780017922200),(1714,15053083657681976754216),(1715,792729753027199111),(1716,1711436585126035516),(1717,76171182131347190468673708),(1718,842273747645841542),(1719,8486466127797655748697),(1720,12617998495),(1721,8043600154838469697559),(1723,747805852612901954708832616486),(1724,1058470171944280203),(1725,981886983951990811),(1726,5111736737221653426897430506045472),(1727,71032878224385271357874344),(1728,247610677356250354299502420008),(1730,1085468127255666827),(1733,824255500577259655),(1734,10671497355),(1735,9298240006262598221958),(1736,1080950781651591198),(1737,1080950779504091151),(1738,4868347801425356497520979045900320),(1739,12483747926),(1740,15302590609),(1741,15302074513),(1742,2312442300355490579888528234397719),(1743,16980541628),(1744,12618036865563303231567),(1745,91277847448039477437923375),(1747,6973693518111768363158),(1749,139102919475354),(1752,9150301213174770221176),(1753,517946396431958042),(1754,203417369329699),(1755,1085468127255675049),(1759,7969961829224621981831),(1760,1540347076943732758),(1761,9335137994165783691452),(1762,424),(1763,15302615227),(1764,86871687438366),(1765,2535600816101810032318700660940834),(1766,16980041901),(1767,990912328974688403),(1768,359),(1769,1504261105521385486),(1770,9335137998015148032176),(1771,886401642377635721902182555727),(1772,13577857559735456055400),(1773,13356005721448724906026),(1775,7969682573058819350665),(1776,12765664862997775466522),(1777,355801964828901393),(1778,139102986379445),(1779,9150638968851158327395),(1781,121510666264719),(1783,8855274888140710928435),(1784,9187577554574280925337),(1786,16711598166),(1787,8634112174271494742030),(1788,93469629595694),(1790,981863889644036127),(1791,916113412467674390415538610231),(1792,487322567697236210098364656279447784841295),(1793,9335137998015349252265),(1794,21475328032),(1795,9150296712869919252510),(1797,14315231909132372639788),(1799,96768433111086),(1800,335),(1801,14905446625006609326090),(1804,886401642377635721902182293551),(1805,1080950781652107297),(1806,132500815093791),(1807,7505115550092362196674147212738590),(1808,981871589849776161),(1809,7505070978810781734718419558088734),(1810,11806997197535364636704),(1811,1116979579208007713),(1812,1932092624492707862),(1813,5801393134317497642352485331558432),(1815,53337808931686455267356489541686280224),(1818,120954668654707),(1819,12322906976431190171665),(1820,1053921485226065969),(1822,15503671382)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568002 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10403384eb0f85 0x3cc708804286cb 0x20c4052840d1076 0x204408e87c28087) (w 0x20c4021807d00f6 0xa32021c0d50f06 0x11dc0208365072a 0xf5447540f3814a)) (q (w 0x29441c80f314ee 0x10b41818aa881e7 0x294033883914ee 0xe0c20a80628607) (w 0xc0c020849915ba 0x210c3d280f311ce 0x1f0c05284cd1062 0x1c0415884ec81e7))) (q (q (w 0x10c0df80f28607 0x3ce06a87831072 0x1ec3e181bf0085 0x3543c1883901e6) (w 0x372c41640439062 0x1f8c41b806f1756 0xeac25f8843105e 0x2a2441f88ff108a)) (q (w 0x20e4278881f09b2 0x11a407485d681e7 0x270c0568c59081a 0x20dc0208d0f072e) (w 0x2b8c3d2882f0fc6 0x2f344a1840107fe 0x18243778a24815b 0xffc1e180ad0562)))) (q (q (q (w 0xeac5e68943169a 0x23fc42284cd106a 0x20c426c8a89107e 0x3cc41c84f1103e) (w 0x20c44e1828c815b 0x2d9450887e481d3 0x1bc03e88111842 0x27d405c85d681e7)) (q (w 0x3a41cb841d1976 0x3cc1ff84011386 0x250c3a280c50082 0x20c45e68909015a) (w 0x207c26683ab106a 0x23fc2788845097e 0x20e441787e3106e 0x2b642180d50f06))) (q (q (w 0x250c41d876f1699 0x2a441a8bcd1386 0xf9c1f8883101e6 0x10c383848b0082) (w 0x1e0c41c80ad014a 0x1f44e1404381aa 0x474418883b1022 0x1e0c0218a2b0bfa)) (q (w 0x19c46fa404381aa 0x1f0c06a87831062 0x14c43df40ad8086 0x210c686883f018b) (w 0x20fc2968943015a 0x29447f88451076 0x2b43b484f0815b 0x2e1a056c0a51072))))) (q (q (q (q (w 0x13dc2db85bd05aa 0x8425288150e26 0x374c1ff80b3028e 0x328438d8401123a) (w 0x20bc3f187830b02 0x250c332883100ce 0x3544848745179a 0x145c02187c3106a)) (q (w 0x2b641ff40ad815a 0x19c3c185810e36 0x133441880430f86 0x2f3406a89430cca) (w 0x262c31440ad815a 0xfc431c40e98d9e 0x289a146c35f01e7 0x19c32643659072))) (q (q (w 0x3541b2883f0f06 0x19c2c0830286cb 0x2b406a80430f86 0x10343ae404386ca) (w 0x74435040d584aa 0x25740e888d884ab 0x9560e782550e5a 0x74431a85e91511)) (q (w 0x95406a82550b1e 0x3544cf895881ab 0x368c45e40d583a2 0x3744290425590b2) (w 0x351c5f287c48607 0xe06080870486cb 0x31d21eac2870f45 0x11421f3c1c9045a)))) (q (q (q (w 0x116622c81371586 0xbca233c39913b9 0x78427a8b750c5e 0x96a248c4bb0a12) (w 0xcec4ee8345050e 0x85c15482ad056e 0xe64248885905e6 0x1494284822106ea)) (q (w 0x13d425d81e119e2 0x29ac39c86bd0dae 0x12466e287291212 0x33c45ba84671081) (w 0xbca233c4f503c2 0x148a114c2f50452 0x1834033449386ce 0x126609f8cba892b))) (q (q (w 0x10225ac6311475 0x2f1417944d98c12 0x24244a28db3042e 0x107456b44eb856a) (w 0x152e07a8d288a03 0x209a219c44b0865 0x2640f6456d82d6 0x163e23b873e83db)) (q (w 0x177649d81bd18c1 0x59c5db82770eed 0x15b418f81b71396 0x17a630581ef03ea) (w 0xa9e15388e31431 0x18be4d884b51899 0x1074232840110d5 0x26743a082f50b7a)))))) (q (q (q (q (q (w 0x209412d86cd12ca 0xe1c174425b80de 0x158c6d583d91bd6 0xa9c31784f304b6) (w 0x1aac1a282a901a2 0xa0c2b68167176e 0x318212dc095046e 0x96c0dd81bd14ae)) (q (w 0x264c11b891103da 0x182c08e85fd0ada 0x9cc4fe425b8bd2 0x1c441e587ec854f) (w 0x59c4c885639bc2 0x14043fa462f827e 0xb0425f87110fda 0x14061ac833d1106))) (q (q (w 0x2a1a317cb210c5d 0xd7c44446318132 0x13ec60e863d874e 0x13ec31e8a7a8cd7) (w 0x20cc31e8bd28d63 0x9ec280866b0d62 0x18bc03784fb054e 0x182c020856d0132)) (q (w 0xa9c5188172854f 0x1042b680990c5e 0x17f412d8bab0c16 0x5ce30580410bd2) (w 0x1ca107c20f0779 0x31945e6417382e6 0x1043178bc084b7 0x26413d82370c16)))) (q (q (q (w 0x9cc2a442a7812e 0x3240ce42a7854e 0x182c0ac83431346 0x335c3b48c66877b) (w 0x6744c780bf174a 0x18c464380cd116a 0x9cc19a85fd011e 0xa9c1a283bd046e)) (q (w 0x2fe04a809702e6 0x3362a18cd702a5 0x2e6c53d8279101d 0x3343178c351056) (w 0x318431740cd868a 0x23c0668c55067e 0x2642fe852b0a52 0x9d413b81ef012e))) (q (q (w 0x5cc05f81f30082 0x3361e5889a817f 0x2fe03980bf1755 0x230c65d86251359) (w 0x2c1a0a9c2b5083a 0x22920b9ca671316 0x143c4378ae50ea2 0x7be44885130712)) (q (w 0x14422283ad0791 0x1cfc23684a70aa6 0x1334448841d1976 0x213c0398c4d114a) (w 0x34a415b81e103ca 0x14142878c1905ee 0x203c43087f70a26 0x24244ba87390d7a))))) (q (q (q (q (w 0x7340e98b071342 0x19a20f9c4bf03a2 0x6740d080a7814e 0x7cc07181010fa2) (w 0x1046a0831509e2 0x17f430088390bfe 0x7440e681d309aa 0x9d626f897083e7)) (q (w 0x2d4443741f383e6 0x11dc24b87af01ea 0x3504020883903e6 0x74c2fe85ff0c02) (w 0x213a0f9c1d1039a 0x32ec4ff89f50646 0x1d142668891083a 0x219c5738909068a))) (q (q (w 0x73440781f31162 0x9de25f81d303a2 0x9dc20681ef1a81 0x13340e981d1039a) (w 0x7cc10288b084ef 0x38743f787d0854f 0xa941a58127109e 0x104414181d1039a)) (q (w 0x23a415388a919ae 0x35044338ae71212 0x9dc44086090562 0x73440781f31162) (w 0x9de25f81d303a2 0x2fc6168af31819 0x74c20e8bdd109e 0x117430781d1039a)))) (q (q (q (w 0x22c2153c2ef03e6 0x9dc40781f31c6a 0xc560e881cd03a6 0x7cc4588af30c91) (w 0x73418a840d1a82 0xc5613b81d303a2 0xef648488e90409 0xe544a08b990f6d)) (q (w 0x182c6a08dc503de 0x7440e681d30c0e 0x117443782770716 0x2c942fc884e8793) (w 0x2e441fe8a370786 0x7340e981ef072a 0x21bc66b828303a2 0x37144a087390dae))) (q (q (w 0xe3c2b3807283df 0xffc1fe806f00fa 0x1edc3cc83c30ad6 0x144c1c583890a1e) (w 0x22921c5c40d10de 0x224457282a71c6e 0x228420688670716 0x25d43a2894103de)) (q (w 0xe2428789091b8a 0x7440e6880f03e6 0x1e4466b827703a6 0x22a443785130822) (w 0xf2441c845d062a 0xa9e3f7807283df 0x9244898a37109e 0x2b941e1821707fe))))))) (q (q (q (q (q (q (w 0xe2428782530ad6 0x20e4158886f0a26 0x7443048d410c1a 0x1ce44c281d3039a) (w 0x28da129cdc51282 0x22446e98467054e 0xab415a8063109e 0x33242dc8415017a)) (q (w 0x250412988a509ea 0x371453587450e4a 0x35044338909160e 0x183430482b11072) (w 0xa0c43781ef1102 0xc544548cd70822 0x7440e681d304ee 0x22c443085050712))) (q (q (w 0x26520e6c27503e6 0x133464b41d18ae6 0x7be0e68aa483a7 0x18620f9ccd108d1) (w 0x357c42a425392f6 0x9de6af87d684eb 0xac218ac2b513e9 0x19ec5e443898872)) (q (w 0xe321c5c8dd0e72 0x7344aa438d839a 0xf260e68a76871f 0x29e2222c1cd1511) (w 0x7343834467839a 0x460e680108a03 0x2a007c1cd001d 0x7343b8400b839a)))) (q (q (q (w 0x143e0e68a0a8a0b 0x2492289c1cd16f9 0x7345364529839a 0x15260e687fa8a57) (w 0x31f22a9c1cd1775 0x73461c4567839a 0x15b60e68b7a8ad7 0x336a2f4c1cd1a09)) (q (w 0x7343954625839a 0xc4e0e683128c5f 0x27ba318c1cd1b35 0x734277463d839a) (w 0x19ae0e688f689df 0x207a33dc1cd19fd 0x73420446b1839a 0x1b3e0e6892e8813))) (q (q (w 0xb2a376c1cd1ba9 0x7346cc42cb839a 0x1a860e686a08e0f 0x3302395c1cd144d) (w 0x734328472d839a 0x1d060e68c708ca3 0x114a3b7c1cd15fd 0x7344d24453839a)) (q (w 0x1dde0e68b4a8ee3 0x371a3c8c1cd1b85 0x73446c4799839a 0x1d260e687488f4b) (w 0x1b123d7c1cd1569 0x73425146c5839a 0x1a60e680688947 0x1a5a369c1cd0da5))))) (q (q (q (q (w 0x7344ac4697839a 0x1efe0e68d308f6f 0x17ea0b4c1cd02d1 0x7343b445fb839a) (w 0x4160e681048ed3 0xf020dfc1cd037d 0x73403543c1839a 0x2a60e680a880d7)) (q (w 0xbda0e6c3870889 0x23542a6438781ea 0x2ec57c84268fa3 0xe545a8825b087a) (w 0x1c043828049010e 0xd14267833c884f 0x191e3238400899f 0x15c28d840d0fa5))) (q (q (w 0x13b41c38c731a36 0x1ce435e82ef0f3e 0xdc23f2cbcd15c6 0x381c3f247f79b22) (w 0xff23f2c6110f96 0xddc1ba8bcd1286 0xd14376437590ba 0xdde1b98e050506)) (q (w 0x12da201ce110805 0x65a3fdc4cb0b96 0x1b5c34183730e9a 0xa3439584128e9b) (w 0xa3626f8a9b03de 0x202e04081470329 0x20463d48c5710d1 0x1bc04986050329)))) (q (q (q (w 0x207e00b88549037 0x34b2412cda70675 0xb7c166482f9892 0x290441586ce85bf) (w 0x1812419c2371356 0x7246bf48398d8a 0x213e35e8d468393 0x21764668b4910a9)) (q (w 0x193a430cd5f10e9 0x219e1ba80890106 0x85c190833b10a9 0xb4c3ef886704de) (w 0xbcc09382a9016a 0x20fc54f88cb05ee 0x21846af88a71002 0x37144ad8909128a))) (q (q (w 0x1cfa430c8b5068a 0x184a434c8870202 0x14de29b851f075a 0xba2437c23b1431) (w 0x14c430c42e98aca 0x12458686da8acb 0x28b444c84a7095a 0xdd420e847d08f2)) (q (w 0x6d433987f88db7 0xdd45504673835e 0xbd44be81929103 0x220e7088d368327) (w 0x122c3aa8211026d 0x133425b421181ae 0x150244cc15f1123 0x251456645418e42)))))) (q (q (q (q (q (w 0x386c38047219212 0x2304532891e9143 0x22a627a88c0914b 0x1aa0afc15f0e59) (w 0x374c460406b8156 0x127c6d040ab90ea 0x2f344a186469163 0x236654f8be491ab)) (q (w 0x2062473c1550339 0x2b8c5c7846b081a 0x2352475c897179a 0x67c03788eb08f6) (w 0x2bc62788870b66 0x26343da88a71002 0x55443a815f112e 0x181c41f447b85de))) (q (q (w 0x11ec2cb883e91d7 0x23de0f0838688f7 0x57442b81a712f1 0x25a242bc47b0fae) (w 0x225c42b8855034e 0x215e23d87d702be 0x228643a807b1141 0x273c3cb87d70202)) (q (w 0x215c3da863108f6 0x23f603d891c90af 0x21d242bc85711d5 0x1ed4318879711fa) (w 0x215c30088cb12ee 0x1f5c33f860d110e 0x21540af889708f6 0x11fc3a488ca91d7)))) (q (q (q (w 0x225c410873f0f2e 0x1cc071810b0f6a 0x215c0af88eb002e 0x34c219817c8217) (w 0x28d43da80d700d6 0x2b8c3cb87491196 0x10740858bcd1042 0x5c039889708ba)) (q (w 0x57c475815d058a 0xb5c23d87d710ae 0x1ed43188e1a80d7 0x1f5c03580d3834e) (w 0x122c434406b88f6 0x1f5c0af889708ee 0x215c035883f08f6 0x18c4450879681af))) (q (q (w 0x1f5c035883f0202 0x844659410b88f6 0x221c0bec10d0eaa 0x2431880d70216) (w 0xedc301887481af 0x1e5c0d2806b107e 0x11ec3eb80d70f6a 0x1f5c1db858e8217)) (q (w 0x35c035883f08f6 0x1c1c0af889710ae 0x1b14443406b8216 0x2772035c10b00d6) (w 0xdd43ac40d786ea 0x161ba80048217 0x19720afc3750cb5 0xdd437041a586ea))))) (q (q (q (q (w 0xb5e1ba86e28423 0x194a219c3750c9d 0xdd4315458f86ea 0x13161ba84c48c57) (w 0x20522bec3750af9 0xdd4187464f86ea 0x76e1ba81da861f 0x1cc2329c3750ffd)) (q (w 0xdd4529465b86ea 0x14ee1ba853a8cbb 0x502370c37513b1 0xdd4495414186ea) (w 0x52e1ba814a8dc7 0x2b520a7c375029d 0xdd46e5473186ea 0x1d661ba89488eab))) (q (q (w 0x189a3ffc37512d5 0xdd40a2462786ea 0x175e1ba85d6828b 0x1d240ac375170d) (w 0xdd4097407586ea 0x89e1ba8226825f 0x1b1a18cc3750631 0xdd421346c786ea)) (q (w 0x109e59a873886eb 0x215e41f8073153e 0x19ba1c4c3890869 0x1da43db4435830e) (w 0x1ede69a84c88cdf 0x320a2c3cc410b0d 0x320433c48698c02 0xd60c380348cf3)))) (q (q (q (w 0xdc4192c32504d5 0x199436b8985032a 0x2872450cbcd0e72 0x2d2442948eb8506) (w 0xadc17c48fd918e 0x243621684b69217 0x3332157c289055d 0x16d471449259ba2)) (q (w 0x3d43b58c19179a 0x24ae5bb86168b6b 0x1c0461380811101 0x11dc40688b307be) (w 0x7cc43d84210832 0x11dc3dd81a708ce 0x2db43dd41f3892e 0x389c6b081a70a62))) (q (q (w 0x1b341b98c8707ae 0xf7e39d87530e6e 0xa0c1458d8b00e5 0x36441eb43df87be) (w 0x1f1427187a68833 0x1c743e544e3908e 0x1c8e04987228e3b 0x220600387e118c1)) (q (w 0x367a497c4df1ab1 0xc1c49bc2e105ca 0x13740c1493b925e 0x21420c1c2e105c6) (w 0x18fc68f88470ce2 0x250c39c8683173e 0x24243a2834f179a 0x1376541860485c7)))))))) (q (q (q (q (q (q (q (w 0x60c18382a905c6 0x2c49d8d6b00b2 0x5d4049802500de 0x18430086ef0132) (w 0x15ac11882170c1a 0xac0f8860b000e 0x3bc3bc40599102 0x188c0a682950e02)) (q (w 0xb3c186860504ba 0x1ce434180590396 0x18404c809300de 0x2401581f10c1a) (w 0x34e45d940599102 0x2d24425884710a2 0x1b343418ae31c56 0x18439d8739179a))) (q (q (w 0xb3c186860502eb 0x5d20c1c60d0396 0x2c26e860d0e56 0x8c402c8b1b0306) (w 0x2400386ef0ad6 0x264049802503e2 0x181c01588810c16 0x207c69c89de80b3)) (q (w 0x1eea0bac8470f0a 0x21ec3ce88cd0bb2 0x30f410b81750c7e 0x9ea0c1c061063a) (w 0xc8c45a425d9a42 0x18140c1881b02ea 0x1ce4341800b061a 0x24c39d86cd0832)))) (q (q (q (w 0x2d243ce41838132 0xf4c302817505c7 0xf0c0c18b170612 0x97411885990ad2) (w 0x24c03781f10832 0x1cec36680610132 0x32fa0bacbcd1286 0x132c6f2800b061a)) (q (w 0x180404981751882 0x16430686ef1192 0x10da0bac6070c16 0x13340c241839952) (w 0xb3c0e782dd00da 0x1c0ba84e7060e 0x182c02c86ef1192 0x181c01581f10c1a))) (q (q (w 0x276a0bac0090126 0x4fc3d887a909b6 0x1a0c380819501de 0x6165e689430e72) (w 0x381c13e8a7f1af9 0x18140c2879f0fb6 0x1d4c00484cd0e56 0x5d402c80610e76)) (q (w 0x181c30586010c1a 0x5d603780930132 0x36dc3b788250015 0x150a0c2c1f11a96) (w 0x30f40058dcd1a32 0xac0c28a730c0e 0x5d411b827b0126 0x2e142fb425d83e2))))) (q (q (q (q (w 0x18342a181830996 0x182c18386010dde 0x9ec0c28a7304ba 0x1640ba82370c0e) (w 0x7c4004802b0126 0xb3c10586ce80b3 0xf7c2e1409384fe 0x181c0bac73b0ea6)) (q (w 0xb94553860d0c16 0x3394184830b05c2 0x1c4fc809314e6 0x60e0f8827f0012) (w 0xb6c3df8aa702e9 0x180430686070b22 0x33940c1860b060e 0x1c4fc809314e6))) (q (q (w 0x16413f80091222 0xe4549418383e2 0x35ac1c183a50066 0x1c4fc809314e6) (w 0x1804305827f0012 0x164488860d0fc2 0xc1c497818303e2 0x1c4fc80930396)) (q (w 0x7c402c89110012 0x181c49b81748073 0xe4184830b0c1a 0x9fc5398ce50c16) (w 0x244400389f90126 0xe600481f100b2 0x1bbc13f85a90c39 0x16401c86070c16)))) (q (q (q (w 0x128c022417583e2 0x72c20583a50066 0x5d4306860b0e46 0x2400389f90126) (w 0xe40f880591222 0xe5459f86e28067 0x15dc13f40399766 0x1eb2022c1f100b2)) (q (w 0x1bdc09f81490e5a 0x69c3d387bb0696 0x11439d86cd07ae 0x9fc1418281042e) (w 0x24440198115023e 0x21a2022c1f100b2 0x27ac54d86cf06c2 0x188c30284df11fe))) (q (q (w 0x454022800713f2 0xcc13f8283023e 0xce0f880591222 0x1c32022c3cf1711) (w 0x1ed449a81571842 0x2bc07d80e700c2 0x195c29d84330fae 0x20044538855068e)) (q (w 0xca4027832a80b3 0x34e06987d68127 0x195a08ac8f11c79 0x15cc34041758866) (w 0x4be09789948307 0x100a0c2c0e31765 0x2064639420b872a 0x37bc41f425d8f6a)))))) (q (q (q (q (q (w 0x9f628c85b884f7 0x64e15a80ed0325 0xa06524892d1c09 0x3812167cb1305ad) (w 0x2b7a16dc2bb05a6 0x1b8216ec4850cf6 0xcac37b8219043e 0x1b9a10cc7390cce)) (q (w 0x122c33442e18b1e 0xc26227843885cb 0x4840ce802505c9 0x672172c1210342) (w 0x48423a84f11052 0x15b41fa832e8617 0x2f8a186c3c9090e 0x14a4531826b042e))) (q (q (w 0x1bc39c8985061a 0x183437e430d8792 0x2d6c04c807300de 0x484295852914c6) (w 0xc3439c8985090e 0xbc185809900e6 0x1e4a18ec6090122 0x1e243c687950922)) (q (w 0xc7430681ab00ce 0xa841858489061a 0x24404c802f00e6 0x4840d0860905ca) (w 0x1ac427841218562 0xefc09086050916 0x48441c42e58d8a 0x1ac41c48dbe8243)))) (q (q (q (w 0x2406e84f1099a 0x4842458117026a 0x122c28840dd85ca 0x37436581a70542) (w 0x45c0b1872c822f 0x45c2178898822f 0x4860ad8890822f 0x24d42668a9b0209)) (q (w 0x45c090842902b6 0x6f40dc8812820b 0x4860aa8962822f 0xac20b1c1ab0f09) (w 0x1e6c3ce834b15ce 0xb960b184bf0356 0x122c49a80a71265 0x70c0d582a107ee))) (q (q (w 0x29e62780dd0026 0xc2e49a852911d9 0x23fc18585ff05c9 0x24d402a82a105ba) (w 0x1b14053815717fe 0x29e05888d280ab 0x5f2058c06b0e19 0x4a0bec48b01ba)) (q (w 0x104a150c6cb0352 0x11d216ec48b1522 0xed41df82b10612 0xac216ec48b05ba) (w 0x1e1416e80e31852 0x5f439581050352 0x41602a86c50c0a 0xeac3ee87550fb5))))) (q (q (q (q (w 0x104c25f84df0bfe 0x1ef43e28a9109e2 0x386c24581050f9e 0x15436286050e56) (w 0x4644804055892a 0x13c41d48aaa820b 0x15406e860913a6 0x36409d8137007e)) (q (w 0x122c06e81c7021a 0xb340bd89a2807f 0xf042b340d98372 0x13c418b80d9021a) (w 0x37430682b10bfe 0x46601f848b00aa 0x36408684510acd 0x15406e82b109e2))) (q (q (w 0x464082803d007e 0x5f4150403d8916 0x185201ec0dd007a 0xf441c403f948a) (w 0x85c54b8072807b 0x1ce44d18827130a 0x58439586c50c1a 0x3402a88390562)) (q (w 0xd14691403d807a 0x19c0718c871832 0xf402a819d0246 0x2a2c0cf8a6300ba) (w 0xf43f7807302d6 0x24cc36c40d980aa 0x71c0e181c50356 0x2f443f78013013a)))) (q (q (q (w 0x41606e8055007a 0xa2c4c186090dc9 0x296438687ef00e6 0x3745e88bab00de) (w 0x36606c803d00aa 0x36606c84110209 0x17409189a30561 0x3640b5819f033a)) (q (w 0xf602a803d17a2 0x15623189a91211 0x7600d801d1081 0x14602780510b81) (w 0x1ca06cc22d00e5 0x2e3c44d40dd9482 0x43647a8072820b 0x358208cc83300e5))) (q (q (w 0x11a2091cc8d16a2 0x23a44a289751256 0x4ee0eb82f6826f 0x1f4c3e487750f99) (w 0x3d45a8417b8f96 0x8b639f8c1682fb 0x41206dc31101b5 0x30b2082c975026e)) (q (w 0x19843c942a19652 0xa6c1f342dd9076 0x174415485ba8537 0x1d0c13d89e485cb) (w 0x10cc38f4309960e 0x2274173878c8617 0x107410142e78f9a 0x26e43e687dd0faa))))))) (q (q (q (q (q (q (w 0x6bc13742038f96 0x1a140d6430d8362 0xc463798392835b 0x28ca0e4c2990391) (w 0x31ec11443178bc2 0xc7633e8b788453 0x1c52195c9890fb9 0x22ba197c4f9034a)) (q (w 0x72c1524383915a 0x1bb4647862f0bea 0x33b2152c5830f82 0xd841b183711442) (w 0x1e42152c2a5068a 0x1b14030436189c2 0x180c68d878506c7 0x20b439583b70f4e))) (q (q (w 0x21645e68ae30c16 0x234c1a58a4886e3 0x1cac1db43899086 0xdc430588d10086) (w 0xe4e2088e1c86e3 0x35ca1b8c40d06e2 0x1cac3d643a58e56 0xe9401b43a9834e)) (q (w 0x212c1d4860b106a 0xd2c140437186e2 0x192c28986a0874b 0x1ce436b8376876b) (w 0x7ec11287fe877f 0x36cc5f280fd0692 0x234448e8281024e 0x35ec43c88731062)))) (q (q (q (w 0x61c43687eb108e 0x182c1df87390d7a 0x2d2443d422586e2 0x2ab442d4281908e) (w 0x1b5c14043c190b2 0x10341b882250e72 0xa0639587ba844b 0x896112837110d5)) (q (w 0xf7e0c3872b1919 0x195a112c22506e2 0x12c14983718a76 0x24744688349068e) (w 0xad43608af50c46 0x22bc40488431196 0xa4c3ff43e78292 0xedc68d836287eb))) (q (q (w 0x1c121fbc1ef0f4e 0x14ec1cf81ff0942 0x1ba429e859d0216 0x15ec30a81c10cae) (w 0xf042e9835114e2 0x1e1440583f710b6 0x2b8c14782930ea6 0x22d41e986651286)) (q (w 0x21545e681270e76 0x1f9c4238859105a 0x9ec08a439f909a 0x182c1cf8149107e) (w 0xfd208ac517044a 0x1df43c781270692 0x2b213dc581116a 0x49a1fbc1ef076e))))) (q (q (q (q (w 0x211440688b307ea 0x2b21fac3490696 0x9ec1fb83f51186 0x24744688081010e) (w 0x5241f381151bc6 0x145c112860b073e 0x18426f8816822b 0xe9447887a910f6)) (q (w 0x45441882b50326 0x145c305839f0292 0x7bc3c64115844a 0x34a41e9889d1ae6) (w 0x1af430588351692 0x212c44b87390dae 0x34a08ac225022a 0x4541128193830e))) (q (q (w 0x9ee0808c28844b 0x42c0af8397130d 0x107c32184f70e26 0x174c1c886410af6) (w 0x216c3418ae30e12 0x1e9c0f78739179a 0x1f9c42388590f0a 0x6a4614841d109a)) (q (w 0xf42f68101034e 0xe7c614884a873f 0x89430580670202 0x45401e85ed0a2e) (w 0x388431887ac822b 0x45608a840c844b 0xe7e71386310f35 0xe34369844d0aa5)))) (q (q (q (w 0xe3626986ed0eb6 0x1a6a1f3cc071141 0x49c42c43f582be 0xd1c149822887ef) (w 0x13c13744038692 0x21c3ff443783d2 0x1c0414782930102 0x40409b444d8c46)) (q (w 0x306415b86e2826f 0x20b408087050e02 0x113e24d87e7108e 0x2b4228c101006d) (w 0x182c3048061089e 0x1e9a227c40d022a 0x30a43c243138626 0x69c189446380ce))) (q (q (w 0x17b4033810108c6 0x454266860b007a 0x404614844f0352 0xf42f6860b00ce) (w 0x381208ac40d089e 0x182c03343138806 0xc26881e68807 0x2c4c32b86f90d26)) (q (w 0x1b34643828f0526 0xe5e68ae30e76 0x113e0d782691001 0x132c2fd84530efd) (w 0x2154534885a88a7 0x118e39d873710a6 0x216a242c4510085 0x2164429885504f2)))))) (q (q (q (q (q (w 0x12265308a5e890f 0x1ca124c5d10491 0xe5436d4491938a 0x3e607c841d1b42) (w 0x5240a0888f0cad 0x49c55983128283 0x227c3fc883b056a 0x251439d86cd1172)) (q (w 0x1a8c2e043139212 0x1d3c2f283210aba 0xd1c1a4865f0e66 0x157224ac9090e8a) (w 0x249210ec21d049a 0x188c24a820103f6 0x1c94126c4f5116a 0x166c1da88c5160e))) (q (q (w 0x45445e8809115e 0x18da24ac8d310b2 0x137c47f86c50226 0xf4c1a2879b03de) (w 0x234c24a88cb116a 0x125639587b08227 0x5140af80710329 0xa5c03a80eb01ca)) (q (w 0x1c1a038c1c10cae 0x3963ce807588ee 0x3ae29c829100ae 0x20840a2c4110f39) (w 0x1eec31180eb00e2 0x166c1a383490e56 0x1b3440688b310b6 0x22d45e686650e76)))) (q (q (q (w 0x12861db8d2880e3 0xed4038c071117d 0x156a26dc113022a 0x15c429c89951b02) (w 0x13240eb8625199a 0xb4412f8853109a 0xb4c60c44dd8ca2 0x20b45ba83b706aa)) (q (w 0x24245358c3f09ba 0x2d5442887e7109a 0x1cac311824b0506 0x132c3bb806289bb) (w 0x138c1b144d389a6 0x137403988210f0a 0x2f3433281870e56 0x1c9426d8113116a))) (q (q (w 0x16321b1c115160e 0xe1626f8445070a 0x251425080430ca2 0x30fc31182831212) (w 0x88435c44a18e56 0x1e4c3be878f09ea 0xa2414384110f2a 0xd2431184a100e6)) (q (w 0x136c2cd8345068e 0xd8c08a8b070e4a 0x10546d54363916a 0x4541b180708943) (w 0x1dc447f40718226 0x136e658811286c7 0x137631685a51181 0x392271c7070f39))))) (q (q (q (q (w 0x44c466832d07a6 0x1c603884db022a 0x1cec3668b4910b1 0x7fc1f083fe81cb) (w 0x1e14423857100f6 0x14bc32987070b5a 0xd4c14184770902 0x22d43118aad0c2a)) (q (w 0x2f344a187530f4e 0x1cec36687810ba6 0x45442887e700e2 0x2d2403880e50e56) (w 0x44e038873b0d9a 0x182074c0e91c09 0xef442a43d38916 0x3944c485d310a2))) (q (q (w 0x1c603881150226 0x2122072c27f00e5 0x216439581070562 0x19dc31b410789be) (w 0x41c33f88b5068a 0x214439d875309be 0x1c45f8811510b2 0x5040ee82f2820f)) (q (w 0x92c1a3832301fa 0x1fcc0938e05006e 0x251439d86cd0292 0x181c51c40379212) (w 0x52444d8893006e 0xde0388115020e 0x22d41a28677154d 0x1cec3a985fb10aa)))) (q (q (q (w 0x45442c885b10a2 0x44e0388606820f 0x36ac2168061090a 0x1c401b813f020e) (w 0x82c0c78374820f 0x24341e1806110f6 0x22fc40684cd0972 0x45401b849b020e)) (q (w 0x178a01bc13f00e2 0x1e4a083c65f0e9e 0x10a0a0c7b103de 0xac403081dd8de6) (w 0x1c40898bcd0cca 0x1c41584037806e 0xc8e23b864884ff 0x1e0432e88230c45))) (q (q (w 0x18a21bac73b0d9a 0x19621dec50d0a16 0x25141a980b909ca 0xf8648488b51832) (w 0xdc13f80610202 0x21443f3884d00e2 0x1c6089882d022a 0x1c413f838100c1)) (q (w 0xdc4c48113105a 0x1c63af8444806f 0x107c5d980ff0db5 0x250c3328775072a) (w 0x44e5e6870915c6 0x9fe45e8bb31135 0x2ecc425834b0d8d 0x9fc23e847911e6))))))))) (q (q (q (q (q (q (q (q (w 0x2fec23b88ff17e2 0x17b40c381891af6 0x2f34571873b0ec2 0xf44848745147e) (w 0x110c0c688d4885b 0x32ec5d9841f0eea 0x202445e889b10f2 0x1c2457186650bda)) (q (w 0x24243a28a3f179a 0x18c46b04481807a 0xdc0c3848586da 0x174c10244db822a) (w 0x1eb444b81ef113a 0x136c08983a91c42 0x1d4c0d385ed0ce6 0x1d1451f8a6b0e76))) (q (q (w 0x10b4240803d1212 0x139608a8037030e 0x21d452d80c510f5 0x1aa443883df03de) (w 0x10b424084e5191a 0x31608a8037030e 0x2045a8847d082d 0x12b4105818d010e)) (q (w 0x1d8a040c03d0bda 0x127c6d0825b08fa 0x107c26184c10102 0x2f34384866515c6) (w 0x21e01e85ed072a 0x12ac1e2810b0c31 0x2f34384873b0ea6 0x42c45843c58e26)))) (q (q (q (w 0x1c4c1e28b0d0102 0x2f343848ae31286 0xf1601e85ed072a 0x324c1e58b0d0101) (w 0x20601e85ed072a 0x26ca216c60700cd 0x117c0cc84170036 0x90a0ccc46108fa)) (q (w 0x105e01e85ed08fa 0xe7a01fc5df007d 0x117e01b81870352 0xe5410584a508d9) (w 0x17b40c4818b1af6 0x2f3457184db030e 0x2e420c4c037007a 0x250c5a8849f831a))) (q (q (w 0x129601e85ed179a 0x1e143d381ef10b5 0x139619188fe895b 0x250c04083c509f1) (w 0x29ac46b8bcd0e12 0x336438188b31212 0x34c29884e510f6 0x29ac0c3803d0bda)) (q (w 0xe4c0c940819212 0x6642524193806e 0xf42f688db079a 0x235c332873b0e6e) (w 0x1bfc4848a6b0a62 0x6665e687090956 0xf1635486311021 0x2f3433281870332))))) (q (q (q (q (w 0x117c0c483930102 0xdc01e80c509b6 0xc620ccc193022a 0x211c23e834b007e) (w 0x130c26080870c92 0x1d4c36685ed0332 0xe4c040873b0ec2 0x14c446b80c50312)) (q (w 0x29ac26d845f0326 0x45401b803d1212 0x20428682048103 0x117c39d87530326) (w 0x110c324408189b6 0x105c46d8755098a 0x21e298873b0e6e 0x61c0d380810449))) (q (q (w 0x13940694081806e 0x3161cf81410bf6 0x3143ce86310f75 0x2040d381a9030e) (w 0x17b2062c115006e 0x22ea0c4c03d1722 0x34a0c9c73b0ea6 0x64c1a583bd010e)) (q (w 0x1d8424d85ed0ce6 0xf44848a6b0e76 0x20401b81870726 0x117c06285d3022a) (w 0x81443a408789b6 0x1d4c2e984db010e 0x31401b83930e76 0x10ac2b3408788be)))) (q (q (q (w 0x316266813f096e 0x62c06281890d51 0x2e642594189830e 0x127c266846d082a) (w 0x250c01e85ed072a 0x6241e28bcd15c6 0x250c332808709b6 0xdc0c3803d179a)) (q (w 0xa4c1b940378102 0x8f412786ec8103 0x231a043c2511432 0x1a2440641899312) (w 0x64e0d881b50ffa 0x21e20cccb491199 0x174c44d42259646 0x1e9a11ec5b9113a))) (q (q (w 0x2a6c209424f8b6a 0x62e0c5832484a3 0x16f42dc84410849 0xcbe0da832e864b) (w 0x25143808cd305f1 0xb841ce43939212 0xb8608080fd01ee 0x35a1cfc1d1025d)) (q (w 0xbe404282b7055a 0xf1648489450e02 0xab41cf839b01ad 0xbe45408535056e) (w 0x1f9c42681e11532 0x2514429882d10a2 0xbda1cfc90914d6 0x57c70943cd83c2)))))) (q (q (q (q (q (w 0x11cc4c1804f048a 0x91607b80fd031e 0x15921e6c6bd0799 0x21d44388879044a) (w 0x10ae2c180708827 0x21444258bb3108d 0x1e9a22fccd10883 0x1e12236c1e1070e)) (q (w 0x127e428884714ea 0x214442a864910b1 0xedc08083d2894b 0x40c1bd8bb087a7) (w 0x2ec40a58b5286f7 0xad45d8823c8957 0x21e452d8c00847b 0x152c3d644b390e2))) (q (q (w 0x105469285c0896f 0x131648487450b7a 0x31cc1c3851b00ad 0x2f9413e861489b7) (w 0x127a13ec2b50ba6 0x16d224fc85503de 0x212425244e788fe 0x2fac6038982894b)) (q (w 0x1e9c07a844089f3 0x211c29886548a57 0x14f642a885110b2 0x5b46118c211b1d) (w 0xcbc10f838a8a97 0x1954181839b1836 0x242453585311366 0x1ce435e81e11aa2)))) (q (q (q (w 0x21d43618b908607 0x21e453a879a8717 0x2f344a1838b0606 0x3ec08186da8607) (w 0x211c2208775072a 0x1c2457189431096 0xc5445f438b979a 0xc5642888bd135e)) (q (w 0x2ef21cdc53104b9 0x1f143e989b913c2 0x154e23b8b508883 0x2162294c7690a51) (w 0x93e0308849049e 0x13dc389810b1559 0x212c2e986410af6 0x157642a885b10b2))) (q (q (w 0x1ca0f5c1eb00e5 0x8dc03942318462 0x7c60f88072846f 0x1ca0fac1f500e5) (w 0x97c04e40998132 0xa7e14f8072813b 0x1ca11fc25f047d 0x25c0394235846a)) (q (w 0x25604a8072812f 0x1ca139c27300e5 0xa64039429d853a 0x9c613880728533) (w 0x1ca2b2ca4700e5 0x290c039456b8cc6 0x160658480728adb 0x1ca2c6c25f0d39))))) (q (q (q (q (w 0x2ed40394591904e 0x167661080728b33 0x1ca2d6cc7900e5 0x30f403945b59632) (w 0x176663080728b87 0x1ca2f0ccaf00e5 0x344c03945e399c6 0x17de63f80728beb)) (q (w 0x1ca301cce500e5 0x1edc03946199ace 0xb6616c80728c3b 0x2bc2312cca500e5) (w 0x36dc039462f84be 0x190e34880728c83 0x1ca043c25f010d 0x35e403946539b0a))) (q (q (w 0x198e5e180728cc3 0x1ca334c9b500e5 0x97c4eb466b8cd6 0x19de12f89028ce3) (w 0x2dca33dc99900e5 0x1bd4039467d84be 0x1a1636780728cff 0x1ca344c6ab00e5)) (q (w 0x8bc03945878b0e 0x1a4612f8b26845f 0x1ca34ec25f0d65 0x5c039411d823a) (w 0x1a8e6268072802f 0x1ca1d3c3a700e5 0x1eac03946ab945e 0x194632880728d67)))) (q (q (q (w 0x1ca35cc9bd00e5 0x1ebc039412b8256 0x1b3e63b80728d8f 0x286a33cc67900e5) (w 0x1bc403946d384be 0x1b9e52780728db3 0x1ca374cb6500e5 0x2dfc03945438a86)) (q (w 0x1bd645580728de3 0x1ca047c08f00e5 0x97c2d743ef87de 0x1bde54380728b5f) (w 0x1ca275c4eb00e5 0x1774039429b8536 0x1be64e380728bbb 0x1ca11cc23900e5))) (q (q (w 0x132403941ed83da 0x1bf63a680728993 0x1ca37fc25f10ad 0x307c039405980b2) (w 0xce01980728e47 0xa92399ce0300e5 0xe4c039425f84be 0x7260e48072854b)) (q (w 0x1ca0b6c16d00e5 0xf42f640738a96 0x152e0de88128727 0xf40ce8803033d) (w 0x326c6638d8e8bdb 0x2ec427e474d9846 0x15940cf44fd89e6 0xe1c037807d03ae))))))) (q (q (q (q (q (q (w 0x1e7443d87bb1ba6 0xa0c072474f913a 0x1af45f2862303ae 0x2543cd475f8e72) (w 0x1d8e311875f052a 0xa4c1478347020d 0x1cec09388b50ea6 0x354419786c8820f)) (q (w 0x1ce448486bd14d6 0xc662ef8318865f 0xc9c0cd806f08e5 0x86610c819b827e) (w 0xbcc17b80e30206 0xa1c39c86bd03c2 0xa1c10c4327990e 0x321c17980e30206))) (q (q (w 0x86639c86bd05ee 0x1f4c1df84e50fad 0x1b2601b87c50656 0x19243eb84050a25) (w 0x144e3e988ff08ee 0xa4c4fd830f0b3d 0x321c23e89c10ea6 0x14c43248b810e76)) (q (w 0xa4e1a587d30f7a 0xc3e208872b0c09 0x144c3ee82930fae 0xdc3e286c90726) (w 0x144e165878488fb 0x23fc294872b0765 0x19fc2fb89508b3f 0x1d7a364c7850c06)))) (q (q (q (w 0x337c3ce8107012a 0x1b245a4880d1166 0x21740938283052a 0x11f439d86cd1962) (w 0x27c03688e48edf 0x734364809f888a 0x3ac04f82968ee3 0xd1c40688b3117e)) (q (w 0x92c0e687711692 0x49c45a8283068a 0x8e43b7859b0cc6 0x1b34658847d05de) (w 0x3ae559809f8e76 0x51214bc4110f09 0x217441082971692 0x1cec366809f01d6))) (q (q (w 0x11fc129409f9962 0x1e22075c39518e6 0x169414a805518a6 0x192429884770596) (w 0x2f344a1873b0e6e 0x94e2ce870c80ab 0x2b8c02a847b04ba 0x1561778239179a)) (q (w 0xa7448b85f70249 0x140412886250c06 0x35043b585d11742 0x27c423b83bb103a) (w 0xe4c02a88ff09be 0xf4177847d0c1e 0xbbc307842b013e 0x14f202ac09f007a))))) (q (q (q (q (w 0xeee4848a6b056a 0xb2c0f783230f69 0x29ac177853d0606 0x1ce435e88f71212) (w 0x15440f082f30776 0x1ce435e809f0726 0x11dc558432380aa 0xd1447f84df0c6e)) (q (w 0x1b3419188b909a2 0x1c2191c0550e76 0xc8c2c180870dde 0x9f43dd405580aa) (w 0x1d4c35e87451ade 0x1ce4484832d0e5e 0x1cc25282b50e76 0x15404f8393007a))) (q (q (w 0x1f9c1c5407188fa 0x21ec36d889c8647 0x6d428e80fb0206 0x8f46948be504fa) (w 0x1af439d87530646 0x2f3438489430e72 0xc5413ec9090e8a 0x24241968745147e)) (q (w 0x27c1c9803d00e2 0x236c18c407180aa 0x11e428687bb0696 0xe6c324820501d6) (w 0x1cec3a987370d9a 0x19cc5e68ae304ba 0xa075c90914d6 0xd2c07a8387007e)))) (q (q (q (w 0x3ac44f88bf0f62 0x104c12e84170ce6 0x1d8435e8ae314d6 0x2f3448486cd0ea6) (w 0x1cc252873b0e72 0x27c1c9803d0936 0xe038847d00aa 0x11dc0608ddf0269)) (q (w 0x424324819d0342 0x1c62ce8d8f08f6 0x104c12e841701d5 0xe4c01e8071094a) (w 0x11f411c8055013e 0x2b8c39d875305de 0x130c1084071979a 0xa3c31581c10982))) (q (q (w 0x12a42fc803f082e 0x22e445f88930696 0x1c442887f9113e 0x1cec36687530ec2) (w 0xe02a809f0006 0x2f9411e851900ad 0x1d1451f832304fa 0x1c639c89090d7a)) (q (w 0x26bc2e9876d0929 0x173a039c071117e 0x115c0848bc7037a 0x140427884590896) (w 0x102c2ce8405088a 0x5f442340eb8db2 0xe4c01e87a71092 0x1ea411284da826b)))))) (q (q (q (q (q (w 0x2f3457187390d7a 0x2e4405087788423 0x31cc3dd85f90822 0x3ac09a8211072a) (w 0x2f34366894315c6 0x1252075c3930e76 0x10443c942118252 0x8443d881ab04bb)) (q (w 0xf4054807301d6 0xc17782390726 0xe23e809f00aa 0x1ce42d85d31175) (w 0x78423089f5117d 0x1cc5f282b51a52 0x1af439d8753065a 0x3ae48487450e72))) (q (q (w 0xc8419784d110e9 0x14f40cd848f043e 0xbcc17b80e30206 0x1cec366847d03c2) (w 0x242453587390d7a 0x154001855101d6 0x22fa075c09f0726 0x3ac42888b91606)) (q (w 0xc02a873b0d9a 0x1e9c251807081d7 0x3ac02a803d17ca 0x1ce435e88f703c2) (w 0x1c604f83930006 0xc9a108c72b0f4d 0x87c190832f10da 0x1c4108819b091e)))) (q (q (q (w 0xbcc17b80e30206 0x78439c86bd11ee 0x27c1c9847d0aa2 0x972038c0eb0006) (w 0xd2c643809f8512 0x1c4428819b917e 0xe075800300aa 0x1e6a02ac7631195)) (q (w 0xd1414a84e10ace 0x270a038c8b50c46 0x15403840eb95fa 0x27345c840559196) (w 0x23fc43c847716a2 0x1f6c42c80550726 0x2f344a188bd006e 0x159c18140558006))) (q (q (w 0x29442b88a9d0fb2 0xdcc1c988ff09be 0x154417780550516 0x1b3446588bd10b2) (w 0x156001873b0e6e 0x19fc06385f70e1d 0xa0c14a879b0c06 0x232c17782390bf2)) (q (w 0xd2c268873b0d9a 0x1cec366805511a6 0x232c01b87db10b2 0x31e2cf80558006) (w 0x10445c880a10f35 0x1b344a185f90726 0x262443c873b179a 0x22f442c80c711a6))))) (q (q (q (q (w 0x17fc001c0550006 0xbdc071860280ab 0xa54072878503ae 0x1ce435e86230506) (w 0x67420d88128143 0x270c37240c78cda 0x87e3f6806f0423 0x167406381091496)) (q (w 0x143428385b8818f 0x8ac05a83f48213 0x12c00c81b1048e 0x244c5f282f305ee) (w 0x249a00cc1e11306 0xd245f2834703b2 0x6442887f9056a 0x134213ec28b09a2))) (q (q (w 0xa00cc28b0032 0x4fc250430389aa 0x404379845f04b6 0x211c1ca87390d06) (w 0x2543c2431590a2 0x28631180a1052a 0x215418a83198f8a 0xc5617780550082)) (q (w 0x34a40a681ef095d 0xc8639c86bd08a2 0x3d404a80c70ef1 0x188c694875f052a) (w 0x8e439c86bd0dde 0x1d7a063c32105de 0xc8411c80b10132 0x1540208315018e)))) (q (q (q (w 0x119c289405585de 0x15a42b8858913e6 0x211c1ca83fd0786 0x31e1c9885110aa) (w 0x125c23384070c09 0x168a191c8ff062b 0x36cc1b38217141e 0x38c0ce813f1186)) (q (w 0xcb635e86ef1a52 0x2c404c873d09d5 0x31c1918239065a 0x1ce45e687371286) (w 0xbbc37780550e76 0x15600184d50006 0xbbc13a8d5f11b1 0x154197c7390d7a))) (q (q (w 0x1cec39b80c68717 0x1bbc0018bcd1286 0x42413e40c78716 0x31c46c827d856a) (w 0x187c308855105de 0x1af44c2873b0d9a 0x15448487450e72 0x15600184d50006)) (q (w 0x1d7c14a80950f39 0x9f446640c78c46 0x1af44c2873b0d9a 0x9f648487450e72) (w 0x4045bc80390de5 0x2b8c42385ff0082 0x21543e2852d0cca 0xbbc3f3885110b6)))))))) (q (q (q (q (q (q (w 0x138a01cc00300aa 0x113431183d3052a 0x1f7440688cd10f6 0x24243a281091312) (w 0xe602a8039056a 0x23321c5c8550142 0xe41c58989018e 0x1d243c2403980aa)) (q (w 0xe2e3e281a9018f 0xe6e1c9827b0fb9 0xf43e384670a21 0xb9c0a484188777) (w 0x230c39d86cd0e92 0xe2c1dd839b0696 0x526001805501a6 0x12fc24c42e78072))) (q (q (w 0x38c24b84f1033a 0x2a4425845f0a56 0x216c42a852d15c6 0xe41c9800300aa) (w 0x16745d243bb85ce 0x8e43a4832d0162 0x1cec39c873705de 0xc01c82e70776)) (q (w 0x1b346af81988073 0xe402a82750e76 0x6442a41498292 0x261439d86cd10a2) (w 0x30620ccc7390d7a 0x230c173c13f12c2 0x66415a827d0696 0x18442a880390292)))) (q (q (q (w 0xe618180550006 0x2f9202ac0ed0df9 0x1afc685414983c2 0x3d444241998cb6) (w 0x16744c686e484fb 0x1eec3c3888a8607 0xcb639d86cd0fba 0x5460a880050ce9)) (q (w 0x1b0404980fb0206 0xeee39c86671832 0xe01c866f0005 0xa01cc82105c5) (w 0xa5436442e38c12 0xc8419543d38506 0x10400181150f8a 0x215405082ef05c6))) (q (q (w 0x7ec0d782288143 0x188c5f28349068e 0x42439c86bd116a 0x7ee15a89090e8a) (w 0x282114c8631a35 0x286001851703f6 0x163c34383490125 0x17541b281e70d2a)) (q (w 0x1af408180fb0a7e 0x306402b876b129a 0x79e15a8b070e72 0x11844fa88ff0fb9) (w 0x30640f3874308ee 0x1f3c3de8393160e 0x1f5c0f3c7c5056a 0xb8e08a85170fb6))))) (q (q (q (q (w 0x1572190c0a10006 0x1544054824f06c6 0xe4c01e83658a2e 0xc0508321109a) (w 0x55420d854a8143 0x306407189610e46 0x55605486e9056a 0xc821fac13f0cfd)) (q (w 0xa82050c0a102aa 0x55606a84df0e66 0x110c24183e50331 0x2ea407489470d9a) (w 0x1f744f08b490696 0x1544395879f02aa 0x3a615a87db0b36 0x3a20aac4110c09))) (q (q (w 0xc08a87c5061e 0x26344a740e98142 0x2ea20ccc6e90b3a 0x246c42542a19c5e) (w 0x1e9c05480410ba6 0x167c395852910b6 0x216407480a105de 0x227407a82288643)) (q (w 0xdf444242298502 0x1ee21bec229074a 0x1041be88d304fa 0x167c39585290152) (w 0x284074832105de 0x674391847084fb 0xdf637480e301ea 0x8a42e98dff14f9)))) (q (q (q (w 0x1c4c1cb814a8453 0x6d427b88791136 0x179c11e82290712 0x2b8c4a687430ea6) (w 0x34a435d86b512ca 0xbbc39580a906fa 0x116c1f7414b8aa2 0xed40a542298dae)) (q (w 0x9f401e83930642 0x284001851701d2 0x57c0248db28143 0xfec3ac81c104ce) (w 0x3ec1a4834717ca 0xe4c64386bd0206 0xa2c15a87391832 0x1f143de87cf1abe))) (q (q (w 0x2acc42a40e98fae 0x232a0a5c0a110b2 0x13bc47f423d9abe 0x9f639d86cd10ba) (w 0x16cc37d8d1b112d 0xd8c23b81bf0f6a 0x2acc17784df11fe 0x2334150885c837f)) (q (w 0x2acc13e8041037e 0x45405080e905de 0x8f40a582b50006 0x99c3ac414b8142) (w 0x4fc3608db306ce 0x2f9408481af033a 0x1af43a280e301f6 0xe4c39c89091832)))))) (q (q (q (q (q (w 0xd9407441bf856a 0xe4c01e8003022a 0x8f6050884d0296 0x1af433385230bf1) (w 0x8f2133c34b0dae 0x45405080e9037e 0xa5a074c14b0006 0x52e07480a11042)) (q (w 0x2d240a2cd070289 0x97c469423d86ee 0x1cec366823d1692 0x3a405080030296) (w 0x40c0ef82f88297 0x24c0d88151047b 0x323c1a286c10652 0x13f42dc84210ba2))) (q (q (w 0x1af433387450b7a 0xad41c987391212 0x93a043c08709e6 0x52c01e80e90e56) (w 0xc08a80868127 0x24c0a580e90142 0x6fc13387dc810f 0x45404380e98e72)) (q (w 0x24c0a580a10006 0x1682043c003081a 0x17f404340938516 0x1c841c940038006) (w 0xd2c1dd4087856a 0x13d45d880870f7a 0xe4c15a89090e8a 0x28618988bc810f)))) (q (q (q (w 0x2dc147834702e9 0x188c45a81af03ca 0x1ce435e8be51a52 0x24243a282b50212) (w 0x52e39d86cd0102 0x93445c4151808a 0x42458387251002 0x6be4848745056a)) (q (w 0x97e0d080e31851 0x3212133c00308a5 0x2aec02988b506a2 0x204133885b03a2) (w 0x21445aa885310aa 0x1c9439d86cd109a 0x22e213ec003160e 0x262419642979152))) (q (q (w 0xc4e01b89e08543 0x113409cc5ff0271 0x13d43e988710142 0x42417781b5052e) (w 0x6d64848745056a 0x9ec3ee834b0fed 0xa843df85ff0082 0xc4c39d86cd05de)) (q (w 0x1d140c481b50b72 0x9f415a80031212 0x217c3c9427b84ce 0x54425942a1917e) (w 0x13d42de8b070e4a 0xc8615a89090e8a 0x16f420a816d1391 0x19fc0c482a109ea))))) (q (q (q (w 0x1d1415a827b02b6 0x9f400182671212 0x1cec366826710ba 0x12e02583fe84cf) (w 0x250c2de8423044e 0xee44848745179a 0x1c941e5855b0aea 0x12c38c4227960e)) (q (w 0x156c2ba8227055a 0x250c42383b90796 0x21345838725179a 0x212c4298b5510a2) (w 0x1b3442a808104ce 0x1132025c0030e76 0x25cc71181010ce6 0x42453582ef0082))) (q (q (w 0x89e4848745056a 0x22d471c834500d1 0xc39d86cd06e6 0xeb4022839c84f7) (w 0x1c0c324814b03ca 0x1a3c3a585e5151a 0x1c9453586570d16 0x1b340408109160e)) (w 0x1d1427a85bd0e76 0xd241a382b51212 0x297 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,15772106807),(2,1805962143481282566),(5,98967590600839),(7,98967590600843),(8,98967590600851),(9,657604719695413264),(11,1080966727187955758),(12,6491138687271034112440052677533743),(14,517972787932028935),(17,10847144921538958262311),(20,4381532852081048213366829793575056),(25,129204898291758),(26,9150580435250074361887),(27,16644522015),(28,11807051193449007407136),(29,824251650810216583),(30,1761313),(31,940948080690412007721328410677),(32,14362787926),(33,1490998),(34,13355924648407215857675),(37,594280738954317114395754610720),(40,58830448975883),(42,130872344540039350153633817),(43,8121024600),(44,326701979066783845137091858860586649600006),(48,14362820694),(49,1053963273782313164),(50,1139547611097399374),(51,12214255649),(52,1139542662825083025),(53,16107331696),(56,9335169459982970003488),(57,7626810007715084200255282056421434),(58,1187929),(59,100615985504398),(60,10551749296938616569873),(64,175929444081696),(67,391226835589276202771967041569),(71,1116995521522630702),(73,1657386792527921199),(74,87420906364974),(75,87420772114478),(76,87420772081710),(77,86871284777103),(78,648596970684858415),(79,1085493960878989359),(80,614090803521047486367787343904),(81,842266599142613106),(82,119309226369078),(83,76171477274726773384159287),(84,1794207),(85,12323506033798926786574),(86,12214755382),(88,131950657454192),(95,69823362131476081516896302),(98,120406254960667),(99,136901680381968),(102,9150566911256583331915),(105,131951999451169),(106,16980517037),(107,264949393471234821048244518918),(108,102815948431406),(109,1121515066619011222),(110,842268248410013742),(111,8117526762519073603724),(112,14698143879),(114,96768164479022),(116,76166569652601208942370846),(117,716154811036917839),(121,139102986543292),(124,258939181378331225745441353314291429497358996488773638),(130,1042420474522404676952757035030),(131,2515318406800869486202915372941344),(132,203417369485362),(133,14942407690241203429452),(134,1441254696504639520),(137,2454456319384417372527687511588895),(138,136354945515551),(139,1058465768998518918),(140,1058448727105191982),(142,100066228879406),(144,990879339464777868),(145,69519064483563997474594838),(147,8120565792),(149,6899793932026177134622),(150,544983388365463574),(151,20605366676720917908702815054700265506),(152,21476384800),(154,74960263689506200886894625),(155,127243907144467899847467039),(156,1121496366464622615),(157,170435509936150),(158,2072665),(160,1139537156407230480),(162,96723363813619171628277792),(164,11437499296285878313007),(165,168799163937402121557565596606912216186912),(166,1080950781651451934),(167,17530678898131968718880774),(168,492747977246135538775141043829911769767968),(169,37783175023969513712836634),(170,132501755592737),(175,1823976541990764550),(177,837748699420696601),(180,1085454381883727902),(182,120407194689582),(185,563012083009683516),(186,247603725516224686323537100806),(188,96768432128015),(189,69521278372114504304230430),(190,3800425643785434095641),(192,9298194903193631940710),(193,4612194984015260409898),(194,103368729011731642826022991),(196,1135035756071837728),(197,747734222024050808454564274203),(200,9003029042994028437618),(201,138554169499683),(202,1288047087694594062),(203,1288047087694561294),(204,1134994527540445230),(205,9298244507110493085743),(210,1841990940500246534),(214,1823975993040371728),(215,39881505134801717831930065665724440608),(218,39881586526894905562376196314320265248),(219,91819019944070),(220,94018043199622),(221,98416089710726),(222,124804368777350),(223,5866582561836069412897),(224,14905419600110310195234),(225,92918531571846),(226,95117554827398),(227,99515601338502),(228,8671005642624953622574),(230,1974477),(232,4612203994514123972650),(233,14698561723),(234,194621209362531),(237,255045873156951779398740230154),(238,10552357313124948500506),(243,30907755822332921302740002991589564446),(244,10847144912192706764806),(245,100616656707630),(246,1040424983082360878),(247,16979796113),(248,100616522227758),(249,623997043438548106786780733462),(250,127004801294382),(251,1035927981128999046),(253,4243210536554473046048),(254,7302553858654636807934968194465862),(255,563016481593196636),(257,5111746641952959591896167779786782),(258,1693419988130340967),(261,463918595677175822),(263,136355549880497),(264,69518621698681122429984782),(265,2072777),(268,3225158172855063879827213930324006),(270,13355924648405873598509),(271,8486159878076333342807),(274,1116976276444995662),(275,38884584370724169656098150273593565216),(276,15975398314778928013358),(277,10994736881380184383498),(278,103371644061172647422779414),(279,1085462628623540270),(280,129204227498030),(281,1085496717980688557),(282,102815813951534),(283,129205167022126),(284,8671005642624014049326),(286,11437373169107428827143),(287,1053936882281431087),(288,1053944578930204810),(289,66528037503049),(290,2150190451166623591223145204506647),(292,74054824005140013426073642),(294,492749472769627473792103545274663564492832),(295,74961296860323657812492343),(296,131956160954512),(297,72541415930624206718238766),(298,6125901788082387373775800200724527),(299,70730646661362233630933022),(300,1040431580085157911),(301,47834259308566),(302,132506587021328),(303,716150413795483703),(307,594280740172122010170209714208),(308,1360149213027319846),(312,97318256042030),(313,97318255845422),(314,1080966169043001376),(315,1080950775141892126),(316,4612231017211802509372),(317,76473413365512336096813088),(319,6937198172229634782358807857717270),(320,138554639351832),(326,16980074649),(329,5030607081880867645859334862626846),(331,8855491124144945102947),(332,97318390079534),(333,8892366574258851520558),(334,97318121644078),(335,132503030800430),(336,76170812786576019994140704),(338,53194765430097064021450774),(339,118210050646062),(343,1360130521329647633),(344,1761394),(349,11289668611578937106450),(350,104576326629737570555781146),(353,102816485367922),(355,102816619585650),(356,102816350888050),(357,16980312209),(358,819754100241612915),(359,279804675123381625397363220514),(363,1837523629186318408),(364,8375664084310824402990),(365,96725355237781912846336018),(366,5801338654073886930349219314401311),(367,9335043393282626437235),(368,193140409412957761349448032266),(369,5030631862746800230843091425542177),(370,74055340563570306096980055),(371,87414865805339),(372,76473708666594335116320883),(385,8486218430369047035950),(388,4868357730336064831845895062315120),(389,1625818158386462726),(390,166029410197518),(391,16174530593),(392,57494912166266087438690674832132268058),(393,9298276008122387439731),(394,136903761575969),(395,2535598340524442603880711335608354),(396,56219219837479933027024926),(397,175925014822929),(398,3209981187697836023822),(400,41875712474293734468770010806815744032),(401,139104932315169),(402,916177787546131378791088799762),(403,393696066022346665017970450479),(405,1134993971475644446),(407,72544035516884413176995872),(412,5608458783282082086936),(422,11585118260682304167978),(423,7505115550092362133623752429551632),(426,307039355139028688265558687778),(430,355810211233259546),(432,1139543210299195506),(433,139103992750195),(436,529893348768790964247219265566),(437,129206173704365),(438,1035907085977788447),(439,896306371617738378730550288463),(440,2028377149487147582856308617043978),(441,21475229728),(442,2535600812170845502468571661484047),(443,1441290985154633760),(444,2028471242300489109506482273075206),(445,4125794409231288888138392282597397246993645578),(446,5866749210415444901911),(448,391843406298734618),(449,206724829847640),(450,139104395690165),(451,1396163716931960857),(453,1121498572400312353),(454,626472622171607635956560248947),(455,16980353224),(456,37783175096029308653264927),(457,704545),(461,76168156365358509897211937),(463,38884584291486334148847883814657450006),(465,8560329705973458714759),(467,8892371099301103083566),(468,1085487363003785247),(473,76473708761182572614697112),(475,83566574952471),(476,109412029908202684592807978),(478,208915598712892),(479,139104396075040),(480,9298276008119501520954),(482,156547669236452464418905822690118446866454),(484,14564384972),(486,1950115267191627798),(488,10551893420373029634070),(489,6862904929887004794926),(490,3991996744684384869592982791661288652735299618),(491,11807051216545395376158),(493,15705137290),(495,132496385908767),(496,20771499883880000182899046885772976150),(499,47757882802809850200064031),(500,121510666264714),(501,1058448727910498350),(502,1116979572227964958),(506,87420905570331),(507,1116994966061973536),(511,183623744045070),(512,183623744012302),(513,15502589985),(516,16174973073),(518,1892466),(521,113648177709826066967355470),(523,66528037380129),(527,856757880895007686586643243027),(530,12470404365078758055954),(531,3691298838),(534,7650852897),(536,120410684416114),(537,1751918947952836614),(538,819738698756382743),(539,50184320121860138040179832348880232454),(540,981901281160478835),(544,61481906586361469475084013708197158942),(546,1974484),(551,1360219032015683619),(553,139103926182003),(559,69521278245990073358565398),(561,9298240005715526107183),(563,16711885004),(564,1540279456911474710),(565,1540279456911376406),(566,767579045015821967696052281391),(567,9297870661063897899023),(569,463901001343385614),(573,131952066846832),(576,614087780763497368844293627930),(578,1035914782559182879),(579,623996742056138865513679257658),(580,70730646931577661048053802),(584,792727002435403815),(585,777520040665255825968759955489),(586,132506587021336),(590,29058531360),(591,5132043910462827105525779290054703),(594,74962256289207963939438650),(595,1558296054712647754),(596,1441220607819079721),(597,503637012845616319352831089184252593659910),(598,837737704304345104),(599,711652309847171095),(602,76473302833720013427794067),(603,767588716422432929576192008247),(605,108203104088588605979025455),(610,66194370739048437453832234),(612,8633913992795328397358),(615,93698650796019503876988959),(616,175929444237359),(617,76473708761182022993109107),(618,2039922),(620,15503638614),(622,111230326070599012875845680),(624,139102516641906),(625,138552961630224),(626,139096342012007),(627,544998782669348889),(628,8855491084563197567006),(630,963870386419859479),(635,194620672491619),(636,72541378996580017582235678),(637,15705333875),(639,15705358563),(640,14564294809),(641,136355885326525),(642,139104597409992),(647,9335174027361318961352),(650,856725234659007280464064102416),(659,856725237389422654143160631322),(660,1974487),(667,113652235457531251960594505),(669,14351814606019314769930),(672,15053047625036465766440),(673,9298240006267967332398),(674,13282196226605859799080),(676,98968060395688),(678,623996742093032377854448730280),(679,74959009283906837427200087),(681,977337749827346454),(682,129207784169611),(687,626472622134709627167687671923),(689,7018293122932747845498288541982746),(690,8633913987296629211182),(691,1736849),(693,1058437182568620078),(694,93469830922286),(699,1450016),(701,563013732679770189),(702,309521583996843522005055995938),(703,277331515939561726010775109666),(704,1049465718582886446),(706,132506923581645),(707,8670987630975223283758),(710,8670987639222432776239),(712,6899902023371278147630),(713,72544293987523164351414387),(714,1080994218401956012),(715,12282224787),(716,1040428282355720238),(718,87421443170350),(719,139104865886443),(726,765704855117422638),(727,11142482000992471924750),(728,1116971880478400527),(729,8855256894083166822423),(730,792727003308638254),(733,70730646931578211273465906),(735,68312389427989571186147442),(736,58830449360938),(737,101716235460654),(738,134705409581170),(739,15235440754),(740,15235178610),(741,14161436786),(742,124808731189362),(747,1393953121746632990587091135090559083788517382),(748,8670987648018592907310),(749,111829881547431942942285874),(750,581901641973834143579191197742),(752,96768164454446),(753,6752224486341106286638),(755,846825948315481241548315213846),(756,842273747646120104),(757,139104664068210),(758,6715330999843625779233),(759,9335174029561348718773),(762,500184299868538469886584078382),(763,96767157788718),(764,175930249535536),(765,16980517083),(769,87421241925678),(770,86871620321313),(771,1499250),(775,1117019165787865203),(777,1693419988130267224),(778,206716307144808),(779,206716307144792),(780,792726452680319022),(782,8633913992795328143406),(784,247723820377620494),(785,393248),(787,2535600816102105216254874847871010),(788,1711436585663037500),(790,9150666053128802877545),(791,1053936882281472047),(792,1253521),(798,98967590625448),(799,68723436568618),(800,1085468126920122414),(801,87421510311982),(802,103372345032980684209872918),(803,6774572423133787505700802631188494),(804,66528037625944),(805,1139547061341495411),(806,7583563793),(807,14942272545964605792262),(808,70729023460508926341382190),(809,1085468126852767790),(810,108202698242195238399959087),(811,14315123789751604543522),(812,2312442301262406305528384630046738),(814,14942074387581001416719),(815,15089887040847405711394),(816,1058470171943985198),(818,3514655),(819,3547451),(820,842269897744498734),(821,6936818037214422122542),(823,2040049),(824,8633918497493259206703),(827,70729060223369592003510319),(828,1085496718316118062),(829,1040428280677720110),(830,797231153564221487),(831,87421510361134),(832,486447589735653418),(833,3547423),(834,810742502202130478),(836,1058448728715903022),(838,3187043),(840,76473192009125537338515503),(841,3186983),(843,16712081627),(844,3186987),(846,8633923006042299793455),(847,481918149437308975),(848,16980517080),(849,1062978719843835950),(850,1657391190909968401),(851,2914918856409968099342),(852,86871082909729),(853,1085460428459401262),(854,3186995),(856,1810632),(857,1085494515199189038),(859,1914056233065988110),(860,842269897073451054),(862,3547447),(865,1080943082922696719),(866,1761425),(867,1085466478256726062),(869,711649014735487006),(871,792726452881645614),(872,842271545871089778),(873,131951059394592),(874,216190376380383246),(875,3547457),(877,31608697296444705490859237808514012121835503763462),(878,1103499570611110003),(879,3318099),(880,247605841542286926641138581510),(881,222853085496281290389923708943),(882,1035908187906162790),(883,71031291678273249297186862),(884,10671448110),(885,3154452512),(886,1139543212648005808),(887,15436898419),(888,1058448726903808046),(889,10551929453568162258970),(890,1139513521672708142),(891,842267148361449518),(892,6936818029516498550830),(894,15975627990661530378262),(895,8855473083357954695190),(896,17594266599438),(898,17594266632214),(899,1769617),(900,3514715),(901,1139543212648317130),(902,1080944184179867760),(903,1116972981198831736),(904,1053922586415644778),(907,13245325261404917006384),(909,10551893412126692425745),(910,846820508149572222535304724502),(913,87421241843758),(914,3416427),(915,130872086713497819736834095),(916,3481963),(917,1974425),(918,1794202),(919,47832447205401),(920,911161652310523858266047774754),(922,71031291804385585078034547),(924,432),(925,413),(927,517963990832963606),(928,98967590600871),(929,3416435),(930,3449203),(931,68727060914224),(932,2039953),(934,76171182131343338218135697),(935,30512303637831880861297394230736811528290472484919),(936,481941791085092943),(938,309521583996802982460778831906),(939,12683968544),(941,1139543212648112304),(942,9335169526511208628397),(946,1010267275345448851108805279782),(947,1139542662825287794),(948,1974493),(949,8121122904),(953,2040035),(954,4243215057748501389391),(960,1441220608355901472),(972,1794235),(976,684627416971264024),(977,487304290122605574901487157182466651111458),(978,1810649),(991,14698094737),(995,1058466323318284403),(1000,623996742093032377855052742828),(1004,9335169523761758806131),(1007,14315123789751940145186),(1008,1859767),(1010,64683361205123622986244126),(1012,837749804301860922),(1014,80273610948686),(1016,1139543212715114672),(1018,981864992377716826),(1021,1139531114261725298),(1026,2213825487468602064910),(1027,1053969871657287846),(1029,10551947481160811274251),(1031,1135006073687965820),(1033,1058470171877130378),(1034,143617366974359995321851920390),(1036,1080990361923018823),(1040,3154378769),(1041,14905419600110645796898),(1045,102816485294234),(1047,69519949954308827194384399),(1056,517972787932479526),(1063,1950106471098531871),(1070,11807051246234088898592),(1072,9150666050926557913120),(1074,9335169523209788039283),(1075,14351922699557398528015),(1079,9335137998015013806219),(1083,9335169523759611019379),(1086,59487983428382150590640564383324520527),(1089,43435407302687),(1092,626472622134709627167352127603),(1106,72544182757539843632652302),(1110,206716307021912),(1114,491552),(1121,517946946456313882),(1127,103371643597288691664085014),(1130,247615514129584102420701659150),(1131,196819561537571),(1133,1657393389933232205),(1134,26391433527334),(1135,3288653839),(1136,1067473522573025395),(1137,1139535512979595432),(1139,10671538323),(1141,11878760480),(1143,202317723664401),(1148,851280397144834163),(1149,886440030384621453999480692766),(1150,11807051242935553966112),(1151,2072792),(1154,3481959),(1155,1135043453391888462),(1156,420),(1157,11437499269896189689875),(1159,66528037625904),(1161,11142297321521979711530),(1162,175929444130848),(1164,842273747041992818),(1167,11142315338119512449038),(1168,70730241085215083955568755),(1169,8633895941007986835498),(1170,517972787999858726),(1172,6936818044912748806259),(1176,139100771729562),(1180,963850593868234838),(1182,594280738806936846278479700010),(1184,3481935),(1185,3514703),(1186,3449143),(1189,85221144477754),(1191,1134987379708313724),(1192,837756952268292154),(1193,74962403881174953736159346),(1195,8486322008206566809616),(1197,3481903),(1199,1396179110094872614),(1200,10671570967),(1202,3383607),(1203,1103481976277581939),(1206,17044175241230),(1207,23878314290927109606203414),(1209,916146359718113035512695078962),(1212,1548320),(1215,9298244509318174343337),(1216,13577884589029197217822),(1217,463901001410535438),(1218,3547439),(1220,8389091360),(1221,3416445),(1222,10671562899),(1224,842260551895662682),(1226,517973337956999210),(1227,911200040096166688525549699102),(1229,819741997224288271),(1232,3416411),(1233,6899902032168378056819),(1235,1139543207480066078),(1238,63779392602162),(1241,13208413754460270542886),(1243,819754099772031030),(1244,8633787858466026315806),(1245,13577884589031882031134),(1247,9150670557827942449320),(1248,3481969),(1249,56630687948814),(1252,1053962723422060682),(1254,10670497807),(1256,1103501769634365555),(1257,102816753819802),(1258,9334894774494520754291),(1261,8080637785666051260531),(1264,9298275992726473170974),(1265,8634062633022300250250),(1267,6715263409007521685530),(1268,8053899350),(1270,1139543212647850098),(1273,202317723697169),(1274,13651153631026661179442),(1275,4243233054552609906714),(1280,31133049944360137064308750),(1281,14429388878),(1282,131946630225967),(1283,13208332681418425950255),(1284,481918149437284378),(1286,129207784136843),(1289,129207784038539),(1290,103366957998188231465033759),(1291,14631395471),(1292,1139543212648317098),(1294,4026925088),(1295,569507429509121524868411686926),(1297,139104597278781),(1300,1693422187489157224),(1304,128657558593683),(1305,8389091376),(1310,931005871429888218025383829558),(1311,1666451723256750181),(1318,124807120380038),(1320,202317723697199),(1322,950359589014364275),(1326,102814740168782),(1327,8634112117639532363818),(1329,131951059410991),(1331,14020088508102268911676),(1332,1657393389933256751),(1333,3449191),(1335,12322780866295170981919),(1336,15089999657227509891106),(1337,131953543487632),(1341,1053941280395296874),(1344,70730646787462470421659686),(1346,1058466323049701515),(1349,87421510361227),(1351,1035914782559182865),(1353,136353804820632),(1354,69519064483545852848431127),(1356,7261682063565781206096727329161263),(1357,1802441),(1359,8855473083357954695207),(1361,8855473083353726836775),(1363,139104597270716),(1366,68727597850712),(1367,563013732679901244),(1369,66528037167136),(1371,563012079788089376),(1372,614088989542148389490777800792),(1373,13356005721448725102666),(1375,1139540460647653546),(1378,8634058098081557733406),(1379,14698143886),(1382,1396163716932059167),(1387,481935743771099215),(1393,3514711),(1395,563016481593065532),(1402,32438948806682),(1403,4464621029226359152672),(1405,13651153627726985224245),(1408,891425031574052344718489354278),(1411,416),(1415,8043496572600890507354),(1416,139104597278907),(1417,15089945614031377539106),(1421,1139543212648317146),(1424,347),(1433,1139544862318362829),(1437,114857251103395480815124540),(1441,58829979639878),(1442,103375480398456633684475911),(1444,175930249535520),(1448,463919145969901590),(1450,8634112156672665083962),(1451,1630361895557636173),(1452,13318999609771288756258),(1456,355810211233259542),(1466,13208413748962376736809),(1468,10551929453568162258958),(1477,1441214007192444960),(1480,1504258906229694478),(1483,100615985512595),(1485,1080962878159519856),(1490,1080947483117223969),(1491,120960977551507),(1493,12550660238),(1494,614092012594657280801826586802),(1496,111829881506892948957519927),(1497,103367400792108542871592982),(1499,103366643761299),(1504,103366643671194),(1507,98416425255046),(1510,428),(1511,1135039063399309484),(1513,98967590600782),(1514,842273747041992855),(1515,9335137998015349260457),(1517,9298244509318241558704),(1519,11031603344631304355874),(1522,1396179110363324454),(1524,29922832695026112912244742),(1526,76171182131347188388020378),(1527,8855491099955487432747),(1530,8855504630003004965036),(1532,963870386017198219),(1533,846820508149126327687409426454),(1534,103366643605651),(1537,129207784546474),(1538,711647911263723535),(1539,86871082655759),(1540,1080950775276232734),(1542,12617969311018801094687),(1543,12550660246),(1544,1053962721878532243),(1548,3691397142),(1550,981883686357368922),(1556,63225878470678),(1562,9298244509318241452204),(1565,8486322015906839584791),(1569,1135039063197065294),(1570,37783396502000237560561704),(1573,96768432914478),(1581,8634112154473641828406),(1583,9335151511563211866284),(1588,9298212957725321977899),(1590,100953792421997815033094158),(1591,13577348635934797389872),(1593,12618117929805699014681),(1603,491568),(1606,86871619780641),(1608,100953940049993600305061902),(1610,824252750724522122),(1613,120407194738827),(1614,100615985438855),(1617,9150404799260976144438),(1619,623996742093032377855321178280),(1622,9298212975317508284491),(1624,16979533856),(1626,132501754732559),(1627,127004197142558),(1633,120408805466259),(1635,87421443252359),(1636,63779392733266),(1637,15235178663),(1638,13208386729564038815782),(1642,1896063275570085919),(1647,9298276032309361516649),(1648,100615985512601),(1651,1116980129165262968),(1655,100953940049995807582707726),(1657,126458133012614),(1660,100953940049925980071518222),(1662,139104060399804),(1665,124806650757288),(1667,1441218404366417937),(1668,886440030384621484789832400926),(1670,9150404784419448447030),(1675,1035914781552861214),(1683,9150666042131673710736),(1684,1396179110363324438),(1685,1139513522210095258),(1686,1035927975088218151),(1693,963870386016215063),(1694,1540350375411367958),(1696,1035926881885814886),(1697,9150620988537844391975),(1699,1396163716931960863),(1706,100954456558789183211757615),(1708,1139531664017686696),(1709,11807051242930184871984),(1711,7583686688),(1712,1035914785915191329),(1713,9150688561780017922200),(1714,15053083657681976754216),(1716,1711436585126035516),(1718,842273747645841542),(1719,8486466127797655748697),(1720,12617998495),(1723,747805852612901954708832616486),(1734,10671497355),(1735,9298240006262598221958),(1736,1080950781651591198),(1737,1080950779504091151),(1738,4868347801425356497520979045900320),(1739,12483747926),(1742,2312442300355490579888528234397719),(1745,91277847448039477437923375),(1749,139102919475354),(1752,9150301213174770221176),(1753,517946396431958042),(1754,203417369329699),(1760,1540347076943732758),(1762,424),(1764,86871687438366),(1766,16980041901),(1767,990912328974688403),(1769,1504261105521385486),(1771,886401642377635721902182555727),(1772,13577857559735456055400),(1773,13356005721448724906026),(1776,12765664862997775466522),(1779,9150638968851158327395),(1784,9187577554574280925337),(1787,8634112174271494742030),(1788,93469629595694),(1790,981863889644036127),(1792,487322567697236210098364656279447784841295),(1794,21475328032),(1795,9150296712869919252510),(1797,14315231909132372639788),(1799,96768433111086),(1804,886401642377635721902182293551),(1805,1080950781652107297),(1806,132500815093791),(1807,7505115550092362196674147212738590),(1808,981871589849776161),(1809,7505070978810781734718419558088734),(1810,11806997197535364636704),(1811,1116979579208007713),(1819,12322906976431190171665),(1820,1053921485226065969)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568002 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6c43f983b90fd5 0x176c43e897284fb 0x9f445a814b08ba 0x1d1453582ef0142) (w 0xc58387251212 0x5444b9414b856a 0x1d1427a85bd0bfe 0xad458387251212)) (q (w 0x9ec0a581fb02a3 0xc133804b0c3e 0x34a40f280588297 0x2dd470282f3008a) (w 0x21d40d78297043a 0x52c45c88c10c46 0x1af439d86cd0c3e 0x1c944848a6b0e72))) (q (q (w 0x12c15a8003160e 0x16e42ff831280b3 0x24243a281b5044e 0x1641338189056a) (w 0x2820a5c04b0006 0x54a050c2ef0642 0x22fc44982a107ea 0x2842ff81510082)) (q (w 0x99c0c482ef0296 0x2174025800300b2 0x12e39d86cd00b2 0xe542ed82f11501) (w 0x214c425845f108e 0x324202cc00310a2 0x21f4711825f00de 0x29ac5e68943006e)))) (q (q (q (w 0x24243a2803d0726 0x33ba050c2b50006 0xc8c0a5c25f00de 0x16415a89730142) (w 0x250c17784530612 0xc4848745179a 0x1660258393007a 0x31a039c07310b1)) (q (w 0x216c2b9807313e6 0x1d4c39b885310aa 0x1ce02c80030e76 0x31e694815b12c1) (w 0x1ce435e80370882 0x16403989090e8a 0x1d243ca41518006 0x138a0a9c7d50352))) (q (q (w 0x6a4080808703e6 0x14cc1bc41af8726 0x230c53383c703ca 0xd2c55d88410a3e) (w 0x1f243ee8d17008a 0x1d8427a85bd035e 0x2c1c3928a6b0e76 0x1d1415a81090726)) (q (w 0x1f4a022c0d31212 0x54c02281af890a 0x22da022c0d30326 0x1120dac8731386) (w 0x1ce435e8151018e 0xc025805900e6 0xe440438892808b 0xe4c1cd8e2302a6))))) (q (q (q (q (w 0x16415a89730142 0xc2403989090e8a 0x12c022803d05de 0x1144b9814b0006) (w 0x12c01e8073056a 0x24243a28bcd1286 0x357c46040458006 0x16619780448097)) (q (w 0x35c2de82d51991 0x40c07d826908ca 0xe7c0f08a070a6a 0x2d5454c885310aa) (w 0x2614177884d10a2 0x24243a28a6b0e72 0x22da039c0450006 0x1cec36688c10032))) (q (q (w 0xc39c86bd130a 0x258461d4087808a 0x27dc0a48c29027e 0x1641c98073010e) (w 0x11439c86bd05de 0x11408a8318808b 0x17f4022405990aa 0x145c0fd405980b2)) (q (w 0x166022805900e7 0x2d1402480fb029d 0x11dc6e98469181a 0x378425384bf09e2) (w 0x211c42583cb083a 0xe4c3f3885308a6 0x2f343848ae31286 0x79c3ed40878006)))) (q (q (q (w 0x145c19180d3022a 0x1fd2050c059008a 0xe4c25b8b0f11ce 0x3ec2ac837a822b) (w 0x36cc6148de100a6 0x36d45d88bcd0e12 0x24243a28393083a 0x1af408a82e700a7)) (q (w 0x114c0a4c2b50e72 0x28412f8099012e 0x11428b8003010e 0xe2c01b40a180b2) (w 0xb8c022414b8f8a 0x1d243ce414f80b2 0x13c20a8c7dd0352 0xd2c53384bf062a))) (q (q (w 0x53c0a980d302a2 0x1d8402c80a10296 0x1d1a0a7c0030e76 0x214c02c848706ce) (w 0x28442d88550006 0x522050c0450bfa 0x1af40228517018e 0x97c04c80970e72)) (q (w 0x1660508059029e 0x162050c1b1089d 0x92455340c784ea 0x1b0c055414f8996) (w 0xd140a78069112e 0x12c110869f1abe 0xc02c8bcd1286 0x2332025c0c7056a)))))) (q (q (q (q (q (w 0x624110863f122a 0x1b3406382b50096 0x12e00180590e76 0x3d42788645049d) (w 0x1e1425684bf03de 0x211c71b841d15ae 0xbbc42984531096 0xf45e68ae31286)) (q (w 0xc30f804b0726 0x7640ba40ab80b2 0x9a41a3834901f6 0x14a024c0491852) (w 0x24243a288950956 0x12448f40538726 0x14c11089f70d3e 0x4244c2828b08a6))) (q (q (w 0xad411e89090e8a 0xe4c00187390d7a 0x62c4b087d68093 0x1a7c614813f06ce) (w 0xad402488c113ee 0x11428b80a10156 0xc02c8739130a 0xc23180458096)) (q (w 0x1b346ad404980b2 0x12402280030e76 0x62c4b087dc80a7 0x1a7c5198c29027e) (w 0x114025805313ee 0x12415a8739130a 0x12c024849300b2 0x16439c86bd0cce)))) (q (q (q (w 0x49a024c4d5008b 0xdc42c87c507a6 0x12e022885509aa 0x2154025828b07ed) (w 0x12b2025c04509aa 0x2164094853111de 0x1cec02481350e6e 0x11430f840d10a2)) (q (w 0xb3a029c04b10aa 0x105c63788db0bbe 0x1f9c42c8531040a 0x1cec3a98737109a) (w 0x2d4412d843d09aa 0x27cc3c2860301c6 0x1144288847072a 0x215442d85730296))) (q (q (w 0x14c39d873710a6 0x14e02583930006 0x166071813b0ac9 0x14e022840d00a5) (w 0xf4024849f0949 0x12e02580530726 0x214c025874710b5 0x2154029828b0006)) (q (w 0x1f42ab83fe8097 0x12a029c2af13e6 0x94a025c045081a 0x41a03ec47b0dd2) (w 0x29c5a488b319be 0x1b3442e8193008a 0x2ae02580030e76 0x1c3a063c1df05ed))))) (q (q (q (q (w 0x1c446540fb8242 0x124038c0451962 0x31cc3498022820f 0x1eec0208657070e) (w 0x66446986090102 0xd2442e880d1166 0x1af4571834b068e 0x1ce45e688b50d9a)) (q (w 0xcac05585170e76 0x12c083803705de 0x2acc05340238092 0x1c439d86cd10ba) (w 0x8e02480030046 0x9442e883f10a09 0x137c2b3876b1536 0x1d9c47f87db08ee))) (q (q (w 0x12401b8003008a 0xfcc27280fa80e3 0x137c37482510606 0x3ee20680ab8b3a) (w 0x41e01e82131a4d 0x225c43a88191685 0x41c05480fb1182 0xe4c02487670ace)) (q (w 0x8c0018045081a 0x90c16b407180e2 0x111c6228b570216 0xa3c5578b130382) (w 0xd2c01f8a670a2e 0x1f7414983d70952 0x1f5c3ea87bd0f9e 0x1c9402580370fb6)))) (q (q (q (w 0x1d4c3668b071316 0xc01183930e76 0x306424b84ec81f7 0xc5c25f82ab09e2) (w 0xd2c2b983bd1ad2 0x34c0c9815102a6 0x2c1c4c580fb0c22 0xf4025804505de)) (q (w 0x42e00180710046 0x180c33f809500b1 0xc39c86bd0216 0xa540d681c080b3) (w 0x17e4254803f051e 0x61c0cc834b077a 0x4a43b087530d9a 0x29c02581930216))) (q (q (w 0xc03880230e76 0x1e740d587ba807f 0xeac25f87548243 0xef45498d2704a2) (w 0xfc02c81210696 0x29c0258193007a 0x1c4011873b0ec2 0x1f45d2403f8006)) (q (w 0x8c01f805900e3 0xfe02284d50216 0x94202cc7670acd 0x13441a284df01e6) (w 0x1cec366804500b2 0x229202cc03f0006 0x1642b38a630d86 0x12c02280030ece))))))) (q (q (q (q (q (q (w 0x2cc57a4059807e 0x13437084331832 0x195c38a81d50b82 0x9a400d81d90cbe) (w 0x22cc6348da3123e 0x17e46ad83470692 0x12c022828b09a2 0x2614050873b0d9a)) (q (w 0xfc00180590e72 0x1b8408180c68037 0x1f7c34681d500a2 0xc9c5048285050e) (w 0xd2c519834d0c7e 0x229c46688c117de 0x12c02280fb0036 0x261405086670d7a))) (q (q (w 0x8c1c980590e72 0x6e024803f0006 0x8e35084050a01 0x1bc42383cf07fd) (w 0x10cc02382411896 0x195c01187a701e2 0x38c30187850522 0xbcc17b82b7055a)) (q (w 0xa0c12584c903ae 0x49c45a86bd1286 0x35439c8bcd010e 0x214c42687e70036) (w 0xdc3e288590006 0x75c14184c88047 0xc1798127007f 0x202412688bc808b)))) (q (q (q (w 0x187c2cd8045118a 0x1c9439c86bd01aa 0x24243a28109160e 0x6c0018023056a) (w 0x1f92022c02300e6 0x17ec023c7cd0e56 0xdc3ed8045007a 0x33e44b940498036)) (q (w 0x25c08a81490a2e 0x250c3a2806f0132 0x2f34484825f0d7a 0xe4c01e82b50e72) (w 0x8c02480450bf6 0x1112011c01b0006 0x8c45a834509c2 0xdf469e40458036))) (q (q (w 0x21e41ca872b11fe 0x11c3ed4049917a 0xdf2023c5fb007a 0x13240eb82f70e56) (w 0x1dac2e886330b52 0x35426f88ff08ee 0x6c00187390d7a 0x6c01b80470726)) (q (w 0x2f345718049008a 0x1141c98047081a 0x8e00d80370046 0xabc022c4110ef5) (w 0x88439c89850f92 0xdc00187c50faa 0xd82023c0230036 0x22d43cd8345081e))))) (q (q (q (q (w 0x6fc20640499042 0x166208879a8097 0x1ce44c282550512 0x6c0018023118a) (w 0x111422a817e80fb 0xd1409f84df11fe 0x216400d88b513ee 0x8c0018cb1118a)) (q (w 0x6c0118cb10092 0x2144395846c8093 0x1af402483930046 0x27a043c01b0e72) (w 0x18dc1a28c87064e 0x11dc1c1876b0ba2 0x1cec3a984df11fe 0xe4c0238023010e))) (q (q (w 0x1e9a043c01b0092 0x1cac20880a782c6 0x8c0258086818f 0x6c0238049018e) (w 0x21c025807c810f 0x8c0238049018e 0xab41aa40238036 0x7dc17981f9008f)) (q (w 0x92c264861d03ae 0xbbc45a86230506 0x1f9c06a861f0006 0x1ce435e801b109a) (w 0x12e5ac85448093 0xbcc1258287008d 0x1ce435e88b50c46 0x86c1428912808f)))) (q (q (q (w 0x1f9c30f804680fb 0x11e42881e1109a 0xc5f2803f0c45 0x6c39c86bd01aa) (w 0x11e0238048807f 0x78412e403f807e 0x6c5f2803f0636 0x1ce435e873b0d9a)) (q (w 0x17f401184d5008e 0x137c511403f8046 0x174439c81bf0452 0xc8c06382b50b76) (w 0x6c2fd83930046 0x8c26a8003007e 0x2cca011c0230bfa 0xd441ea403f8f4a))) (q (q (w 0x1cec3668e050c46 0x11e03e890914d6 0xf0423b876909e1 0x19bc024c01b0046) (w 0x1cbc020407d8036 0x22d41a582810a52 0xad4011801b05de 0xbbc307407d80fa)) (q (w 0x48203ec07d007a 0x19bc00d40878332 0x135401b407d80fa 0x1d4402040f180fa) (w 0x2a429488471096 0x6c001885305de 0x3c642880f10f8a 0xbdc1a882871b39)))))) (q (q (q (q (q (w 0x1b34702862305e6 0x3ce39c86bd0e76 0x135401180370655 0x10207dc0f100fa) (w 0x2a429484110e9e 0x1ce435e82ef0332 0x8c4638bcd1286 0x262400d80fb0006)) (q (w 0x219c43d40fb81e2 0xbcc1a382b30fbe 0x368c0f084731c0a 0x88440688b3117e) (w 0x1cec36688fd1312 0x8c39c86bd130a 0x3ee07d80f10006 0x368c0f083670431))) (q (q (w 0x40e1c988b3117e 0x3ec085c30f0035 0x4a62088086822b 0x358c22482a91759) (w 0x1da41be84f11832 0x111420582ef0e56 0xc09ac393007a 0x135400d80fb022a)) (q (w 0xd2c193407d80fa 0x86209dc8a3118e 0x4ec081834b077a 0x1d840cd839303c2) (w 0x3c439c89850e76 0x3ec00180230036 0x1032001c11500fa 0x1032024c0030092)))) (q (q (q (w 0x1ce001804900e6 0x1245a4814511a5 0x6c39d86cd00e6 0x1f608580738046) (w 0x4a41a582290819 0x6c39c8073018e 0x6e03e80030046 0x103203eca710a81)) (q (w 0x1cc01b804901d2 0x17f401180030036 0x6ac3d940038006 0x182c3e1401b8f2a) (w 0x100a011c0370006 0xc02140498006 0x3644272899680e7 0x1ca063c7d70a62))) (q (q (w 0x357c41f40e98c16 0x1f4c145890e81e3 0x3ee01b87d70fb6 0x1ca081c54f1b29) (w 0xd14402410b8c02 0x1c3455b894e822b 0x2b600180ac8253 0xf0c2b48bf5174d)) (q (w 0x237c707820b0462 0x1f1c31181d70506 0x1b2c30680611a12 0x1f2437780330cc2) (w 0x371448280370fa6 0x375c6cb413b815a 0x1f6c3e4813b0faa 0x241401b87d70fa6))))) (q (q (q (q (w 0x387a09dc0ad1b8a 0x381c36d81ef0572 0x34240bd801f072a 0x1f34306871d00c2) (w 0x26843e787bd0276 0x24144a08b070e86 0x2b45e68ae31b8a 0x1f6c29888ef0ef6)) (q (w 0x1f4c39d87370f92 0x4ee01b87d70f8a 0x183405641458152 0x214435287848293) (w 0x2bc009414b90b2 0x7c0eb86db0ad6 0xe545d987751366 0x188c14a87890f1a))) (q (q (w 0x1c2457189410066 0x241429888d7179a 0x23bc3c440139b8a 0x53e6e285311382) (w 0x4c0a78dd71bb1 0x371448289c10a62 0x4c07588788027 0x19343c940138c06)) (q (w 0x233a009c6030026 0x2fea075c86b044a 0x3ac1ca827f1ade 0x38c088814f8bce) (w 0x5240308a3f0026 0x2f344848ae30e8a 0x4e09d80ad028a 0x178407280990e19)))) (q (q (q (w 0x6820a4c57708f6 0x7c40db8163812e 0x1845d980e30292 0x2b8c0a288970c1a) (w 0x11ec43a88b9179a 0x42c056813b0026 0x1f6c70386488027 0x4c30340ad9b92)) (q (w 0x47c391401380e6 0x3ee07d80128277 0x4c13a8a6307cd 0x10020a2c0fb0e92) (w 0x301c4c085af0a36 0x1f243eb828b0e92 0x256c4a081450fa6 0x4c07d8dc51382))) (q (q (w 0x4a40f7810281f7 0x327438780610fd2 0x3ec6618c9b0c1a 0x4a081c01300e6) (w 0x272081c1030da6 0x2b1c07084b900be 0x40a070c4cd02b6 0x4a081c0730c02)) (q (w 0x6140d041299abe 0x1c34306808d00c2 0x11ec43a88b9112e 0x40c5e68ae30252) (w 0x181c03980fb193a 0x3a400986d300e6 0x1e1402988528027 0x2b41c94053908e)))))))) (q (q (q (q (q (q (q (w 0x23600980370fa6 0x26ea056c0030859 0x14c439d808d0e6e 0x23601b87db0fa6) (w 0x12604680490025 0x180c2f183050ad5 0x2fec075408d812a 0xe4c165845308ee)) (q (w 0x234182856481d3 0x124301867f012a 0x236001801300ce 0x137c3ec857114a1) (w 0x1d3440940958596 0x1bc02d826b042e 0xf6207dcce100ee 0x15542c68d8f1986))) (q (q (w 0x4c033803d1526 0x256c04a80fb0006 0x32743778dc51382 0xa2c001801300ce) (w 0x19c303808d0092 0x254204ac0030026 0x38c0ce84dd0e4e 0x19c64e81ef01d2)) (q (w 0x37144e087390006 0x3a60098bcd15c6 0x28241a58157129d 0x46c037819f027e) (w 0x118c6ad8727123e 0x1ce44ad86cd01d2 0x19c64e8dc50e76 0x12414580030026)))) (q (q (q (w 0x19c3038095011a 0x41a046c0130006 0x1ba46c7409586c6 0x4ec04680950b2e) (w 0xc00980670092 0x4c00180670c0e 0x2ae055810681d3 0x1bc0da827919cd)) (q (w 0x3ee1c98ce100ee 0x9e42cb86e90e1d 0x21c1a580fb0036 0x37144e0814b0156) (w 0xc00980670276 0xc03380e90c0e 0x21e04680130092 0x163460184b104a1))) (q (q (w 0x16c13582171026 0x19c670807700de 0x2ae53180030026 0x52c05585f90241) (w 0x1cec4e0895b0d9a 0x4c37780951b8a 0x124043808d14c6 0x6d204ac013015a)) (q (w 0x44403b872700de 0x4841a5827880ef 0x355403b801b020e 0x27044ad894100a6) (w 0x19c1c98dc50e72 0x181c53180130006 0x1240468087012a 0x182c001801300ce))))) (q (q (q (q (w 0x126001801300ce 0x11ec64e8d8d0e19 0x4c03380370fae 0x250420040538006) (w 0x14c03886c31b8a 0x1f5c43a83931032 0x1243058013006e 0x1804001801300ce)) (q (w 0x4e001801300ce 0xe1432840498822 0xd143ee875d0dda 0x188c45a8b490506) (w 0x1f0c009873b0d9a 0x208401b87c50006 0x8c01b80490ef6 0x55439580128047))) (q (q (w 0x8e08580230026 0x8a01bc8210f11 0x153c3ba40538152 0x1843fa87ed0dca) (w 0x14a42cb813b0dd2 0x14c01180130e56 0x1c6039860b00e6 0xe203bc31b0f09)) (q (w 0x2fea01cc73b0d9a 0x23fc23b8df7139a 0xdc03b80390b3e 0x1cec36680490026) (w 0x18340308bcd15c6 0x14c038802300e6 0x35ba01bc0730c16 0x3ac2f38bfb072a)))) (q (q (q (w 0x16c024809c8073 0xe4071819d0342 0x1c40298bcd15c6 0xf41c980130e56) (w 0x2822024c023006e 0x29c00d891f06ce 0xf642c680490122 0x674037805b027e)) (q (w 0x261401c80e30342 0x1bbc5e6873915c6 0x1cac011803d0726 0xdc0298013039a) (w 0xdc033860b00e2 0x32746d8401b8006 0x6c3dc81ab0f36 0x19c00985970e56))) (q (q (w 0xe0118003006e 0x1ea43d68bb30f61 0x2f34571822c8027 0xe08580028037) (w 0x181a011c4110f05 0x3a001c0730006 0xa007c22f0ca6 0x12c416f4037863e)) (q (w 0x12d2024c0031346 0xc0248bb701a2 0x22f40e888d28093 0x231c3168a2880a7) (w 0x16e39d8753118a 0x232a030c03d0c1d 0x29544e4405380a6 0xc41583430b22)))))) (q (q (q (q (q (w 0x1ce0e887dc80e3 0xa03bc4f5117d 0xb040014087857e 0x2561618002811b) (w 0xa053c3590005 0x8ec00140ab86ae 0x3a611b8002815b 0xa075c6d10005)) (q (w 0x59400140fb82e2 0x41e0b780028207 0xa085c16b0005 0xccc0014111866e) (w 0x4860b080028237 0xa094c1590005 0x574001414582ce 0x52e19d80028293))) (q (q (w 0xa0aac33f0005 0xcf400141578682 0x56e1af800282b3 0x8aa0aec3430005) (w 0xdc15d4161806e 0x59e163800282cb 0xa06cc0d90005 0xb24001416b846a)) (q (w 0x5c6162800282df 0xa0bdc3310005 0xcd4001417f86b6 0x61e01b894a830b) (w 0xa0c4c9910005 0x2eac001418b93a6 0x28e05180028327 0xa0cccbed0005)))) (q (q (q (w 0x2f04001419b8b22 0x6ae2ec80028343 0xa0d6c8650005 0x37400141b587d6) (w 0x6fe2f4800281bb 0xa0e6ca850005 0xdc6bb41d58bea 0x79e695800283cb)) (q (w 0xd520f9c2d90005 0xdc37141f7806e 0x84e52e800283f7 0xa10cca4d0005) (w 0x35c4001421d8cd2 0x43608680028443 0xa113c66b0005 0x19dc00142298ce2))) (q (q (w 0x8b648c80028457 0xa117c9290005 0x161c00142318d12 0x8de6088002846b) (w 0xa11dcbd50005 0x2afc001423d8d22 0x90e34e80028483 0xa00bc0170005)) (q (w 0x2ff400142498d46 0x93639a80028497 0xa127c5930005 0x238c00142519b9e) (w 0x9564d1800284a7 0xa119c2330005 0x2754001425d8b7e 0x99e35c800284bf))))) (q (q (q (q (w 0xa095c12b0005 0x2c4400142758f32 0x9ee373800284f3 0xa13ec0371029) (w 0x1bc4001427f8a86 0xa3e37a80028503 0xa148c82b0005 0x1bdc001408f811e)) (q (w 0xa5614d80028527 0xa14dc5dd0005 0x74c00142a18df2 0xa9e153800283a7) (w 0xa05fc0bf0005 0x133c00142ab981e 0xace6b68002855f 0xa146c28d0005))) (q (q (w 0x21bc00141198232 0xe4988002856b 0xf8215cc03705b5 0xdc12242bb806e) (w 0xafe01b8658848b 0x1a1201bc03701e5 0x316c2de40f38ada 0xb0607b80b5016e)) (q (w 0x37614880dd01e5 0xa4c075843104b9 0x23146ed88d281e7 0x1bcc08082ba84bb) (w 0x200445388b9119a 0xaee39c8683107e 0x1242161c29d0d9d 0x4045bc82f900de)))) (q (q (q (w 0xc1a162c6bd0d06 0x34342db42c78abe 0xdca164cc5b108a 0x379c45e42cf8506) (w 0x1f440f5830685ab 0xd140a542d78a9a 0xb6e098815885b3 0x2222171c7390dae)) (q (w 0xc0e0bd82e7811a 0x2112182c96718bd 0x552184c83b03a2 0x2312189ce05068a) (w 0x33612e8879019a 0x20ec41a83b91061 0x225c1dc887484bb 0x28340d543159172))) (q (q (w 0x21ac43e8896862f 0x1bbc20e83170633 0xc5c0cd81aa8637 0xb8438f81fc863f) (w 0xa0410c41fd8a76 0xc9e6218a5e8643 0x56218fc6ef063d 0xa9c30743298552)) (q (w 0x9ec04c81188657 0xfa431d432d8472 0x1714681858b06d6 0x94e129814b012a) (w 0x47e08f80990345 0xa4a0d1c31f0659 0x2f3a197c0e913c6 0x9446d584c7088a))))))) (q (q (q (q (q (q (w 0x9541248235085e 0x183c0cd832f00e2 0xba425c42358dde 0x27d403b42518996) (w 0xd140ac82a9098a 0x85c02d80531c0a 0x10a4128873b0d9a 0x27244848745082a)) (q (w 0x66c12a80e91242 0x10a422282350012 0x66c07489211392 0x14e11a800904aa) (w 0x1de0e685c70cc1 0x1b1c13f85cd03a5 0x1dc13d802d1c1e 0x46411882910ff6))) (q (q (w 0x5ac079402d81d2 0x1dc2e5815c80ef 0x3ce029802d09fe 0x3cc25e805f01b9) (w 0x1dc051815d0376 0x17e029802d09fe 0xb8a03bc3db0971 0x17c00389c90b96)) (q (w 0x15ba029c053005a 0x1bbc0748119142e 0x3ce0bd888880bf 0x11120ddc30305c5) (w 0x3445e3847519e6 0x192c30783c905c6 0x36402f82930376 0x23e418241bb82d6)))) (q (q (q (w 0xc437e41cd85c6 0x122423a87d501c6 0x135c2b883a10872 0x259c16f8635071e) (w 0x183c1e482e311f2 0x6ec00481cd0c96 0x85c029805f0e72 0x1cc3ea403181b2)) (q (w 0x74444a40738fa6 0x6020ddc893113a 0x16c24481818772 0x85c193806b0376) (w 0x17c6e287290062 0x3920e6c29300a6 0x74e61a854d0412 0xb3c0e984110135))) (q (q (w 0xc406c8293039a 0x14c02f873b0d9a 0x6ee0dd88968137 0x16c24481810629) (w 0x1ca410b83270376 0x1f320c0c05f1b8a 0x1f4c3ea87c90772 0x72c16682da839b)) (q (w 0x60431182830a9a 0x1cec366809b0012 0x14c02f80d90062 0x17e4bc81548063) (w 0x75449140318062 0x6064bc82a08137 0x10a0eac09503cd 0x104037820996f2))))) (q (q (q (q (w 0x2f3433282b10c32 0x2f343328208846b 0x8d40c042098082 0x36401881d50c7a) (w 0x7bc15883688303 0x1f4c3ed814d0f92 0x82409385b0846b 0x604141829d0562)) (q (w 0xc40ea863d046a 0x75c072418181b2 0x8d65bc884f00de 0x26e41a809b1089) (w 0x8d2128c0310561 0x10439c8bcd0cca 0x94402082bb0136 0xf740c082170062))) (q (q (w 0x26e0b580e900a6 0x1f243e684e90d01 0x26a128c7d50fba 0x14c0c082510aee) (w 0x10a04dc0e9042e 0x2f3439c8665046a 0x60614f82b10082 0x1f243e68d171685)) (q (w 0x18f40c082358faa 0x364074805303aa 0xc404d82b10082 0x1f24562820a8303) (w 0x74c03782090fa6 0x1d5c11341d58082 0x6040ea8283053e 0x3a406c809b0562)))) (q (q (q (w 0xc602f803100a6 0x14e41e8309107d 0x93a039c0730fad 0x26e265863907e2) (w 0x1e5c3ca81d10f25 0xedc3df818188de 0x19940ca87050e36 0x14c1938073179a)) (q (w 0xb3c0e9409b8136 0x1cec366819500de 0x5d20e8cbcd0cca 0x15e405e82ad079e) (w 0x33242dc85c116ea 0x27843e489b9132a 0x1f0c3ed87d50fba 0x7443de87cf0fa6))) (q (q (w 0x5404d860f09a6 0x85c09f80fb0526 0x2414018818501b2 0x3a448487451b8a) (w 0x26e06789d0802b 0xa2067c25d1079 0x7bc175809b0396 0x122c62f855f1112)) (q (w 0x1c6c36281808053 0x1040ca8029064e 0x2f3438486650622 0x1c1406783b701c6) (w 0x371439481cd027e 0x1c1406783b70e56 0x37143948015039a 0x85c07480d9030a)))))) (q (q (q (q (q (w 0x52a00ac031027e 0x54086402992f2 0x383a00ac73b0d9a 0x152204dc20d040e) (w 0x1c5a067c1c9053a 0x1f6c47d87dd0a62 0x40c01841818fa6 0x7460ad814a8393)) (q (w 0x16d200ac0150561 0x1020eac0e90292 0xa0c02183ed0702 0xc409f801503aa) (w 0x9401381b483ab 0x1c143df84ec804f 0x772103c04113ce 0x7760208bcd0cca))) (q (q (w 0x72400a8041046a 0x56018813f03aa 0xf430781030059 0x72618f8031802a) (w 0x8c42e48a130355 0x7560e480310232 0xa34105c29d0c09 0x351a106c0e904a6)) (q (w 0x1af403781b503ae 0x40409f873912da 0x340c099820a83af 0x2ac0bb817f03e6) (w 0x19c0eb839283e7 0x13cc1c98e1b0302 0x25406786c7062e 0xa0c10681f30296)))) (q (q (q (w 0x48414080270b6a 0x75418b82190292 0x5407480310392 0x33e03080148063) (w 0x18120c0c391117d 0x1a6146815b00d2 0x1c1c31884770245 0x154c27841238726)) (q (w 0x48c354803506da 0xd603383930202 0x1f4c3ed812b018d 0xa4c161863c818f) (w 0xd4063412381b2 0x54187873b0e6e 0x1f2200ac0cf0062 0x9fa018c7d30406))) (q (q (w 0x8c42b782490092 0x285416e403581d2 0x14c19385ff0082 0x19943df80770996) (w 0x272420a8bcd15c6 0xd403882170336 0x2bc0fd40498dde 0x1c140cb85ff1242)) (q (w 0x199424d8049076e 0x14c58387431b6a 0x1c410b84cb064e 0x2f344e4841500ee) (w 0x5437780350336 0x85c03b84cb00e6 0x66c377803500e2 0xd608180150d2e))))) (q (q (q (q (w 0x317a024c3450651 0x1044bc815905ca 0xd418f80150bfe 0x60445b4053851e) (w 0x1c60dd83271766 0xaa41a288eb0589 0x85c39c815d02aa 0x2b8c021810100e2)) (q (w 0x14c2ff8041179a 0xc401a831f002a 0xc7c00a80530bfe 0x7742934053806a) (w 0x268400a85ff0082 0x4fc01a831f160e 0x186c01f405380a6 0x14c00a86a108ce))) (q (q (w 0x17c46f88012807f 0x16ac138868500aa 0xaa416d4013853e 0x37400982a500ab) (w 0x824021818f00de 0x2f34571829503ba 0x17fc02087390dae 0x14c2228035002a)) (q (w 0x7740c7801b08ee 0x10418f80310412 0x5401a803f0bfe 0x17fc01881dd027e) (w 0x5401a803f063e 0xd610b81548027 0x4e00a801309a9 0x5443a3836702e5)))) (q (q (q (w 0x12fc19180d302a6 0x9d418f830f09e2 0x6a01fc0150026 0x9d423b849709da) (w 0xf41c98015007e 0x4e00a84d50026 0x563888e010fd9 0x1fb201fc32b0025)) (q (w 0x28c403780990422 0x14e083816d033e 0x16cc07a83390f71 0x1d4c02085b3147a) (w 0xb402940778e76 0xa9c020803f020e 0x264092402d8026 0x2be153819d033e))) (q (q (w 0x6d466587570295 0x6f42da80990506 0x8e419681ab028a 0xb401f801301d2) (w 0x190c10f819e805b 0x254a063c98d0b3a 0x5bc0658a9b0a06 0x6840ce80af1a4e)) (q (w 0x20fa057c67f054e 0x15417a40cf947a 0x1d4c0638077019e 0x1ce439d86d70d7a) (w 0x4c33f82a70082 0x89c04c86aa80ab 0xfc02a89790542 0x1d4437240558026))))))))) (q (q (q (q (q (q (q (q (w 0x16740c487110fda 0x51408582a70082 0x5f437240778026 0x17da06ec7a10a9e) (w 0x1ce436b8723059e 0x1dc067841301ba 0xa9c020873b0ea6 0x1540a2810b005a)) (q (w 0x3743f640cf8026 0x17ac0c8863681bb 0x254311828303a6 0x37404c86ab0016) (w 0xa9c02088b5068a 0xa540a2810b09fe 0x1540678077023a 0x2e009803f005a))) (q (q (w 0x4c15380c70081 0xe409a80ae805b 0x2b8c01685ed046e 0x2645e38231179a) (w 0x6740cf80e3011e 0x4c15380410c86 0x4c094800b00ce 0x4c05481a28017)) (q (w 0xe60838316805b 0x2c0098773005a 0xa9c0298040805b 0x203a01fc02d0026) (w 0x29ec5cd8bd306de 0xd2029cc1d1a82 0x33bc59d8327068a 0x11dc27884bf09be)))) (q (q (q (w 0x2f344a180410036 0x1354071873b0ec2 0xa9c0ce819f00de 0x2c016803f0026) (w 0x2c33780130252 0xacc3778a128017 0xcc08c8231045a 0x40c009c0e90016)) (q (w 0x6c3f083168037 0x2a009c0130016 0x6fc0ae401b8c1a 0xce300800a805b) (w 0xc04380f302cd 0xd606c80130016 0xe4c038818d1bed 0xfe1938bcd15c6))) (q (q (w 0x564303821712f2 0xd3c3c540558016 0x1de03d8df680e3 0xc203dc1f1036d) (w 0xd400d860700aa 0x156009800b04ea 0x6fc15982c300e1 0x1d1403b80550552)) (q (w 0x181c01883271212 0x3640b580350036 0x9d40058013042e 0xd40ad8154806b) (w 0xa7414c81be80ab 0x383c0f882b2811f 0x1dc038808f04ce 0xc40ae82a912e6))))) (q (q (q (q (w 0x24243a280550c1a 0x4c13a8035045a 0x373401640358016 0x2c3008034805b) (w 0x942d38214806b 0xbec18087f10d56 0x1b1c0bd81bf0566 0xd418782e3010e)) (q (w 0x960b580d90016 0xa7c342818b060d 0x5c416b827304e2 0x6c4e489210196) (w 0x5ac06c800b0c0e 0x7ac138854c80ab 0x37dc4b9407181b2 0x1b1c0e9860d00de))) (q (q (w 0x15417182a9010e 0x1d1418780d9004a 0x2c01a86071212 0xa0c65340258026) (w 0xb40aa8345143a 0xc3c00980250c82 0x2c300800b006a 0x18344708606804b)) (q (w 0x4c0058cfd0b2a 0xb6012818501b2 0x4fc07180690e09 0x7c4138821c806b) (w 0x1ca40e68035058e 0x2c08882171b8a 0x940c280d90026 0xb60058607005a)))) (q (q (q (w 0x1bc01ac2cf01c9 0x40c0124055832a 0xa4c0f8803480d3 0xfc0ca806f0292) (w 0x199436b80690036 0x4fc0398bcd0e72 0x4c0058025042e 0x6e0058607005a)) (q (w 0x132c55386dd00c5 0x940c2801301f6 0xbb42f98444805b 0xbf43a082930182) (w 0x1bc01a81eb03e2 0x1b5c39481cd032a 0x2f3439c8dc50cca 0x4fc009864b005a))) (q (q (w 0x61408880d9042e 0x6c3068607061e 0x152016c00b004a 0x1ce436b8bcd0cca) (w 0xb403880690062 0x6c18786070c1a 0x9409f800b0026 0x21c08d88888037)) (q (w 0x4c00d802503a2 0x2c303800b1b9a 0xc63068030805b 0xa0c01881790329) (w 0xb645e68665143a 0x1a400d8025027e 0xc60058013005a 0x70c2d6803b0c09)))))) (q (q (q (q (q (w 0x5dc055817f00a6 0x4840a480130016 0x1a4018814b004a 0x3714394802d0036) (w 0x6540378df88063 0x95a01acbcd0cca 0xc0401a403b93c2 0xec012801b027e)) (q (w 0x4c01680310552 0x27d465640358016 0x25cc18d8de10902 0xf41c981030632) (w 0xc4154803b006a 0x242438489050e8a 0x9409f8bcd1b8a 0x2c303802d0026))) (q (q (w 0x4c18780288027 0x1b1c2da40298036 0x4c014808702e2 0xcc012800b0036) (w 0x5ac64a82aa8027 0x57400dc0130016 0x25c17f8df8804b 0x6c01282b302c6)) (q (w 0xa6009800b023e 0x42c67380151271 0x2646fc4015828a 0xe46e28905002a) (w 0x181c00b82a70dde 0x42c0a2807b0036 0x56009800b0052 0x94043800f0565)))) (q (q (q (w 0x54009800b023e 0x6242b18938801f 0xe45e687090276 0x3c09f810b028a) (w 0xa9c00586070dde 0x2e00586010026 0x37f43ce83910f29 0x6a405581230d52)) (q (w 0x2484171800304a2 0x2c304804102b2 0x3e118816b042e 0x38e43c481830f19) (w 0x321c23b87070f3a 0x94406681a9026e 0x242410b83450e5a 0xe4c1188dc50e52))) (q (q (w 0x19c03581590006 0x19ea001c00f05c6 0xc206400f8506 0xc12001c15d0016) (w 0xb9c074817b01b2 0x4e074817b01b2 0x24841288acd0085 0x1ce435e86090082)) (q (w 0x85c074816b0026 0x5600580030552 0x9440218acd09b1 0x4c00a80d11392) (w 0xaa400587390d7a 0x3a4001816b042e 0x5609986048027 0x4e00580130819))))) (q (q (q (q (w 0x5e12f82910a91 0x1ce436b80130625 0x9540bf80108037 0x4600981550522) (w 0xa7406180c90029 0x16642e1809b059a 0x2c00d80110396 0x2c20680130006)) (q (w 0x4614f897e8007 0x1014222806d01bd 0xe8a009c6b10822 0x7d41c780158a8e) (w 0x18f46ac808d0526 0xc0058609074e 0xb8c07484fb01b2 0x5ec0b580128037))) (q (q (w 0x23414981f5002a 0xc27d80110c7a 0x6c17180d90016 0x46001830f01d2) (w 0x1522009c01702b9 0x1acc11882910cf2 0x56008800b0006 0x2f6a00bc01102b9)) (q (w 0x55414886c70b02 0xc00b86b30026 0x103400a80110016 0xe0442140038016) (w 0x3c09340118fb6 0x1040088207029a 0x2c07d82930c12 0x2a007c003027e)))) (q (q (q (w 0xc4429340118c12 0x1c2400780110082 0xc09f8bcd0cca 0x4f4082400f81d2) (w 0x145471040118202 0x13c438384bf0d52 0x40408281a908ee 0x242438481030a4e)) (q (w 0x3c1c98067179a 0x3e0748003027e 0x772009c1030005 0xc0058609027e) (w 0x545908526802b 0x4fc00586090082 0xc3c00980e90006 0x3e005840d001e))) (q (q (w 0x71c6c7815b045d 0x432009c1490242 0x5639c86d7001e 0x28642c182411a05) (w 0x29cc0f9822e802f 0x16d414d8321004e 0x5240908013062e 0x3c001800b0206)) (q (w 0xaf43884013802a 0x52409081870426 0x2f343848393027e 0xbc10788068037) (w 0x240fa85b51bf2 0xc00580130036 0x541878015001e 0x2c305800b081a))))))) (q (q (q (q (q (q (w 0x712001c00b0bfa 0x42c00580d903da 0x552004c003028a 0x2fc06c800902fe) (w 0x103400182a70016 0x337c25d40038016 0x2642288bf118e 0x25141798a951831)) (q (w 0x2184001400b9212 0x4e6af8002801f 0x563eb8a9f1a8d 0x9a41358913105d) (w 0x24f443a401b8516 0x3c4ad80670036 0x3e10b80031b8a 0x6e38082450329))) (q (q (w 0x502012c00f00bd 0xc0d481a70032 0x643e9402780ce 0x256c4a280270033) (w 0x1cec6e289090d9a 0x572013c0670006 0xe4a014cdab14aa 0x38643ed40118022)) (q (w 0x5401380110fa6 0x37144848905128a 0x941c980670052 0x55a008c00f0006) (w 0x1bbc0cc40278552 0x16c53480088053 0xe4c03380150052 0x1cdc4828945004a)))) (q (q (q (w 0x4439d8dc51212 0x792004c003001e 0x351c020400f97be 0x4648489450bfe) (w 0x2a7c41f87d70012 0x6a00ac0130006 0x1f5c40085511b26 0xa5c02388c0804b)) (q (w 0xb610b815c8053 0xbe001874912ad 0xbe413482a90059 0xe4c08081a9005e) (w 0x25146e2895b00ce 0x154400c80031212 0x1cec36680d300ce 0x24244a28dc512b6))) (q (q (w 0xbc6a340198006 0x251403383930352 0x29a43ee402d9212 0xc8c00c802d0faa) (w 0x34c001873b0e6e 0x21da004c009002a 0x56004858312f2 0x99438080ed0281)) (q (w 0x350c0f08d07024e 0x66001873b0d9a 0xb617982b70cb9 0xbe3fe88a31046) (w 0xc628487eb025d 0x22c0178841124a 0x37144ad84731226 0xbe484894512be))))) (q (q (q (q (w 0xa1c492850901ad 0x260c00d82c101fa 0x1d145e686650e02 0x6c4484894512be) (w 0xd613186228067 0xbe01780338066 0x3f406b865d04dd 0x7e417b82b71046)) (q (w 0x22dc6a082f3024e 0xbc3fc889f117a 0x187c06a801912be 0x24244a28dc512b6) (w 0x4c443b40198006 0x1cec36689950ae2 0xee130849c8073 0x175435782b90b71))) (q (q (w 0x84002c0d7000a 0x1b3413187010582 0x1f8c48487450e76 0x14e4292883d0446) (w 0x1ce441b803b0a42 0x20ec6e2890518b6 0x210c41e8039093a 0xc39c80191076)) (q (w 0xd1410b80268033 0x22d40f0803905e6 0x643e987c30faa 0x2400a8909128a) (w 0xa0c3ad40158006 0x160c58d850f0c46 0xc442040198b0a 0x11cc04588730976)))) (q (q (q (w 0x24140f0803303c2 0x4e45b040279b8a 0x187c013803190e2 0xf8c2198e0a804f) (w 0x9bc4ca85c103c6 0xc2a019cdc512b6 0x9844208b010732 0x14414382850066)) (q (w 0x2d8404586230166 0x316c41e806506ba 0x9c3f1883b014a 0x2414308861f0b36) (w 0x184400c89a71b8a 0x243778003002a 0x1994186801a802b 0x666e2895b179a))) (q (q (w 0x784702804905e5 0x1cec3668909128a 0x14ec17b401b8006 0x1fac4af81270fbe) (w 0x22c484894510da 0xec403e402780fe 0x7e455686150073 0x22fc6a085d31c0a)) (q (w 0x6c3fc889f117a 0x166c39d86cd0ea6 0x1bbc0048233002a 0x185401c86168037) (w 0xe636687531c0a 0xee42185190c29 0xec137804f02c1 0x1a6435681650b72)))))) (q (q (q (q (q (w 0x127405982850fbe 0x1f8c2a88701032a 0x2f343328739106e 0x37144ad873b0ea6) (w 0x1e044cd89090e8a 0x210c686873b0d9a 0x6c41d87c3108a 0xf1200dc0150006)) (q (w 0x4bc111821b06e2 0x231c27a884116ea 0x3714482880d1166 0x24244a281e112be) (w 0x2dd428481c08077 0x86c27a84bb02be 0x6416080fd0446 0x256c380830d08e6))) (q (q (w 0x257c3a28dc5120a 0xfe484894503c2 0x80411181a50ec9 0x260c23982c101fa) (w 0x148448487450e02 0x11e6e2890503c2 0xb041ba85090c29 0x24243a2873b0ea6)) (q (w 0xbcc0d9803f0ba6 0x24244a2803b05ee 0x22c43c403b83c2 0x202416a88c5008e) (w 0xe201dc59b0076 0x22fc2e98127050e 0xec3fc889f117a 0x126001873b0b36)))) (q (q (q (w 0x742bc804d02e9 0x13623989950b82 0x35c029c02105ed 0x16e44af82b7009a) (w 0x26e40f08b75140e 0x27843ed87d50fba 0x1243de87cf0fa6 0x1d144a28dc5120a)) (q (w 0xde2024c0031212 0xb4c573862907ca 0x2102026c0bd04fa 0x14402681e30042) (w 0x2f343328701032a 0x24243a285b90ec2 0x1d4c6e289050a6e 0x20f44cd804d8e76))) (q (q (w 0x211462d88431a1a 0x20dc41d87c30592 0x24243a280490fc6 0x5400480030036) (w 0x15665a80028037 0x4600181e10021 0xc202dc08b10e1 0x4600d80030022)) (q (w 0x15bc1e183ff0f91 0x32d43e98473042e 0x240088bcd1286 0x11a008c0030dde) (w 0x256c186801909ea 0x7f417b40319b8a 0x13d425d8841075e 0x1fc439886d0fd6))))) (q (q (q (q (w 0x166c0f080310116 0x25146e289050c22 0x27a2023c0031212 0x2f34332861116f2) (w 0xc023805b008e 0x80410d804a80bf 0x154025c98308e6 0x12ec50383af15f6)) (q (w 0x1f4c3ea87dd1372 0x1d1402f87bd0f9e 0x446e28909120a 0x184400a859b0006) (w 0x8a008c0090036 0x6946b240159042 0x9b401083af0402 0x5200dc841124a))) (q (q (w 0x4600480030022 0x125200ac1e1084d 0x19bc0304023834e 0xa42004c0090022) (w 0x19940124011842e 0xc6af88b9179a 0xb82012c00301e2 0x17bc430405f875e)) (q (w 0x9c01f4061814e 0xfe0f08d5f1196 0x200445380291199 0x18401f86111abe) (w 0x38946e2895b03c2 0x16f2014c73b0d9a 0x35c15b82f9016e 0xa2c1348983003a)))) (q (q (q (w 0x26e40f084bb0a6a 0x1f3c3e987d70faa 0x24144ad82d10052 0x24243a289451b8a) (w 0x24001802501e2 0x960f088dc803b 0xc92014c6b71b89 0x65407b82f10c9e)) (q (w 0x77c132870116f2 0x1d145e686650dbe 0x14ec485403f9212 0xfc137807f0cba) (w 0x3714484895b128a 0x208c3ef868d09ee 0x2416880030c46 0x1f4c44f87f90aa2))) (q (q (w 0x242a01fc0090022 0x44012406181ee 0xbcc05583288023 0x24244a281e10012) (w 0xfe0218003007e 0x86c11181d906e1 0x256c014826d0e02 0x123406d40639b8a)) (q (w 0x38c07680410f62 0x2f34332870116f2 0x194132802c80cb 0xb4402486231046) (w 0x24244a2801d0012 0x1f4c44f87f90006 0x16c031402d807e 0x16e44f87f905a2)))))))) (q (q (q (q (q (w 0xa1c14281f71c09 0x22dc016861f00b6 0xb443fc889f0fa6 0xfc39d86cd0012) (w 0x1544c1402d8006 0x15600e8003005a 0x2fa4290852f1869 0x21403f8287050a)) (q (w 0xb440e780610062 0x25146e289050b36 0xc614181e11212 0x26e414382850f45) (w 0x15401887bd0f9e 0x2416880490c22 0x3714482801d0b36 0xc01681e1007e))) (q (q (w 0x55c15482f28063 0x24244a28025042e 0x35a012c0a703c2 0xbdc09782b70042) (w 0x1f3c3ea884105e6 0x94143802f0f7a 0xb40f080310c3e 0x24244a2800905a2)) (q (w 0x76a012c003007e 0x1c04111821b0582 0x37144ad802904da 0x76a016c9090e8a) (w 0xb44308801b050a 0xc641b87e30b36 0x210c1648d0d0099 0xb416080510062)))) (q (q (q (w 0x21144cd8701032a 0x256c5e6866505a2 0x1f8c48487451b8a 0x316c3e1883b106e) (w 0x266c0164031907a 0x1f0c41d883705a2 0x84292402d907a 0xb04028815f03b6)) (q (w 0x2f343328701032a 0x24243a28dc5120a 0x98c09785248093 0xa14411804904ca) (w 0x20f4018861f005a 0x20dc41d87c318b6 0x371448280250fc6 0xb44001801d007e))) (q (q (w 0x443e9401d8012 0xc0088022804b 0x740338003004a 0x335448440258012) (w 0xc01181e1005b 0xc600e80670726 0xbdc01fc16909d9 0xa24484877b128a)) (q (w 0xc01887d303c2 0x9400e8067007a 0xc60d7801c804b 0x2400e801100cd) (w 0xe4a004c0310006 0x24244a280671a8e 0xc40f080091812 0xc012801d00ce))))) (q (q (q (q (w 0xc1ae88708013 0xe2008c009027e 0xdd4501401d8ba6 0x10443d886d0fd6) (w 0x64382810101ee 0x4fc001835d0022 0xf62008c5510012 0x85c601856f0206)) (q (w 0x1bbc0048a0d08e6 0x6600880030fa6 0x78417b8169095d 0xadc0af40258fa6) (w 0x17fc1f6882305e6 0x20c04480250082 0x257c3e48019180a 0x1f4c0f08909128a))) (q (q (w 0xc00887bd0f9e 0x961ae88308033 0x4fc00180190f86 0xd4c00740198012) (w 0x257c5c5828b0102 0x1f4c3ee87d703c2 0x154400887bd0f9e 0x37144ad873b0d9a)) (q (w 0xc00c8909128a 0x12c41f4400f8086 0xad438581850c72 0x1bbc008ca190b06) (w 0x2e2c12381608033 0x1fac32e869b04d2 0x65403f8d2d1b26 0x1994366895b01ee)))) (q (q (w 0x2f3439d8dc50e0a 0x4fc001835d0032 0xc600785510012 0x1b3448a83770fad) (w 0x3c00180310e76 0x4e009883e8063 0xc4004800f0032 0x281c02f8520801f)) (q (w 0x37144828801052e 0xdd44f4401983c2 0xc3fc889f117e 0x2f3433286f3032a) (w 0x31827e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,46),(2,18582182821590338570861046182463745049316350003076716579340294),(4,1035927980457803891),(5,8486213926214093389871),(7,8671005642623946743840),(8,1139543212648317083),(9,131953609588768),(10,56628540203030),(11,9335137998011389788328),(12,2676407966336750408636540717153624030173126666),(13,27587181605881204564528582821091183470666145972234),(14,68457777383739874170255098776406736928),(17,1085493960878858271),(18,6714858063050825785370),(19,299616248153729485297766621199),(20,26391433527310),(22,47832447107103),(23,318542514434582809887828999399286342156319),(24,623991298753409559977374507026),(25,11327920134627694021264090269067654552687088877578),(26,25841409196047),(27,2535583481010590713603295122047008),(29,2810231495170584113164529771353087247152054303),(30,1761313),(31,72845676657986958795194391),(32,14362787926),(33,1490998),(34,132501754593296),(35,41377110008945444932021789285085872159),(37,1338197176192772320601281808523540557876969486),(38,766338323979549662432692617156279226226894935412407787534),(40,58830448975883),(41,1396154920838938631),(43,8121024600),(44,136355616063504),(51,12214255649),(58,1187929),(60,10551749296938616569873),(62,2535578530763325079249585648762914),(73,1657386792527921199),(78,648596970684858415),(79,1085493960878989359),(80,166042362306595),(81,93468824330354),(83,16980091061),(86,15771984011),(88,131950657454192),(98,120406254960667),(106,16980517037),(107,264949393471234821048244518918),(112,120407194730543),(117,98415552807026),(124,258939181378331225745441353314291429497358996488773638),(130,1042420474522404676952757035030),(131,14698143899),(132,203417369485362),(133,10671579275),(137,2454456319384417372527687511588895),(138,6973085458485666381838),(139,1058465768998518918),(147,8120565792),(148,1302683),(150,544983388365463574),(151,20605366676720917908702815054700265506),(160,1139537156407230480),(167,6937198172229635205717515674771478),(171,103366039781530),(173,2072765),(174,11946770586),(175,1823976541990764550),(176,1342130966025822218),(178,1378131176279400466),(191,1548461),(201,1302670),(202,1288047087694594062),(214,1139547060938580083),(220,94018043199622),(223,100617327837352),(237,255045873156951779398740230154),(243,139100369076378),(244,10847144912192706764806),(247,16979796113),(255,563016481593196636),(258,1693419988130340967),(272,1540255),(274,1116976276444995662),(276,1053940179675463727),(277,8633769856713981050927),(281,132506923581613),(285,100616723710103),(286,9335106444225487724591),(287,1053936882281431087),(289,1053945678844493871),(293,12617703571),(294,8670789457197181001843),(298,819748601005752435),(300,1040431580085157911),(301,47834259308566),(314,219),(315,1080950775141892126),(316,16980541660),(318,16322417255883433553510406),(326,2072729),(341,1302678),(343,11437674927875386957855),(344,1761394),(345,100617327558790),(351,282280554353289553171869614098),(352,916146359717950851494646571027),(357,16980312209),(358,819754100241612915),(362,9150639029324633497699),(390,166029410197518),(398,3209981187697836023822),(430,355810211233259546),(438,1035907085977788447),(441,21475229728),(442,2535600812170845502468571661484047),(454,626472622171607635956560248947),(457,704545),(468,1085487363003785247),(473,76473708761182572614697112),(479,139104396075040),(486,1950115267191627798),(488,10551893420373029634070),(495,132496385908767),(502,1116979572227964958),(511,183623744045070),(516,16174973073),(518,1892466),(527,856757880895007686586643243027),(530,12470404365078758055954),(538,819738698756382743),(539,50184320121860138040179832348880232454),(565,1540279456911376406),(569,463901001343385614),(590,29058531360),(605,108203104088588605979025455),(616,175929444237359),(617,76473708761182022993109107),(618,2039922),(620,15503638614),(624,139102516641906),(627,544998782669348889),(630,963870386419859479),(636,72541378996580017582235678),(691,1736849),(699,1450016),(701,563013732679770189),(702,309521583996843522005055995938),(703,277331515939561726010775109666),(715,12282224787),(747,1393953121746632990587091135090559083788517382),(758,6715330999843625779233),(770,86871620321313),(771,1499250),(777,1693419988130267224),(778,206716307144808),(779,206716307144792),(784,247723820377620494),(785,393248),(787,2535600816102105216254874847871010),(791,1053936882281472047),(792,1253521),(803,6774572423133787505700802631188494),(810,108202698242195238399959087),(818,3514655),(823,2040049),(830,797231153564221487),(833,3547423),(841,3186983),(844,3186987),(848,16980517080),(851,2914918856409968099342),(852,86871082909729),(854,3186995),(862,3547447),(874,216190376380383246),(875,3547457),(879,3318099),(885,3154452512),(886,1139543212648005808),(887,15436898419),(889,10551929453568162258970),(895,8855473083357954695190),(896,17594266599438),(898,17594266632214),(900,3514715),(901,1139543212648317130),(907,13245325261404917006384),(916,3481963),(917,1974425),(918,1794202),(919,47832447205401),(920,911161652310523858266047774754),(924,432),(925,413),(927,517963990832963606),(930,3449203),(932,2039953),(960,1441220608355901472),(1007,14315123789751940145186),(1029,10551947481160811274251),(1040,3154378769),(1041,14905419600110645796898),(1056,517972787932479526),(1083,9335169523759611019379),(1089,43435407302687),(1110,206716307021912),(1114,491552),(1130,247615514129584102420701659150),(1151,2072792),(1154,3481959),(1155,1135043453391888462),(1156,420),(1162,175929444130848),(1185,3514703),(1186,3449143),(1199,1396179110094872614),(1202,3383607),(1206,17044175241230),(1207,23878314290927109606203414),(1212,1548320),(1216,13577884589029197217822),(1218,3547439),(1222,10671562899),(1229,819741997224288271),(1235,1139543207480066078),(1238,63779392602162),(1243,819754099772031030),(1244,8633787858466026315806),(1247,9150670557827942449320),(1249,56630687948814),(1261,8080637785666051260531),(1270,1139543212647850098),(1274,13651153631026661179442),(1280,31133049944360137064308750),(1282,131946630225967),(1292,1139543212648317098),(1295,569507429509121524868411686926),(1311,1666451723256750181),(1329,131951059410991),(1332,1657393389933256751),(1333,3449191),(1335,12322780866295170981919),(1349,87421510361227),(1351,1035914782559182865),(1359,8855473083357954695207),(1361,8855473083353726836775),(1366,68727597850712),(1372,614088989542148389490777800792),(1393,3514711),(1403,4464621029226359152672),(1405,13651153627726985224245),(1421,1139543212648317146),(1456,355810211233259542),(1466,13208413748962376736809),(1480,1504258906229694478),(1483,100615985512595),(1507,98416425255046),(1510,428),(1513,98967590600782),(1515,9335137998015349260457),(1532,963870386017198219),(1538,711647911263723535),(1539,86871082655759),(1548,3691397142),(1590,100953792421997815033094158),(1603,491568),(1606,86871619780641),(1617,9150404799260976144438),(1627,127004197142558),(1635,87421443252359),(1636,63779392733266),(1638,13208386729564038815782),(1648,100615985512601),(1655,100953940049995807582707726),(1667,1441218404366417937),(1668,886440030384621484789832400926),(1675,1035914781552861214),(1686,1035927975088218151),(1693,963870386016215063),(1697,9150620988537844391975),(1699,1396163716931960863),(1706,100954456558789183211757615),(1711,7583686688),(1712,1035914785915191329),(1737,1080950779504091151),(1760,1540347076943732758),(1762,424),(1769,1504261105521385486),(1795,9150296712869919252510),(1806,132500815093791),(1811,1116979579208007713)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568002 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0xb0401880470075 0x24243a2813f0e0a 0xe60048003001e 0xc401c8d5f0031) (w 0x1c140ca82c100fe 0x1994004813f06ba 0x3c4848745179a 0xadc06b40198006)) (q (w 0x12c2e98b750b72 0x24243a28afb08e6 0x12ec0f08841075e 0x25140298dc5120a) (w 0x210448487cf0f7a 0x17fc1f6403183c2 0xfe4020856104c6 0x166c01887c91a2e))) (q (q (w 0x37143ee89b90e52 0x1f4c0f087d51082 0xc453487d68063 0x1cdc00c87d50fba) (w 0x66001800f0e76 0xba018c12f1081 0x3b40a081e10c3e 0x1a0c09f870500f2)) (q (w 0xc2017c0030e72 0x57a01ac1e1006a 0xbcc17b82b70042 0x257c01a826d1046) (w 0x88c39c86bd130a 0x1f540f088410062 0xbc3e987bd0f9e 0xc00480190c3e)))) (q (q (q (w 0x4fc012400f801e 0x3c3e180030012 0x1a0c37984d8801f 0x99409340198e72) (w 0x960458879004e 0x63c1b9826505ed 0x1ce436686bd0032 0x6600780030e76)) (q (w 0x9e380810109b1 0x9dc00cc00f0032 0x182401f402f8006 0x1b344d38d070ef6) (w 0x3c00c80030e76 0xaa41214035805e 0x22d41a280351832 0xd6017800301aa))) (q (q (w 0x96201cc2770005 0x1c04410878303de 0xc01a87c3001e 0xd600180351336) (w 0x3a01cc039077e 0xe40128039004e 0x17f400740258006 0x26da012c025004f)) (q (w 0x15dc5eb86ed014e 0x3c01a8013035a 0x72009c025004e 0x1f3c3de83ed050e) (w 0x9ba00ec7db0e76 0x17f400e402581ae 0x643ee802f0b36 0x4c00785170006))))) (q (q (q (q (w 0x4e305800f8086 0x3a00cc60d001d 0x2e4445c401d8c02 0x357c6c98875110e) (w 0x640018bcd1286 0x13466440198026 0xcc130801a804f 0xc3405984f500a2)) (q (w 0x92017c739130a 0xa1c3ef869303d2 0x57c3498436804b 0xc3414388230fbe) (w 0x9bc2ac85b8806b 0x8400f816514de 0x963ef80250d5a 0x7c01cc16104dd))) (q (q (w 0x1f7c01a86990002 0x92000c2850166 0x24243a28bcd1286 0x22c39c8985061a) (w 0x2ec05c89f4803f 0x1d14382870106ea 0x2dc4d640259212 0xa0c3534035816a)) (q (w 0x441c683c3042e 0x2c6c001870b1432 0x18344e1888c8077 0x1bbc045803b117e) (w 0x6fc0f3403b8006 0x301c08a403f97a6 0xfc0e582a310ee 0x2c6c1c682170506)))) (q (q (q (w 0x21ec50c80110b06 0x6400782330076 0xc00986ef003a 0x1274142802e8023) (w 0xd745b088c5117a 0xffa017c7390116 0xee26989db0786 0x8f401d860d19dd)) (q (w 0x4fc0458bcd1286 0x1201dc00306ba 0xcc13088410732 0x13d4142828700a2) (w 0x22fc45988c7093a 0xc34059802f0076 0xbbc0458b6106ba 0x1ce44c286d70b36))) (q (q (w 0x1600189090e8a 0x842dc85d501ad 0x9840ae88410552 0xa141438033042e) (w 0x127409f80b300a2 0x199439c8701032a 0x13d44848745179a 0x98c13280308043)) (q (w 0x21e443980210c46 0x14438886d0fd6 0x642cd800f0022 0x1600e80130006) (w 0x22f424e87810001 0x261418686d7113e 0xc41080588003 0x10fc2bf81fe8023)))))) (q (q (q (q (q (w 0x5944fa842506fe 0x208c3ef86df0d5a 0xc3424e8285050e 0x8636b8781130a) (w 0x2e44010860d10fd 0x1d145e6894305de 0x2cc39c808b1212 0xe2017cb6106ba)) (q (w 0xa143ef81db0d32 0xc64c2830d093a 0x42428f839904f9 0x202c01885090a0e) (w 0x40088781005e 0x2d841ae830d0166 0x19942cd82ef0116 0x1ce44c286d7179a))) (q (q (w 0xc484874514d6 0x146430940018aa2 0x5944fa85b908c2 0x13c356802104de) (w 0x127401887df028e 0x26145e68665032a 0x24243a2873b0ea6 0xd439c86d70f02)) (q (w 0xd41ba8011804a 0x1fac43c8907004a 0x1544000887110da 0x187c001859b05de) (w 0x76c1a888b48003 0x127402882850036 0x22bc46288bd05aa 0x1ce44c2808b061a)))) (q (q (q (w 0x6e5b0835d0166 0x227c45b801f0939 0x2d841ae80b30e72 0x4427a8026803f) (w 0x174c39c8985061a 0x1440f1827c8023 0x141c4518109199a 0x1e0400f80110a12)) (q (w 0xc34059801b0ba6 0x1b5c0458b6106ba 0x1d145358739130a 0xd41ba401b9212) (w 0x21e44838011004a 0x6c438886d0fd6 0x4c002861f0002 0x3c1778003003a))) (q (q (w 0x112000c0190b36 0xc00c86230512 0x24c45340018002 0x2352002c5090a16) (w 0x1cfc20f808b08f2 0x2274469887b101a 0x2f343848ae30cca 0xa2c1578c86801f)) (q (w 0x1af41c98003112e 0x175c1ff40118e72 0x107c12d83ad072e 0xf4409f8011083a) (w 0x2b8c4a186650116 0x26140508bcd0e12 0x1cec39b80050e72 0x40448481050006))))) (q (q (q (q (w 0x15f431340118726 0x185423c82ad03b2 0x21e460c8d470af6 0x281443a890710d6) (w 0x11dc47f800f0022 0x1d4c08280a1000a 0x24244c286bd0e6e 0x17f413a87390e76)) (q (w 0x41c980670202 0x1cb2002c0030a2e 0x19c080896d027e 0x41ef808b0726) (w 0x1022007c003000a 0x50c51f86470876 0x24244b689430e8a 0x188400783a9179a))) (q (q (w 0x1470e83df0116 0x19c080803d0006 0x351a002c0010726 0x25b435e808b1a5a) (w 0xe4c03381010e72 0x2409f80030002 0x263058005800a 0x3fc3d880f90f59)) (q (w 0x250c713814f01de 0x28fc5e6870915c6 0xf41c989090e8a 0x35540898c6c801f) (w 0x1d1451f863106da 0x1804007803d1212 0x2845e689430116 0x9d41c98739130a)))) (q (q (q (w 0x400280090006 0x241c1028878800b 0x32344388749051a 0x1d4c00286a910ea) (w 0x1600480010e76 0x8c1ef83951105 0xe4c0018009000a 0x137c13c40058002)) (q (w 0x2ab430b87dd0ba2 0x1cc2004c73b0ea6 0x1f74556835108f2 0x139c268879f051a) (w 0x1b5c14587bd00ce 0x1f6c39d87370e72 0x41c98003000a 0x143eb85fd0c16))) (q (q (w 0x180427c8066801f 0x2602008c0030e92 0xa2c00887db0a62 0xc3eb873b0e6e) (w 0x1400787d30002 0x1f6c7038008801f 0xe4c007866f0e56 0x952000c0050002)) (q (w 0xac04e40058372 0x8fa004c19f033a 0x8a412a82cd039e 0x4669682f6801f) (w 0x16000824d0009 0x8a2009c9790495 0x17412a40198192 0x76048819e8037))))))) (q (q (q (q (q (q (w 0x672007c01b001d 0x4e00080050026 0xacc00dc1b902b9 0x86056823a803f) (w 0xaac0098597003e 0x3c0c940138002 0x7e00180130002 0x400680190339)) (q (w 0x4e009801f0006 0xacc0dc897902ad 0x20843c540198026 0x8e07182aa803f) (w 0x7c30580e1029e 0x2a2c3008bcd15c6 0x4009860d0032 0x40098b970006))) (q (q (w 0x1c00480028027 0x1e0008013003a 0x6740878005001d 0x4670819f131a) (w 0xa2002c0070006 0x85c20880b10516 0x2f1c037800302ba 0x6740cf802b1516)) (q (w 0x8412640078002 0x67c0158003013a 0x260008007033a 0x17401e823b17f1) (w 0x1c0ce802b013a 0x140018001033e 0x14670800e800b 0xac001809d001a)))) (q (q (q (w 0x1c000819d033e 0x600081290012 0x4303400589aa 0x2600082b0800f) (w 0x1b52006c0010819 0x328c045896f1546 0x42007ce07044a 0x1b544b2899b0116)) (q (w 0x4648a828b0d9a 0x364c41f8a9f0639 0x2bdc3ed40138022 0x3c00987d70fa6) (w 0x56c2708566801f 0x1a82009c0010c0a 0x13b4009800f0766 0xc00680090082))) (q (q (w 0x3e0008607000a 0x25bc54f81e1013d 0x22c00886d50086 0x441588d3a8023) (w 0x52008c0010006 0x444188871086a 0xda008c00d0006 0x784009c623050a)) (q (w 0x1f3c3e187d30fba 0x3c00080110f7a 0x11aa007c00d0006 0xbdc35d8ae300ea) (w 0x13b46b081e1072a 0xe4c0338605191a 0xc006800f007a 0x1eb2007c0010c0e))))) (q (q (q (q (w 0x25b44a180c51ba6 0x22c0d387b3179a 0xf43028c8d09da 0xc00780010022) (w 0xafc07382f68023 0x343e9800b03c2 0x188c45a86bd050a 0xc00087390dd6)) (q (w 0x1f0c3cf87cf0f7a 0x2b8c6e08ab88017 0x381c3978bcd0552 0x181427687491c4e) (w 0x1f0c005803d0726 0x3c00080110f3e 0x19f2005c0010c0e 0x35400b89bf0596))) (q (q (w 0xc2c189ed0766 0xd14110400f8002 0x5600588b50023 0x1bfc366801109a1) (w 0xc1c980f50e76 0x14c45358654802f 0x1ee43da87b11212 0xe4c00580170f52)) (q (w 0x1f464340178006 0x22fc04f8057075e 0x78423f812d115a 0x6cc17b8d4303b2) (w 0x1ce460c87530d7a 0xc1c980f50e76 0xbda00cc0170b36 0x1ce40f086bd0046)))) (q (q (q (w 0x5c00780190f62 0xc00a803d081a 0x10c002800b0002 0x17b431780a2801f) (w 0x4a40c9822102fe 0x4001800f002a 0x321a005c0070016 0xf34438400f8022)) (q (w 0x404001873916c2 0x10c00680090082 0xa2400283ec8013 0x2400581ef0ef6) (w 0x4c3ee40058006 0x32dc3e981e1000a 0x243de87cf0f86 0x430380010006))) (q (q (w 0x287c5008a8e800b 0x1d243548c0514c6 0x19c1c980030bfa 0x1400580070e56) (w 0x321c09f82ae8013 0x22c145894512da 0x40443888b91212 0x1cac20680030726)) (q (w 0x400380670016 0xb41c9400d800a 0x19c001800d03c2 0x3422006c005000e) (w 0x78414585310e2e 0x1f4c3ee87d70fb6 0xa34004800d196e 0xf400380670e56)))))) (q (q (w 0x2c0008003000a 0x4a4545822a800b 0x2c0008003198e 0x42c0838116800f) (w 0x2a2c075801a8013 0x466380070012 0x3a000c00b131a 0x14000800314c6)) (w 0xb0e56 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1.H3 := by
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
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
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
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
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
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
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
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
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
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
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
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
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  intro h28 h31 h32 h55 h59 h61 h78 h80 h95 h96 h97 h103 h104 h112 h123
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u40 := (R u104 Z2011 104)
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u123 Z3249 123) 127)
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568002 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4009,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u18 Z983 18),(R (R Z1983 u40 40) u55 55),(R u127 (R u123 Z3051 123) 127)⟩,⟨⟨Z315,Z4117,Z315,Z315⟩,(R (R Z1181 u95 95) u119 119),Z2239,Z3465⟩,⟨Z531,(R u123 Z1382 123),(R Z2538 u97 97),Z3721⟩,⟨(R (R u78 Z721 78) u80 80),(R u34 (R Z1729 u2 2) 34),Z2779,Z3900⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4028,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1038,Z2080,Z3194⟩,⟨⟨Z361,Z4142,Z361,Z361⟩,Z1218,Z2285,Z3538⟩,⟨Z556,Z1452,(R (R Z2616 u55 55) u59 59),Z3800⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),Z1781,(R Z2881 u55 55),Z3921⟩⟩,⟨⟨⟨Z187,Z4047,Z187,Z187⟩,Z1074,(R u34 Z2125 34),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨(R u65 Z437 65),Z4158,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1267,Z2335,Z3591⟩,⟨Z630,(R Z1498 u125 125),Z2670,Z3833⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1840 98),(R u123 Z2942 123),Z3963⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4088,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1130,Z2174,Z3333⟩,⟨(R Z509 u66 66),(R u82 Z1325 82),(R u78 Z2374 78),Z3639⟩,⟨(R u78 Z652 78),(R u78 Z1545 78),(R (R Z2726 u55 55) u61 61),Z3873⟩,⟨Z935,(R u34 Z1910 34),Z2989,Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4013,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1000 82),(R u104 Z2053 104),(R u127 (R u123 Z3061 123) 127)⟩,⟨⟨Z319,Z4121,Z319,Z319⟩,(R u32 Z1190 32),(R u112 Z2255 112),Z3489⟩,⟨Z539,Z1423,(R u34 (R u18 Z2557 18) 34),Z3739⟩,⟨Z725,(R u98 Z1740 98),Z2787,(R Z3906 u103 103)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4032,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1046,Z2091,(R Z3199 u61 61)⟩,⟨⟨(R u104 Z389 104),Z4146,(R u104 Z389 104),(R u104 Z389 104)⟩,Z1235,(R Z2299 u61 61),Z3543⟩,⟨Z565,(R (R Z1469 u31 31) u61 61),(R u123 Z2629 123),Z3806⟩,⟨(R u32 Z785 32),(R (R Z1795 u97 97) u103 103),(R u104 Z2901 104),(R Z3928 u103 103)⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4054,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z1083 18),(R u98 Z2145 98),(R u63 Z3269 63)⟩,⟨⟨(R u65 Z446 65),Z4162,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1280,(R u112 Z2357 112),Z3602⟩,⟨Z634,(R u32 Z1502 32),Z2680,Z3841⟩,⟨(R u82 Z906 82),Z1860,(R u123 Z2953 123),(R Z3969 u103 103)⟩⟩,⟨⟨⟨(R u78 Z287 78),(R Z4103 u103 103),(R u78 Z287 78),(R u78 Z287 78)⟩,(R (R Z1151 u31 31) u55 55),(R Z2193 u59 59),Z3341⟩,⟨Z516,(R u82 Z1332 82),(R u63 Z2399 63),Z3651⟩,⟨Z657,(R u32 Z1626 32),(R (R Z2747 u119 119) u125 125),Z3879⟩,⟨Z941,(R u98 Z1936 98),Z2997,Z3986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4017,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1010 82),(R u112 (R u104 Z2057 104) 112),Z3071⟩,⟨⟨Z331,Z4126,Z331,Z331⟩,(R u32 Z1199 32),(R u112 Z2262 112),Z3496⟩,⟨Z544,Z1436,(R u98 (R u82 Z2583 82) 98),Z3765⟩,⟨Z742,Z1751,Z2799,Z3911⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4038 u103 103),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1053,Z2109,Z3223⟩,⟨⟨(R u1 Z411 1),Z4150,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1245,Z2311,Z3560⟩,⟨Z595,Z1478,Z2652,Z3816⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1813 34),Z2920,Z3934⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4059,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1107 82),(R u98 Z2154 98),Z3318⟩,⟨⟨(R u65 Z452 65),Z4166,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1288,(R u78 Z2362 78),Z3616⟩,⟨(R Z640 u14 14),(R u32 Z1513 32),Z2700,Z3854⟩,⟨(R u82 Z912 82),Z1872,Z2965,Z3974⟩⟩,⟨⟨⟨Z302,(R Z4108 u103 103),Z302,Z302⟩,Z1156,Z2200,Z3437⟩,⟨Z520,Z1355,(R (R u112 (R (R Z2484 u80 80) u111 111) 112) u128 128),Z3684⟩,⟨Z663,(R u32 (R Z1630 u31 31) 32),Z2753,Z3883⟩,⟨Z960,(R u104 (R u98 Z1943 98) 104),Z3007,Z3996⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4023,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1025,Z2067,(R (R Z3096 u28 28) u59 59)⟩,⟨⟨Z343,Z4130,Z343,Z343⟩,Z1211,Z2273,Z3517⟩,⟨Z548,(R Z1443 u96 96),Z2598,Z3787⟩,⟨(R Z750 u31 31),Z1765,Z2805,Z3915⟩⟩,⟨⟨⟨Z172,Z4043,Z172,Z172⟩,Z1065,(R Z2115 u97 97),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨(R u1 Z423 1),Z4154,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1254,(R (R Z2326 u111 111) u125 125),Z3577⟩,⟨Z615,(R Z1494 u95 95),Z2656,Z3828⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1829 98),(R (R Z2934 u59 59) u61 61),Z3938⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4063,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1119 82),(R u98 Z2161 98),Z3324⟩,⟨Z488,(R u82 Z1316 82),(R u112 (R u78 Z2368 78) 112),Z3620⟩,⟨(R u78 Z647 78),Z1533,Z2719,Z3861⟩,⟨Z922,(R (R Z1900 u97 97) u103 103),Z2972,Z3978⟩⟩,⟨⟨⟨Z308,(R Z4112 u103 103),Z308,Z308⟩,(R Z1176 u95 95),Z2226,Z3460⟩,⟨Z525,(R (R Z1367 u31 31) u59 59),Z2512,Z3706⟩,⟨(R u78 Z704 78),(R u34 (R u1 Z1668 1) 34),Z2762,Z3895⟩,⟨Z970,Z1971,Z3017,Z4005⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4010,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u82 Z997 82),(R Z1984 u55 55),(R u127 (R u123 Z3055 123) 127)⟩,⟨⟨Z316,Z4118,Z316,Z316⟩,Z1182,Z2243,Z3467⟩,⟨Z532,(R u123 Z1383 123),(R Z2539 u97 97),Z3722⟩,⟨(R u78 Z722 78),(R u98 Z1735 98),Z2781,Z3901⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4029,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1039,Z2083,Z3195⟩,⟨⟨Z380,Z4143,Z380,Z380⟩,Z1227,Z2289,Z3539⟩,⟨Z557,Z1453,(R (R Z2619 u55 55) u59 59),Z3801⟩,⟨(R (R Z776 u95 95) u111 111),Z1782,(R (R Z2883 u40 40) u55 55),Z3922⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4048,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1076,(R u34 Z2128 34),(R u63 Z3265 63)⟩,⟨⟨(R u65 Z440 65),Z4159,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1268,Z2337,Z3593⟩,⟨Z631,(R (R Z1499 u95 95) u125 125),Z2671,Z3835⟩,⟨(R u82 Z901 82),Z1852,Z2946,Z3964⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4095,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1132,Z2179,Z3335⟩,⟨Z512,(R u82 Z1328 82),(R u63 Z2394 63),Z3641⟩,⟨(R u78 Z653 78),(R u78 Z1546 78),Z2732,Z3874⟩,⟨Z936,(R u34 Z1911 34),Z2990,Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4014,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1007 82),(R u112 (R u104 Z2054 104) 112),(R u127 (R u123 Z3062 123) 127)⟩,⟨⟨Z320,Z4122,Z320,Z320⟩,(R u32 Z1191 32),(R u112 Z2256 112),Z3491⟩,⟨Z541,Z1424,(R u34 (R u18 Z2560 18) 34),Z3745⟩,⟨Z726,(R u98 Z1742 98),Z2788,Z3907⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4033,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1048,Z2096,(R Z3200 u61 61)⟩,⟨⟨(R u104 Z392 104),Z4147,(R u104 Z392 104),(R u104 Z392 104)⟩,Z1236,(R Z2300 u61 61),Z3546⟩,⟨Z572,(R (R Z1470 u31 31) u61 61),(R u123 Z2635 123),Z3808⟩,⟨(R u32 Z794 32),Z1799,(R u104 Z2904 104),Z3929⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4055,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z1087 18),(R u98 Z2148 98),(R u63 (R u32 Z3271 32) 63)⟩,⟨⟨(R u65 Z447 65),Z4163,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1282,(R u112 Z2358 112),Z3613⟩,⟨Z637,(R u32 Z1504 32),Z2691,Z3847⟩,⟨(R u82 Z907 82),Z1866,(R u123 Z2954 123),Z3970⟩⟩,⟨⟨⟨(R u78 Z288 78),(R Z4104 u103 103),(R u78 Z288 78),(R u78 Z288 78)⟩,(R (R Z1153 u31 31) u55 55),(R Z2195 u59 59),Z3427⟩,⟨Z517,(R u82 Z1334 82),(R u63 Z2401 63),Z3670⟩,⟨Z658,(R u32 (R (R Z1627 u28 28) u31 31) 32),(R (R Z2748 u119 119) u125 125),Z3880⟩,⟨Z948,(R u98 Z1937 98),Z2998,(R Z3993 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4018,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z1011 82),(R u104 (R Z2060 u103 103) 104),(R Z3092 u59 59)⟩,⟨⟨Z332,Z4127,Z332,Z332⟩,(R u32 Z1200 32),(R u112 Z2266 112),Z3498⟩,⟨Z545,Z1440,(R u98 (R u82 Z2586 82) 98),Z3773⟩,⟨(R Z747 u31 31),Z1752,Z2800,Z3912⟩⟩,⟨⟨⟨Z139,Z4039,Z139,Z139⟩,Z1058,(R Z2111 u97 97),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨(R u1 Z417 1),Z4151,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1247,(R (R Z2323 u111 111) u125 125),Z3572⟩,⟨(R Z612 u80 80),Z1479,Z2653,Z3817⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1815 34),Z2921,Z3935⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4060,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1109 82),(R u98 Z2157 98),Z3319⟩,⟨⟨Z455,Z4167,Z455,Z455⟩,(R u18 Z1293 18),Z2363,Z3617⟩,⟨(R Z643 u14 14),(R u32 Z1515 32),Z2706,Z3858⟩,⟨(R u82 Z914 82),Z1874,Z2966,Z3975⟩⟩,⟨⟨⟨Z304,(R Z4109 u103 103),Z304,Z304⟩,Z1158,(R u123 Z2212 123),Z3445⟩,⟨Z521,(R (R (R Z1363 u28 28) u31 31) u59 59),Z2488,Z3686⟩,⟨Z664,(R u32 (R (R Z1631 u28 28) u31 31) 32),Z2755,Z3884⟩,⟨Z961,(R u104 (R u98 Z1944 98) 104),Z3010,Z3997⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4024,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1027,Z2074,(R u123 Z3100 123)⟩,⟨⟨(R Z348 u103 103),Z4131,(R Z348 u103 103),(R Z348 u103 103)⟩,Z1212,Z2276,Z3524⟩,⟨Z550,(R Z1445 u96 96),Z2604,Z3789⟩,⟨(R (R Z772 u80 80) u111 111),Z1766,Z2859,Z3916⟩⟩,⟨⟨⟨Z175,Z4044,Z175,Z175⟩,Z1069,Z2117,(R Z3228 u125 125)⟩,⟨⟨(R u1 Z424 1),Z4155,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1256,(R Z2327 u125 125),Z3578⟩,⟨(R Z616 u80 80),(R (R Z1495 u95 95) u125 125),Z2657,Z3829⟩,⟨(R u82 (R u65 Z864 65) 82),(R u104 (R u98 Z1836 98) 104),(R (R Z2935 u59 59) u61 61),Z3939⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4064,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1120 82),Z2166,Z3325⟩,⟨(R u78 Z497 78),(R u82 Z1319 82),(R u112 Z2369 112),Z3632⟩,⟨(R u78 Z648 78),(R u78 Z1534 78),(R (R Z2721 u55 55) u61 61),Z3864⟩,⟨Z924,(R (R Z1901 u97 97) u103 103),Z2975,Z3979⟩⟩,⟨⟨⟨Z309,(R Z4113 u103 103),Z309,Z309⟩,(R (R Z1177 u95 95) u119 119),Z2227,Z3462⟩,⟨Z528,(R u123 Z1371 123),Z2513,Z3716⟩,⟨(R u78 Z707 78),(R u34 (R u1 Z1669 1) 34),Z2767,Z3897⟩,⟨(R u18 Z971 18),Z1976,(R u127 (R u123 Z3045 123) 127),Z4006⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4011,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z998 82),(R u112 (R u104 Z2051 104) 112),(R u127 (R u123 Z3056 123) 127)⟩,⟨⟨Z317,Z4119,Z317,Z317⟩,(R u32 Z1184 32),(R u112 Z2250 112),Z3473⟩,⟨Z533,(R u123 Z1387 123),Z2541,Z3724⟩,⟨(R (R u78 Z723 78) u80 80),(R u98 Z1736 98),Z2782,Z3902⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4030,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1043,Z2086,Z3196⟩,⟨⟨(R u104 Z383 104),Z4144,(R u104 Z383 104),(R u104 Z383 104)⟩,(R Z1229 u96 96),Z2294,Z3540⟩,⟨Z562,Z1455,(R (R Z2620 u55 55) u59 59),Z3803⟩,⟨Z782,(R (R Z1793 u97 97) u103 103),(R (R Z2884 u40 40) u55 55),Z3923⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4049,(R Z193 u66 66),(R Z193 u66 66)⟩,(R u18 Z1077 18),(R u34 Z2131 34),(R u63 Z3266 63)⟩,⟨⟨(R u65 Z441 65),Z4160,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1273,(R (R Z2351 u14 14) u48 48),Z3595⟩,⟨Z632,Z1500,Z2673,Z3837⟩,⟨(R u82 Z902 82),Z1854,Z2947,Z3965⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4097,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1135,Z2185,Z3337⟩,⟨Z513,(R u82 Z1329 82),(R u63 Z2396 63),Z3642⟩,⟨(R u78 Z654 78),(R Z1548 u96 96),Z2736,Z3875⟩,⟨Z937,(R u34 Z1922 34),Z2991,Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4015,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1008 82),(R u112 (R u104 Z2055 104) 112),(R u127 (R u123 Z3063 123) 127)⟩,⟨⟨Z328,Z4123,Z328,Z328⟩,Z1192,Z2259,Z3493⟩,⟨Z542,Z1428,(R u34 (R u18 Z2561 18) 34),Z3756⟩,⟨Z729,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2793,Z3908⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4034,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1051,Z2102,(R Z3201 u61 61)⟩,⟨⟨(R u104 Z395 104),Z4148,(R u104 Z395 104),(R u104 Z395 104)⟩,Z1239,(R Z2302 u61 61),Z3553⟩,⟨(R Z588 u28 28),(R (R Z1471 u31 31) u61 61),(R Z2643 u119 119),Z3810⟩,⟨(R (R Z799 u14 14) u48 48),(R u34 Z1801 34),(R (R Z2907 u119 119) u128 128),Z3930⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4057,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z1089 18),(R u98 Z2151 98),(R u63 (R u32 Z3273 32) 63)⟩,⟨⟨(R u65 Z449 65),Z4164,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1285,(R u112 (R u78 Z2359 78) 112),Z3614⟩,⟨Z638,Z1507,Z2697,Z3848⟩,⟨(R u82 Z909 82),Z1867,Z2958,Z3971⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z4106 u103 103),(R Z296 u66 66),(R Z296 u66 66)⟩,(R (R Z1154 u31 31) u55 55),(R Z2196 u59 59),Z3428⟩,⟨Z518,Z1337,(R u63 Z2402 63),Z3680⟩,⟨Z659,(R u32 (R (R Z1628 u28 28) u31 31) 32),(R (R Z2750 u119 119) u125 125),Z3881⟩,⟨Z949,(R u98 Z1938 98),Z3003,(R Z3994 u103 103)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4020,Z88,Z88⟩,Z1021,Z2064,(R (R Z3093 u28 28) u59 59)⟩,⟨⟨Z334,Z4128,Z334,Z334⟩,(R u32 Z1202 32),(R u112 Z2267 112),Z3500⟩,⟨Z546,(R Z1441 u96 96),(R u98 (R u82 Z2587 82) 98),Z3774⟩,⟨(R Z748 u31 31),Z1763,Z2802,Z3913⟩⟩,⟨⟨⟨Z146,Z4040,Z146,Z146⟩,Z1063,(R Z2112 u97 97),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨(R u1 Z420 1),Z4152,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1248,(R Z2324 u111 111),Z3574⟩,⟨(R Z613 u80 80),Z1481,Z2654,Z3823⟩,⟨(R u18 (R u1 Z840 1) 18),(R u104 (R u98 Z1826 98) 104),Z2922,Z3936⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4061,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z1113 82),(R u98 Z2158 98),Z3321⟩,⟨Z459,(R u18 Z1297 18),(R u78 Z2365 78),Z3618⟩,⟨(R u78 Z645 78),(R Z1525 u14 14),Z2707,Z3859⟩,⟨(R u82 (R Z916 u66 66) 82),Z1886,Z2969,Z3976⟩⟩,⟨⟨⟨Z305,(R Z4110 u103 103),Z305,Z305⟩,Z1161,(R Z2218 u111 111),Z3446⟩,⟨Z522,(R (R (R Z1364 u28 28) u31 31) u59 59),Z2499,Z3697⟩,⟨Z670,(R u34 (R u1 Z1663 1) 34),Z2757,Z3885⟩,⟨Z962,(R u98 Z1948 98),Z3013,Z3998⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4026,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1032,Z2076,(R Z3123 u128 128)⟩,⟨⟨(R Z349 u103 103),Z4132,(R Z349 u103 103),(R Z349 u103 103)⟩,Z1214,Z2277,Z3525⟩,⟨Z551,(R Z1446 u96 96),Z2610,Z3792⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),Z1768,Z2872,Z3917⟩⟩,⟨⟨⟨Z184,Z4045,Z184,Z184⟩,Z1070,(R u34 Z2119 34),(R Z3229 u128 128)⟩,⟨⟨(R u1 Z426 1),Z4156,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1260,(R (R Z2328 u111 111) u125 125),Z3579⟩,⟨(R Z617 u80 80),(R (R Z1496 u95 95) u125 125),Z2664,Z3830⟩,⟨(R u82 (R u65 Z866 65) 82),(R u104 (R u98 Z1837 98) 104),(R (R Z2938 u59 59) u61 61),Z3961⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4079 u103 103),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1121 82),Z2170,Z3327⟩,⟨(R u78 Z498 78),(R u82 Z1322 82),(R u112 (R u78 Z2370 78) 112),Z3635⟩,⟨(R u78 Z650 78),Z1535,(R (R Z2722 u55 55) u61 61),Z3866⟩,⟨Z926,(R (R Z1904 u97 97) u103 103),Z2977,Z3980⟩⟩,⟨⟨⟨Z310,Z4114,Z310,Z310⟩,(R (R Z1179 u95 95) u119 119),Z2231,Z3463⟩,⟨Z529,(R u123 Z1376 123),Z2525,Z3718⟩,⟨(R (R u78 Z719 78) u80 80),(R u34 Z1719 34),Z2768,Z3898⟩,⟨(R u18 Z974 18),(R (R Z1979 u40 40) u55 55),(R u127 (R u123 Z3049 123) 127),Z4007⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4012,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z999 82),(R u112 (R u104 Z2052 104) 112),(R u127 (R u123 Z3057 123) 127)⟩,⟨⟨Z318,Z4120,Z318,Z318⟩,(R u32 Z1187 32),(R u112 Z2254 112),Z3488⟩,⟨Z534,(R Z1388 u95 95),(R u34 (R u18 Z2551 18) 34),Z3735⟩,⟨Z724,(R u98 Z1739 98),Z2783,Z3904⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4031,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1044,Z2089,(R Z3198 u61 61)⟩,⟨⟨(R u104 Z386 104),Z4145,(R u104 Z386 104),(R u104 Z386 104)⟩,(R Z1234 u96 96),(R Z2297 u61 61),Z3542⟩,⟨Z564,Z1464,Z2624,Z3805⟩,⟨(R u32 Z783 32),(R (R Z1794 u97 97) u103 103),(R u104 Z2897 104),Z3924⟩⟩,⟨⟨⟨Z194,(R Z4053 u103 103),Z194,Z194⟩,(R u18 Z1081 18),(R u34 Z2134 34),(R u63 (R u32 Z3268 32) 63)⟩,⟨⟨(R u65 Z443 65),Z4161,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1274,(R u112 Z2356 112),Z3596⟩,⟨Z633,(R u32 Z1501 32),Z2679,Z3840⟩,⟨(R u82 Z903 82),Z1855,(R u123 Z2952 123),Z3967⟩⟩,⟨⟨⟨(R u78 Z275 78),Z4099,(R u78 Z275 78),(R u78 Z275 78)⟩,Z1141,(R Z2191 u59 59),Z3339⟩,⟨Z515,(R u82 Z1331 82),(R u63 Z2398 63),Z3644⟩,⟨Z656,(R u32 Z1620 32),Z2745,Z3877⟩,⟨Z940,(R u104 (R u98 Z1932 98) 104),Z2992,Z3985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4016,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1009 82),(R u104 Z2056 104),(R u123 Z3068 123)⟩,⟨⟨Z329,Z4125,Z329,Z329⟩,(R u32 Z1197 32),(R u112 Z2261 112),Z3495⟩,⟨Z543,Z1429,(R u98 (R u82 Z2577 82) 98),Z3763⟩,⟨Z735,Z1746,Z2794,Z3910⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4036,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1052,Z2103,Z3222⟩,⟨⟨Z406,Z4149,Z406,Z406⟩,Z1242,Z2309,Z3559⟩,⟨(R Z590 u28 28),(R (R Z1473 u31 31) u61 61),Z2647,Z3813⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1802 34),Z2912,Z3933⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4058,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1103 82),(R u98 Z2152 98),Z3317⟩,⟨⟨(R u65 Z450 65),Z4165,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1286,Z2361,Z3615⟩,⟨(R Z639 u14 14),Z1509,Z2699,Z3849⟩,⟨(R u82 Z910 82),Z1868,(R Z2963 u125 125),Z3973⟩⟩,⟨⟨⟨Z300,(R Z4107 u103 103),Z300,Z300⟩,(R (R Z1155 u31 31) u55 55),(R u123 Z2199 123),Z3434⟩,⟨Z519,Z1341,(R u112 (R u104 Z2472 104) 112),Z3683⟩,⟨Z660,(R u32 (R (R Z1629 u28 28) u31 31) 32),(R (R Z2752 u119 119) u125 125),Z3882⟩,⟨Z950,(R u104 (R u98 Z1942 98) 104),Z3004,Z3995⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z4022 u103 103),(R u1 Z89 1),(R u1 Z89 1)⟩,Z1023,Z2065,(R (R Z3094 u28 28) u59 59)⟩,⟨⟨Z340,Z4129,Z340,Z340⟩,Z1205,(R u112 Z2268 112),Z3505⟩,⟨Z547,(R Z1442 u96 96),Z2594,Z3784⟩,⟨(R Z749 u31 31),Z1764,Z2804,Z3914⟩⟩,⟨⟨⟨Z158,Z4042,Z158,Z158⟩,Z1064,(R Z2114 u97 97),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨(R u1 Z421 1),Z4153,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1251,(R (R Z2325 u111 111) u125 125),Z3575⟩,⟨(R Z614 u80 80),Z1490,Z2655,Z3826⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1827 98),(R (R Z2933 u59 59) u61 61),Z3937⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4062,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z1115 82),(R u98 Z2160 98),Z3323⟩,⟨(R u78 Z486 78),(R u18 Z1305 18),(R u112 Z2367 112),Z3619⟩,⟨(R u78 Z646 78),(R u78 Z1532 78),Z2710,Z3860⟩,⟨Z917,Z1898,Z2971,Z3977⟩⟩,⟨⟨⟨Z307,(R Z4111 u103 103),Z307,Z307⟩,Z1167,Z2223,Z3447⟩,⟨Z524,(R (R (R Z1366 u28 28) u31 31) u59 59),Z2511,Z3704⟩,⟨(R u78 Z703 78),(R u34 (R u1 Z1666 1) 34),Z2761,Z3886⟩,⟨Z967,(R u98 Z1950 98),Z3015,Z4002⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4027,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1037,Z2077,Z3177⟩,⟨⟨Z353,Z4141,Z353,Z353⟩,Z1215,Z2281,Z3536⟩,⟨Z555,Z1447,(R (R Z2615 u55 55) u59 59),Z3793⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),Z1770,(R (R Z2880 u40 40) u55 55),Z3919⟩⟩,⟨⟨⟨Z185,Z4046,Z185,Z185⟩,Z1072,(R u34 Z2122 34),(R u63 Z3235 63)⟩,⟨⟨(R u65 Z434 65),Z4157,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1262,Z2329,Z3589⟩,⟨Z618,(R (R Z1497 u95 95) u125 125),Z2665,Z3832⟩,⟨(R u18 Z890 18),(R u104 (R u98 Z1838 98) 104),(R u123 Z2941 123),Z3962⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4081,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1129,Z2172,Z3328⟩,⟨(R u78 Z504 78),(R u82 Z1323 82),(R u112 (R u78 Z2371 78) 112),Z3637⟩,⟨(R u78 Z651 78),(R u78 Z1536 78),(R (R Z2724 u55 55) u61 61),Z3868⟩,⟨Z934,Z1905,Z2978,Z3981⟩⟩,⟨⟨⟨Z314,Z4116,Z314,Z314⟩,(R (R Z1180 u95 95) u119 119),Z2233,Z3464⟩,⟨Z530,Z1381,(R Z2537 u97 97),Z3719⟩,⟨(R (R u78 Z720 78) u80 80),(R u34 Z1723 34),Z2776,Z3899⟩,⟨(R u18 Z982 18),(R (R Z1982 u40 40) u55 55),(R u127 (R u123 Z3050 123) 127),Z4008⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
