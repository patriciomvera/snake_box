import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1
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
private def s2525943 : Store4 := (node (node (node (node (node (lf 90119) (lf 3288703019) (lf 5973385237) (lf 3457359)) (node (lf 96217938927759) (lf 1482805) (lf 1585320401323032608) (lf 10603446296)) (node (lf 102814874558603) (lf 68723570860061) (lf 7852679219) (lf 133052584837166)) (node (lf 123708011454623) (lf 14027399367) (lf 3162371) (lf 123708011454623))) (node (node (lf 10134560903) (lf 1360113478899384334) (lf 1558296054712647754) (lf 3490145)) (node (lf 3422724115) (lf 3825655859) (lf 1941733) (lf 100066027552796)) (node (lf 1286173) (lf 106115557138589) (lf 1126034063570518194) (lf 15369453626)) (node (lf 1466531) (lf 5436448781) (lf 3522841) (lf 1466531))) (node (node (lf 9597722763) (lf 106114751783081) (lf 68725718605853) (lf 3391859)) (node (lf 17044108140563) (lf 35737953558581) (lf 16175145161) (lf 10603749406)) (node (lf 88521357615255) (lf 1441187618913386528) (lf 9298262528114529304756) (lf 16912449603)) (node (lf 12282306727) (lf 183623408467982) (lf 3326245) (lf 12282306727))) (node (node (lf 112710479126669) (lf 8855301943827497320592) (lf 139103322218701) (lf 3383707)) (node (lf 50029859676187) (lf 1414162721943142426) (lf 132507057627309) (lf 14631067738)) (node (lf 53330676293663) (lf 1679561) (lf 2072701) (lf 138554706460786)) (node (lf 11879653513) (lf 63228026200147) (lf 3350935) (lf 11879653513)))) (node (node (node (lf 1204359) (lf 4094042157) (lf 16443482325) (lf 3277139)) (node (lf 783705509597364358) (lf 3825639445) (lf 15101296800) (lf 12482723864)) (node (lf 120407194820755) (lf 68723570810909) (lf 13651113095330339110962) (lf 12214362166)) (node (lf 123708011454609) (lf 15638012041) (lf 3260675) (lf 123708011454609))) (node (node (lf 13355835527) (lf 792729753094504590) (lf 1126020867820241098) (lf 3260771)) (node (lf 10134659219) (lf 3691405351) (lf 16040927431) (lf 119857237147676)) (node (lf 121506840682651) (lf 139101174472861) (lf 2007157) (lf 12885450816)) (node (lf 1417379) (lf 13758980237) (lf 3391773) (lf 1417379))) (node (node (lf 11476787339) (lf 132504104607919) (lf 53332555702301) (lf 3252619)) (node (lf 100615985488019) (lf 106115288719541) (lf 16175145161) (lf 15369224222)) (node (lf 87971601793166) (lf 106115490054304) (lf 1999080) (lf 133055537627226)) (node (lf 12282290311) (lf 6510223377) (lf 3359023) (lf 12282290311))) (node (node (lf 1140973575) (lf 92487031301390908245950482) (lf 139103053652125) (lf 95667175669776)) (node (lf 50029859659795) (lf 138001260109979) (lf 1080994217999302828) (lf 1966243)) (node (lf 35736342732817) (lf 1876173) (lf 1711436585126035516) (lf 35736342732817)) (node (lf 8560118009301034123400) (lf 16309199059) (lf 3506497) (lf 8560118009301034123400)))) (node (node (node (lf 1335443) (lf 15906218155) (lf 14161600663) (lf 3391835)) (node (lf 114909770817679) (lf 12416622771) (lf 1859683) (lf 15033171992)) (node (lf 120409073868947) (lf 106115557187757) (lf 134706483716307) (lf 15369420854)) (node (lf 1008911880453079184) (lf 6107521035) (lf 3482023) (lf 1008911880453079184))) (node (node (lf 13745036271623) (lf 1071952929991475342) (lf 1126020317460381850) (lf 3391851)) (node (lf 12013723795) (lf 101717107957911) (lf 16040878247) (lf 133051376877596)) (node (lf 8117414157133615939724) (lf 9298023808194401697964) (lf 16980549875) (lf 15369502784)) (node (lf 1876137) (lf 15906611405) (lf 3440927) (lf 1876137))) (node (node (lf 13624500363) (lf 132503030833297) (lf 139103322218715) (lf 3449251)) (node (lf 10671546503) (lf 12953526453) (lf 199018853187626) (lf 11677319203)) (node (lf 18144022470681) (lf 581699) (lf 1900728) (lf 133055940280416)) (node (lf 3825541159) (lf 132506252353737) (lf 3522863) (lf 3825541159))) (node (node (lf 2080497675) (lf 133603213615283) (lf 9298167940976811278492) (lf 9664225296)) (node (lf 85231410240267290920763402) (lf 1126003273486450842) (lf 1958063) (lf 100067235512366)) (node (lf 53328528744465) (lf 1646791) (lf 139104127525053) (lf 53328528744465)) (node (lf 90067113590792198824411146) (lf 14698569875) (lf 3195205) (lf 90067113590792198824411146)))) (node (node (node (lf 4764852231) (lf 15906349229) (lf 14094483606) (lf 3318163)) (node (lf 7674638247921714299016) (lf 12416622741) (lf 893029) (lf 16912449560)) (node (lf 8043618172539944263826) (lf 139100906021045) (lf 138005018599603) (lf 105565599039546)) (node (lf 417827) (lf 1679437) (lf 3457297) (lf 417827))) (node (node (lf 1138699) (lf 35737416622097) (lf 68725987057755) (lf 3244397)) (node (lf 14161436819) (lf 101167352135830) (lf 127558517047462) (lf 95668115193886)) (node (lf 1288047087694594070) (lf 35738222010417) (lf 139104664576181) (lf 14630469699)) (node (lf 1368103) (lf 5436432399) (lf 3178789) (lf 1368103))) (node (node (lf 95117487743115) (lf 132504104607889) (lf 139103053766861) (lf 3391869)) (node (lf 84628054252200188107210772) (lf 32439015923739) (lf 8389501005) (lf 12483584058)) (node (lf 35736342749209) (lf 630851) (lf 16846315739) (lf 16241279077)) (node (lf 12416524455) (lf 1080987069898653896) (lf 3473723) (lf 12416524455))) (node (node (lf 87420906365067) (lf 133603213598867) (lf 53332555800657) (lf 16107307024)) (node (lf 102815008792731) (lf 35738222026805) (lf 1085498367919390896) (lf 123156980039726)) (node (lf 106113677910173) (lf 5436416071) (lf 1139548160517701820) (lf 106113677910173)) (node (lf 102816082649227) (lf 5973385299) (lf 3162439) (lf 102816082649227))))) (node (node (node (node (lf 155655) (lf 4094009387) (lf 6241820693) (lf 3490127)) (node (lf 96217938911371) (lf 4094074931) (lf 1585320401054597152) (lf 1335320)) (node (lf 120407060603019) (lf 68723839311925) (lf 64329148424243) (lf 138550143057966)) (node (lf 106113677893777) (lf 15638012103) (lf 3187075) (lf 106113677893777))) (node (node (lf 11208302727) (lf 1360112928808026126) (lf 1558296054712647706) (lf 3514795)) (node (lf 1812127763) (lf 3825655847) (lf 2007269) (lf 102265050841116)) (node (lf 51131384602653) (lf 139101174472885) (lf 1126034063570387122) (lf 16107651130)) (node (lf 1859747) (lf 14027432139) (lf 3244315) (lf 1859747))) (node (node (lf 10403029131) (lf 97318524493969) (lf 68725987057749) (lf 3228021)) (node (lf 17044108140551) (lf 35737953558553) (lf 16175145129) (lf 119857371365406)) (node (lf 88521357582479) (lf 1441187618644951072) (lf 942135) (lf 123159932829786)) (node (lf 100617059360903) (lf 1712209) (lf 3162407) (lf 100617059360903))) (node (node (lf 112711552868493) (lf 8855301943827497287824) (lf 123709890863261) (lf 9663873040)) (node (lf 50029725442067) (lf 103916399648923) (lf 139104127393965) (lf 15033720928)) (node (lf 18143888220177) (lf 1745097) (lf 1711436585663037532) (lf 18143888220177)) (node (lf 15637815465) (lf 63228026183699) (lf 3375425) (lf 15637815465)))) (node (node (node (lf 1335431) (lf 3288702989) (lf 14832803989) (lf 3293523)) (node (lf 783713206245908618) (lf 7852204085) (lf 123709823778976) (lf 12885426200)) (node (lf 102815008776331) (lf 68723570745373) (lf 138005152948451) (lf 119858981978166)) (node (lf 864779649745649808) (lf 1663051) (lf 3293443) (lf 864779649745649808))) (node (node (lf 11208417415) (lf 1071953480082866342) (lf 990912328639266970) (lf 3309923)) (node (lf 10403094675) (lf 3691405335) (lf 16040927399) (lf 123155772080156)) (node (lf 121508719730843) (lf 139100905971869) (lf 68727329415221) (lf 119859653066816)) (node (lf 1482915) (lf 14832771277) (lf 3522845) (lf 1482915))) (node (node (lf 13624270987) (lf 132503030849681) (lf 68725987057693) (lf 3277175)) (node (lf 10671546515) (lf 12416639157) (lf 16175145129) (lf 16107421726)) (node (lf 87971601760398) (lf 106115489988768) (lf 16376463544) (lf 138553095848026)) (node (lf 6715398561535624495238) (lf 132506252353741) (lf 3408175) (lf 6715398561535624495238))) (node (node (lf 25840603766799) (lf 102816619602099) (lf 9298167940976811344076) (lf 100065222246416)) (node (lf 32437673615371) (lf 138001260044443) (lf 1135037413527748780) (lf 16241279011)) (node (lf 53328528777233) (lf 125358554317000) (lf 139105067245789) (lf 53328528777233)) (node (lf 1400875) (lf 14295916691) (lf 3522881) (lf 1400875)))) (node (node (node (lf 89070240874630) (lf 12685025453) (lf 1720518) (lf 3473755)) (node (lf 114910844690577) (lf 12685058227) (lf 13060808269526108487714) (lf 1875992)) (node (lf 120409073868939) (lf 106115557187741) (lf 134706483716275) (lf 16107618358)) (node (lf 1008911880453062800) (lf 120410282221707) (lf 3514795) (lf 1008911880453062800))) (node (node (lf 9740205152083120300038) (lf 1450033) (lf 1810525) (lf 3457387)) (node (lf 14161207443) (lf 101717107859607) (lf 16040648871) (lf 138548935098396)) (node (lf 8117414155484147122316) (lf 9298010295745849426076) (lf 16443662549) (lf 16107700288)) (node (lf 1482925) (lf 14832738445) (lf 3473695) (lf 1482925))) (node (node (lf 7453250302387237781643) (lf 106114751733905) (lf 123709890977949) (lf 3187075)) (node (lf 12282224791) (lf 12953526441) (lf 199018852991018) (lf 11678277678)) (node (lf 35736342749213) (lf 614467) (lf 16980599027) (lf 138553498501216)) (node (lf 3825606697) (lf 123709085524113) (lf 3162419) (lf 3825606697))) (node (node (lf 2080497671) (lf 102816619585683) (lf 9298154428528259072156) (lf 119856431841296)) (node (lf 85232590957988797898440714) (lf 1126003273486385306) (lf 132506789224625) (lf 105564793733166)) (node (lf 53330676293657) (lf 13490512007) (lf 1139548161054703836) (lf 53330676293657)) (node (lf 102816082665643) (lf 16309182611) (lf 3260741) (lf 102816082665643)))) (node (node (node (lf 2617434119) (lf 1433647) (lf 53332287332377) (lf 3375457)) (node (lf 7674638256168252850316) (lf 16443187381) (lf 958565) (lf 86871887822876)) (node (lf 8043618172539944263818) (lf 103916399599773) (lf 138005018468531) (lf 12482797626)) (node (lf 811043) (lf 5436448843) (lf 3490065) (lf 811043))) (node (node (lf 1812062219) (lf 106114751783085) (lf 53332555816989) (lf 3260781)) (node (lf 15944596496403) (lf 101167352037526) (lf 130857454583974) (lf 100066161770526)) (node (lf 1288047087694594062) (lf 11806208974138999439392) (lf 16980549845) (lf 15033172035)) (node (lf 10846928731713944436742) (lf 183623811153990) (lf 3195173) (lf 10846928731713944436742))) (node (node (lf 95118293049483) (lf 7084346957107568115856) (lf 121510733389981) (lf 3416479)) (node (lf 84628054252200188107194376) (lf 1414163272303001642) (lf 13429788191944442740780) (lf 12885426211)) (node (lf 53328528793625) (lf 696387) (lf 16846315707) (lf 16242221170)) (node (lf 11342766217) (lf 1008921229187940496) (lf 3506491) (lf 11342766217))) (node (node (lf 96216999387275) (lf 6863008549520194945170) (lf 53332287299617) (lf 133050571571216)) (node (lf 120407194837147) (lf 35738222026797) (lf 1085498367650955440) (lf 11677769774)) (node (lf 123705863954589) (lf 5973286983) (lf 1139544861982818492) (lf 123705863954589)) (node (lf 783720904639398026) (lf 7852433491) (lf 3211591) (lf 783720904639398026))))) (node (node (node (node (lf 9518817198302440800262) (lf 3020251149) (lf 14832804051) (lf 3539279)) (node (lf 96217938911367) (lf 3557187605) (lf 123709890896033) (lf 11677319192)) (node (lf 120409073885339) (lf 68723839311917) (lf 7718330451) (lf 102266795671606)) (node (lf 123705863938193) (lf 15638077641) (lf 3195139) (lf 123705863938193))) (node (node (lf 10134610055) (lf 97318524510375) (lf 1558296054712582170) (lf 3539297)) (node (lf 5570256915) (lf 3825655831) (lf 16040927459) (lf 105563585773596)) (node (lf 85837127663781805736280084) (lf 106115557073053) (lf 1099011914909499570) (lf 133053390143546)) (node (lf 10773348927599370633250) (lf 14832738507) (lf 3277083) (lf 10773348927599370633250))) (node (node (lf 11476770955) (lf 132503030849705) (lf 53332555767837) (lf 3309941)) (node (lf 30238650343447) (lf 35737953542169) (lf 1908937) (lf 123155906297886)) (node (lf 87421577519247) (lf 106115288670369) (lf 25099649078) (lf 15369715802)) (node (lf 12282355879) (lf 6510223437) (lf 3211559) (lf 12282355879))) (node (node (lf 112711552966797) (lf 8855301943827363070096) (lf 139103322218653) (lf 85771570872336)) (node (lf 50031738724379) (lf 138001394393267) (lf 1135039063399366860) (lf 1876131)) (node (lf 35736342732825) (lf 1876169) (lf 1711436585663037500) (lf 35736342732825)) (node (lf 15637881001) (lf 12470512450370236071954) (lf 3408193) (lf 15637881001)))) (node (node (node (lf 1204363) (lf 11879686315) (lf 16443416725) (lf 3342675)) (node (lf 783713206245908614) (lf 4094074901) (lf 15101198496) (lf 548888)) (node (lf 120407194820747) (lf 95509714816837451367415836) (lf 138005152948435) (lf 123157516910646)) (node (lf 1008894837821505680) (lf 6107537483) (lf 3326211) (lf 1008894837821505680))) (node (node (lf 13355901063) (lf 1071953480082866318) (lf 1126020867820241050) (lf 3342691)) (node (lf 14161191059) (lf 3691307031) (lf 15637995687) (lf 15369207836)) (node (lf 121508719763613) (lf 139100905906333) (lf 13724904574675183108148) (lf 123158187999296)) (node (lf 1417385) (lf 15906513101) (lf 3359007) (lf 1417385))) (node (node (lf 11476885643) (lf 106114751766673) (lf 123709890978005) (lf 3309943)) (node (lf 12282159251) (lf 12953526455) (lf 7315480619) (lf 133051511095326)) (node (lf 87421510402190) (lf 106115221553312) (lf 1999032) (lf 15369764960)) (node (lf 1384489) (lf 123709085556881) (lf 3457327) (lf 1384489))) (node (node (lf 2080514063) (lf 100617462112403) (lf 8265136760400524181660) (lf 102264245534736)) (node (lf 50029859659787) (lf 846779546229620890) (lf 1974511) (lf 16241680498)) (node (lf 53330676293661) (lf 1630279) (lf 139104664527037) (lf 53330676293661)) (node (lf 32438747488267) (lf 133605361361107) (lf 3547567) (lf 32438747488267)))) (node (node (node (lf 1105927) (lf 11879686285) (lf 1720470) (lf 3490139)) (node (lf 6493974569610265067656) (lf 16443154611) (lf 133056209641634) (lf 1966104)) (node (lf 6862900449933387776138) (lf 139101174472891) (lf 134706483585203) (lf 133053121708086)) (node (lf 319523) (lf 14631403723) (lf 3547567) (lf 319523))) (node (node (lf 109960827576454) (lf 35737416622125) (lf 53332555817045) (lf 3506539)) (node (lf 12013756563) (lf 100617327796375) (lf 130857454813382) (lf 10603487262)) (node (lf 8117414157133615890572) (lf 9298023808193998979228) (lf 16443662517) (lf 133053792796736)) (node (lf 1876141) (lf 15906480269) (lf 3490079) (lf 1876141))) (node (node (lf 1155085) (lf 132504104607913) (lf 139103053766869) (lf 3219847)) (node (lf 12282159239) (lf 864792845495992488) (lf 199018181902378) (lf 12214255651)) (node (lf 53328528793629) (lf 680003) (lf 16980599003) (lf 1966181)) (node (lf 3825541129) (lf 132505178546321) (lf 3359035) (lf 3825541129))) (node (node (lf 3154239495) (lf 133603213631667) (lf 9298167940976408625308) (lf 123154966773776)) (node (lf 87421711769747) (lf 1126002723126591642) (lf 1085498367919587536) (lf 11677491246)) (node (lf 53330676293649) (lf 1630343) (lf 1139548161054703804) (lf 53330676293649)) (node (lf 96218878664843) (lf 133605361344659) (lf 3293509) (lf 96218878664843)))) (node (node (node (lf 4764917767) (lf 1360113478899417126) (lf 53332287234073) (lf 3408225)) (node (lf 7674638256168252833928) (lf 16443220149) (lf 1876195) (lf 10940022812)) (node (lf 8043618171440365453450) (lf 139100906021037) (lf 133605898215603) (lf 119859250413626)) (node (lf 1368227) (lf 6241755211) (lf 3277079) (lf 1368227))) (node (node (lf 2885902347) (lf 97318524526737) (lf 51133398294557) (lf 3285391)) (node (lf 116560313360530) (lf 100617260679318) (lf 130857051930790) (lf 102265185058846)) (node (lf 1288047087694561294) (lf 1441187618913452080) (lf 16980549813) (lf 1966147)) (node (lf 100617059377319) (lf 183623811153934) (lf 3260709) (lf 100617059377319))) (node (node (lf 112710479093899) (lf 8855301943827497320616) (lf 139103322218709) (lf 3506557)) (node (lf 1269787) (lf 1414163272303001626) (lf 139104396091597) (lf 12886237248)) (node (lf 35736342749201) (lf 696393) (lf 16846119099) (lf 16242311282)) (node (lf 15637749927) (lf 1080978823225868432) (lf 3522875) (lf 15637749927))) (node (node (lf 87420906365063) (lf 8929043885775664726162) (lf 1585320401323098192) (lf 138548129792016)) (node (lf 102814874558611) (lf 35738222026781) (lf 1085497268139327664) (lf 15369355310)) (node (lf 106113677910161) (lf 4899528713) (lf 2056431) (lf 106113677910161)) (node (lf 837764100167843978) (lf 6241853525) (lf 3359055) (lf 837764100167843978))))) (node (node (node (node (lf 1138823) (lf 7315234859) (lf 16443416787) (lf 3162451)) (node (lf 711647915559436422) (lf 4094107701) (lf 15101296848) (lf 12214255640)) (node (lf 102815008776339) (lf 68723839311901) (lf 7718199347) (lf 105565330604086)) (node (lf 123708011454621) (lf 14027399305) (lf 3227907) (lf 123708011454621))) (node (node (lf 11208351879) (lf 96218744414351) (lf 1558295504352788506) (lf 3162467)) (node (lf 5570453523) (lf 30239992635415) (lf 15638225095) (lf 10469531676)) (node (lf 85837127663781805736280076) (lf 139101174472877) (lf 1126033512673722546) (lf 138550948364346)) (node (lf 1384611) (lf 15906480331) (lf 3293467) (lf 1384611))) (node (node (lf 10403045515) (lf 106114751783057) (lf 68725987057741) (lf 3162487)) (node (lf 10256632912558071889926) (lf 35737953443865) (lf 1908905) (lf 10604027934)) (node (lf 87971601793174) (lf 106115490054320) (lf 16443580601) (lf 16107913306)) (node (lf 11745419399) (lf 6510223433) (lf 3326251) (lf 11745419399))) (node (node (lf 1171471) (lf 1466419) (lf 139103053717661) (lf 86871082516496)) (node (lf 32437673615379) (lf 102816351084699) (lf 1135039063399366828) (lf 1966115)) (node (lf 53328528777241) (lf 1745101) (lf 1711436585662906428) (lf 53328528777241)) (node (lf 15637749897) (lf 14698586323) (lf 3473729) (lf 15637749897)))) (node (node (node (lf 1335435) (lf 12684992683) (lf 1098999269653364884) (lf 3359067)) (node (lf 82209907429036952849072136) (lf 7852236853) (lf 123709823778976) (lf 14630469656)) (node (lf 120409073901723) (lf 106115557187765) (lf 138005152948403) (lf 12214640694)) (node (lf 1008911880453079196) (lf 745547) (lf 3350935) (lf 1008911880453079196))) (node (node (lf 13356032135) (lf 1071953480082833550) (lf 1126020867820175514) (lf 3359083)) (node (lf 10403111059) (lf 101717107957927) (lf 16040878279) (lf 16107405340)) (node (lf 6936696433977169445004) (lf 7084401006900703232156) (lf 13724936101521842143284) (lf 12885729344)) (node (lf 1482921) (lf 14027432077) (lf 3408159) (lf 1482921))) (node (node (lf 13624369291) (lf 132504104607917) (lf 123709890977997) (lf 3342711)) (node (lf 100615985488007) (lf 12416639145) (lf 199018853187658) (lf 138549069316126)) (node (lf 1318945) (lf 869298094524989600) (lf 16376463544) (lf 16107962464)) (node (lf 3288670247) (lf 132505178579089) (lf 3506479) (lf 3288670247))) (node (node (lf 3154255887) (lf 133602945179827) (lf 9298167940976811344028) (lf 105562780467216)) (node (lf 50031738740763) (lf 1126003273486450858) (lf 16175194287) (lf 16912769148)) (node (lf 35736342700049) (lf 1468213065706651654) (lf 139104664395965) (lf 35736342700049)) (node (lf 3959808043) (lf 16309248211) (lf 3178821) (lf 3959808043)))) (node (node (node (lf 4764803079) (lf 15906250925) (lf 1622166) (lf 3539291)) (node (lf 7674566190327676371080) (lf 12685090997) (lf 827491) (lf 16241279000)) (node (lf 8043492070650799079562) (lf 103916399665309) (lf 138005018599635) (lf 138550679928886)) (node (lf 352291) (lf 13691871370) (lf 3178761) (lf 352291))) (node (node (lf 109962438189190) (lf 35737416622121) (lf 53332555817037) (lf 3539307)) (node (lf 14161240211) (lf 101167352135846) (lf 130857454813350) (lf 10940039198)) (node (lf 1302559) (lf 1581121) (lf 139104664576213) (lf 138551351017536)) (node (lf 1026919682631073954) (lf 8707854109071898132620) (lf 3522847) (lf 1026919682631073954))) (node (node (lf 86321394720907) (lf 132503030800529) (lf 121510733455517) (lf 3375485)) (node (lf 819742003734659206) (lf 1531963) (lf 1941613) (lf 12215148598)) (node (lf 18144022437905) (lf 811075) (lf 16980598971) (lf 1966309)) (node (lf 11879653543) (lf 132506252353681) (lf 3391803) (lf 11879653543))) (node (node (lf 3154370575) (lf 133602945163411) (lf 1843297) (lf 9664503824)) (node (lf 87421711769739) (lf 1548349) (lf 1085498367919587504) (lf 119858445107246)) (node (lf 88521357631633) (lf 1646665) (lf 1139548161054572732) (lf 88521357631633)) (node (lf 102815948431499) (lf 1089990970819895442) (lf 3342661) (lf 102815948431499)))) (node (node (node (lf 9597689991) (lf 1360113478899417102) (lf 1794139) (lf 3473761)) (node (lf 1204243) (lf 1499191) (lf 1908965) (lf 95667980976156)) (node (lf 8043618172539877081226) (lf 139100906021021) (lf 1126034063570518226) (lf 123157785346106)) (node (lf 1400995) (lf 7315529805) (lf 3424537) (lf 1400995))) (node (node (lf 5033385995) (lf 132503030849709) (lf 51133398229021) (lf 3482023)) (node (lf 1237015) (lf 1515577) (lf 1974505) (lf 105563719991326)) (node (lf 1288046537603203086) (lf 1441187618913452064) (lf 16443416757) (lf 16241279043)) (node (lf 11745435815) (lf 183623811121166) (lf 3309861) (lf 11745435815))) (node (node (lf 95118293082253) (lf 8855234388183685070992) (lf 123709890928797) (lf 3539325)) (node (lf 32437673631771) (lf 1414163272302936090) (lf 139104396091565) (lf 1335363)) (node (lf 53328528793617) (lf 11953940565911115726914) (lf 1135045111048782010) (lf 16913399932)) (node (lf 12416589993) (lf 1728595) (lf 3277117) (lf 12416589993))) (node (node (lf 96216999387271) (lf 8929061900174174208146) (lf 1585320401323098144) (lf 10469212184)) (node (lf 120407060603027) (lf 68723839311931) (lf 1990771) (lf 16107552814)) (node (lf 123705863954577) (lf 5973352521) (lf 2048238) (lf 123705863954577)) (node (lf 1417261) (lf 7852466261) (lf 3408207) (lf 1417261))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x104a3b1c3ef0825 0x19842d6476586da 0x4e43b3c5e30b5b 0x1dae33085e28ed3) (w 0x4e23b6c7670681 0x16542f5476f81de 0xd0c2c985e88bd7 0x3bc38f47718b6a)) (q (w 0x1dd633085c88ee7 0x186a3bbc1610905 0x19842ea47798b5a 0x17263b585c88bab) (w 0x10a23bdc2bf0571 0x16542db477d87de 0x166e311859a8b6f 0x1dfe3a3843b0d5d))) (q (q (w 0x1e062e6863f0b65 0x4ea3c1c2fd0d5d 0x1e1e0b0878581de 0x1af43c4c1ef043d) (w 0x57433a478b8d72 0x9e4009478d82c2 0x5fc0a5478f8342 0x16e432985d28f23)) (q (w 0x532134c1a504d2 0xbfc19e45d381a6 0x13ec1d684f68f27 0x8c01b47958afa) (w 0x1e5e3c0813a8047 0x15d23ccc29104f5 0x178a3cdc20f0422 0x6040a5479d8baa)))) (q (q (q (w 0x16442e682208f3f 0x1e8e09e85b30f43 0x12fc3d2c1c5096d 0x1ccc379870709da) (w 0x1ea629885228f4f 0x1eae1a087670279 0x1eb635f83290d9d 0x17a43d7c6230c41)) (q (w 0x18023d9c4810f63 0x188c30146018c7e 0x12023dac5cf0c07 0x196c2f247b78ef2) (w 0x188424047b98cb2 0x198430746218b26 0x176a3dec61b0f77 0x196c2eb47bf8b26))) (q (q (w 0x18523e1c5af0f83 0x1b8400947bf8f7e 0x1f163dd86568dc3 0x4a377c6ef0025) (w 0x1b8c00946dd8dba 0x1b6636c80128dc7 0x1f1e230845d06d5 0xd023e4c1c50455)) (q (w 0x16442e647b18f62 0x17363d085e68b23 0x46608d800d0231 0xdac08dc6e50025) (w 0x1b9613382dc8bcf 0x174236bc6d70025 0x7d411645d18b2a 0x1f2e0e282bc8f43))))) (q (q (q (q (w 0xdaa3e6c4f10afd 0x196c32c445988b2 0x164e2c985b48cb3 0x15d22dac1dd036d) (w 0x17023e7c4a10946 0x17dc2c7c1a50b1e 0x522144c35f0512 0x14c42a645c18106)) (q (w 0x128c29a85b48fa3 0x16d60ce854d0aa2 0xbc23e9c4a30a41 0x12417a47d5862a) (w 0x1f661f884148faf 0x1f6e0ce81a10579 0x42c3eec0830299 0x1f8612483468fbf))) (q (q (w 0x15fa3f1c5310a41 0x17341a047e58aaa 0x1fa608481468fcf 0x186c2fec6610bf9) (w 0x1fb632d86108fd7 0x15223f7c4bf0ebd 0x18042d947f18a62 0xd2a3fac3bf0fe7)) (q (w 0x46402947f7849e 0x12ea3fcc3a5089e 0x8c23fdc1c509e2 0xbf435947fd838a) (w 0xbf439247ff85fe 0x1dc409e48018d62 0x1b4e36980129007 0x147a3edc7db0025)))) (q (q (q (w 0x4ca402c49d0946 0x1052403c469065a 0x9ac17743eb87d6 0x128c2a54809861e) (w 0x11043a1480b893e 0x18ba406c6ab0ea6 0x7bc16f462f8cc2 0x8e41a146618602)) (q (w 0x17362e68342901f 0x13ec27b83ad09d5 0xe5a0d8c1b103ca 0x20462168431074a) (w 0xcca409c7b9067d 0x12842754333852e 0xa4414b82f0902b 0x20662f1833e902f))) (q (q (w 0x206e19f879d05b9 0x16e440ec6530b01 0xbc240fc1a5000a 0x196c320482185ee) (w 0x208e0f782228c83 0x172610f85c90681 0x16062c185810009 0x172a0fec20d03f9)) (q (w 0xcfa2c1c5d70cb6 0x1e7416f45d78f3a 0x16562ca85dc904b 0x18ca22cc45508b1) (w 0x8b22ecc5d90c7e 0x7bc26945dd83ae 0x134c2ec82de904f 0x176632d863089a7)))))) (q (q (q (q (q (w 0x181a318c4c109e9 0x51a303c5ef0ca6 0x8e433c48298302 0x10c2416c6ff1057) (w 0xdaa417c55907de 0xc043524831889e 0x20d6109832e9067 0x1c6241bc2670579)) (q (w 0xa6c2a0483983de 0x20c241dc5490aa2 0x6b41304831889a 0xa4416a426184c6) (w 0x20f60f1855084c7 0x8c40fa826503be 0x1a0c009483f845e 0xd3414b834a8d07))) (q (q (w 0x1440e85ee9083 0xa4c1a445ef86be 0x122240ec79904f6 0x4a421c415080a) (w 0xf441b541a7834e 0x1524251883a908b 0x212603c8148908f 0x1222425c2750579)) (q (w 0x1e7a426c48d0756 0xbd23cfc149015e 0x522427c57d04ea 0x11fa428c07902fe) (w 0xd9c23848538f62 0xfbc20a446f88de 0x2156204851e88e3 0x215e2a481e50a99)))) (q (q (q (w 0x21661d583b30131 0x11fa42dc2470459 0x10b23bcc1390ef2 0x16ba42ec431074a) (w 0x1f0c09d485f8cb6 0xe341c885ee90c3 0xe141c084ba871b 0x17be3e182de8723)) (q (w 0xe5a431c2190ae5 0x21962168429009e 0x13aa433c307067d 0x95427b44eb8762) (w 0x21ae25f84fa90d3 0x1dbc308c85f0c21 0x211242fc0ef084a 0x38421248458796))) (q (q (w 0x85c275486d871e 0x184a275c4fb09ea 0x135421086330c7e 0x37c09c4633871e) (w 0x21c62ad857e90df 0xda439c5530ae5 0x7e04e809b003e 0x8c243ac4390849)) (q (w 0x9d429045dd8bba 0x21e607d814890ef 0x12da43dc15b0d09 0xd2243ec1c10986) (w 0x17dc1af487f8652 0x220616a854e8bef 0x10523dcc7b90ad1 0xb72016c413005a))))) (q (q (q (q (w 0x9541a348838602 0x221e1678550910b 0xaea444c7bd0901 0x7642a8488b83be) (w 0x12da446c4c7096e 0x1522447c4c70382 0x14c44394891897e 0x224e30d848090e7)) (q (w 0x109244ac0ef05c1 0x17d41af489781de 0x22660c0884c8beb 0x1fae1de87eb0901) (w 0x1852303c60706bd 0x1dac30746158c46 0xc4c178460f867e 0x1dae25f84f48c47))) (q (q (w 0xefa44dc06d0275 0x1fd409d489d86da 0xb342a647f580da 0x8e0ed8022913f) (w 0x72a0edc1a104fd 0x128c2a041cb833a 0x12560d1849484ff 0x7ea13ec1a104f9)) (q (w 0x68413d41fb833e 0x13a625084e884f7 0x139a272c4a109c9 0x6843cc44e78942) (w 0x7f60cf81fc8a83 0x14ba1b7c35106dd 0x126c296452f8936 0x136e24c84da8a5b)))) (q (q (q (w 0x7c21f2c35507c9 0x6540dd41f1832e 0x66e0cd84928377 0x2072032c065100d) (w 0x66413444938342 0x1e6623187f884d3 0x20fa1c6c3530719 0x162c00247f98106)) (q (w 0x16362c680048b17 0x122c2c5850009 0x162400245878b0e 0x16262dc81a4800b) (w 0x6922dcc5bb0349 0x16fc0d245bb8b7a 0x16f62f8835e834b 0x15121afc5f306bd))) (q (q (w 0x19342a245bf8c96 0x17ce32785448be3 0x16a22a2c6470a89 0x19442cf45a98cb6) (w 0x166631f85988b3f 0x16aa2d0c5ed0b41 0x194c31345ab8bda 0x17e632985f88bdb)) (q (w 0x15122e1c6530b85 0x19542c245458ca6 0x16e632a85b88b0b 0x190a2dec6550b79) (w 0x19242c346278c92 0x18a631e86288b0f 0x1231dc63d0c75 0x18f42dd40058c7a))))))) (q (q (q (q (q (q (w 0xd7e31e835e8b77 0x182a2d3c6190b4d 0x18642c5460b8c32 0x17d630c85f48b17) (w 0x16322e3c5e10b8d 0x674009458d8bc2 0x6ae0d58012833b 0x4a0d1c1a30025)) (q (w 0x684009419f833e 0x6a60d480128343 0x4a2f0c6df0025 0x1bb400946198d6e) (w 0x18fe37480128c7b 0x6da009c69d0025 0x3c0db400b8016 0x4600881b6801f))) (q (q (w 0x66e24b83570335 0x1e620dbc49d0929 0x1fb42ff44958766 0x191e07288828c87) (w 0x15fa324c2b10a81 0x2c0d0464b8aa6 0xbf419f464d801e 0x194602681fa8c9f)) (q (w 0xbd4178820f03f5 0x195600680b70ca7 0x215232dc6110275 0x1fcc09d469d880a) (w 0x15fa36fc3c10d6f 0x1bb637f86e989da 0x1e6620984af0afd 0x2052403c4050d3a)))) (q (q (q (w 0x207627a84fb042e 0xdac3cc85330a3d 0x20fe30884268f33 0x21562bb821909d1) (w 0x1092182c3050b1d 0x110407285690f8a 0x14cc44848838602 0x228e192834a9143)) (q (w 0x1bf41b588a10dfd 0x229e220886c914b 0xd02454c3cb0dfd 0x124429347b98f72) (w 0x22b602481fa9157 0xb7a457c1d304d1 0x2c369486190c2 0x148a458c00f0022))) (q (q (w 0x1adc1de48b387be 0x47245ac06d0d6f 0xf7c45548b78012 0x22a445248ab84ce) (w 0x22a625f84ea914b 0x1ee23bdc2670ef5 0x13d427d84d70466 0x22a437f47b9897e)) (q (w 0x154c45284870dfa 0x15e2452c6ed0afa 0xe8c3be48b9862a 0x1df62278559090e) (w 0x159a45dc3750831 0xf8c1c648bd8cb2 0xf8e1b683ba871b 0x15fa3e2c7c50845))))) (q (q (q (q (w 0x184421148bf8952 0x230e26b84f89183 0xc0407287c50acd 0x231606986b88f8b) (w 0x108a463c6010781 0x23262b386470a06 0x4e4465c767067d 0x233e44886fe919b)) (q (w 0x105a468c31f0aed 0x9c0ce48d3817e 0x235e03e814a91ab 0x10b4057804f0da5) (w 0x1b4e20a802d0852 0x97a3e2c4410f89 0x23661a683490426 0xd2a46dc6590ac9))) (q (q (w 0x15ca46ec24f0622 0x105242ac53b10aa 0xacc20a48df87be 0x1544471c4b711c3) (w 0x1bc444884bf080e 0x1c0437f81b70a86 0x1bf41b5857d114a 0x39446448e58dda)) (q (w 0x2ac05e48c98882 0x104a055c1350262 0x1084473c36d07be 0x133c10384da91d3) (w 0x22c637e88b091d7 0xeea476c16d10a5 0x23a62fe87bb11d2 0x1082303c60707c9)))) (q (q (q (w 0x641b748ef871e 0x119c234836a91e3 0x11a612888b088cf 0xfda479c173067d) (w 0x23d620b84130166 0xdc427684c10969 0x23e612c834a91ef 0x12d247dc1b70969)) (q (w 0x2941f248fd86e2 0x13e41c284f691ff 0xf94305862a9203 0x108426780a50336) (w 0x195c3dd862f10ea 0xd0c379460b8ac6 0x1082481c23304b2 0xeea47fc87511fe))) (q (q (w 0x19a2478c3bd11e2 0x11ec1e484f91206 0x17ac30088f10786 0x182447f86170c26) (w 0x13642de835f0bf6 0x13b437a86fb0c16 0x96427d447b871e 0xf941ae88f089b3)) (q (w 0x142c286090bf6 0x108401d8019014a 0x1eec1dd83bd084a 0x6623e861b0bfa) (w 0x22ea1aec1830695 0xfbc369447d81aa 0xdc420946d38ab2 0x22ee2ac86e88df7)))))) (q (q (q (q (q (w 0x23c617a831d03f5 0xbca427c84f10e1 0xbf447648ff862a 0x240e1ba841691db) (w 0xbd4179829304f9 0x241e3db8138920b 0x1952484c0b50571 0xf2c47246558172)) (q (w 0x23d21e8c48707a2 0x23d2485c3630702 0x2072486c36306e2 0x243e1b084ed0982) (w 0x4e2488c275056d 0x115c1b548c19182 0x14a42a5491388b6 0x196419f8567057e))) (q (q (w 0x1204312861d0bd6 0x240a3dcc7b90786 0x12fc3dc491581a2 0xdce1b984168f73) (w 0x72a48bc2cd068d 0x246625b84b5005e 0xaf415d829103b5 0x247606781c91237)) (q (w 0x105a454c4ed1151 0xafc1a1491f86e2 0x105c033889c9243 0x11a41ed489d829a) (w 0x11a627b84f503be 0x23f2491c4c906d5 0x35448148fd898a 0x24862f58920924b)))) (q (q (q (w 0x2244493c4091075 0x132441d4929897e 0xf9c470492b86c6 0x20ec2a884b71232) (w 0x238627684bf111a 0x1bfa496c2ff067d 0xd02470c6fd11c2 0x6dc470492f85fe)) (q (w 0xacc0e548e18dee 0x105c25c802b03b2 0x22fe45f84169263 0x1bdc47085550dd9) (w 0x14f4165854a8ddb 0x24ce498855091c3 0xe1441d493586e2 0xf4437f493786c6))) (q (q (w 0x24e613982bc87a3 0xb2c2a6493b819a 0x24fe14e827e927b 0x221a4a0c53b0a91) (w 0xd9c4724943898e 0x1efc21148e586c6 0x251e25f86fe928b 0x1974310c3c30c41)) (q (w 0x85c2b184ed09f6 0x11a2272c4d709ca 0x5cc27286ff09da 0xb3445886850de6) (w 0xd9c294853f1286 0x15242a886f106c6 0x1c0437e85431076 0x1c0c4a386ed0872))))) (q (q (q (q (w 0xcb445844698df2 0x231420a432b8656 0x108424083df10f6 0x17fc30087ed0c3e) (w 0x12d41e183e289cb 0x1921f1c4ed09ea 0x10541fb80b7015a 0x15e42be84b70566)) (q (w 0x22c4486836b09c6 0x14ec29e89430656 0x150c2a485510de2 0x1bf4219843b0d3e) (w 0x6dc376841f0e02 0x1964a384690df2 0x13d41f183c309c9 0x250c45884e309da))) (q (q (w 0x152429d836b0a7a 0x1bc448686ff0dfa 0x6dc380841f0a86 0x11a437c86ed071e) (w 0x20ea032c065128e 0x19447286fd128e 0x24343e383d08657 0x194376841f0dfa)) (q (w 0xf841c640658656 0xe361c184128657 0x159a1e8c5351279 0xfd429343e19026) (w 0x11a6262854887c7 0x14d431289210a95 0x95c0b988b108fe 0x13ec379823304a2)))) (q (q (q (w 0x1bfc33484ed09b2 0x1bd400c83c30792 0x6603284ff0da2 0x13f2272c2ff0c1d) (w 0x1a1227ec4e104a2 0x1ee200cc38f0032 0x8642bb460f85fe 0xfe61fc84208c3f)) (q (w 0x6638184390031 0x106c30584d708f5 0xe3c03284ff083a 0xafc00c86850872) (w 0x152429486ff0aa2 0x233a00cc703128e 0x1be403280190a62 0x11ee06281388033))) (q (q (w 0xe9e1d883a70851 0xdc445483ab06d5 0x251c37f85490a66 0x1bf436983ef0826) (w 0x197605e81328c17 0x192334c27505e1 0xe3422c460b8c16 0x152437e86d307de)) (q (w 0x6437b860b0a62 0x9c4291401980ca 0xc441a3438d8a6a 0x1a1630283be8c17) (w 0x1bfc34fc845121d 0x19445288e50dfa 0x1c06b46d18032 0x11a629884688da7)))))))) (q (q (q (q (q (q (q (w 0x19400c88a50da2 0x19618088c88033 0xdaa368c53f0a99 0x14ec1b546ed880e) (w 0x1be642a836a8def 0x10ba37ec0b105e1 0xb341a446ff9226 0x17d4322852c8e07)) (q (w 0x1052147c28f07fe 0x158a1ffc3f3019a 0x1052147c569051e 0x77c27d452d87e6) (w 0x1916149827a8ac7 0x4fa409c4c310d1 0x215607784250c22 0x152a434c0251205))) (q (q (w 0x104a43dc4c7059e 0x3240a348c587e6 0x1efe3df82de9193 0x15fa467c5590afd) (w 0x14f42a648e58aae 0x196e32d88a6921f 0x20ea490c4bf0969 0xb4c2a8493d8ab2)) (q (w 0x252610b8574928f 0x6724a5c0e50845 0x8ba4a6c02b0166 0x7e4179494f838e) (w 0xe84200828892a3 0x49c09281d30416 0xa260b786868417 0x1a1a1d0c1670d0d)))) (q (q (q (w 0x3ac2c6440182ca 0xa2c2b340e781ce 0x1622145c303067e 0x24ba4a9c235046e) (w 0x162a412c2ff104a 0xdaa074c0e901da 0x1ba24aac46308be 0x10ec47649578ab6)) (q (w 0xbe4162833e91db 0x8d411b81a485f3 0xbcc14982f4834b 0x4400786d692b3) (w 0x8ba4adc00b0e22 0x92c116495d80fe 0x8bc0fe823092bf 0x3e40bd814883fb))) (q (q (w 0x11fc3de842092c3 0x42c08386d68f7b 0x256e388895a92c7 0xbc2451c24d1145) (w 0xc841a4496584f2 0xc94190895a92cf 0x79c1c4801e92d3 0x1e3c1f1409d813a)) (q (w 0x14d429041e78dae 0xa420b438984e2 0xc3c4ad43e38296 0x2d4177496b8622) (w 0x38409d496d85e6 0x155422c842c92df 0x249e493854892e3 0x2536209894d082d))))) (q (q (q (q (w 0x25ce05880250341 0x6824bac2930669 0x1340fe49778162 0x32c3f449798462) (w 0x25ee1f785268fd3 0xfbc28f82950a4d 0x207e101881e92fb 0xfbc4be827b0a4d)) (q (w 0x25fe1cb842a92fb 0x8c24c0c1c50575 0x1b824c1c19f033a 0x9f24c2c0d10196) (w 0x157417982f5061e 0x160e2c182da930f 0x5224c4c0cb028d 0xdc41b5498b821a))) (q (q (w 0x25f62ac897c931b 0x15dc2ba83b108d9 0x26461c18416931f 0x12f22b7c56f127d) (w 0xbca49fc0270052 0x2e420a49938aba 0x23c647882f0932b 0x15e24cbc4bf096d)) (q (w 0x6e441b499989c6 0x266e07b8148906f 0x2ee07180bb0249 0x38e2ab853110ed) (w 0x21de03780770ccd 0x1cb435f815f0cdd 0x1b2c06f86ae933b 0x1dc35f499f8e46)))) (q (q (q (w 0x22e62ab88b89343 0x1d6c007800b0c79 0x90411d800a9347 0x90411d864c934b) (w 0x3c00586d8934f 0x157417a49a98e42 0x13c411649ab821e 0x67c0ce822a935b)) (q (w 0x23524d7c00f0016 0x2356116822b008e 0x9f24d4c0111351 0x26c617982ed0ab6) (w 0x18624d7c011135d 0x44364800b001e 0x4436e49b38d92 0x26d6398800b001e))) (q (q (w 0x26de277823f11a9 0x8aa4dcc0850db9 0xeb440a49bb89de 0x26e240ac4f709f6) (w 0x42c36e49b98106 0xe3c3f549bd820e 0xbba4e0c3c9137f 0x76411549c3852e)) (q (w 0x2d415e49c583be 0x27262ae842e938f 0x8a24e1c2911385 0x1aca114c1df03b2) (w 0x13ea4e5c4390876 0xd1416a49cd908a 0x27462fe83bc939f 0xef24e9c38f0775)))))) (q (q (q (q (q (w 0x3d44c449d5871e 0x2626083898893af 0x5324ecc02f082d 0x20424edc0d1010a) (w 0x15744ed819f07e2 0x184a4eec1f9021e 0x231e210836d118e 0xaf24efc0d30fb5)) (q (w 0x1f43ed49e18386 0x264a4f1c0d300f2 0xa40a64993821e 0x2240a649e5882e) (w 0x25962ad896493cf 0x272c354844b0e95 0x52402482f29397 0x213423949e98216))) (q (q (w 0xa4417649eb8912 0x5244b982f093db 0x27be298857492e7 0x27c617680b11361) (w 0x19aa4b9c9e912e5 0xc3c1a449f382c6 0x15fc175823093eb 0x27de1d884e885d7)) (q (w 0x11ca459c5291165 0x20324fcc36106c6 0xb4c1a6480d9396 0x15d44fb85769397) (w 0x27ee277881493ef 0x27f620a802d01ad 0x12da4a7c93f129d 0xdaa4ffc55b036e)))) (q (q (q (w 0x8ba500c3cd07a6 0x26ca015c0250056 0x11b2501c245047e 0x119c1d587c708b2) (w 0xd9c1ed4a058812 0x94412b89b2940f 0x1a7e1b1869e9413 0x13ec26f81d71365)) (q (w 0x75c1a74a0b89ea 0x93c480434f83b2 0x1eb41a789b309be 0x5ac0ba869b0d7e) (w 0x16221a7c561029e 0x5c1b782870bf2 0xefc1a1834103aa 0x166c30185e3011e))) (q (q (w 0x21dc11085cf0eea 0xddc2608a0b0786 0x199c0dc86c70d6a 0x13b4318401789da) (w 0x5c35f41d589be 0x8cc11f824f0d72 0x13b425d8901069e 0xe141c083d50cce)) (q (w 0x137c0ff81b303aa 0x15d45028578802f 0xd3e27684f683ff 0x166e1098377897e) (w 0x7fe26f86c903fe 0x13e22fcc0e51289 0x7fc26f821309da 0x5a443b89c08c63))))) (q (q (q (q (w 0x93c33386b90d7e 0x13b427c8a09047e 0x119c36286c30d36 0x15e421987c708b2) (w 0x6cc36481ff0c62 0x211436241ff89be 0x7fc1b181d5002e 0x13c08a40178d92)) (q (w 0x1b342a186ba809f 0x154429882cf022b 0x13ea0eac4cb10ae 0x5cc34041ff89da) (w 0x1ae642284868c63 0x7544d9853d1121 0x1b1e14b854a83ab 0x15ea364c2d30a95))) (q (q (w 0x1092363c53d0d8e 0xf541b547ad871e 0x122420489ea928b 0x4142ae842c9383) (w 0x13460f784d0940b 0x282e34d81670d01 0xdaa506c4c7096d 0xb343054a0f898a)) (q (w 0x1f8e2a987e28c17 0x2532508c2cd056d 0x1542509c007005e 0x271c4644a15859a) (w 0x2e40ed49c78192 0xf7250bc2950a2a 0x121c50cc36306ce 0x424086819c9437)))) (q (q (q (w 0x287e14a82b6943b 0x8aa3fec4f10ff9 0x2c40ed4a218092 0x26ca511c2bb056e) (w 0x8ba512c3250642 0xf5c43b4a219442 0xb4c16889b2944f 0x42c08387da9367)) (q (w 0x2052514c0d30ba6 0x54423d4a2b8996 0x27be2a989ee88f7 0x1e3433381750d89) (w 0x954127895a8f1b 0x934129895a945b 0x28c62298488945f 0xed4030832f0af1))) (q (q (w 0x15be204856e80c3 0x26723b5c4ed0ed5 0x13b4409478d8f1a 0x25ee2ac897a9027) (w 0x193227ec3cf09f9 0x156c1c4464d8022 0x26762be89fe8713 0x24aa4f0c0d513c1)) (q (w 0xd54303492b86ca 0x2476004891c8c0f 0x79a4ffc1ad1455 0x13bc2bf41e78ab6) (w 0x18603180609467 0x232031c4ed0f71 0x23fa045c08b000e 0x155449e408d8aae))))))) (q (q (q (q (q (q (w 0x1861d980608f73 0x26a247fc21109d1 0x70c48d493d8e42 0x28d606286889353) (w 0x13da45bc007116d 0xaea51bc49f0942 0x3d44644a39804a 0x32413b82bc9477)) (q (w 0x6a24dcc9b9147b 0x9bc13b89b503ea 0x29060b386a4947f 0x242606489091191) (w 0xd9c20283dd090d 0x1a40474a4386c6 0x21fe0bc887e811f 0x152a4b3c17912cd))) (q (q (w 0x2043c84a45853a 0x291e0b886808f23 0x29262a582950571 0x260a525c1c5056d) (w 0x26940078a4d8022 0x109a120c23b0482 0xe3c26a49a5871e 0x294621c8736949f)) (q (w 0x26ba529c0af022d 0xbc252ac311061e 0xc3c0d988090ca2 0x20262ad82ee8ca3) (w 0x68a52bc38f13a1 0x1274005800f0022 0x2966135864c893b 0x9fa52dc0110339)))) (q (q (q (w 0x15742bf4a5d880e 0x177e2dd85de94bf 0x1632530c3ef0059 0x13bc4af4a638186) (w 0xbcc18d8a5892bf 0x94c52c4a6585ea 0x9d44044a67849a 0x29a607e82ec9013)) (q (w 0x1862535c5570ae9 0x9c51c4a6d808e 0x29be1c285509473 0x29c613a826b04fd) (w 0x29b2539c1c30461 0x33415c4a6d804a 0xaec0e08a5894eb 0x22cc2b34a778572))) (q (q (w 0x131c2a848b38846 0x260253dc2d314f3 0x15f44904a7d81a6 0x1b24168849c9243) (w 0xb3c24e46c98a96 0x13c40fd4a7f8596 0x155c18c82f09503 0x134028882e9507)) (q (w 0x2a1e16a854c950b 0x155443185550aed 0x2a260f9896c90c7 0x2a2e008800b033d) (w 0x1e14546c0df0d51 0x12fc2a54a8f8276 0x28b615b8a2c9523 0x28b2549c55705dd))))) (q (q (q (q (w 0x2c4d1819d0a86 0x14f43268011001e 0x221454884a30a62 0x268a442c347049e) (w 0x127432687e30a86 0xc8c193880b0022 0xadc4ad4a2d910a 0x44005819d145a)) (q (w 0xc9c405800f0c9a 0xb6a516c8850646 0x15b44094a9583de 0x28b444284cb0a96) (w 0x134e0f784d28adb 0x2a32409c38f0e85 0x150c4ad488581de 0x44005863d059a))) (q (q (w 0x128432687e3001e 0xb4c16884df093a 0xe3c42f4a2d8ada 0x24662768918951b) (w 0x29aa549c3151525 0x12fc48c4a97862a 0xb3454cc21b1233 0x15b416882d3093a)) (q (w 0x13bc51b89ae9537 0xb4454d88b10492 0x62458c56d05a6 0x93c1a74a9b89de) (w 0xc9c2b685750a8e 0x13da1a7ca2d1162 0x93c1a7857d097e 0x1b8a1a7ca2d1162)))) (q (q (q (w 0x15b600780110016 0x5ae0b581670cc5 0x15d607280ef0d35 0x19d2458c0e10d45) (w 0x15b2516c15702b6 0x444d1456d8e9a 0x87c3da83bc8e9b 0x268e0f782e08f6b)) (q (w 0x1d8a54ec4ed096d 0xe043b14a9f8706 0x1a7425387629543 0x10b442e8a9f06d6) (w 0xf0254fc3ef0ab2 0x5f41a54aa380ee 0x2a9e0128146954b 0xcfa554c1590d21))) (q (q (w 0x1e8a555c2c302b2 0x1ac40147a380ee 0x127c2a44aad8472 0x20ac3994aaf8946) (w 0x12242b589c09563 0x25c0f0825c8ad7 0x91c1a541e18136 0x2ace13a85229383)) (q (w 0x109255ac0b10829 0x1ac09d47bf8f7e 0x6040a44ab781de 0x2aee22185f49573) (w 0x51a182c3030609 0x110c2fb497392e6 0x111c55d4443888e 0x160e2c1821c9577)))))) (q (q (q (q (q (w 0x4e255ec4ff1445 0x10e42404abf817e 0x236e46d85e49583 0x25ca424c0f71091) (w 0x2b0e18980f902f2 0x2052506c1bf1419 0x2802562c3770422 0x2b1e246848908be)) (q (w 0x22ca564c8a11089 0x4fa459c6590fda 0x153209fc2df0f86 0x259a565c53505a2) (w 0x2804246496785a2 0x2b3e152833e959b 0x241a1aec24706b9 0x21b2568c0ef0872))) (q (q (w 0x240422c4ad38c22 0x252e21d894a9203 0x2b562a985310aed 0x2b5e19f82a105b9) (w 0x175410e82a905b5 0xa8c2c14ad98eea 0x2b642f187930542 0x66c26842a385fe)) (q (w 0x1e4e16883488b07 0x88256cc4390acd 0x2e413d4adb8466 0x2b7e3e3848895bb) (w 0x248a1afc35f0b7d 0x138627c84fb09c2 0x13842dfc3cf1289 0x2884015897689c3)))) (q (q (q (w 0xae0e28981056e 0xf5626083d509f5 0xa4e1498297056d 0x209a260c0770f09) (w 0x14f45114827871e 0x25161e987c69247 0x2b8622f88450919 0xbc417a820f0669)) (q (w 0x17d41cf856895c7 0x88a160c2c1034a 0xc321cfc13d0f02 0x14a445e430d8bbe) (w 0x166e10c859a8ad3 0x1c4a048c09112bd 0xf2433c45df897e 0x1de60708778917b))) (q (q (w 0x29c225dc4c70975 0x8f41164ae58812 0x1dc35d4ae783e6 0x2bae25f855095d3) (w 0x2a2a576c0770279 0x12845354a8b801e 0x3c08b4a6b8946 0x10ec3bc4aef8022)) (q (w 0x1d363ad874c8ef3 0x2bc611c806f0b91 0x2c007819d056d 0x2bd6037866e95e7) (w 0x2bde33e84390ce5 0x1d7a57cc3ab07b5 0x1d1a57dc6af060e 0x25ba57ec6af01c2))))) (q (q (q (q (w 0x11142fb4aff95a6 0x10cc24044458892 0x2c062db896e8893 0xd0c0dc82bf0575) (w 0x2408b4b038442 0x2bec19f4b05800e 0x3c52c8a82960f 0x2c2618284429507)) (q (w 0x1532585c0ef0e09 0x19345794b0d8a76 0x1f042f18ad695e7 0x3c256bc5af0b5a) (w 0x29605285870b46 0x3c6212832b0845 0x18fa195c27105e1 0x161e007800b0022))) (q (q (w 0x168e27b82191029 0x152a548c5351521 0x7bc44a4b0f8a6a 0x2c4621d86a4912b) (w 0x21b2589c4dd0ed5 0x86427b4b158876 0x2c661068a8a962f 0x3c00885430c79)) (q (w 0x4ea58dc95b0016 0x2c0430b4b1d81be 0x2c5658a81551603 0x127258fc24f0939) (w 0x131c590c3270646 0x6cc19189f69647 0x2c960f787228647 0x2c9e39387850d9d)))) (q (q (q (w 0x2bca580cb01114d 0x1dc35e40118022 0x7a60dc81e895e7 0x1cca512ca250691) (w 0x1a2a594c69502e6 0x18c2595c16102b6 0x55433f463182c2 0x161a505ca0b02b6)) (q (w 0xb2c48745878eae 0x2cb61268aa4921f 0x1992549ca8b1525 0x5ae0b5867f02e2) (w 0x2852597c3271659 0x112c3574b31897e 0x9642c34b338ebe 0x60c4e54b35849a))) (q (q (w 0x78c50a4b3784a6 0x1acc03b896e83c7 0x291e0af8a469673 0x291c333815b0cc5) (w 0x2cee0378672948f 0x2cf634a81670d5d 0x1eb259fc0f905e5 0x2d0e09d8b418c22)) (q (w 0x4bc098840b0179 0x102e32687e2825f 0x4ca20cc4b30831 0x6341928347042a) (w 0x2d162558a148967 0x285c44f4b479422 0x104a50bc57f168e 0x2d2e50a8b498952))))))))) (q (q (q (q (q (q (q (q (w 0x1d2a50bc57f142e 0x143444f4b27964e 0x104c2568a14969b 0x227a5a6cb4d1422) (w 0x285c287cb4d0a1e 0x228e0c188a2942f 0x285c4388275168d 0x2d1e5a2857e942f)) (q (w 0x88a14ec29d113d 0x16cc2c88b4d964a 0x6e45988077027a 0x2d3e0ad80bf1422) (w 0x2c40ed8295113d 0x19ea14aca17169e 0x12b420b4b4f8792 0xb345a8c2bb142a))) (q (q (w 0x7bc3934295852a 0x246c0e487da96a7 0x1946135865096ab 0x2d5e52c8a670c15) (w 0x2d66166880b1422 0x274630d83c913a1 0x194413f84071695 0xb342a6821b0afe)) (q (w 0x2d2e25688f48ca3 0x29640078a110a7e 0xb342a68a151016 0x634080813296b7) (w 0x93410a8409081a 0xc44305827f0e06 0x33431f8b5b0366 0x11dc328855d124a)))) (q (q (q (w 0x12ca13fc2cd0a9a 0x2b9453888d9081a 0x29dc5a38b5705d2 0x153413f82bb0572) (w 0x11dc10d82cd1016 0x29ec5988295142e 0xa56276864a84ff 0x12ce007800b14b5)) (q (w 0x239209fc0bf027d 0xb343e8465189da 0x25244fb48d984fe 0x153425589229293) (w 0x2d2c5114923942a 0x248c29e853b0fca 0x9fc1668a150a9a 0x4a445c48d991b2))) (q (q (w 0x634106821714ca 0x12ac5088b5914b2 0x245c3818a7b142a 0x239418a8a6b0aae) (w 0x63613f88d908ee 0x63450a84bf0d95 0x6b412a8a2a831b 0x1a8c070871c84ff)) (q (w 0x63459886949173 0x21bc3b786a8831b 0x1e5e3cb821e91b3 0x262a2fcc5f90c8d) (w 0x33c46b492380f2 0x2856069814a9317 0x2c5c1a54a1793c6 0x11c0444a2b849e))))) (q (q (q (q (w 0x26c1c3803694b7 0x2dc4f34095812a 0x34c20a891d16aa 0xc9619287f6870f) (w 0x34c0a38a5b0295 0x296e2ad8ab28fef 0x2a7a536c14514d9 0x13b443e4a9f893e)) (q (w 0x2ace1298b3490fb 0x1a7a3dccaaf0f71 0x13c43d2469f86ca 0xe362ad838c8f4b) (w 0x21221eac4ed07a9 0xb2c524484982ee 0xae278802a9493 0x23c21b2c365126d))) (q (q (w 0x57455648f18aae 0x13860da84e0926f 0x29b2556c17910f1 0x6043cf4a6d815e) (w 0x138612884e08f3f 0x183a0aac1550ef1 0xd8c503460f89da 0xb340698b508ef3)) (q (w 0x844545418d831a 0x2a4e3268a92940f 0x1b8a0fdc20d03f5 0x3943594b179092) (w 0x2d1e2268844966b 0x2d4636581510d5d 0x625aac2730341 0x10e423f4b5789e2)))) (q (q (q (w 0x2d465a8869496b3 0x234a5adc1510d55 0x226c33c48d386da 0x6040c486cb133e) (w 0x37c16e4b5d829e 0x210c5004b5f8602 0x1bee37d836a9087 0x1134227869f06d5)) (q (w 0x171400181ba889f 0xe0cc85b904d2 0xc24b849909a1 0x88c1048283039e) (w 0x7bc3c4889505be 0x16cc3e085d90b22 0x2d72001c0ef0b5e 0xc2604199830e))) (q (q (w 0x29d20e7c0770007 0x7cc545420984e6 0x9cc13589a684d3 0xa0e0e282b70056) (w 0x1f6224bc1bd1441 0x18c435f4499819a 0x5c433744d19656 0x1f660bb88c88b73)) (q (w 0x232615e80b91235 0x2a0a595c8490c7d 0x2d762ab82f3063a 0x2a0e5ae81f71505) (w 0xbcc1788273033d 0x2d862dc868a96bb 0x148a5b1c10913bd 0x2c443954b6587d2)))))) (q (q (q (q (q (w 0x155c18f8b5c9623 0x26964d2872a96cf 0x274a5b4c0830ba5 0x103409946438c86) (w 0x125e1228496881b 0x24024a8c95116b9 0xf2433649018ae2 0x2d8e0868b6296bb)) (q (w 0x2d605a80b70a4d 0x2dae0ba81730cc5 0x2db64c980490ba5 0x176c19f877b05b9) (w 0x940fe477b8bd2 0x1c467855d1236 0x20925b7c57f0012 0x77c134482583de))) (q (q (w 0xbd2134c22f0462 0x14dc5b24b7183f2 0x9043d0800e96cb 0x1e8613988f08483) (w 0xf72478c3930851 0x128427a4b7386ca 0x44c217449f893e 0x23c443244a18726)) (q (w 0x9d408587d689eb 0x12b415e47d79452 0x23c620a84170a36 0x25fa3fbca170fed) (w 0x198a4bfc00d015e 0x34446b4a2982d2 0x2dd60b2869291af 0x15641b383ed10c9)))) (q (q (q (w 0x5940b7866487db 0x14b6065852c96ef 0x1a52514ca290cfd 0x1d8a5bcc67902de) (w 0x14a41f0498d931a 0x2dee2a88549057e 0xfa42a685410a49 0x98c2904b7d8a66)) (q (w 0x27fa131c54d10ae 0x12fc54e8b7f83ae 0xb542a84a9d9232 0x224444684bf0a7e) (w 0x1024292453f89da 0x6042444b81880a 0x41c085863e9707 0x2e1e4aa8488970b))) (q (q (w 0xdaa1f1c0d107c5 0x2b405e4b898eae 0x1c8c59d8788815b 0x178c3ba87bb0846) (w 0x2cec57d833a9677 0x1fe400c8ab10e66 0x15342a482bf095a 0xfcc286811d1122)) (q (w 0x50420a841707be 0x53c0bd817f0302 0x154c2be8433091a 0xfaa0a0c0dd0ab6) (w 0x27ac08e833b8196 0x7bc17f87be9677 0x19cc33e866d071e 0x8cc11680190472))))) (q (q (q (q (w 0x28a65bb8a289717 0x1eb25bbc1ef0031 0x1d2a321c71d0c86 0x14342094b8d8f5a) (w 0x2e3e1c283810a92 0x104c25380d316f9 0x10142a4800d082a 0x25541b5856b1676)) (q (w 0x12141d58aaf171e 0x5062ad85530282 0x39400c8b8b1049 0x4c4c186dd0dde) (w 0x3444c286d9033e 0x4e0a781430196 0x34c1ff89e50fb5 0x25dc0d18b808ad7))) (q (q (w 0x51c4f580cb01a2 0x6ac16a46d98aa6 0x1434014854d10ae 0x105420b814d07e6) (w 0x1b640bf81810026 0x156c2a9857d0866 0x179a009c1410ad6 0x32c068819d0722)) (q (w 0x117c231848d028e 0x5042be801302f6 0xe4659a874a8027 0x22a21cac3a50729) (w 0xe9655784850aa6 0x8b42ee821504c9 0x175c16f456b80a6 0x1eec47787468baf)))) (q (q (q (w 0x104c1ef833f0bc6 0xb5429a8549095a 0x15ac0fa85b503b2 0x49a2b5c7ff0ff2) (w 0x7bc2eb405580aa 0x39435745b58ffe 0x15ac45285b50e8e 0x1a522b5c72310a2)) (q (w 0xe94389856b0586 0xe542ad857d0866 0x6040a7855313f2 0x14a2b5c1410026) (w 0x185c0f585ab00aa 0xc041c787ad0f7e 0x1cac352873701ca 0x154c219856b0e32))) (q (q (w 0x4c0a083950ab6 0x172202ac181029e 0x1ccc39187ff03de 0x229428688911562) (w 0x19c0a18083082a 0x27e4428855b00aa 0x4c0c0814f0aa6 0x23c42a440558282)) (q (w 0x15406984150a1a 0x27ac45083dc80ab 0x27e402a848d109a 0x50400988510aa6) (w 0xe3c0f787b480ab 0x1d1439082330287 0x15ae1e18845146e 0x1fb42dac4230e8d))))))) (q (q (q (q (q (q (w 0x104c28b84b48bcf 0x15ac1ee83850702 0x12342e080670032 0x5ec22f899b08c6) (w 0x504009885100aa 0x2532009c55b0afa 0x127c4544055895a 0x16ea0a0c5530afa)) (q (w 0x80424d860903a6 0xfec1f2892f0516 0x175a100c33f0ace 0x1c4c34a8b250586) (w 0x7f400c86cb110a 0x53c2be8b7b00aa 0x17ac567428b8ffe 0x2e341c7861710be))) (q (q (w 0x1b3c38b874b0722 0xa2e0a787ff0516 0xb7c18087ad0d51 0x23642d787c10fda) (w 0x2fc0f583fb910a 0xfcc1a28415045a 0x284c02a819d0aa2 0x53c2ad857d03fa)) (q (w 0xfec15382e080ab 0x1f042c881ef0446 0x1c4c54785af0b66 0x221402a801910ee) (w 0x6243af814f0d96 0x156c2a9828b0e66 0x65c053820080ab 0x1ffc16f85e705ba)))) (q (q (q (w 0x16b42f186590f82 0x221454780a78b5e 0x184459342018d96 0x1ccc1008391171a) (w 0x19c43480870312 0x53c2a984ff00aa 0x11ec34440558ab6 0x21b4145c6170b6e)) (q (w 0x1c1438e86a301c2 0x10cc1d280550d7a 0x11ca02ac55b0026 0x1792153c1eb092a) (w 0x18542da44958bce 0x101415382df0bb6 0x1ffc4fe82a787be 0x342ad85530866))) (q (q (w 0x6224dc6cb110a 0xd145478a2110ee 0x15342a484ad0b5e 0xf7c28684170bce) (w 0x15f40c489fd01ae 0x22140068007029e 0x19c24d43458d96 0x10cc1a287330402)) (q (w 0xd160a7855309fe 0x217c24dc0c50d31 0x1b3c38b874b071e 0x53c2a98433068a) (w 0x229c070828a868b 0x1c1438e87270d46 0x1541d283450d7a 0x156009855b0aa6))))) (q (q (q (q (w 0x35430c8a8d0dc1 0x284c15e428b817e 0xa2c20a87db0a36 0x2a343a5428b87fe) (w 0xa9c20a43458d9e 0x19c05388d9017e 0x13fc21987ff0402 0x1b2c442855b0aa6)) (q (w 0x80428787328403 0x806219814f0516 0x105400c851b0f95 0x217c2db80bf1672) (w 0xe445c6838f0c2e 0xe9410086cf0e96 0x53c2a980130866 0x2afc478420180aa))) (q (q (w 0x15f4275855b0d7a 0x1c84242814f0aa6 0x185c2db87230ab6 0x1c7435180e110da) (w 0x10cc02a82010d7a 0x6202ac0130ab6 0xefc033807710b6 0x29c0f586010e66)) (q (w 0x221446c83fb0b66 0x190a053c3450d96 0x1af438e86a301c2 0xf745a880a68403) (w 0xdb405f82011142 0xf0c2028413082a 0x154246884d13d6 0x15f427f843313f2)))) (q (q (q (w 0x156009855b0aa6 0x127c053c69f12a9 0x1542a9857d090a 0xa2e55788448403) (w 0x15422f8201091a 0xa9e54687448403 0xdc4209851711f9 0x10cc05f82a712aa)) (q (w 0x53c02a86cb0afa 0x2552009c0130402 0x143455785490706 0x1540098415082e) (w 0x80607784228027 0x2e3c153caaf12a9 0x4e02a8013091a 0x29a1a2c06d0cf9))) (q (q (w 0x15400987230e42 0xa8a009c55b0aa6 0xe3c474405583de 0xa8e0a78480814f) (w 0x1b12190c3210f25 0xe0e5238691145a 0xeac23584091121 0x50600985530282)) (q (w 0x22f4053c0a71125 0x18fa1c8c7470e9e 0xe440bb884907c6 0x1ccc0ba86788723) (w 0x53c1f18b2b0e9e 0x11bc219852d0722 0x5d600985530282 0xa942f5892d0e65)))))) (q (q (q (q (q (w 0x1c4c54688970c2e 0xe463a3838f0d96 0xbfc05f86150ef5 0x1ccc0778a8d112e) (w 0xe443a3838f0d96 0x1ccc0b086ca8723 0x10cc0ba874f0722 0x154c3af80130282)) (q (w 0x2cac45e41758282 0xe4405387468723 0x14b40bc83e30e9e 0xecc123809a8723) (w 0x130423580670032 0x10542db84050f0a 0x2a3444b80bf0c2e 0xf0c45e86cb0306))) (q (q (w 0x11bc21980a7071e 0x10cc1c8874f0e8e 0x1a5204dc55308de 0x18fc424867902e2) (w 0x53c29683e30e9e 0x1b2c0ad8694814f 0x11bc04d80a70e9e 0x4c0a081750aa6)) (q (w 0x4c0a087228027 0x54435f40138ab6 0x19fa04dc6a50d16 0xc043df40a782b2) (w 0x25da0a0c38f01ca 0x8fc00c417581a2 0x228442288a88723 0xf8e00986e8874b)))) (q (q (q (w 0xe921fdc1ef0281 0x1f0c54743a5955e 0x121644280770cc2 0x127e55580c50ed1) (w 0x16bc3e086e51165 0x13ae009857e896b 0x143e1b0836308d5 0x2a5426a88ab0841)) (q (w 0x1eec2ea838f03de 0x2744240451b8c5e 0x16d61e4806f0ad7 0x19d22ddc5351121) (w 0x17065b5869102de 0x24b22ebc2551395 0x226a2edc2dd0f3a 0x15b22f3c3c90f6e))) (q (q (w 0xc842b646119082 0x15b626588868643 0x198a321c8050df5 0x1f3400c467d82b2) (w 0x1a7e594874e8d13 0x9ea354c3d30919 0x283c2a4427b87e6 0x1b6622f8463155e)) (q (w 0xb5c3578b250281 0x1b9628d86568dc3 0x24ca370c4330dc1 0x190c26283710a22) (w 0x117c23186d912aa 0x4c3e680190dc2 0x24b2370caaf07c6 0x14a42a682bf1652))))) (q (q (q (q (w 0x146c2f186570ace 0x1ccc3e680190e9e 0x146c17f87328a37 0xf8c00984330dc2) (w 0x192605886488a37 0x1522029c08b00a5 0x22e204869d094a 0xdc453785111261)) (q (w 0xdac32186d9098a 0x2abc3e6808b08e6 0x15fc0c08899091a 0x1482377c0130a36) (w 0x227c2a48493094a 0x1b9637285668df7 0x4bc07b89150c7d 0x1bec29486e505ee))) (q (q (w 0x22c00c846b0766 0x14b416b84330f9a 0x259c0bc80130afe 0x146c1f186ef08de) (w 0x3bc25a87848117 0x53c0c186cb10ee 0xeac1d9809c896b 0x1bec25488c4813b)) (q (w 0x1b92377c57f0a92 0x10cc25a86ef0a52 0x4c3e6801908de 0x129c28f44b585ae) (w 0x2d043c246e58a92 0x60c365887701de 0x1bbe3e68019029e 0x185c2ca82ab1129)))) (q (q (q (w 0xe3c3d688550e26 0x1c0c365807701de 0x6425a82f70dde 0x11bc00984330f9a) (w 0x22c28d83e30dc2 0x1484168827a8117 0x9ee44f854d0a3e 0x272a25ac0770031)) (q (w 0x104a169c2d3107a 0x22c3a3451b8dca 0x13c447e408b87c6 0x1d7a370c5511262) (w 0x29a045c08b07c6 0x28ec50b40a782a6 0x39417e87be8dcb 0x1cb455486c48ddf))) (q (q (w 0xf52390c4d10df7 0x3541b947458496 0x1da626287c686e7 0x1e762988549155e) (w 0xb523dac0d3117d 0x15045b2898f052e 0x215c2a487d10f6a 0x6a22a0c52d0a62)) (q (w 0x24943e6809d00a6 0x1e6c1d9818f05aa 0x263c14b832f0426 0x146c1f9840508da) (w 0x15243e8839510ae 0x1e742a081190a62 0x14e16b80130116 0x2abc02984c508cd)))))))) (q (q (q (q (q (q (q (w 0x14e04585310a92 0x2762e08b610e59 0x104a08cc1890d51 0x1314253836b080a) (w 0x9ec59089ef0762 0x14c4557854910ae 0x22c16b801300a6 0x22e119833c80a7)) (q (w 0x272a13dc7830e65 0x2b4c59c432f84a6 0x1a6a1cac6b30d9e 0x26c053868102ca) (w 0x104c25784ea8137 0xec6070847a814f 0xf821d2c3a508dd 0x154415f873315f6))) (q (q (w 0x146c20985290952 0x23ba23dc57f029e 0xc1c1a085e30f76 0x1abc558873309d7) (w 0x1d7c0a7847b07be 0x34c3eb87da88f7 0x11ee0bf847a8a83 0xd0428d85690bc9)) (q (w 0x1ccc275830707be 0x13ae1ca8ab10d5e 0x1c4a2b4c0e1093d 0x219c34dc6950586) (w 0xf7c294851a8d53 0x1eec32c88ef0ace 0xc1c35485e30bca 0x268458046a98d5e)))) (q (q (q (w 0xe5435486a50d7e 0x216410988088d53 0x45c5778047009a 0xffc4928ae3006e) (w 0x1aa44a183d104ea 0x229423d872309d6 0x27e402984330f9a 0x11cc0a783a5155e)) (q (w 0x1d1c009846f100e 0x2bf432d4117874a 0x53c43b83d18d96 0x1d1c0a783950d5e) (w 0x22640c487cd114a 0x201c23989eb022e 0x27e40098433074a 0xe3c2da411788de))) (q (q (w 0x9c40f9864c872b 0x11be55a89fc874b 0x292239c4ed13fd 0x10843d6803b00d2) (w 0x186c2fe87bb077a 0xee1c783c90902 0x1a636086b50cce 0x29617983a505e1)) (q (w 0x19ba1d2c1c712b9 0x95c49e4395872a 0x1e3c329425184a2 0x105c1ef88c688f7) (w 0x35442544eb882a 0x3f40cf465b8392 0x1aa64048669009a 0x1b8235ac0fd0345))))) (q (q (q (q (w 0x14444aa84c506e2 0x118c36c8643155e 0x6fc25d446388be 0x71c25e41bf89e2) (w 0xbba0e3c4f106ea 0x12ee3c780fd033e 0x1f32321c4f11419 0x40435a46d98026)) (q (w 0x1b861c783c08d6b 0x1b1235ac6b505e1 0x21dc2db813b00d2 0x108c04b86170f1a) (w 0x48421980dd0252 0x21a401082f1012f 0x1ad400c89151206 0x147423583ab0766))) (q (q (w 0x1c8c05383df080a 0x4c08b84630db2 0x1cca053c05307c6 0x1b8430285eb067a) (w 0x104c2a7836d057e 0xbd4558851d0a26 0x68c03388ad1092 0x4a600c852d0292)) (q (w 0x27f4237800d0ca5 0xbd40f58632867b 0x4c19e83df0a3a 0x10cc24880530e46) (w 0x1c8c26380130252 0x70415b412980a6 0x4a419ec27514fe 0x4ac17b80530e46)))) (q (q (q (w 0xc6c18b849d025a 0xf8c08b8723014e 0xb2094c6d900a6 0x4a400386530a3a) (w 0x14c39180a70256 0x1b64009811707c6 0x4a632d86a8814f 0xd0c10e82bf03d1)) (q (w 0xa8c31285eb0ba2 0x2a2c263874f117a 0x1e3c0f581f70e66 0x53c1308ab1006a) (w 0x25cc0bb82f105e6 0x12ea01ac01901f2 0x145413141e98202 0xbc4131c9fd043b))) (q (q (w 0xe2401a81e912ca 0xda421984630e46 0x25c10e82f0806b 0x240c43483df0042) (w 0x6401a8915005a 0x118c39183b30756 0xe52010c7230252 0x22f459484810f62)) (q (w 0x1e3c4248ab10e9e 0x640a488ad05ea 0x2bc40f08678806b 0xbd204bc1eb0092) (w 0x25a094c00d04c6 0x1240f087330f1a 0xd400c847b0252 0x3a01ac31b05ee)))))) (q (q (q (q (q (w 0xe2401a847b1286 0x131c25c40358636 0x1c1ba800b129a 0x4ac18d812d006a) (w 0xecc1d583690042 0x10cc23187230712 0xd60f4847a8043 0x1b2c34a80c515d9)) (q (w 0x1dc4ea40978e26 0x1a74010846a8253 0x118c28786d9014e 0xf8c08b80530026) (w 0x26fa010c3e30e8e 0x1d3c053c8bd10ee 0x9c4097814f0306 0xbcc4b282f1008a))) (q (q (w 0x6418981e9006a 0x53c0c180a6806b 0x4ec03440458866 0x16dc55988770706) (w 0x1a616887ad0c2e 0x1a406e81fb05e5 0x1d3c022834b0692 0x4842198035000e)) (q (w 0x1f3456180190626 0x843a384630e46 0xf8c08b80530026 0xd60fc819e8043) (w 0x2a1a022c877043d 0x1014204838d10ae 0x14c4448872280d3 0x1a92029c0530042)))) (q (q (q (w 0x5fc24640a795fe 0x2dd4356411787a6 0x78629888568257 0x7a618e83190b0d) (w 0x15c41d5876b03c2 0x14c034898f08da 0x4c010879d0a62 0x7ee24e840a80d3)) (q (w 0x1f1c58280d71321 0x101428d421d8302 0x25b41a5821d131e 0xb445038949011a) (w 0x1f3c3e8854910ae 0x1a41a78315152e 0x8429880530026 0x1f3c234846680d3))) (q (q (w 0x4c0298069063e 0x13440440698042 0xcf424e408d8cd2 0x68c0468319063a) (w 0x296c1f980e30cb6 0x8403480530a62 0xf5c33d40138026 0x14e48689548043)) (q (w 0xaf44f080cd033d 0xafc133881a80d3 0x38e0e28981057a 0x121a10ec02514e5) (w 0x251a131c75b1252 0xb4436842a38996 0xda60bd86a4867b 0xe3609c876f1161))))) (q (q (q (q (w 0x206a1cac06d0279 0x2b5c43782ab054a 0x1c94358880101be 0xf8e46983be8767) (w 0x2244575829b14b9 0x118e228890a8817 0x2462234c5570f99 0x138c1bb823f036e)) (q (w 0x14f429d8b1b06d6 0x11ae14f875b1122 0x1d6c029c45300a5 0x12463b283be88db) (w 0x224435c8601080e 0x1b41ca875d0b66 0x121c0c283c30cf6 0x3143ad846d0912))) (q (q (w 0x15a2236c69702b2 0x15743b08749060e 0xecc35887cd08d2 0xece34b815908da) (w 0x8cc27d89370041 0x1d7440184ed097e 0x3141d9870100ee 0x8634b81590586)) (q (w 0x14ec20e8b090ec1 0xdac24087771122 0x13ec55583ad0786 0x178c30d83d506ee) (w 0x13b425f8233046e 0x1d74401867b0b5a 0x1d6c03b893715da 0x314375873f0eb2)))) (q (q (q (w 0x1d4434b81590586 0x6dc29f43b38042 0x13ec1d6836b08db 0x12fc3a2824b06ee) (w 0x6427883370eb6 0x12e614f81150766 0x12ee20d841d0bed 0x1d72263c1b71119)) (q (w 0xa6c16a44b98972 0x224457581bf0a1f 0x16cc30083bf06da 0x2d3c03683950eba) (w 0xecc00c84b90cf6 0xcdc0ac80210ea2 0x1a5c14f8115018a 0xefc1b688fa8043))) (q (q (w 0x6fe25f84ed0792 0x98c20583c30921 0x16cc30081bf0ea2 0x3140368157027a) (w 0x2444e041bf8d2e 0x281c2cd81b71232 0xf3c1b5833d1636 0x96426c83d506ee)) (q (w 0xd3c15181bf0cf6 0xa7c3ad84ed097e 0x17ec00a836e8123 0x2443ae41bf81ae) (w 0xa7c08a80210e6a 0x1d240bb88788043 0x24622584390d62 0x2cb208aca570bc5))))))) (q (q (q (q (q (q (w 0x1e5440a83db0b36 0x246447b824909f6 0xd3c25f84ed036e 0x1d74010829f0546) (w 0x2b9c40a425988ee 0xec33d824b0102 0xc1c39281b71232 0x1cfc21c80630c1e)) (q (w 0x13b401081370dd6 0x5cc14f875d097e 0x1d8434b82590e6a 0x24604080908077) (w 0xeec1c5840b0855 0x178c2fe8091169e 0x24b41b68a1d0866 0x24840e384b70c1e))) (q (q (w 0x15740db87251232 0x12fc3b0803b0e92 0x96439a81730586 0x1d7414f84ed0afe) (w 0x11aa01dc6970042 0x1d7401d81b711ee 0x24627684c68077 0x267201dc03b0eba)) (q (w 0x71e25f84ed16fe 0x14ec16a81df1399 0x11b212cc29b069e 0x24a441d84890302) (w 0x1d444488aeb04b2 0x1d7427684bf0076 0x863ad829f0042 0x154420581b711c5)))) (q (q (q (w 0x12fc27680210e2a 0x211426f876a8077 0x22442b6853b0e9a 0x1d6c25f803b11c2) (w 0x24b212cc0210e2a 0x2652131c7850ece 0x287c2a642a3819a 0x9643ae42d58596)) (q (w 0xece1f1813c84b3 0x29d21e7c5ad0bfa 0x3341f5426d84da 0x11ae16a8a2287d7) (w 0x15442a684c90dd9 0x1dc1e283ce88db 0x11b415f83430bc6 0x1cd40b0875b0732))) (q (q (w 0x1d440108715031a 0xefa236c41504b2 0x11b41af449180ee 0x1cfc010875d0d9a) (w 0x1dc401446d8eb2 0x63439a8161057e 0x9643a880210e2a 0x1b342368aeb017e)) (q (w 0x10dc240446d8eba 0xa0c2354437878a 0x63400c875b038a 0x1cd416682590ea2) (w 0x18f2235c0210e2a 0xe8c1ec44b9819a 0xf6606a84b88747 0x105225ccaeb0eb9))))) (q (q (q (q (w 0x12e415882af1192 0xaf2263c0210e2a 0x714010871507b2 0x8438a84c707b3) (w 0x2a244db875c898f 0x7cc18e855705e6 0xb3c165874d098e 0x131e01087150972)) (q (w 0xb2c3a6823f0eb9 0x8438a84b9059e 0x1d340fa87c88993 0x1c5425c82cf0596) (w 0x132626484f10042 0x1ff438a44c7898e 0x3042c645138042 0xfc20e84430a37))) (q (q (w 0x120c240813b027a 0x1fc5a786cd077a 0x1cfc3ac8015010a 0x9643a881730dd6) (w 0x17f42d6806708d6 0x1fe2f487af0bc6 0x21c0648b4f1139 0x9643a880210e2a)) (q (w 0x147631e85e30bfa 0xef4221803f0b19 0x13bc461453f8902 0x11e41e2875d051e) (w 0x1d6420e853f0786 0x1a5c0b986eb0e7e 0x1d8423582590ea2 0x2aec2f8428f898e)))) (q (q (q (w 0xa3c3bb847f078e 0x1b3409d813d0186 0x1cfc3ac8081047a 0x5cc16782cb0e9a) (w 0x19c23582590ea2 0x19642f185fd0b5a 0x27c2f487af0bca 0x131c3b0807f0c7a)) (q (w 0x8438a84b90d2e 0x2034240428f8992 0x147407a8109169e 0x1fc31e828f010e) (w 0x1a5c0b985e90f5e 0x1d8423582590ea2 0x29a203fc4c9098e 0x26ec3ae428f84e6))) (q (q (w 0x7cc147863d004e 0x8cc358872505ee 0xd0c433892d067e 0xb2c3a682bf00fe) (w 0x12e434b8173059e 0x9643a880210e2a 0x1324263876108d6 0x99c1ec407f8a26)) (q (w 0x24b42f185d505b6 0x7ac0f9872505fe 0x131c3b084c900fe 0xb3c165874d057e) (w 0x1c5425c869702e6 0x11ac12c87510042 0x4160828a6480ff 0x1d44147c1730d2d)))))) (q (q (q (q (q (w 0x1b3216dc46b04b2 0xf66010871501a6 0x11b223cc2c70d2d 0x9643a8841d0836) (w 0x1c02236c07f0e02 0x12e61ec807f00ee 0x10741afc41b06bd 0xef42418481073a)) (q (w 0x132601085f0898f 0x100c06c82bf15d5 0xd7c23f84c90bea 0x131c1e383c50eba) (w 0x9643a8873f0eb2 0x16c42cf80210d2e 0x16b430d85b30c02 0xb6c05f84b9027a))) (q (q (w 0x74440f40d987b2 0x87c051803d0036 0x174409e813b0442 0x1dc0e8c2870b6e) (w 0x1cfc3ac83430682 0x1fc380846b0dd6 0x1d4424186250bd6 0xdf401942db84b2)) (q (w 0xb1419f828d01b6 0x165c4a9859d018e 0x7401f8581000a 0x12441de813b0146) (w 0x8e411b807715da 0x16dc2d085fd05b6 0x120c312861b0bd6 0x84375873f0eb2)))) (q (q (q (w 0x1c0423582590ea2 0x6ec111403380fe 0x31e276886a807f 0xcc1e180db8466) (w 0x11142c1830c851b 0x9643a8858f0c5a 0x74431b82870ac2 0x1c0423583430682)) (q (w 0x1d6439f86eb00fe 0xc3623c846a85b7 0xb6c17d8a770e49 0xd0c1a082bf061a) (w 0x11ac01087150eb6 0x1fc380807701b2 0x111421a80f285b7 0x142c685a50bee))) (q (q (w 0x1e24051801b007a 0x2bb409d8221043e 0xb6c2f185ad0eea 0x1bac39f875909be) (w 0x1c0403b82590ea2 0x1632002c4d700fe 0x87c051801b007a 0x1dd4576813b0442)) (q (w 0xc1200dc0770b5a 0x178c1a1834108f2 0x143b084430036 0x11ac375873f0eb2) (w 0xf141e3807f0e02 0xa3412c87510066 0x1601983c30ed6 0x18942f581d10685))))) (q (q (q (q (w 0xa34002847f10a6 0x1bac39f875900ee 0x1c0423582590ea2 0x223c3a6400580fe) (w 0x12fc26f88e1036e 0x1436640338ed6 0xf62368696800b 0x1d2206dc00501b6)) (q (w 0xf3c1f3861b1582 0x36412c8751082a 0x1b3403f870100ee 0xf411c867b0b7e) (w 0x1fc38080050786 0x87e3ad80db08d6 0x1d84146c53b1121 0x8e433d85bf043e))) (q (q (w 0x1fc3808005007a 0x163ad80db08d6 0xe1a01dc5610075 0xa342df83f7001a) (w 0x105403f875b0066 0x155c27687e501b2 0x1d8401087150dd2 0x31a002c0050076)) (q (w 0x18a010c76b042e 0x1622019c3070896 0x155c2bc403b8a8a 0x16002875c807b) (w 0x17ac1a181d10681 0x17ac2e88b0280ff 0x11ac147800481b3 0x2722002c2590ea2)))) (q (q (q (w 0x10e421040db821e 0x9cc05782f483a3 0x1cb42208368843f 0x1fb421042598872) (w 0xb6e16782b8851f 0x12f2186c3c90ad5 0xbac0a6435f838a 0xda61b6849085d7)) (q (w 0x2e007800b1499 0xf021bec5530a3d 0x122a1c3c4bd06da 0x12221e7c17f1402) (w 0x1b721ecc465030a 0x45c56f4403815e 0x151c511443582fe 0x1dac2518844888b))) (q (q (w 0x132c3f8809088d7 0x11b63f983c08123 0x11e6077883f0f09 0x11ae448828d08d5) (w 0x180424383c30779 0x4ec5a185b30866 0x42c541448b871e 0x23641c6871c8947)) (q (w 0x14f44e1854c871b 0x127e0ac849e8973 0x19a2263c31d1331 0x2a9c4b044c98ab6) (w 0x130c0ff451381f2 0x130e14b8a4483ff 0x2c3a28ec4a70a91 0x143c2a8453f85a2)))))))))) (q (q (q (q (w 0xb441a3450f8a92 0x15a62d6813a868f 0x27da2b5c43b0849 0x2c6229ec1b30a7a) (w 0x15c61a5834903be 0x10b22b5c0e50ad5 0x1622027c429009e 0x211a184c3090616)) (q (w 0x22d2185c99108e2 0x160e33c88bd071e 0x163607e81010c7d 0x8ac4e282130b0d) (w 0x7142788597852e 0xe1a2cec98103f2 0x1d1c2f1838f0bfa 0x5742ae8343036e))) (q (q (w 0x269c33c89510e66 0x19c03d80470466 0x1d5c27882310456 0xafc00680071096) (w 0xaf413587df0d96 0x7140fc89810b3a 0x13c449f87fc870f 0x161c0f9884b036e)) (q (w 0x18fc1358981059e 0xaf40e2838704e6 0x2e145b84387838a 0xe1c06480cf0c7e) (w 0x15f402382f48b3b 0x77c0fc8a210452 0x167e17b88ca8453 0x8a427880691389)))) (q (q (q (w 0x161c1c382b30562 0x8c403d82648453 0xbb2132c1f91442 0x24ec0d581f9008e) (w 0xe1c15882b3004a 0x15f44e145a1852e 0x6be0d781f904ca 0x1a44e1857d0461)) (q (w 0x8a416485a1035e 0x6be1c382b10566 0xbdc06e81591199 0x167417782f50d96) (w 0xe1c15882bf017e 0xb3439981af03e6 0x11c52942298d2a 0x87417681450b1a))) (q (q (w 0x15f42ae82690b2e 0xe1c15882b30eae 0x8a40d781f30366 0x8760ac8694835f) (w 0x8a606680d50c7d 0x34c1c34265870e 0xe3c236839484d3 0xdb43a3867916f2)) (q (w 0x297c399806700f6 0x13c414187fd097a 0xe1c05f8757036e 0x9a4365826503f2) (w 0x6be0e281af1222 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,282277834196421956409000976398),(2,1982578),(5,71939498793112199188775054),(7,1026919682631073931),(8,8412544060560386654376),(9,16309264602),(11,9335178533706638016542),(12,1425454),(13,1022662087549966119252370128927),(15,62871522110316105037914252),(16,16174940333),(17,13423141001),(21,101167352119471),(22,1720455),(25,8891893646812101476381),(26,842269349062525062),(29,34458075451054643522895906),(30,1139540462862303419),(31,747804641768571413518958575622),(34,11142545068429752524842),(39,619036518643388704525888225426),(41,1089996469250531485),(42,4611978784842451386415),(48,626473225306158197038409457805),(49,72842392754699580916334624),(50,940939013525403965817992208413),(52,6752310067930112245898),(63,71946493676246668789299004826024402958),(69,1441249191900184632),(70,9224466514930870706315),(71,82209907429036952849022983),(72,16980517033),(74,53198934889708114599313542),(75,10552618574138594156576),(77,105563720744993),(78,123158188392481),(82,619043470298793803329509327002),(83,475416126587161768414245281806),(85,66498742345067554189582476),(86,116562393989269),(90,1126033512673271955),(93,703177750965524787600633831443),(99,16174940336),(108,1072111387911702669827462397966),(109,990912328102273183),(113,453138950417373309717425946650),(115,123615100291544634567647238),(116,122407096840658888262115334),(120,7017998479299053705291418459914246),(130,619038936494924349344346079389),(138,176477723820046),(139,123708548309137),(140,123708548587665),(141,125903880405126),(148,1504252308689903647),(149,125904550895649),(151,56826155070416369027793036),(159,45639163565476566330982414),(160,4612100399624844820509),(161,3357667741824142663694),(170,3579078226246335963158),(181,85771571437601),(186,98416962232458),(198,106115153797167),(204,10552618597780444102817),(205,23757471843),(206,91819019944070),(207,94018043199622),(208,98416089710726),(209,124804368777350),(210,122105197422654854925770786),(211,92918531571846),(212,95117554827398),(213,99515601338502),(215,131953946189999),(216,76171219038323593962684585),(219,1982691),(221,1324087979945549830),(223,118481445648728253448912967),(227,1135045110981419177),(229,819750800968704134),(231,34457743432180414600708127),(232,12765709902292852555850),(234,1139543208419901470),(237,1089973376486105234),(240,16980533417),(241,106115154452649),(243,601707171482019217629267410998),(244,1139542659805175976),(248,10994520702001000833034),(253,9335147001362890719400),(254,8781487944834846146698),(255,132505111232681),(256,12765561280206010277919),(260,102816686727315),(261,212523165492200682788326650029407069528578917757329434),(270,131945757679647),(271,9224214310601817776275),(276,131953677492362),(288,589328374592813001318297878667),(296,8892168412026620747834),(300,58034379909235001332031552),(304,1080969475564880016),(305,309512515282083774287235506190),(310,101167352160403),(317,1080969474154668091),(318,1089971177462849682),(319,1135039613222002857),(324,819690869933482001),(325,132506252378321),(326,16980517077),(327,1878051628255952970),(329,103916131229862),(330,16980533489),(334,106115557154997),(337,12282388627),(339,123709890822301),(352,2329486767356351424437063343924869841002446768916767563810),(361,12953395360),(362,12282405030),(365,100617260703894),(373,71937986137575208193802382),(380,11806208973589042167833),(386,123617277192009961460531234),(388,117270416639030957860732957),(389,1135027516849332374),(390,3579082722149448949774),(400,67706967116343191293632608),(401,9335178535360402038965),(402,1085473624679514269),(405,9224466514930870689946),(407,106114214789265),(409,9298010295746184970396),(413,14295490707),(414,14295769269),(418,1134986279256317967),(419,106115490029744),(423,16980517057),(430,869298093920854161),(431,1071980969417171119),(434,138554707157193),(436,1504311682317803551),(439,179225227747334),(441,13490380935),(443,16175169712),(446,1139544862452629714),(449,123155906691105),(452,133605830910133),(454,86446239720617418101612566),(456,132503030833198),(458,1288047087694561297),(463,14206428078128464511811598),(464,819708462119526429),(465,1080987069898645704),(466,1071953480082661511),(467,1126030213669077197),(472,10551947467966604615705),(473,12323713114714021289998),(487,8412728728488221335697),(488,4868318094491855149476029455900686),(490,132504641470609),(492,139103321694353),(496,37783211921949166198521888),(497,183623810736142),(498,1522279351851835410),(501,14295687315),(502,133605428519125),(508,12765561280206480253002),(509,4612100399624844861469),(511,16308953235),(512,819690869933482013),(513,7084247865269100265536),(517,138554707419347),(518,74054823978158554413744268),(524,131405733748886),(538,1139536065151099025),(539,1585320401255899168),(545,123315045737123898500644930),(546,74055635724968692414840998),(548,1585388571379499040),(551,9298244506019237175515),(556,1139536064883155144),(561,9335142496116747673801),(563,1139536064882999453),(564,16980074671),(565,139104396083425),(567,115460936196254),(568,16309248150),(569,138554639777961),(572,27506087995559712257204238),(573,75566829685802944427016326),(574,14094360711),(578,539789009847342527039905456157),(581,8301444678329655574542),(584,1504246260704862239),(585,7121280982050149761170),(586,11843890679085043171354),(587,8892402600856377434251),(588,14698340499),(589,1134975279509528599),(590,124806650757288),(591,2398346975798534291481),(592,9224362949183079407755),(593,76472970648196653763518603),(601,1026919682631073959),(602,11677196303),(604,1139548157229047978),(605,123314123386405014953541657),(608,10551947470166701637663),(609,15570804917),(611,9335178522163913646253),(612,1094478076094898330),(616,105563720261665),(617,3984830019282997207066),(620,8892402627796627103889),(621,1639378441399271468),(624,1085498366308491409),(626,12802603372845937917984),(627,138554573168812),(628,131957301805228),(629,675590527747964942),(634,1126020867820241035),(638,1085495067303846033),(647,127556235215016),(649,8301877094271218327687),(653,1012654900665982928595003195398),(654,16376422599),(662,16308756627),(663,1675407238955171892),(670,1139548160785875125),(671,133606233612469),(672,75566829685807892564951174),(674,26106282038),(689,8892402627796627038377),(692,1860004240370647054),(693,12765583798203610259485),(694,16174735529),(695,134706416558269),(696,8412584595705812050080),(698,711654509138894875),(704,14351864145614343323654),(705,72540862276070172614975514),(706,14499438098204019736582),(707,131953476337832),(708,14315123789751604543522),(709,14942159955973048975366),(710,1080966725443477638),(711,15089887040847405711394),(712,3481903),(713,3514655),(714,3547451),(716,3481873),(717,16174784685),(719,1292637001266692128),(721,9298244511517264814256),(723,3318043),(724,3416349),(725,3547421),(726,3383583),(730,3579082722150455705617),(731,3547423),(732,7084198295981418356761),(733,16309428405),(734,14499591248083033849922),(735,1085492868750647441),(736,123154966519841),(737,3186983),(739,3350827),(740,19647258394225192691040270),(742,19647110820272602746191886),(744,3547439),(745,100615985512590),(747,132504104542368),(748,3416427),(749,309504657079788838461712367642),(750,1071952929991499918),(751,15637856310),(752,80273610948675),(755,3579082699059637731345),(757,3547457),(758,3187043),(759,1292566082363932698),(761,27381350454),(762,14942313105852063088706),(763,15052993570294320398402),(764,37782326473739374294351901),(766,3383631),(768,3481935),(769,3514703),(771,34458075586179676921987090),(773,869297544702066861),(776,67706967134359789363265632),(778,3514715),(780,711649014735487006),(783,9335178535360200933549),(784,1932159145617358880),(785,9224241334399142174874),(787,3252597),(788,3285347),(791,3383659),(792,86867928686625),(793,441403347124764714),(797,3285357),(799,131951194357894),(800,3416435),(801,15168037033),(802,851282596369686674),(803,11585118278274758623261),(804,102266997989527),(805,16980533486),(806,1026919683100868776),(807,11806208973589243494429),(808,16980517051),(809,9224214307853307166858),(810,1126015917870137491),(812,3416445),(813,133603213631623),(814,544757697290793402271590924428),(816,11585118260681767100442),(830,648554082684100624),(833,80273610948632),(834,237499880882190),(836,2048046),(845,131953609678905),(846,1126033512673812693),(847,131956429291553),(859,2951812335760220307470),(860,1085492869623152852),(867,1139540463667871925),(868,1099005867662516396),(873,819742003734659211),(875,819735405792378934),(878,864771402066083904),(879,2730433392477196206094),(880,183624549318670),(881,1008886590141939808),(882,824246703410618513),(884,2048241),(887,27808651491859996669722653),(891,1139545411201630408),(892,76473782543651419736080584),(893,1008911880251244577),(894,9224218816399394660499),(895,75566276427611317466275994),(897,106115490046112),(912,123158188507169),(945,16309248198),(947,2629919),(948,1139538814132035805),(950,1292568831210160160),(951,10551947470165694996502),(952,1292568830941724704),(953,8264979067335235330075),(954,3383599),(956,123159598211216),(957,1059731987518848873676346228762),(958,133605764063437),(959,1080983767806124125),(960,2482463),(962,10551947470165694996494),(963,86441775180659589822799886),(964,1360119526280519694),(965,91280762353413122446049294),(967,1094477525801844870),(968,1013406134097330321),(969,106115490029728),(971,14508844018487257410519054),(972,9224466536922646937800),(975,1013416029701955726),(976,76471457997163262328856714),(977,1771099121151472033814),(978,127558516924591),(979,1017919073197408302),(980,1139548160987381938),(981,19647258394216945615552526),(982,190221686366234),(983,3514721),(985,1445708812874547232),(987,1292586425543950368),(988,138004280336596),(989,3383643),(990,29319845736440270149992480),(992,3416379),(993,2580767),(994,4612208486017445355549),(995,1139536065151606984),(997,100617260753046),(998,2048175),(1000,16980533432),(1001,1126033512875180210),(1002,9335178507319298637978),(1004,6752224489640446550161),(1005,824241204979908742),(1006,788217356300238987),(1008,1085473625686343855),(1009,139104530219186),(1010,16980492507),(1011,19647258394225192422604814),(1012,120407261962387),(1013,3579082725450802528270),(1014,3416411),(1015,16913342588),(1016,16980533480),(1017,2744607),(1018,2951794321361710825489),(1019,6752292045284460085382),(1021,127556637876399),(1022,100617059385486),(1023,1134992872366907451),(1028,1094478076094898346),(1029,1876152),(1030,1135030266030686301),(1031,11806208971939372072977),(1032,1126020317459988618),(1033,123159932829771),(1034,9298244511517264707756),(1035,1126002723596443802),(1036,1855518784631537696),(1038,9298244511517264969932),(1040,1126002723126460477),(1041,1360119526213337102),(1043,1630362444843409455),(1044,1013416029702013078),(1045,1080943079768596527),(1046,1080959577744744497),(1047,133605361270938),(1048,1026944424931451080),(1049,7084252354570109820987),(1050,7084401006900703273116),(1051,100615380688935),(1052,864793387331870763),(1055,1292583126337929242),(1056,106115020226720),(1057,8412728722437417648273),(1058,1085492869623087313),(1059,138554707345620),(1060,87421711687819),(1062,15101173920),(1063,1094477526070542490),(1064,1013397337668722827),(1070,1126020317460406426),(1072,18136064199188913963876366),(1073,1139544860909068461),(1074,1126020867820241100),(1075,11806479192865420607517),(1076,1171591),(1078,1558296054712229917),(1079,10551803340134145040406),(1080,16309403835),(1081,139104530301148),(1082,12765709902292852490266),(1083,86871082655759),(1084,986376289995956366),(1085,16376062121),(1086,132506319249577),(1087,1139516820946149533),(1088,9003056048649142698152),(1089,4612172457219889520669),(1090,981870484633411611),(1092,1562802403186180128),(1093,824256049930616982),(1096,1999089),(1098,11584965138294637977631),(1100,123708817023135),(1101,1288047087694594065),(1102,1504289697052147792),(1104,16309428437),(1105,106114483200145),(1107,1558314196654088221),(1110,95669055742095),(1111,2312442300053332916468614301057042),(1113,8458383848191200402402953375744026),(1114,2951812335760220307473),(1115,981886983818403975),(1116,8043618171433854951451),(1117,16309428443),(1118,131951059804241),(1120,27808651527870649867649046),(1124,8929174493463661822102),(1126,19647258430245742634549270),(1127,16309403867),(1128,9335178535359059812509),(1130,8781442908838840983698),(1131,87971601719431),(1133,1445724207648178236),(1134,1085473625619144864),(1135,1228883),(1136,139103791669429),(1138,16980492475),(1139,680007),(1141,110025605586140855578214443),(1142,29319808829428677921341469),(1145,11806353092076122865689),(1146,133055538430150),(1147,16175087817),(1148,1085473625686147217),(1150,15973761225),(1151,131957301805227),(1152,626470506440711321818253205680),(1153,1228935),(1154,75566792792319196128297106),(1155,29319845686869884500394006),(1156,828762947488833683),(1157,133055538405577),(1158,16242131145),(1159,16980041909),(1160,1094477526137757862),(1161,1026942225773822109),(1162,1302663),(1163,106115490046128),(1164,1085491767225467048),(1165,8929061901822569136274),(1166,1089973376687267975),(1167,1646742),(1169,986376289995858059),(1170,1499271),(1171,1135040162575450333),(1172,1135040163179430109),(1173,138554707419337),(1174,11806479192865622130720),(1178,127558517072046),(1179,2398328957001978265617),(1180,842273746773524627),(1181,102816619479187),(1182,837768498281513018),(1184,16980443349),(1185,1499305),(1186,9335079445721964486801),(1188,9335178535360401998001),(1189,12765583798204147130397),(1191,1071980967940710535),(1193,117269494144196338226946082),(1194,1026944424931295389),(1195,16309428411),(1196,1126002723327918234),(1197,819754099772031030),(1199,1085463728873414798),(1200,1013412731167154318),(1201,6899902026121131114550),(1202,1094478076094660755),(1203,106115020087453),(1204,7121294492848293650486),(1205,7121294495598012334134),(1206,1126003273486385299),(1207,10551947455322220896270),(1208,9335079442422691332250),(1209,9224218816399797379226),(1210,9298023808193931870364),(1211,98416425255046),(1212,8781487944834846253198),(1213,133605831172274),(1214,8966135553747634798738),(1215,8117553796213009211539),(1216,101167352111254),(1217,8781438389294415822982),(1219,599229174824033439647664390290),(1220,102815075917971),(1221,824246703410520199),(1222,1094500068475175116),(1225,986391685037899935),(1226,12013715603),(1227,132507124908198),(1230,138004280074406),(1231,1080966175754780699),(1232,864777994169081871),(1233,1414162721943183386),(1234,12766128789284396204058),(1235,68915892971992665942253714),(1236,73146875099735434166681735),(1237,986391134678106271),(1238,96768768688270),(1239,71939498793112749145948328),(1240,56826413423925238221193362),(1241,869296444452093982),(1242,864790096045736000),(1244,601696894284332867983982583872),(1246,7084391984856363483200),(1248,869298093920878737),(1251,824250002012627091),(1253,106114684625056),(1255,6826115061372641673377),(1257,183624549400646),(1258,183624549400590),(1259,87971601817747),(1260,11208409223),(1261,96217939001479),(1262,986391134476787871),(1263,824246152782233734),(1265,824246152782291087),(1266,87421510402183),(1267,52594139911488624389079174),(1268,9224218816399797379211),(1270,6936818046562083356826),(1271,139104530301116),(1272,56826413423925238221193367),(1273,6715263390865646919705),(1274,869297544769216672),(1276,1135028616763613340),(1277,9298244508214971719852),(1278,115460936024210),(1279,1135039613221863593),(1280,1026944424327389329),(1281,8892141388779454971934),(1282,990912328639144093),(1284,8892141388778314014750),(1285,86871888371745),(1287,128108407193804),(1288,106115154460838),(1289,1368199),(1290,100616052662414),(1291,824246703410528401),(1292,131955691233424),(1293,1080987620392738960),(1296,1071953480082833547),(1297,8929061902373466046630),(1298,58337459954917691727519774),(1299,8892344068353730928655),(1300,85771571175457),(1301,8892402627795620307104),(1303,7121262966551994310710),(1304,123709756276893),(1305,16779190447),(1306,837701420219359255),(1307,132507124932784),(1308,101167351849095),(1310,1094475325906346131),(1311,4929100957977402469016370397888576),(1312,7084252339176946802713),(1313,1080987619922960528),(1316,127555631227030),(1317,101167352135855),(1319,199018182041642),(1320,9298023757610624966720),(1322,589328374592853540312551121064),(1324,8412557571359201657000),(1326,1135041812513841332),(1327,15973703867),(1328,16309248135),(1329,1012654900665982928595003260938),(1331,68915893003520062491336849),(1333,139103590383803),(1334,85222285762590),(1336,9298262511619103187123),(1339,8412557571909225906326),(1340,1507497),(1341,1581225),(1342,101167352111263),(1344,131403183644810),(1345,76472970648196653763477643),(1346,133605361016971),(1349,1026919682631098536),(1350,3394610769566388969494),(1351,86446239585456102966550542),(1352,133606837518517),(1353,76472970675220451356410024),(1356,1085491767225417775),(1357,16175194158),(1358,9298244511516862103726),(1359,133606300934298),(1360,133605361328329),(1361,1504242962169978911),(1362,869298093987979409),(1363,720663361889624199),(1365,11806208974138932191257),(1366,986394431937814670),(1367,229),(1368,1080969473349263407),(1371,86441553675605619815735313),(1372,1013416029702013070),(1374,6863017558368784269427),(1377,1126006022265364637),(1378,9298244511517264707755),(1379,1026944420837302417),(1380,1094507215904841937),(1381,16309035189),(1382,1026944424326987921),(1384,309514329630138465305336471574),(1386,139104530170044),(1387,86742825904327642453377050),(1388,14020088509750865256508),(1389,1360184397399375886),(1390,950361788171845811),(1392,8892357587952934846621),(1394,9298262516566905512115),(1396,819741997224288271),(1397,1974456),(1398,1288055334098952214),(1400,2398346971401226027025),(1401,837756396002205711),(1402,864770297587687439),(1403,9298140877039728304144),(1404,1008927826593251472),(1405,1135039057962213437),(1406,1080983767805583387),(1408,4612095863587745275918),(1411,96723363809133160428929056),(1413,6863008500583537827867),(1414,16980287672),(1416,8043645193034236928064),(1417,139104395854029),(1418,436899193714614286),(1419,67705712670180088998838368),(1420,1026919682966642856),(1421,8929251052458102587560),(1422,10551803340134145040398),(1423,8892353066758370107560),(1425,1139538814064664765),(1426,131953877966891),(1428,131954281029665),(1431,1139516820207952017),(1432,16174817463),(1433,1135039057962475613),(1435,106114214764689),(1438,131951865110561),(1439,9224218816400468467869),(1441,3394610754722914844686),(1442,131404593029287),(1443,8892357587952935330001),(1444,16040927442),(1445,1089999217559765159),(1446,11142914386688873906190),(1448,131951999811617),(1449,1135009369000632363),(1450,842273747645841542),(1451,1957934),(1452,12987070831177367224352),(1453,8264843959342521901081),(1454,837748702038335546),(1455,11585118260681968443421),(1457,986388934379659398),(1459,76471457997153916479946886),(1460,824254949747802251),(1462,66195625441946408410366091),(1463,8781636568021200060551),(1465,9298249016214860431504),(1467,11677425707),(1473,123709823656095),(1474,1080966725577695366),(1475,1026944423521681565),(1476,131955624083656)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2525943,get4 s2525943 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2525943 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9963a380ef0e45 0x133a134c7c316bd 0x1f92141c35306ae 0x2bc37e42c989e2) (w 0x11b618f8b3e870f 0x9c0ec82af0395 0xac457581ae899f 0x167611f864c8b2f)) (q (w 0x1122d0c4c50aa1 0xf443a340459562 0x1c84533834c87a3 0x2d522d2c14f0706) (w 0x155c26345b181aa 0x13b44cb446188c2 0xad413a81b7098f 0x2b942068a708bab))) (q (q (w 0x101e20383f6881b 0x23fa2cbc5970031 0xf409882f3076a 0x155c04d84650202) (w 0xd2406985d50b62 0x123a2f8c2b1029e 0x4c402e805716e6 0x131404d810112aa)) (q (w 0x16c413a85f10aa2 0xd242ea80d31016 0x34c2d282b1029e 0x193202ec2b11016) (w 0x202c13584e31286 0x153429d8a0f0562 0xf4158880b0aa2 0x1b2c5a187468263)))) (q (q (q (w 0x14ee03b86ca891f 0x37408985a5891e 0x4c4219805d05e6 0x34c2ab85d50b2e) (w 0x250c54145f18b62 0x202c2d885f105ce 0x10342a642e78562 0x17c61588a78881b)) (q (w 0x1b2c03b8afd091d 0x123e2548a5f101a 0x374089880d0b49 0x123c25e857d05e6) (w 0x123e0db855103ee 0x123c080805b0819 0x9ac13a85f10c9a 0x34c2ea85b1056a))) (q (q (w 0x1742cb82b11016 0xf0c1b4405b85ce 0x16cc30084870826 0x153452e80bf15da) (w 0x1742ea85970d96 0x34c02d854d15ca 0x176158827504d6 0x16843e341318262)) (q (w 0x202c02d805d0262 0x15bc2a6405b8562 0x15345418a5c80bb 0x4c6405842d1286) (w 0x15445a484070a99 0xb9402e81310afe 0x9ac2d8805b05c6 0x16e158827504e6))))) (q (q (q (q (w 0x17657687f31545 0xe8a098c8bd0e9d 0x16404a426b870a 0xe3c35b4059800e) (w 0xb3440580108563 0x1d4c1fd86aa8023 0xad6406871f0e86 0xf42171caaf1599)) (q (w 0x1d7c35786cb00ee 0xb9e0bf8a1685cb 0xda60da8ac90041 0xe8e0ec88171515) (w 0xd321e8c2cb1521 0x25221fdc189048e 0x21ba206c5530a62 0x99c05f826984d2))) (q (q (w 0x123e1668a110576 0x17442db8a8f0f15 0x8042818ad88adf 0x1f043f6865905ba) (w 0x10e43c280ef0b5e 0x140e02d82ba8403 0xe1a2cbc2cd1422 0x1f4a2d0c21f041e)) (q (w 0x213c10783a3093a 0xa5c0ec82750ab6 0x20241c3819e8747 0x168454043878ab6) (w 0x87e006855b043e 0xae415e83a30991 0x12c405a43a384ea 0x156c10f82bd0746)))) (q (q (q (w 0x140c15b40b584ea 0x12c61b9836a843f 0x23224bc4ef092d 0x14c41be408d8ab6) (w 0x11b62ab846c86fb 0x1f6213fc4ed04fd 0x1574250450381ea 0xe9627883a48943)) (q (w 0xe1a289c1810a25 0x156c0524387811a 0x5062208140814b 0x4120e3c557038d) (w 0x343d041058aba 0x1660d680588b43 0x2dba2d2caaf124d 0x2cc4bf45b18386))) (q (q (w 0x17560af85e68167 0x12e22a0c55b0a81 0x42c5b644b98aae 0x121609084848bcf) (w 0xb0223dc55b08f5 0x13b454e42c18672 0x8e43b6813a8673 0x12fc40a45f180d6)) (q (w 0x12443481a88c1f 0x1444209463d915a 0x19ee0c384888cd3 0x1a5e18a8a6b1525) (w 0x1f92097c041025d 0x288c25688f50956 0x2c342a8890f0fa2 0xd1436746a9859a)))))) (q (q (q (q (q (w 0xd163a981810312 0x297a356c06f0cf1 0x4ec10f8afd168a 0x1b40a782cd0332) (w 0x60436581890cf2 0x84c14e80108d63 0x78c38182cd069a 0xb7a0f1c2cd069a)) (q (w 0x7143e08019164a 0x267c180848f0b5e 0x1c8c0cc875f0d96 0x61c0c0814f0d5e) (w 0x15643e6419983c6 0xb7e16a89a6853b 0x1ac2247c4ab0aa1 0x61c11085cf0b26))) (q (q (w 0x71400c88770372 0x6241668199043e 0x420f1c1e30302 0x463058917061e) (w 0x704008823303c5 0x461668199043e 0xb3410f848f11c9 0x1aa400841998022)) (q (w 0x6343a740118332 0x666008818d8032 0x165c4bb8a3903f9 0x7142788a4b1302) (w 0x22d20f1c199059a 0x123e3a1881301de 0x28440cc82df0055 0x78c00682cd1016)))) (q (q (q (w 0x78e03b86c48333 0x440cc81c50319 0x13b42cd860e8023 0x465988010831b) (w 0x148a0ccc48f0ce9 0x2c4405342cd8c92 0x1a42053c72b0e5a 0x1c2a16fca0b16b6)) (q (w 0x11ca247c68f018a 0x1d1a0e5c1cb03ae 0x187c2b944738b06 0x53c4e584d08ae7) (w 0x13444e586fa89a3 0x22e409d44d1829e 0x9e42934583951e 0x75c445452787e6))) (q (q (w 0x47e023811e8b2f 0x66636281990e3d 0x182e004800d010d 0x1e5a307c38f0e95) (w 0x8230fc8771562 0x864439468f8786 0xbfc24f46a995aa 0x1ad60e780188d63)) (q (w 0x1ffc35183070e4d 0x10408f81328d9b 0x1b46528872a823f 0x28ca2cec2450b39) (w 0x5dc4c545198a32 0xdce1b981a88db3 0x11fc24183c70885 0x82e1bf820a878f))))) (q (q (q (q (w 0x1c8c43b856f0d09 0x19ec44c823b0032 0x24c0a783c30466 0x1e9211dc4870912) (w 0x6cc0db81c5088a 0x101c4fe437f84c2 0x143c5a582310c16 0xd9c10681ad06fe)) (q (w 0x1c4a1bfc09304c2 0x111600284438a86 0x11143d2854714f9 0x15f401e826106fe) (w 0x122404981b70aaa 0x15e424385530af6 0x1b0a1bfc213042e 0xdb447a44458286))) (q (q (w 0xf41b3837f0476 0x85c2bc85530aaa 0xe1437b423b8426 0x273c2a8437f836a) (w 0xdfc24481ad0366 0x85c2bd84870476 0x1e9413043858426 0x8ec1bf83850022)) (q (w 0x24c2a981b70af6 0x85c2bc84870912 0x13cc4a040938426 0x121c0da80930d72) (w 0x23d41b887c68127 0x84c10b81b513de 0x24e049845108ba 0x38607085750d45)))) (q (q (q (w 0x1c7210bc7310f8d 0xd2a070c88501c2 0x1fc2049c3270126 0x2c2c385423b8ed2) (w 0x19e40ae807e84c3 0x1b9c3aa873d1562 0xafc466437f8e66 0x1aba15bc2b7017e)) (q (w 0x10520a9c6cb02a6 0x16c4b68573080e 0xc742bc821105de 0xdcc37c405b8aae) (w 0x11840da805b0226 0x844179896d09be 0x16e18e85570af2 0x11440da890d0f8d))) (q (q (w 0x8444f7405b80b6 0x16e18e805b1012 0xcfc240820b08fd 0x16a42f1861b0682) (w 0xdce17e85af0b5a 0x8140508285115d 0x49c092833f0682 0x4a050c5ab0bd6)) (q (w 0x13fc4954125905e 0xbcc1388570824f 0x19e2102c55b05e2 0x150c002855b0dd2) (w 0x220a142c0110cd6 0x27541e184f909ae 0x924300822d00ce 0x6433c861309de))))))) (q (q (q (q (q (q (w 0x3940f581ef0f5a 0xe3c142866d0282 0x594331422d8882 0x19bc33b829f0142) (w 0xa8404583768143 0x159c28080a10cd6 0x17ac2ca86570c8e 0x135c30b87bb0cf2)) (q (w 0x50407288830f5a 0x19bc1838441071e 0xeb4063408b845a 0xa5c0fd40a186ee) (w 0x2b543e881e1155e 0x7ee13f8b1e83c3 0x19fc348816d0d15 0xa160b286aa845b))) (q (q (w 0x293a183c5430e0d 0x1fb42ec84210a0a 0x88c12c85cb071e 0x89c00c85a10e6e) (w 0x1240cf893b0372 0x21a4033814703d6 0x1cca183c14d060e 0xbb414b89b50b36)) (q (w 0xa5e104827303b2 0x1cac1c7825909d5 0x84c0c6873284b3 0x2a0c39b82590bce) (w 0x19c0a38731035a 0xa5c01386dd01a6 0xabc53b418d8ba6 0x34c398855d05ea)))) (q (q (q (w 0x7045418736870b 0x1b740c6838504b2 0x51c3988027052e 0x9e2e9806701a6) (w 0x1b7439b82cf0945 0x34c398886904b2 0xb3c52c418d80ce 0x9663988737063a)) (q (w 0x36c0c9830b1061 0x21a41f386dd0096 0x15841678105082a 0x278c0c6899304b2) (w 0x9c49c82bd0576 0x34c0a385d30e62 0x194c139863c804f 0xc1c395855d13ba))) (q (q (w 0xe8c39a80270092 0x782013c0d30ba6 0xc3c19540db8d52 0x15642a986d0831b) (w 0x3ec553887883c3 0x19e403586ca84b3 0x24b43b3876e80d7 0xa5e00489a884e7)) (q (w 0xaee55788430919 0x1b22183c0110135 0x233c002430b9646 0xcae4ab8004863b) (w 0xe162a1852d0009 0x11761e184870261 0x12230c43909d5 0x19a447b44f381b6))))) (q (q (q (q (w 0x13b440e836b0702 0x16ec0fd850e8703 0x2bac0ef84bf0fe2 0xce411f84b289f3) (w 0x13b40ef84f9096e 0x12fc3f885bb15d6 0x1fc41c044b7955e 0x28dc05088a11122)) (q (w 0x131a1c0c4bf09da 0xe0224ec4b3093a 0x150c002829f096e 0x13e614a8004896f) (w 0x176a282c2ff15ad 0x14143b782ab054a 0xb342a642ab85fe 0x153432485248adf))) (q (q (w 0x14cc2b784148a4b 0x149420a456f87d2 0x15422b9c3e90a66 0x1912265c4cb0ac6) (w 0x154c1be852107e6 0x3143b745638a62 0x32c08681a28aeb 0xfbc238885d01a2)) (q (w 0x24b43af45a18ab2 0x158e2b18ad48b97 0x25f4084800d1021 0x8c2084c55907de) (w 0x2c28781f5095a 0x104c29285350482 0x2abc32184f1082a 0x2b2c120400b8106)))) (q (q (q (w 0xafc2f5892d0e66 0x1434210854d0c2e 0x20c1c7800b07be 0x12dc3a3863f0872) (w 0x424278852d122a 0x190c2a1800505ae 0x1d7c557829f0f9a 0x110424a41f5896e)) (q (w 0x1ccc35785cb01ca 0x1d1c426889902f6 0x153415f875f0e9e 0x42425b83df0a1a) (w 0xb5c2b9836b0f9a 0xa7c27888fd155e 0x4260fa8543000a 0x14b4084800b0c7d))) (q (q (w 0x1416b84b7122a 0x104a005c29f0a86 0x1f3428b850b0a3a 0x7d6166854e8213) (w 0x13c432581090015 0x162005c543000a 0xd7a02cc07902fa 0x5e44eb410989e2)) (q (w 0xc6018808e8483 0x210446e81e5135d 0x23e2778a37069a 0x88a166c185158d) (w 0x1f042c882e1106e 0xd3609d85af0b66 0xd7e2448b470919 0x25ca24ac5570fa9)))))) (q (q (q (q (q (w 0x5f40a4451d8302 0x14b63c985708a4b 0x10b41c584330fd5 0x112421445358862) (w 0x1adc2d6838b0c36 0x10a629a80dd0276 0x2d7c224c7c31639 0x153e14887ca8a6b)) (q (w 0x2b1228dc51b0975 0x155c5194571897e 0x176e0e289388ae7 0x9a131c06d04c5) (w 0x100a013c011137a 0x79451f4403808e 0x44015822b129e 0xe522f3c4f1038a))) (q (q (w 0xa7c3d3463d82ae 0x1a92321c011036e 0x1cdc395811f1602 0x55c3258a9f024a) (w 0x3c14982990d16 0x124025823f109e 0x1afc30580871442 0x94201866f0e62)) (q (w 0x444dc44038022 0x167428c85e68c8b 0x79420187cb0522 0x190c32284f10e62) (w 0x79600886f3038a 0x103c08f86b9014d 0x55c2088125105e 0xa6c14c87cb0d16)))) (q (q (q (w 0x213c007826f0526 0x1240258047047e 0xa404384971442 0x13c439881e50ff6) (w 0x190c322860b0d7e 0x4433786f3038a 0xac137859c8053 0x1bcc39880291496)) (q (w 0x4439980110c86 0xae00887328053 0xac12283d11369 0xa411787fd041a) (w 0x1bcc32184f1038a 0x1b435f40298022 0x442cb802b81a6 0x13c40e28067045e))) (q (q (w 0x9bc01587ca810f 0x8bc1068087136a 0x19bc01480670ffa 0x4437984f1038a) (w 0xb2c52540298c86 0x90c4da864304de 0xa400886f3047a 0x1b7413b80688057)) (q (w 0xac1158a21074a 0x71427886430052 0xcc2014c0110de6 0x4bc0a4402b8b36) (w 0x21e07286a480d3 0x29e57a8ab10f11 0x4a08fc4ed0fc9 0x113c47a412f8ec6))))) (q (q (q (q (w 0x121c2098405025e 0x20c40098928825f 0x1a4c243812f06e2 0x7961338a4a825f) (w 0x131c2a182b30d0d 0x2bac2058415036e 0x4bc42288a1000a 0x83614a812f8d26)) (q (w 0x1ae41e583e710c9 0x1a4c2aa8451090e 0xa3435c423d825e 0x4bc349890d0f8e) (w 0x12097c20d047a 0x8363e6855b0a86 0x1a5211ec8690111 0x8ec06d412f825e))) (q (q (w 0x8ee550883081b7 0x22740a780d90c09 0x1a5a121c0d3028e 0x14b416980930972) (w 0x8ec0094093862a 0x1b41f1839484df 0x2dcc23183dc8523 0x275c34142938756)) (q (w 0x18c40a7884911ae 0x17043488337045a 0x116c22b898c845b 0xcc64bd8004852b) (w 0x4434384b70d29 0x19aa19bc22d0d16 0x9bc49443a580da 0x156c00243cb955e)))) (q (q (q (w 0x100e062812e87c7 0x12fc19c853f036d 0x192c002444f8022 0x1036206800488a3) (w 0x62424689450911 0x154c29c832288af 0x1e7c08e8ab88647 0x118e3d4800488b7)) (q (w 0x168a24bc01310e5 0x1272047c34b011e 0x1a2a25cc0210b76 0x19f43334519845a) (w 0x5bc0ae86808a5b 0xe944ea415d8a5a 0x3bc17f82dc8a5b 0xf243db839485bb))) (q (q (w 0x62419e82e2872b 0xcf616889f485c7 0x76a1f7c3ef0009 0x156400241db89fe) (w 0x9c613880048a73 0x12290c5210009 0x148c002451f8a3e 0x15663c780048a47)) (q (w 0x120dbc4ff036d 0x142c00245178a2e 0x144628880048a17 0xfda13ec4ff04f9) (w 0x154c00243f789fe 0x14c629880048aa7 0x1229bc5370009 0xfd400243e987d2)))))))) (q (q (q (q (q (q (q (w 0xfce1f9800487eb 0x1228ac5150009 0x13fc2af450d8a1a 0x9d613a80048ab7) (w 0x12299c5330009 0x9dc002427984f2 0x157e417800484ef 0x122cec4ff108d)) (q (w 0x1df400245a390e2 0x179e27f88f48b77 0x12305c8a10009 0x13fc49446318d3a) (w 0x191627f890c8c87 0x2472323c7630009 0x13fc1b2464989fe 0x192e27f890a86cb))) (q (q (w 0x121ffc3ff0009 0x13fc48d465392fa 0xe261c480048cc7 0x12334c4ff130d) (w 0x13fc2d241e783ce 0x19de4b280048b4b 0x1233ec7e30009 0x2024002467f94c2)) (q (w 0x1a4e48880048d03 0x1234bc9ef0009 0x2a7c002469d950a 0x11c623880048d87) (w 0x12368cad50009 0x22cc00246eb8fa2 0x1bce27f8b1a8ddb 0x1237bc4ff1191)))) (q (q (q (w 0x196c00240138026 0xfb61f680048cb7 0x12046c08d0009 0x150400240a5814a) (w 0x1bee4c680048a83 0x102a23dc47b0009 0x213c002440b89fe 0xdf61be80048dfb)) (q (w 0x12380c7f10009 0x13fc52e47039596 0x14fe29f80048e2b 0x12264c4c90009) (w 0xa7400243d187a2 0xda61b48004853b 0x121d1c3a30009 0x13fc4824387870e))) (q (q (w 0x2d605a80048e4b 0x12203c4ff080d 0x49400246a98d52 0x8161028004824b) (w 0x12293c5270009 0x63400245638ac6 0x1cc645d8004831b 0x1239ac7990009)) (q (w 0x13fc14b41e183c2 0x7d60fa8004852f 0x122b7c56f0009 0x168400243818702) (w 0x1cfe51e80048b43 0x12029c4ff00a5 0x36c002423b8476 0x9be137800481b7))))) (q (q (q (q (w 0x12149c4ff0525 0xc8c0024295852a 0x125e24b80048647 0x1c8a002c4b90009) (w 0x5cc2dc44b984f6 0x16e64ca87ca89ff 0xbae06889d905d5 0xbaa1fbca4307ed)) (q (w 0x23a175c4f1010a 0x2952047c4ef0492 0x13bc1248a3704fe 0x6c60d681b08e8b) (w 0x13dc1d6836507b5 0x23c0be818109f6 0x29425f824909de 0x28dc3a287e10362))) (q (q (w 0x23e2b984ef0492 0xf8c33b803505e5 0x6c61f187cc814b 0x6c404780110885) (w 0x442a18962811f 0x2e121d6c08f05d6 0x23c1d683e31466 0x14c419a408f85d6)) (q (w 0x23c1f1852105de 0x68401a81a301f2 0x42c17581a90356 0x11a419a43ad820e) (w 0x6a40d580f9011e 0xf6e083810b05d6 0x260c0a287db0de5 0x69c0d5811b0afa)))) (q (q (q (w 0x41c08582eb0352 0xf6c177411b875a 0x41c01a81a10236 0x105208dc10b05d6) (w 0x277c36b414587e6 0x1c340bd86a08343 0xe3c27584390882 0x11a42ae87170e16)) (q (w 0x46c0a680670f9a 0x32c2ed89890196 0x69e175820d0342 0x17742a185df0a1d) (w 0x46c5b4808f07c6 0x20c0fc87cd0afa 0x3dc3ee408f834e 0x131c11285708237))) (q (q (w 0x50435241a78afa 0x83637b841483f3 0x2c5a112c1730459 0x150c382422d91ae) (w 0xbbe4f9868685d7 0x1c321d6c4010e0d 0x119c3e386a102ce 0x212436b43db8e22)) (q (w 0x1a84120c8d70482 0x59c35d87070cd6 0x53c0ad817302e2 0x19ac08b86ba8803) (w 0x1194350816302a2 0x1a1c1ed84010e1a 0x1aec21a870c87b7 0x1c44350815102ce)))))) (q (q (q (q (q (w 0xed427444018d0e 0xa6c14c857b026a 0x21fc55288f9145e 0x1c3209ac329165e) (w 0x1c1c0b9829987b2 0x1a1c1ed814f026a 0x56c14c41358802 0x1a1c20081350d76)) (q (w 0x5c433d870c826b 0x4d433583db0d0e 0xa6414487068533 0x1a1a144c1350cd6) (w 0x19ac14486a102c6 0x5443434135826a 0xe8438641518d76 0x59c244870c8513))) (q (q (w 0xa66350814f0d0e 0xaea144c2890d41 0x116c03e86d70196 0x25ac4ad883100b2) (w 0x1c4424689cb07a6 0x53c42082890532 0xb8c5174059954a 0x1a84177828900b2)) (q (w 0x1a841d686a102a2 0x1e403e86d680b3 0xa2638882cc82a3 0x1c4a14cc365170d) (w 0x1c44171c48915c2 0x19aa177c059029e 0x56c35d81710482 0x1c340b98707029e)))) (q (q (q (w 0x16602c868705de 0xb8a120c17b1461 0xa42171c71102f6 0x27ea177c5ad0bfa) (w 0x203c37887130122 0x143c15f81ad03be 0xbbc2f185df0aa2 0x19ac33d83c30e0e)) (q (w 0x1c441448053090e 0xa2617186bb00b2 0x1ae2171c4530025 0xa2438882e30c16) (w 0xc4c10242ef8e26 0x84c48041838306 0x137c0da86a90d2e 0x8160b98518836b))) (q (q (w 0x1b12043c0870e55 0x4d216fc2df1416 0x1b7209ac0110a86 0xd964eb884911ae) (w 0x1c8428c872d09fe 0x1621d0c465029e 0xe842e085430dca 0x53c23281350e42)) (q (w 0xa160b982848743 0x14641428a410e59 0x58c08b866e850b 0x26c352868b042e) (w 0x10d208bc3a1050a 0xa1408b8a290256 0x45e09a83a10136 0x194c19880b108e1))))) (q (q (q (q (w 0x14e442e86fa8257 0x79a09ac71107de 0x4ac0f3c1130cfe 0x14e43188134842f) (w 0x79c2164135842e 0xfbc29c812b026a 0x191c257831c826b 0x40c36b4135826a)) (q (w 0xa6c24e41e781fe 0x91411f8aeb1122 0x916048850e842f 0xcc636688330e6d) (w 0x4ca14bc0d5052d 0x3bc41f40ad815a 0x1b3438c43a18ede 0x2bdc24043318662))) (q (q (w 0xe8439343ad8cea 0x2b4438b43a18e96 0x164386870b0e0a 0x4436943b58d76) (w 0xf6600889f087a7 0xdaa166caaf0599 0x2abc3e3436b955e 0x1006557845887b7)) (q (w 0x190a007caaf001d 0x2abc37c4453955e 0x11a6557891288b3 0x1932233caaf08cd) (w 0x2abc4b844e9955e 0x13de5578a0089df 0x2a2a27dcaaf135d 0x2abc37f44ff955e)))) (q (q (q (w 0x15ce5578a828a43 0x20c22bdcaaf0df5 0x2abc2df45c1955e 0x10d655784348b7f) (w 0x4121e7caaf079d 0x2abc2514105955e 0x176e5578b188947 0x12c2259caaf0965)) (q (w 0x2abc39a44b1955e 0x1276557849c8bbb 0x36a1afcaaf06bd 0x2abc22b40db955e) (w 0x24e557809288af 0x14a14acaaf0529 0x2abc1374053955e 0x8ee557823a84df))) (q (q (w 0x2b82002caaf0009 0x2abc14c4631955e 0x60e55781828533 0x1d3a10bcaaf042d) (w 0x190e008870d096e 0x4438685430701 0xcfa124c74f0492 0x178c16085f7060a)) (q (w 0x7ea160c2370cae 0x7ee19c8377089e 0x7461aa835303a1 0x1f32227c4b70e79) (w 0x170427a45f78aa6 0x191c24c83710bc2 0x113c38483ef08fa 0x115422c464d8a72))))))) (q (q (q (q (q (q (w 0x194e4af86f488ab 0x175433886df00ee 0xd4c1a880dd008e 0x1ca436081610e7a) (w 0x1cec22787090022 0x17432945d58c9a 0x2fc02583950ce2 0x5842ea84710abe)) (q (w 0x1ca41a983510d82 0x1cec22787090022 0x175634e873d0c9a 0x13d2326c0d308e1) (w 0x1c2432685d50866 0x17561f78539089e 0x194e22783ff0e11 0x1c242f080d508e1))) (q (q (w 0x175632985d5089e 0x2740e884391111 0xda427083c30e76 0x15b43a0849d000a) (w 0x12fc1e8860b0e02 0x1ce422787090022 0x74639e84ed0baa 0xb64313852f0a11)) (q (w 0x136c38d863905f2 0x13540f5820708da 0xd4c39c84270506 0xd6c1aa835906ae) (w 0x113c38480110e52 0x1cf408f856103a2 0x17643f686050bd6 0xd441e085ff0c82)))) (q (q (q (w 0x8e4121420786a6 0xfc42f08b690dea 0x81c3a084390e72 0xf24186841510d2) (w 0x1a340a781770ce2 0xd4c2e9814700ce 0x1c2406980110e52 0x27642f04207889e)) (q (w 0x3e407b80f50cc6 0x113c38480d303a2 0x174a103c73b040e 0xba44ce8551099e) (w 0x23c39e86e9097e 0x76a121c44f0e12 0x34c25f8a49132a 0x1cf4227870903a2))) (q (q (w 0xcc3a041db8486 0x1ca40b6873d0ca2 0xce22787090022 0x17f41dd868f0e79) (w 0xcc38d864f0bc6 0xafc0ec82cb0966 0x34c0ed82b9057a 0x1a9c0b6835306a2)) (q (w 0x1c240088729040e 0xdda019c73b089e 0x131c26b81b915b6 0x17442ec873d0506) (w 0x2a8c03b86050bfe 0x7441a98351036e 0x1cf2019c0330d82 0x7440db81c5098e))))) (q (q (q (q (w 0x1bd40b6c44f0e12 0xf5c06340338066 0x8cc11c86710e7a 0x44019872901b2) (w 0x2fc0ecc44f0e12 0xd441e0860500ba 0x34c0ec41db86a6 0xf0430281db0d82)) (q (w 0x113c384835306a2 0x19c40bf8a1483b3 0x19c03b806f0d82 0x113c384803303b2) (w 0x34c15d867080df 0x14c353830702d2 0x74400887290912 0xcc0a7844f0e12))) (q (q (w 0xce0b686f500de 0x2192037c37106d5 0x3b409d416988ea 0x304531407180e2) (w 0x212436e40ed8066 0x1cda0b6c5030db2 0x107c0f781f9092e 0xf3c37480a683a3)) (q (w 0x148c26085370d7e 0x1cb41ef84330246 0x15ac4d2842504ce 0x16dc2ca861505c2) (w 0x134c31b86350ba2 0x154c0e884d7104e 0x107c04386a5071e 0x21e0f781f90e6e)))) (q (q (q (w 0x7e00f821304b9 0x6743ed8159056d 0x37430c86dd0d06 0x4407c810101fa) (w 0x1a0417b865b04ea 0x4063b8813a814f 0x532091c3e706d5 0x13dc243407d80fa)) (q (w 0x7660bb86e483a3 0x1afa0edc5ef0271 0x574345866f02ae 0x2428189e682af) (w 0x3d606480f5001a 0x160a0aec16f101d 0x1bac3af416f8f02 0x31c3bc859c83f3))) (q (q (w 0x1ccc57e849e840f 0x84e17b8315063e 0x1c4c10980130da1 0x34436586950cb6) (w 0x1d3c0ad80968427 0x1a5427882cd0032 0x19e435785a30d96 0x196c389863d0762)) (q (w 0x2d6204bc6cb0d2a 0x10dc21c85bd07f2 0xdbc3a785fb02b6 0x27541e18379090e) (w 0x1f3400c853b1546 0x16b43f686010c36 0x1d7c04b85af0b66 0x1b2c009838f0426)))))) (q (q (q (q (q (w 0x1d5405f80d10d2a 0xcc00a83e30e8e 0x1e429240159206 0x2cf43bf85b50cf2) (w 0xf8c5c28ac308f6 0x25e3a3838f0032 0x44608881130c7d 0x1052109c7cb0031)) (q (w 0x1052121c0b7015e 0x1264389425d816e 0x157c42e839684cf 0x99c2a1853907ea) (w 0x9a2121c243001a 0x99e36586af16a2 0x572134c1c50e7d 0x1ecc496415d8586))) (q (q (w 0x71410642838872 0x32416b80f504d2 0x252a106c3850e26 0x1abc3a3874f11be) (w 0x38c04485d2856f 0x340048415016e 0x59407282d70972 0x1a5435780110e66)) (q (w 0x90c10680c90e8e 0xaee5928af0816f 0xcfc2f187751045 0x6403382bf0372) (w 0x1e440a58909138e 0x185415b80b702fe 0x1ccc25c81650ef6 0xb5c34a80110192)))) (q (q (q (w 0x1d1c10686af01ca 0x150c0a240b78486 0x2de05b80cb0e26 0x140c3bf838f09d5) (w 0xafc0dc85cd1562 0x44104893b004e 0x53c03383850e26 0x23c4c4814d0032)) (q (w 0x90c3a380090196 0x1d3c05b8723020e 0x5340bf823c8193 0x34065808f1312) (w 0x32405b8723020e 0x12341378488816f 0x2d605a85a28193 0x1b2c12182630e8d))) (q (q (w 0x11943544145816e 0x161c39181450ebe 0x53c16582cf016a 0x61433c81870e66) (w 0x127a05ac2bf0192 0x23442bb826505ee 0x1a542a984650a62 0x1ac20a2c1870e66)) (q (w 0x1d7c0d8872304ca 0x100c49b8019028a 0x1b2c12180b50e26 0x61c3998695016e) (w 0xafc06481850cf2 0x51617f81f8816b 0x5142f88a4b0031 0x1b2c121872304ca))))) (q (q (q (q (w 0x61c399814f016e 0x2d406481850cf2 0x2bc400c416584ee 0x1bf40d782f703d6) (w 0x53c0b280fd0992 0x61433c81870e66 0x16b431e41658192 0x29417b8aab0bc6)) (q (w 0x24dc00c800901fa 0x61c39986950586 0x1c4c20181850cf2 0x2dc36580c902ca) (w 0x9940a2849e814b 0x59438980a50e46 0x61c34a8733016a 0x2dc36582430192))) (q (q (w 0x19e42f88018814b 0x3411482cd01c6 0x4439980b70d96 0x1b2c391826505fe) (w 0x443998243016e 0x32614c848c816b 0x614416806b0b99 0x8240dc82bf0192)) (q (w 0x2d40d780191276 0x1ccc05280b70ac2 0x3f45b340b58022 0x402064c00d0012) (w 0x1b2c00c882d00d6 0x1ccc15f85b900d7 0x2dc36582650022 0x3f600682290486)))) (q (q (q (w 0x7b42c0845d0061 0xbec30f85890b32 0x17c414382c70b66 0x64416806b156e) (w 0x1b9c04f80fd1302 0x4439987470eaa 0x2dc36582650e46 0x8a433c86950486)) (q (w 0x3242328033001a 0x87416680b50ebe 0x2dc36580110e66 0x62018c0a50886) (w 0x54c12181af05ca 0x1ae05b80110e66 0x1c8c24280e30031 0x1abc006822900d6))) (q (q (w 0x54c12186cb15fa 0xc457d875f016e 0x150c38980110e66 0x90c32283da80d7) (w 0xfac0e8806b80d6 0x1222052c5430e26 0xc405b818b00d6 0x2942a187130022)) (q (w 0x36c453875e80d7 0x1c4c1d885af0fda 0x29634a87470022 0x2d61c788eb149d) (w 0x1c609c807101d9 0x66c05a86370b6e 0x182430686290c76 0x109c21e843f07ca))))))))) (q (q (q (q (q (q (q (q (w 0x1b9c04f88a710da 0x1a543658afd0d5e 0xe3c05b803116a2 0x2d6121874700d6) (w 0x1dc05f82770425 0xec44b781390e26 0x1d1c05a86170b6e 0x90c3658afd0d5e)) (q (w 0xc45a8869500d6 0x154c2314031816e 0x1fb41cd8424816b 0x230448385af0c0e) (w 0x106c20e84390272 0x2d434a875f02b6 0x27c20a80bf0162 0x2dc36587470eaa))) (q (q (w 0x90c1f980310e9e 0xca424f8732813f 0x10cc3af86d105ee 0x1abc30d847f16b2) (w 0x31409c81550b5a 0x1c4c04f869502b6 0x1b2c121874707fe 0x27e018874f016e)) (q (w 0x17d2058c0330b15 0xcc2de40b58066 0x3f601985848193 0x39a074c03301d1) (w 0xcc03f40e78066 0x40601984ba80ff 0x82a00dc0330035 0xcc1e341398066)))) (q (q (q (w 0x54e0198372828b 0xb020aac0330a35 0x1a4c34d40338066 0xcfc15f854b03ba) (w 0x1ccc23f86250bd6 0xc7c0f483150efe 0x4a0b2c53105ee 0x1d7c0b286d1083e)) (q (w 0x14442094165883e 0x15fc25784a50a92 0x60c399418587c6 0x17b418483050d5e) (w 0x13fc0cd81cd0c5a 0x1d540f581f709aa 0x18bc1f182f30dce 0x10e41c785b50cf2))) (q (q (w 0xbdc43a80dd0032 0xf7c28f852915b2 0x5431f838f0f7a 0xf8c0c283890a4e) (w 0x186c3dd8439083e 0x5945ac861d0cb2 0x1d7a0b2c3e30f9a 0x1b4406b853b08c2)) (q (w 0x4c293838f012e 0x13c40c280150032 0x107c1f183110afe 0x29ec2c341838022) (w 0x60e3818183030b 0x14a421c882107c1 0xb0c23185230ebe 0x1ccc1f1871308de))))) (q (q (q (q (w 0x163434a81831652 0xe3c02e418b805a 0x2fc0c581af0032 0x2ca4209841506da) (w 0x16ba02ec6cb0306 0x1b2c576838f051e 0x6bc00c80bf01a6 0x13401787da8317)) (q (w 0x62c1d182bd082e 0xbe13a83f307be 0xd0424085ab0271 0x179430e861710ce) (w 0x29c37684230d5e 0x1a0437e82f701ba 0x13cc3af8439005e 0x1d541f182750026))) (q (q (w 0x60c59487330dce 0x7c2017c3df083e 0xd0c4e982030066 0x17ac300863311e6) (w 0x185c30987bb0336 0x2d421085c70c56 0xdac1cc838f0202 0x1d5420b836d06e2)) (q (w 0xb0c20e841b0dce 0x212458340338872 0x16d430b86790bd6 0x23c00c838f0842) (w 0x18fc01c803301ae 0xb0c1f483f307be 0x13cc3af84390e26 0x1a5420f802f0026)))) (q (q (q (w 0xb5c0c187331652 0x2bb2017c41f002a 0x2fc06a83870b3e 0x178c06e85688067) (w 0xce019833f0746 0x2fc3d1854512a5 0xb1434982b90372 0xbdc0ac8033057e)) (q (w 0x150429d808d0d96 0x249439980190c7e 0x440d7827507fe 0x1363738755053e) (w 0x35c3a7818113d1 0x1d1c00a89770306 0x9e41f18647082e 0x9c453d84e90622))) (q (q (w 0xbcc5c289fc811b 0x6a42a481f70a2a 0xc4404683750952 0xf8c2bf8a7b09d2) (w 0x1d3a046c27904e2 0xbcc28e869d012e 0x25e5c2808f07c6 0x2bf2046c0110119)) (q (w 0x90c04f80a78c46 0xf8c31f8559015e 0x4400680d6816b 0x61205ac6cb016a) (w 0x2dc31f80970622 0x2d41f18b85031a 0x27c06e80a6812f 0x29e1f1863f0ab2)))))) (q (q (q (q (q (w 0x2d61f1808d0c45 0xd400c8b5105c9 0x2d404682f5092a 0xf8c09b80a7001a) (w 0x1d3a01ac09708e2 0xd436588290306 0xd604b84710e8e 0x1d1c0c180a50e9d)) (q (w 0x16345c286cb0d5e 0xd604b8471006a 0xd2046c0d11051 0x3444fe4097802a) (w 0x2404b83ef08e2 0x2202004c011006a 0x15ec4ba8409035a 0x264c4ac812d0e02))) (q (q (w 0x217400481491356 0x10b4218804b0d86 0x1a7437e83e307de 0x19fc08882430c7e) (w 0x18fc34e86fd01ae 0x90c33f811108e2 0x18142f5815c806b 0xf0c1e683bb0cf2)) (q (w 0xe3c0d88019090e 0x1341b580130e26 0x24399869506e2 0x105c1b680350e8e) (w 0x592026c41507d2 0x2434f874f005e 0xd43a3804d082a 0x1ab408a8b06809b)))) (q (q (q (w 0x35c161817f02f6 0x53c01887130d2a 0x1d1c24384890786 0x27a04bc01309e6) (w 0x1b2c06b805d15fa 0x1d3c34f8165005e 0x6c400c8015012e 0x1d1c0048733009a)) (q (w 0x10dc303402f806a 0x16a43d784210176 0x178c2f285e90f76 0x21243578b0715f6) (w 0x18fc1c785b50cf2 0x106c20e802f016e 0x10e40b286950586 0x5404b874f0d3e))) (q (q (w 0x6c400c84f30ebe 0x2439987550e26 0xd4009804d0e8e 0x8d4162803a802b) (w 0x5643d5803303a6 0x1a54365853b05ee 0x35406983870032 0x2fc00a829f035e)) (q (w 0x1d540048733009a 0x444b440098dce 0xbe09b80e0802b 0xe52019c00d07a5) (w 0x440b6403582be 0x13600886688077 0x15c202ec0110925 0x18c4244409789da))))) (q (q (q (q (w 0x1a60068068813f 0x198a052c1370c3d 0xb2c2a840a78392 0x12fc10b8206816b) (w 0x38651980188177 0x44638c81610d79 0x456575829b1121 0x7fa096c54f1301)) (q (w 0x18144ea413984ae 0x57606080b082b3 0x1c620afc6e10e8d 0x68a0b0c72b01de) (w 0x2b0c218812b0096 0x4407d8aad04b2 0x3ee3f483ef0a72 0x5961c188a31365))) (q (q (w 0x282c0b28b371449 0x12dc2c341658706 0x5b64b3832f1146 0x60e0a7801100b2) (w 0x1640c184b70d5d 0x12720b3c1670022 0x19e41c0832504aa 0x59c0b589670a86)) (q (w 0x5c40088059029e 0x11dc0a7815b02ca 0x56c23b833682b7 0x596097869082b7) (w 0x190a0b3c9d70459 0x29b412e416b82b6 0x47609b845b023a 0x68c0b8c5430255)))) (q (q (q (w 0x60e02c814f0fd2 0x440c182cd0239 0x4760a788d702d6 0x60e2a180131705) (w 0x20a406581a302e2 0x5ac0088059023a 0x20a208ec14f11ae 0x5c608789ab02ea)) (q (w 0x235c4c4819f0306 0x4402c814f023a 0x150c009411d82d6 0x474491818282eb) (w 0x5ac0088059029e 0x1640868182823b 0x2e0a0c2c16b0022 0x524025816b024a))) (q (q (w 0x1642a1814f030a 0x58c35741858022 0x22dc046418b8cf2 0x62c1af845b0112) (w 0x5ac0ad8165029e 0x5960c2811d0436 0x117c171828b0525 0x53c0b2867b091a)) (q (w 0x5c20b2c11d02d6 0x236087808d033e 0x124025804d0249 0x43c0a48489011a) (w 0xf2c1ee404d9312 0x2264246809313f2 0x594026811d1706 0x1a2026c14f02d6))))))) (q (q (q (q (q (q (w 0xd24044804913da 0x258407c83130a26 0x86c0b5814f009a 0xa4a026c165023a) (w 0x123413781170796 0x1a60b58b83029e 0x10d4199820f1359 0x27041238081059a)) (q (w 0x64047806907f6 0x1360a7816b009a 0x56c0a788a30c21 0x1a402684d080d3) (w 0xb341904069859a 0x53c0348253049a 0x150c137406982b6 0x4402c8489091a))) (q (q (w 0x1a416f814f0103 0x2041c14069809a 0x1360a7804d00d2 0x1a92034c3930a41) (w 0x206514866f02c6 0x23604d82cd02ad 0x1343908915009a 0x44438f408f922a)) (q (w 0x13404687208127 0x8c40ef85da811b 0x3fc21540f9845e 0x13dc14940ff87e2) (w 0x1234226835f0476 0x1b72088c14f0912 0x23c02686e3040a 0x234088814f0fd2)))) (q (q (q (w 0x53c491809c822f 0x234088804d022e 0x45e02682848223 0x47608b814f02cd) (w 0x1340a7822506c9 0x13404e811d022e 0x4c32582a6822f 0x204097411d8912)) (q (w 0x1360a7804d023a 0x134040c14f0919 0x18fa026c1170222 0xf5c04784f70676) (w 0x20602681170102 0x4440a781750911 0x53c0068a1700b2 0x13608b804d0102))) (q (q (w 0x232040c7f30921 0x474246404d809a 0x7640b686d6811b 0x21240bb88d713ae) (w 0x1b5c25b863e811f 0x5dc46b89d71092 0x11c099411183b2 0x3401b80bd0132)) (q (w 0x21a40fe4117800e 0x4762be80071426 0x1774092c3630af5 0x150c2d0857a82af) (w 0x58e262840082b7 0x15ca0b2c1f30031 0x58c38041138226 0x10341a5416389e6))))) (q (q (q (q (w 0x1dcc3a14167864e 0x5b6121863e82d7 0x5c60cb81950445 0x71409680f91301) (w 0x5d605f80e2825b 0x9cc16e82bf03c9 0x5d43b785af0f82 0x640bac0ef05fe)) (q (w 0x4b6278812c82ef 0x6161e284470901 0x163c0c5c1010289 0x1f9a0c6c185058a) (w 0xb1c16281bb034a 0x6140aa8144832b 0x65449685e90f5e 0x3b407e80b10b8a))) (q (q (w 0x48a058c2ff0186 0x1a6081842d00d2 0x24b207ec4110ded 0x5562f1861b031a) (w 0x1463fe805103f9 0x38c0a980bf10dd 0x38e17f80df0896 0x7143fe869d03f9)) (q (w 0x19c579801909e2 0x14e409b83ef0852 0x78c2248660832b 0x1aac06f8a330032) (w 0x10cc0a94197826e 0x1abc4cf804f163a 0x1dc37387550486 0xa7400c404f826e)))) (q (q (q (w 0x6b621d86ee8337 0x6ee26b88db067d 0x108a061c0c302b9 0x10e42d787ed11be) (w 0x54e0a9813a82bb 0x8820e6c28d06d5 0x64443b80ab02de 0x12cc2cd823f0032)) (q (w 0xebc11981d70d8e 0x28458984dd0756 0x4dc47e81cd06ce 0x131c0dc84bf09da) (w 0x2ae2ad857e8143 0x2860db84ed0142 0x127412588e11231 0x12fc01080c70272))) (q (q (w 0x4e414685be8273 0x5be17f87e68273 0x6dc05081390155 0x132c00240a189da) (w 0xa441d6400589da 0x17a42d685fd0f5e 0xe0411983430bc6 0xf0c27c8aeb057e)) (q (w 0x12055c0a1000a 0x18c15a41918142 0x16fa031c80d0662 0x2ac0c881cd8c16) (w 0x99423940a18142 0x243c0e280f88157 0x150c2ef419189e2 0x19ac13087f483a3)))))) (q (q (q (q (q (w 0x4dc055819883a7 0x75e05081998262 0x1fe2e8817100fd 0x10520b8c1b70f49) (w 0x64407e807b0452 0x7140db8abd0212 0x141c44a407b921e 0xe3c2d784790f82)) (q (w 0x4dc391853b0982 0x150c389807b0032 0x1ee0eb80a10e8e 0xbfc0ba84b50401) (w 0x6463a3875f0e46 0x39c07680730279 0x6443a7407381d6 0x1ee050807b0886))) (q (q (w 0x39e2a987cd0d69 0x1ad2075c01309e5 0x1c8c14f875f02ea 0x28403d80eb0e8e) (w 0xa94272887481db 0x14143c3876f0772 0x1d1c39180ef0ebe 0xa9456841758e26)) (q (w 0x239c1dd41918506 0x16cc300860f0742 0x64424d81910ede 0x3ac0ba87230e26) (w 0x3b4050807b0e8e 0x1d4c155870c8143 0x28438f874302d6 0x1ee03d80eb01da)))) (q (q (q (w 0xeca050c2cb04d9 0x186c2fe86250b6e 0x224438a841481d7 0x15440b5c2b301db) (w 0x6dc263811f016a 0x9445ae40b5897e 0x5d61e88381032a 0x14c40da887b0939)) (q (w 0x5d20c8c3d109da 0x5d603d8723016a 0x5aa05ac0b500f5 0x29208acaeb022a) (w 0x63c0238043012a 0xe4c034842f133e 0x11e09b8b250c7e 0x161a04ac7e500f5))) (q (q (w 0xb5455e854710c6 0x131420080950956 0x25605a894300f6 0x267c052c1530d5d) (w 0xcb40c7801e82a7 0x116403084e30af2 0x7e1e181310b0e 0x267c02380d50699)) (q (w 0x138c2bc832d106a 0x250c00c8b250b0e 0x24d4200845911c2 0xfc409b85550f9a) (w 0x24d4200801f0852 0x6dc4a1809511c2 0x15543e6801900ee 0x2d40ba807b026e))))) (q (q (q (q (w 0x10ac0338050803f 0x8cc08184690f56 0x38c51080bf0d5e 0x1fbc31f866305fe) (w 0x131412186e70eaa 0x42407e81c509e2 0x11e0db81c5052e 0x4dc219846902a5)) (q (w 0x292028c7550dce 0x1b9c09b899f1666 0x8a405340618eaa 0x45a04ac24302da) (w 0xedc27382190366 0x12c21583e71712 0xdc02b81030132 0x3f425e4007800e))) (q (q (w 0x15e06080b0806f 0x10ac01b81b9073e 0x15f434a800704d6 0x25401c80690206) (w 0x8cc558805100c2 0x1fbc59282ff0b92 0x250c14f86e70eaa 0x6403b84c5036e)) (q (w 0x5d405a801f008e 0x16b40aa400780f6 0x15c11b823515da 0x1a5417f80390b92) (w 0x1d54592875f012a 0x6403b829f0dce 0x7c00381b70f4a 0x1e05a817500f6)))) (q (q (q (w 0x1d543af80e30031 0xa54357804f0dce 0x7e0b183ef0a72 0x5b2023c3610249) (w 0x14e4398801f09ea 0x5d400383ef08fa 0x2d43a7400780f6 0x11a41f6401f800e)) (q (w 0x19d406383d50b7e 0x7bc2e48af10466 0x6417f819703c6 0x4dc0c88a330ea6) (w 0x7c38f874f0a72 0x4e2003c07b000e 0x12fc122401f836e 0x1460dd8376809f))) (q (q (w 0x85c17f82bf0a52 0x15e38b8aeb1122 0x6dc19c40618a86 0x1ec175811f00c2) (w 0x1c2214061800e 0xa84133406180c2 0x10cc14a852907c2 0x68c25384f503ea)) (q (w 0x11c433f8647017e 0xbfc12183ef0a72 0x1c8c09b81630ebe 0x1ec09a812b0e62) (w 0x232034c061000e 0x1ee201838d030e 0x62424481190b81 0x110428085f8811b)))))))) (q (q (q (q (q (q (q (w 0x11740e940958f8a 0x1c5c22b834f07b6 0x105c1ef836d012a 0xa24350870b082a) (w 0x179a04ac0110e0a 0x121c0e98a1906da 0x115c1a783db08ba 0x1fb432c80650e2e)) (q (w 0x2fc1c685af0f82 0x1c143508645012a 0x442a182890e16 0x104c1f980d680cb) (w 0x22c1a24095882e 0xefc3fa86650ce6 0x145c50984bc8117 0x268a052c4130afa))) (q (q (w 0x1dc053cb4d0552 0x25405287cd0032 0x36c23b808b06da 0x121c1e181370022) (w 0x12240c4867b005e 0x16442d787c10026 0x19403d85b30c02 0x229c351402f896e)) (q (w 0x1fb4017871d0e4e 0x1ec06d867b0b5e 0x1c4a017c0650026 0x7ac03383a512be) (w 0x154c38b81411602 0x1a840e780190f9a 0xbc385870505de 0x55a017c01100ca)))) (q (q (q (w 0x19629c83ef0b76 0x22e2a1807b805e 0x121c1e184cd0d6d 0x76c2b385650866) (w 0x37c29a83010a02 0x1c4a04ac2890d42 0x2c600880a5869e 0x102c1b6845d077d)) (q (w 0x159c20a84170866 0xc0404a8501017e 0x180405887170a6a 0x226c2d785b30cb2) (w 0x23406f866b074a 0x22c14487050d42 0xbe008802f00f6 0x1d1a03dc0ab0491))) (q (q (w 0x13ec451880d151a 0x1ee2be807b048e 0x161a045c13705c9 0x640cc808b1146) (w 0x1d1a03dc70300f6 0x164441182a9112a 0x1dc2d785b30f82 0x1ec3e6801915da)) (q (w 0x1ee53d84b7005e 0x158c36886a90615 0x57a045c0110a62 0x1dc41185cf0c06) (w 0x3bc0ae8784811b 0x3e4247869900ce 0x14342a4854d095a 0x6427887cd0492))))) (q (q (q (q (w 0x105420b836d011a 0xab405f80110e06 0xbc25b807b018a 0x1c8a03dc0130116) (w 0x29ec49e824d0702 0x10e401a866d0e06 0x4c04587270e3a 0x1ec51a802f0e3e)) (q (w 0x1ee0948018806b 0xed41e180050e25 0x1c14385813701ce 0x1c4343408d8022) (w 0x17cc045871702ba 0x1b54130870b0026 0x2fc008870d0022 0xd60178035011a))) (q (q (w 0x102c38940718a86 0x22e0088415014a 0x13b425f84d90cd5 0x441e187130792) (w 0x441ae852c811b 0x10ec350801500f6 0x16cc300808d120e 0x29ec04580bf0ede)) (q (w 0x1c3438582610e0a 0xbc008803500e2 0x105c1f3806e806b 0x7ec34a406f882a) (w 0x58c02385dd074e 0x1f3400880c507de 0x1c62a180350a72 0x3740fd80a70e45)))) (q (q (q (w 0x11c2ee885d074e 0x1f042c883ef02c6 0x1c409e85af0b66 0x1f3400c801100ee) (w 0x11e2a180350a72 0x1f34038c5df0f71 0x1c421740778022 0x16dc219813b01ba)) (q (w 0x124407586050902 0xe4c03b801915d2 0xd9c1b683f10dae 0x240c0378417082a) (w 0x1c60468011026e 0xbc3868035017e 0x241a03bc0470022 0x4ca03dc0df0896))) (q (q (w 0x2a407f80b30752 0x5423480330dae 0x23f403d86a103ce 0xb240db811d0e2e) (w 0x1c1409b84f10f9a 0x560088a7b011a 0x104c06483f1037d 0xef41b6837b073a)) (q (w 0x120c30083fd0922 0x2bb407585b30902 0x1c400a801915d2 0x2343878035026e) (w 0x11c008802f0e1a 0xd4023813500ee 0x17200ac04d0022 0xbe33e837d0172)))))) (q (q (q (q (q (w 0x127416884c30691 0xce2eb84bf1456 0x14c425281670d91 0x150c2a9857f005e) (w 0xd600a86ca805f 0x4ac1f785a102d1 0x14e4008856f01f6 0x11e0178543006a)) (q (w 0xe3c21c85b50031 0x1d7c3a386790016 0x50202ec08f0e46 0x1d1c357800b16ee) (w 0xd402e87230ebe 0xbe321802f008e 0xbc019c4ed0065 0xbe01980110e26))) (q (q (w 0x11e33e8add06f9 0x11c22884a50e01 0x11e2a180110646 0xe2c3a3810d0abd) (w 0x18fc0f785b50282 0x2ccc00589150032 0x1c8c33c86af0ebe 0xd40be8179016e)) (q (w 0x1d3c2a1802f008e 0x127202ec34f008f 0x150c29f8381049e 0x11c02e827f097e) (w 0x1760de8018808f 0x62038c1c30031 0x86c0444077810a 0x216115801880f7)))) (q (q (q (w 0x62044c21b04b5 0x20c00c408b838a 0x23611380188107 0x1952047c21b04bd) (w 0x280c00c40958436 0x29e46a8018814b 0x62055ca210031 0x86c3fb40b18b62)) (q (w 0x2d610d83388167 0x6205cc1af0031 0x86c0e540c18362 0x2e0058018818b) (w 0x62064c9db0031 0x69c00c40d5842e 0x37e08d801881af 0x62071c9790031))) (q (q (w 0x86c07a40e78bee 0x3be134801881d7 0x6205dc0bb0031 0x86c49a40f581f2) (w 0x3ee0b8801881f3 0x6207ec12d0031 0x134023401980ae 0x15fc2768712808f)) (q (w 0x15e00880470aaa 0x9fc0db8a990175 0x5f402b87130e62 0x5435d8059005e) (w 0x1eb202bc011008e 0x1c2c072843b1112 0x1a8433583c900ae 0x1c34017817902fa))))) (q (q (q (q (w 0x11c38280590d76 0x39a017c0150022 0x150c03240478a86 0xbc01a8183005e) (w 0xda429f849c806b 0xd3c13f8543097e 0x1c4a01ac02f006a 0xd435d81810066)) (q (w 0x560088015005e 0x5438c80610d79 0xce00a8093005f 0x275201ac36308a9) (w 0x5ec24640578d5a 0x24e00a806880c3 0x150c27981630025 0x39600a87328177))) (q (q (w 0x5400580690d95 0x7d207fc0e50e46 0x191c0ad84a70a66 0x14e409583ef08e2) (w 0x44435781410e8e 0x15441580930d96 0x150c14f875f164a 0x3fc07280bb0e46)) (q (w 0x18f43394055809a 0x178c2d684030aea 0x19409782c30b96 0x1c8c023854300aa) (w 0x1c8c00586cb01ca 0x105405489fc808f 0x13dc29983e9081e 0x1940098487008e)))) (q (q (q (w 0x1c8c2a1829f0016 0x2684245400b80aa 0x5435f872b02c2 0x16b42f185ca808f) (w 0xb0c06d840315da 0x150c3918065008e 0x1b2c02a812f0016 0x17f402b8746808f)) (q (w 0xcc439983410bc6 0xf0c0bf817b1562 0x19400984870912 0x54005804701b6) (w 0x2e02680550a86 0x27a023c0911531 0x12dc005405582f6 0x15e06a83808017))) (q (q (w 0x1960d1819d098d 0x1c4a01ac3670069 0xfac1b540a98016 0x1b6445b40bb824e) (w 0x20e203ec0cf00fa 0x212435540e5802a 0x1aea07fc09d0dc6 0x2c00a870700d2)) (q (w 0x3e626280f880d3 0x540b082b10e55 0x5400387328207 0x1c1a003c6cb00d2) (w 0xa600580150052 0x2d5c04580370829 0x6dc054800701a6 0xfc402581a0806f))))))) (q (q (w 0x155420084ef085e 0x1a606c86848097 0x12c558816f0ebd 0x2d8c2e9806713c6) (w 0x1c8c00a87330016 0x188404c404b816e 0x1dfc06e80430ef6 0x278c0ec85d304f6)) (w 0x2dc39982331056 0x4381a6 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,282277834196421956409000976398),(2,16174940274),(3,1080987068354773024),(4,16107659378),(5,1523767),(7,98967590600843),(8,1581239),(9,14832844914),(10,1581242),(11,9335178533706638016542),(12,623994624295371049202207801376),(13,124836680528061379620634655),(15,139104395337843),(16,16174940333),(17,13423141001),(19,842273746303631424),(20,12482773038),(21,9298244486225611669684),(22,1720455),(23,8264979101421706625056),(24,16107970707),(25,1008908581716516922),(26,1139548160786129109),(27,8855446063959415046176),(29,824246153520488512),(30,1139540462862303419),(31,747804641768571413518958575622),(33,2676386181952813808826823143688241109788909600),(34,91282754682837882812882986),(35,1139543212043976751),(37,39881282216482913419925723461596790816),(38,33),(39,139104395722934),(40,596740296283824807907382722592),(41,123709890470003),(42,132506251944093),(43,16174170158),(44,12214255649),(45,1139534413333717165),(46,100616656707630),(48,123709018071197),(49,343044673393478542872157665170839656849440),(50,132500950171782),(52,3712052363661140530888086766485518),(53,131956496031859),(55,14698512534),(56,100616522227758),(57,1012721392508412451532799434777),(59,87420772081710),(61,648596970684858415),(62,8043618186284040855687),(63,1072086299564922611997035716622),(64,1292577078218448927),(65,87420772114478),(66,1071953479747289134),(67,58034195239113587360751663),(68,7084346956007787855919),(69,12282290222),(70,94019452526638),(71,8855234387083904811055),(72,16980517033),(73,1008908575474712607),(74,1126015917869916207),(75,138554639777963),(77,105563720744993),(78,123158188392481),(79,132506251952285),(80,12282405011),(82,8892141388778313203742),(83,8781442906089055207470),(84,16107651254),(85,1071953479478632494),(86,544757698139379671103834374284),(88,1071977120119447598),(89,6752228994339048570927),(90,1135039612416606255),(91,16107430035),(92,131953946189870),(93,9298244492822278463603),(96,12550291502),(97,14942015839136175546378),(98,9298244480726576709679),(99,16174940336),(100,87421510279214),(106,16174686254),(107,9298289549162403160110),(109,16980385906),(111,716158662482157614),(112,16779190318),(113,8781487939886305624110),(114,102258876735531),(115,16979476526),(116,14942272545964605792262),(117,824246153520504879),(118,1135039609329336435),(119,824246152849145902),(120,7017998479299053705291418459914246),(122,8781483443983997845550),(124,15168249903),(125,127555630686254),(126,100615381434414),(127,554655171905914080014148837404),(128,15052993577442018426905),(129,65893319718115866684153870),(130,8080516178031825715357),(136,10671595665),(137,9335038892432046751883),(138,1135039609530802291),(143,16980517083),(145,120410684883144),(152,131956428898385),(159,45639163565476566330982414),(161,3357667741824142663694),(162,123323420671525002857349152),(168,6715330995445109481526),(172,237500619161614),(175,1504334231567384590),(178,102815948431406),(182,131956093304966),(187,453123836667912325604386799647),(194,1585335794821341216),(197,1010265462141132823406598946841),(198,479138343840596636246881671159805177495577),(205,14697775150),(207,94018043199622),(208,716152614362857526),(210,122105197422654854925770786),(212,95117554827398),(213,99515601338502),(214,29319808766378283138105373),(219,1859699),(227,138004884054185),(230,132505178087538),(232,15637856371),(234,1139543208419901470),(236,100615985537169),(240,9261130278809323151424),(244,1139542659805175976),(260,102816686727315),(271,102816686727334),(288,123709756268701),(306,1080983769818849307),(317,1080969474154668091),(318,819754100241612915),(322,123158188490785),(325,132506252378321),(328,12323713114714021290001),(337,12282388627),(346,76170591758953643703533615),(349,72542411658440134717866001),(358,15100780689),(361,12953395360),(362,12282405030),(365,100617260703894),(371,1013410532143808657),(375,123707273224246),(386,123617277192009961460531234),(398,15973703794),(405,16174768242),(414,106115422920864),(419,106115490029744),(436,132506252058738),(447,130875075275209285193424910),(448,16174678130),(456,132503030833198),(488,132503433551986),(492,58337607614449670245531799),(507,72543851193611646823170163),(512,139103053766856),(515,1103501769634365555),(517,138554640064627),(524,131405733748886),(538,139103321710737),(545,16107618419),(546,539789612650045368271395602446),(552,16980492402),(553,138554640146547),(558,131956160462929),(563,139103053611165),(565,139104396083425),(581,8301444678329655574542),(590,132503232151720),(592,990912328303599755),(593,9334894775043940933771),(600,116561924251783),(601,98967590600871),(604,1080969476168712253),(611,16175087782),(634,1126020867820241035),(636,16980516978),(638,1085495067303846033),(639,98967590625448),(641,824246153520504977),(645,138005152817266),(647,127556235215016),(652,123158187483160),(669,131951998918671),(670,1139548160785875125),(694,16174735529),(707,131953476337832),(711,15089887040847405711394),(713,3514655),(715,100617193595030),(717,16174784685),(718,138554036093043),(722,138554036166771),(723,3318043),(726,3383583),(730,3579082722150455705617),(731,3547423),(736,123709890977992),(737,3186983),(744,3547439),(745,100615985512590),(755,119860996128883),(757,3547457),(766,3383631),(773,16174981234),(775,138553095848011),(778,3514715),(799,131951194357894),(804,837770146676269171),(806,120408805466226),(808,16980517051),(814,544757697290793402271590924428),(817,6863013045421294633075),(836,2048046),(854,131951059394575),(875,819735405792378934),(884,2048241),(912,123158188507169),(914,75564763627946491797192819),(920,16175030386),(956,123159598211216),(957,1059731987518848873676346228762),(959,1080983767806124125),(981,19647258394216945615552526),(983,3514721),(1005,824241204979908742),(1011,19647258394225192422604814),(1034,9298244511517264707756),(1036,1855518784631537696),(1044,1013416029702013078),(1060,87421711687819),(1064,1013397337668722827),(1072,18136064199188913963876366),(1075,11806479192865420607517),(1083,86871082655759),(1085,16376062121),(1086,132506319249577),(1096,1999089),(1136,139103791669429),(1138,16980492475),(1142,29319808829428677921341469),(1153,1228935),(1162,1302663),(1167,1646742),(1170,1499271),(1181,102816619479187),(1185,1499305),(1193,117269494144196338226946082),(1201,6899902026121131114550),(1220,102815075917971),(1221,824246703410520199),(1231,1080966175754780699),(1232,864777994169081871),(1240,56826413423925238221193362),(1263,824246152782233734),(1265,824246152782291087),(1266,87421510402183),(1272,56826413423925238221193367),(1279,1135039613221863593),(1282,990912328639144093),(1284,8892141388778314014750),(1293,1080987620392738960),(1299,8892344068353730928655),(1316,127555631227030),(1327,15973703867),(1341,1581225),(1357,16175194158),(1368,1080969473349263407),(1372,1013416029702013070),(1374,6863017558368784269427),(1388,14020088509750865256508),(1396,819741997224288271),(1397,1974456),(1400,2398346971401226027025),(1404,1008927826593251472),(1408,4612095863587745275918),(1411,96723363809133160428929056),(1418,436899193714614286),(1422,10551803340134145040398),(1426,131953877966891),(1433,1135039057962475613),(1449,1135009369000632363),(1451,1957934),(1474,1080966725577695366)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2525943 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x1a609886ad00d1 0x1d430a841d01e1 0x3743f3877b11da 0x174c13d86af0efe) (w 0x10c03489e303b2 0x105c1b686950046 0x247c31f804b0e8e 0x34c33181b90c92)) (q (w 0x1ccc3aa86e7006e 0x1c05b8723002a 0x1f6a011c74f0152 0xde07e80770106) (w 0x2a4021c0d301de 0xda025c0070046 0x1ab40a1403781a6 0x1abc0ec81311562))) (q (q (w 0x1d1c592838f035a 0x1ccc00587130c9a 0x1c0118723002a 0x40a003c74f0096) (w 0x5435f866f00da 0x12e06489de8047 0xda036c0870e55 0xf3424340378062)) (q (w 0x1be48f806f0b82 0x1afc4d080030e55 0xe00580150e32 0x19e55e806701e9) (w 0xbfc16a82330f56 0x18fc3af80bf0156 0x66c05885550cc6 0xc439180150e66)))) (q (q (q (w 0x1a240458b570d96 0x1d6003800b0e26 0x39c16a80670915 0x1d1c13281770ebe) (w 0x1c5ab808b00ea 0x54399800b0e26 0x4fa033c6cb0e46 0xb34037899f0972)) (q (w 0x1b2c3918007002a 0x1be0338b250a76 0x18142e785930521 0x1bc33c837f008a) (w 0x3e42e084870786 0x1c00a8b25036e 0x116033853b0d96 0x218433c82cd133d))) (q (q (w 0x2c943af82ff15e2 0x1ccc003804501b6 0x14ec3658723002a 0x994245404580ce) (w 0x19c29d80450e8e 0xb9a022c0070d96 0x2c38980070062 0xdc0034031808a)) (q (w 0xde022800b0e26 0x1c12084b90575 0x19e402280150e66 0x12e2033c0370062) (w 0x50c57883c300c2 0x1ab40338747164a 0xc433c80371562 0x5402287330e46))))) (q (q (q (q (w 0x3fa003c04d000e 0x484281803b02e6 0x53c4c58519050a 0x2c02c8015013a) (w 0x5407d804e8063 0x6201bc007097e 0xbc014803701f6 0xbe00384bf0016)) (q (w 0x19bc1e4811f0045 0x543968007003e 0x1cc0c2818a8047 0x173c2c987af0276) (w 0x39426381b90446 0x8c39b868b036e 0x1b6c397872d1342 0xbc0198007002a))) (q (q (w 0x24c01440238126 0x24c3988002805f 0xe0038023005e 0x1c00580190e09) (w 0x12fc07d80370052 0xafc40c4019800e 0xbf458e8aeb0b5a 0x1c141778ae90d42)) (q (w 0x1c00580150e0e 0x137c24e40238032 0x12fc470856d08d6 0xdb4040813c805f) (w 0x289c20a8413017e 0x114c243840b0786 0xc011802f0032 0xa2c0024023800e)))) (q (q (q (w 0x1c00180230c16 0x8e42aa84448007 0x199c43b83c3002e 0x1c0ea801f0042) (w 0x1600a86bf0d7a 0x6dc00bc115098d 0x1aec0038019000a 0x212002c0030016)) (q (w 0x22c0528451012e 0x31a011c3d109da 0x2bc43338a09039a 0x7bc27c86cf05fe) (w 0x1afc00283d10046 0x5400186bb0d7a 0x1c82001c0070016 0xc0a7809b013e))) (q (q (w 0x62001c007002a 0xc00380550062 0x2440ef89fe800b 0x12fc2768aeb0a1e) (w 0x1972011c007002a 0x842cd877915f2 0x5345248041093a 0x3dc25f891f0382)) (q (w 0x44406989df0cc6 0x1c02a80eb000e 0x192400280030046 0x62002c0030046) (w 0x14438b4019809a 0x14a4287809103be 0xbf45758891057e 0x5438387050d42)))))) (q (q (q (q (q (w 0xce00384bf0016 0x2cc0a5800d00f5 0xde06980150326 0x106017840b0829) (w 0x34c524801f01d9 0x140198007097e 0x10401b401f8006 0xcc32480d3003e)) (q (w 0x6400280070006 0x12240178452800b 0x140a780590062 0x1600180070016) (w 0x12c03b807101c5 0x13b4002831c8033 0x14021401f800e 0x1b438c402f8006))) (q (q (w 0x2d4c0d64033802a 0xde359874b0c1e 0x10600284f9000d 0x1ba433781e10b69) (w 0x1cac019838f0076 0x543968029003e 0xc400380050046 0x640d040298006)) (q (w 0x2a6c01180030016 0x34c06f80ef000e 0x2e0018023000a 0x1c03e884900c9) (w 0x1f6a00cc0030046 0x2f409980f71206 0x22410a80210ef2 0x34c00983810b2e)))) (q (q (q (w 0xf4402080150056 0x3ac00c8007000a 0x7c01180030016 0x4e01780228017) (w 0xad403180370e4d 0x7c00580410026 0xc00a80310052 0x142c43e4003800e)) (q (w 0x1ba41b4849d10f6 0x14011800307a2 0x1616b8003800e 0xa003c8e50005) (w 0xc64001400b861e 0x5618b80028027 0xa00cc10f0005 0x41c001401f8216))) (q (q (w 0x8e17980028043 0xa014c2f10005 0xbb4001402b8aae 0x1600280f2805f) (w 0xa018c55d0005 0xc44001403382ca 0xee0fb8002806f 0xa020c31b0005)) (q (w 0x258c0014043812a 0x12e1958002808b 0xa027c9f10005 0x281400140519362) (w 0x1664c4800280ab 0xa030c2090005 0x2e1400140638942 0x19e328800280cb))))) (q (q (q (q (w 0xa036c93b0005 0x71c001406f94be 0x1ce082800280e3 0xa03ac4a30005) (w 0x2e4001403d807a 0x1f6060800280ef 0xa040c21f0005 0x16c00140838e4a)) (q (w 0x9e013800280b7 0xa043c33d0005 0x7a4001408987b2 0x2600480028123) (w 0x202001c1130005 0x13fa02ec2cf00ba 0x174019808d05aa 0x5402084fe8067))) (q (q (w 0xdc028408d80e6 0x10400a84b280a3 0x1060158688802b 0x1f2049c5430dad) (w 0x2bc053407d8886 0x166c1c880ed009e 0x35c0388b57093a 0x3840208057036e)) (q (w 0x6cc06a881480af 0x2d5c03e84bf00ae 0x15e03b80418082 0x21402b83910939) (w 0x20416580f50066 0x2d5c020808b00ba 0x2e00583468067 0x1c4c01981b7008d)))) (q (q (q (w 0x2d438940418a86 0x1042a18033036e 0x12c4271803c8083 0x101c202857680af) (w 0xdb401584130bce 0x10c20c806c80bb 0x15c0b64043819a 0x161c00180350802)) (q (w 0xe01580910a7a 0xd6302805d02bd 0x37401e82110045 0x16dc357813b08ce) (w 0xc3a38035162a 0x14f42c3804301f2 0x1c4a1802b0122 0x14ec02081b70066))) (q (q (w 0x1a52001c74f0066 0x1d3c3aa81450202 0x17c1f380ac8047 0x10cc5998055011a) (w 0xa0429585870ace 0x4ec06e80230b1e 0x1d5419f85e30b5a 0x8d455889430dce)) (q (w 0xcc0088733046e 0x1d3c31281850cbe 0x61401140358ebe 0x2b643a340238e9e) (w 0xc142c780350a56 0x1d54312865f0046 0x8d43a7875f0dce 0xcc0088733046e))))))) (q (q (q (q (q (w 0x7ac000803e806b 0xa7c20f8073000a 0x57c00e80e88003 0x186c2fe80010e8e) (w 0x254c01185a70b86 0xc0c18280a3034a 0xcfc583813d0276 0x17ac2e885b710ce)) (q (w 0x1d7c3738755006a 0x4439982371286 0x30c09e40018066 0x6340d286250b6e) (w 0x18fc01c8695058a 0xafc04080610392 0xcc11a82370002 0x1ccc3af86e70eaa))) (q (q (w 0x1a52000c74f0022 0xd041a18305058e 0x1894011801b0bc6 0x1d54019800100fe) (w 0x44399875f0dce 0xcc02080030a76 0x13d403181228003 0x161a001c0310b82)) (q (w 0xac02d80910a7a 0xdfc22e8158800b 0x2c0435782cd00a6 0x249431f80030e8e) (w 0x250c002875f01f2 0x1ac0db80330022 0xcc02080010a76 0x4c29e40018d96)))) (q (q (q (w 0x1603380168007 0x60008041036e 0x2009c2af005d 0x150c0224001809a) (w 0x277a00dc915002f 0x32c049401d924a 0x4019807b029a 0x105c1b680688047)) (q (w 0x9c4ef80791562 0x245405b80d30ba6 0x9e22180010066 0x7c010801d0001) (w 0x42218027003b 0x11c05a4027809a 0x9c0db802f8066 0x406889e48063))) (q (q (w 0x540098550806b 0x131c25f80490326 0xa7c0d089e31286 0x4e06981470ba6) (w 0xb6c25f84fd0939 0xa8c05080bb00f6 0x9c0198013001a 0x6dc00085d301a6)) (q (w 0x4e013803100ce 0xc400980cf13c9 0xc4000801d0002 0x23c00584fe8027) (w 0x150c0a8401594f6 0x76008817d0292 0x3a00ac03b0029 0x51c0438089006e))))) (q (q (q (q (w 0x440d98050804f 0x23c005800e8063 0x8c53d80150062 0x40198011003a) (w 0x6dc008802f0026 0xb4c013400b8026 0x1ea007c1490092 0x32c02c814d02fa)) (q (w 0x4019800b001a 0x5a005c0350026 0x400580130022 0x2c48a80008017) (w 0x4603d814c8017 0x1c1c33582f715e1 0xc13e85430052 0xac04181eb0066))) (q (q (w 0x421a800709da 0xcd402740038016 0x51c0d4819f0356 0x2c000817f10a2) (w 0x169450d859c800f 0x5600581d10027 0x6dc00a80c5098d 0xe00180070066)) (q (w 0x2c001854305dd 0x32c0bf80108007 0xc003c00d00b2 0xe019800b0002) (w 0x34c3ed894300e9 0x12a4037400d800e 0x105c205801307ee 0x174c4f180d3082a)))) (q (q (q (w 0x2c0018007001a 0xe01a80330002 0x214406585430341 0x44148ab9004a) (w 0x3c03d40078016 0x2ae441480250302 0x1c00580010066 0x1c0268002800f)) (q (w 0x6c4c589de8007 0x8400f800b02fe 0x192003c0010006 0x6401083f7005a) (w 0x1400580010006 0x60db80070082 0x804b0011 0x0))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2937 := (m.lowC 56 0 [57, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h39 h53 h56 h59 h76 h95 h97 h107 h108 h111 h115 h117 h124 h128
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u43 := (R u107 Z2170 107)
  have u51 := (R u115 Z2594 115)
  have u123 := (R u59 Z3018 59)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2525943 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R u18 Z1077 18),(R u34 Z2132 34),Z3684⟩,⟨Z334,Z1288,(R (R Z2459 u47 47) u64 64),(R Z3919 u76 76)⟩,⟨Z652,Z1510,(R u59 Z2916 59),Z4031⟩,⟨Z813,(R u98 Z1826 98),Z3317,Z813⟩⟩,⟨⟨(R u65 Z116 65),(R (R Z1154 u31 31) u55 55),(R (R Z2297 u47 47) u61 61),Z3762⟩,⟨(R u1 Z414 1),(R u59 Z1345 59),(R u98 (R u82 Z2586 82) 98),Z3944⟩,⟨Z671,Z1538,(R Z2960 u123 123),Z4058⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1918 34),Z3439,(R u82 (R u65 Z864 65) 82)⟩⟩,⟨⟨(R u65 Z221 65),Z1213,Z2339,Z3835⟩,⟨Z513,Z1395,(R u115 Z2679 115),Z3967⟩,⟨Z751,(R (R Z1630 u31 31) u64 64),Z3016,Z4101⟩,⟨(R u115 Z952 115),(R (R (R u39 Z1984 39) u47 47) u55 55),Z3496,(R u115 Z952 115)⟩⟩,⟨⟨Z288,Z1232,Z2369,Z3881⟩,⟨Z622,(R (R Z1473 u31 31) u61 61),Z2795,Z3998⟩,⟨Z787,(R u98 Z1735 98),Z3177,Z4166⟩,⟨(R u82 Z1008 82),Z2070,Z3613,(R u82 Z1008 82)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u18 Z1087 18),(R u98 Z2160 98),Z3703⟩,⟨(R Z349 u103 103),(R u18 Z1302 18),(R (R (R Z2484 u108 108) u111 111) u128 128),(R Z3924 u76 76)⟩,⟨Z657,Z1519,(R Z2937 u61 61),Z4036⟩,⟨Z823,(R u98 Z1841 98),Z3323,Z823⟩⟩,⟨⟨(R u65 Z127 65),(R Z1176 u95 95),(R Z2323 u111 111),Z3771⟩,⟨(R u65 Z434 65),(R u59 Z1356 59),(R u115 Z2626 115),Z3951⟩,⟨Z701,Z1542,Z2965,Z4065⟩,⟨(R u82 Z902 82),(R u98 Z1938 98),Z3452,(R u82 Z902 82)⟩⟩,⟨⟨(R u65 Z232 65),Z1217,Z2344,Z3854⟩,⟨Z550,Z1421,(R u124 Z2690 124),Z3974⟩,⟨(R (R Z774 u95 95) u111 111),(R (R Z1655 u95 95) u128 128),(R (R u124 (R (R Z3118 u108 108) u123 123) 124) u128 128),Z4130⟩,⟨(R u115 Z963 115),(R u39 Z2020 39),Z3536,(R u115 Z963 115)⟩⟩,⟨⟨(R u39 Z307 39),Z1259,Z2375,Z3900⟩,⟨Z631,Z1492,(R Z2802 u117 117),(R Z4010 u56 56)⟩,⟨Z791,(R u98 Z1740 98),(R (R Z3201 u61 61) u64 64),Z791⟩,⟨Z1021,(R u107 Z2093 107),Z3618,Z1021⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u82 Z1109 82),(R u107 Z2211 107),Z3735⟩,⟨Z388,(R u82 Z1316 82),Z2488,(R Z3931 u76 76)⟩,⟨Z663,Z1528,Z2946,Z4043⟩,⟨(R Z828 u76 76),(R u39 Z1867 39),Z3335,(R Z828 u76 76)⟩⟩,⟨⟨Z146,(R Z1181 u95 95),(R Z2328 u111 111),Z3803⟩,⟨(R u65 Z446 65),Z1370,(R u115 Z2633 115),Z3958⟩,⟨Z721,Z1548,(R u124 Z2992 124),Z4072⟩,⟨(R u82 Z909 82),(R u98 Z1948 98),Z3463,(R u82 Z909 82)⟩⟩,⟨⟨(R u65 Z239 65),Z1224,Z2358,Z3861⟩,⟨(R u107 Z556 107),(R u124 Z1433 124),(R (R (R u53 Z2722 53) u55 55) u61 61),Z3981⟩,⟨Z778,(R u34 (R u1 Z1663 1) 34),(R (R u124 (R (R Z3122 u108 108) u123 123) 124) u128 128),Z4138⟩,⟨(R u18 Z972 18),Z2054,Z3543,(R u18 Z972 18)⟩⟩,⟨⟨(R u39 Z315 39),Z1268,Z2379,Z3904⟩,⟨Z639,(R Z1496 u95 95),(R u127 (R u115 Z2850 115) 127),Z4017⟩,⟨Z795,(R u115 (R u107 Z1780 107) 115),Z3223,Z795⟩,⟨Z1044,(R u107 Z2103 107),Z3633,Z1044⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u82 Z1120 82),(R (R (R u107 Z2222 107) u111 111) u123 123),Z3756⟩,⟨Z402,(R u82 Z1328 82),(R u34 (R u18 Z2560 18) 34),(R Z3939 u76 76)⟩,⟨Z667,Z1533,Z2956,Z4050⟩,⟨(R u18 (R u1 Z838 1) 18),Z1905,Z3395,(R u18 (R u1 Z838 1) 18)⟩⟩,⟨⟨Z194,Z1190,Z2332,Z3813⟩,⟨(R u65 Z452 65),(R (R Z1390 u95 95) u123 123),(R (R u115 Z2644 115) u123 123),Z3963⟩,⟨(R (R Z747 u31 31) u47 47),Z1617,Z2998,Z4083⟩,⟨Z917,(R u39 Z1962 39),Z3488,Z917⟩⟩,⟨⟨Z276,Z1228,Z2363,Z3874⟩,⟨Z588,Z1464,(R u53 Z2761 53),Z3986⟩,⟨Z783,(R u34 Z1715 34),(R u127 Z3162 127),Z4147⟩,⟨(R u82 Z998 82),(R Z2058 u103 103),Z3594,(R u82 Z998 82)⟩⟩,⟨⟨Z328,Z1280,Z2446,(R Z3914 u56 56)⟩,⟨Z647,Z1501,(R Z2909 u128 128),Z4025⟩,⟨Z806,(R u34 Z1800 34),(R Z3227 u128 128),Z806⟩,⟨Z1063,(R u34 Z2119 34),Z3642,Z1063⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u18 Z1081 18),(R u34 Z2135 34),Z3686⟩,⟨Z340,(R u18 Z1293 18),(R (R Z2460 u47 47) u64 64),(R Z3921 u76 76)⟩,⟨Z653,Z1513,Z2922,Z4033⟩,⟨Z817,(R u98 Z1828 98),Z3318,Z817⟩⟩,⟨⟨(R u65 Z117 65),(R (R Z1155 u31 31) u55 55),(R (R Z2299 u47 47) u61 61),Z3763⟩,⟨(R u1 Z417 1),(R u59 Z1350 59),(R u98 (R u82 Z2587 82) 98),Z3945⟩,⟨Z687,Z1539,(R Z2961 u123 123),(R Z4061 u56 56)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1932 98),Z3445,(R u82 (R u65 Z866 65) 82)⟩⟩,⟨⟨(R u65 Z225 65),Z1214,Z2341,Z3845⟩,⟨Z517,Z1400,(R u115 Z2680 115),Z3971⟩,⟨Z755,(R (R Z1631 u31 31) u64 64),(R u63 (R u59 Z3031 59) 63),Z4124⟩,⟨Z960,Z2011,Z3498,Z960⟩⟩,⟨⟨Z289,Z1233,Z2370,(R Z3895 u76 76)⟩,⟨Z625,Z1479,Z2799,Z4000⟩,⟨Z788,(R u98 Z1736 98),(R (R Z3198 u61 61) u64 64),Z788⟩,⟨(R u82 Z1009 82),Z2083,Z3614,(R u82 Z1009 82)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u18 Z1088 18),(R u98 Z2161 98),Z3704⟩,⟨(R Z350 u103 103),(R u18 Z1303 18),(R (R Z2485 u111 111) u128 128),(R Z3925 u76 76)⟩,⟨Z658,Z1520,Z2943,Z4040⟩,⟨(R Z824 u76 76),Z1852,Z3325,(R Z824 u76 76)⟩⟩,⟨⟨(R u65 Z128 65),(R Z1177 u95 95),(R Z2324 u111 111),Z3773⟩,⟨(R u65 Z437 65),(R u59 Z1357 59),(R u115 Z2627 115),Z3952⟩,⟨Z707,Z1545,Z2972,Z4069⟩,⟨(R u82 Z903 82),(R u98 Z1942 98),Z3458,(R u82 Z903 82)⟩⟩,⟨⟨(R u65 Z233 65),Z1218,Z2345,Z3855⟩,⟨(R u107 Z551 107),(R u124 Z1424 124),(R u124 Z2691 124),(R Z3977 u56 56)⟩,⟨(R (R Z775 u95 95) u111 111),(R (R Z1656 u95 95) u128 128),(R (R u124 (R Z3119 u123 123) 124) u128 128),Z4132⟩,⟨Z964,Z2051,Z3538,Z964⟩⟩,⟨⟨Z308,Z1262,Z2376,Z3901⟩,⟨Z632,Z1493,(R Z2804 u117 117),Z4011⟩,⟨Z792,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z3209,Z792⟩,⟨Z1023,(R u107 Z2094 107),Z3619,Z1023⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u82 Z1113 82),(R (R (R (R u107 Z2217 107) u108 108) u111 111) u123 123),Z3738⟩,⟨Z399,(R u82 Z1319 82),(R Z2512 u51 51),(R Z3933 u76 76)⟩,⟨Z664,Z1529,Z2947,(R Z4046 u56 56)⟩,⟨(R Z829 u76 76),Z1887,Z3337,(R Z829 u76 76)⟩⟩,⟨⟨(R Z164 u2 2),Z1182,Z2329,Z3806⟩,⟨(R u65 Z447 65),Z1375,(R u115 Z2639 115),Z3960⟩,⟨Z722,Z1551,(R u124 Z2994 124),(R Z4075 u56 56)⟩,⟨(R u82 Z910 82),(R u98 Z1949 98),Z3464,(R u82 Z910 82)⟩⟩,⟨⟨Z244,Z1225,Z2359,Z3866⟩,⟨(R u107 Z557 107),(R u124 Z1438 124),(R (R (R u53 Z2724 53) u55 55) u61 61),Z3982⟩,⟨Z780,(R u34 (R u1 Z1666 1) 34),(R u127 Z3151 127),Z4140⟩,⟨(R u18 Z981 18),Z2055,Z3553,(R u18 Z981 18)⟩⟩,⟨⟨(R u39 Z318 39),Z1273,Z2380,Z3908⟩,⟨Z643,(R Z1497 u95 95),Z2904,Z4019⟩,⟨Z796,(R u107 Z1781 107),(R Z3224 u128 128),Z796⟩,⟨Z1051,(R u107 Z2106 107),Z3637,Z1051⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1129,Z2236,Z3758⟩,⟨Z403,(R u82 Z1329 82),(R u34 (R u18 Z2561 18) 34),Z3940⟩,⟨Z668,Z1534,Z2957,Z4051⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1906 34),Z3397,(R u18 (R u1 Z840 1) 18)⟩⟩,⟨⟨(R u1 Z205 1),Z1210,Z2333,Z3814⟩,⟨Z460,(R (R Z1392 u95 95) u123 123),(R (R u115 Z2645 115) u123 123),Z3964⟩,⟨(R (R Z748 u31 31) u47 47),(R Z1627 u31 31),(R u124 Z3003 124),Z4085⟩,⟨(R Z941 u51 51),(R (R (R u39 Z1979 39) u47 47) u55 55),Z3489,(R Z941 u51 51)⟩⟩,⟨⟨Z281,Z1229,Z2364,Z3875⟩,⟨Z591,(R (R Z1469 u31 31) u61 61),(R Z2779 u56 56),Z3987⟩,⟨Z784,(R u34 Z1716 34),(R u127 Z3163 127),Z4148⟩,⟨(R u82 Z999 82),(R Z2059 u103 103),Z3595,(R u82 Z999 82)⟩⟩,⟨⟨Z329,Z1282,Z2453,Z3915⟩,⟨Z648,Z1502,(R Z2910 u128 128),Z4026⟩,⟨Z807,(R u34 Z1801 34),(R Z3229 u128 128),Z807⟩,⟨(R Z1072 u117 117),(R u34 Z2125 34),Z3644,(R Z1072 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u18 Z1082 18),(R u98 Z2148 98),Z3688⟩,⟨Z343,(R u18 Z1296 18),Z2476,(R Z3922 u76 76)⟩,⟨Z654,Z1515,(R u59 Z2926 59),Z4034⟩,⟨Z818,(R u98 Z1837 98),Z3319,Z818⟩⟩,⟨⟨(R u65 Z125 65),Z1156,(R (R Z2300 u47 47) u61 61),Z3764⟩,⟨(R u1 Z424 1),(R u59 Z1351 59),(R u115 Z2621 115),Z3946⟩,⟨Z694,Z1540,(R Z2962 u123 123),Z4062⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1936 98),Z3446,(R u18 (R Z900 u2 2) 18)⟩⟩,⟨⟨(R u65 Z226 65),Z1215,Z2342,Z3848⟩,⟨Z518,Z1406,(R u124 (R u115 Z2681 115) 124),Z3972⟩,⟨Z761,Z1649,(R (R u59 (R (R Z3042 u43 43) u51 51) 59) u60 60),Z4126⟩,⟨(R u115 Z961 115),(R u39 Z2013 39),Z3500,(R u115 Z961 115)⟩⟩,⟨⟨Z293,Z1234,Z2371,Z3896⟩,⟨Z628,Z1480,(R Z2800 u117 117),Z4004⟩,⟨Z789,(R u98 Z1737 98),(R (R Z3199 u61 61) u64 64),Z789⟩,⟨(R u82 Z1011 82),(R Z2088 u43 43),Z3615,(R u82 Z1011 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u82 Z1103 82),(R u98 Z2163 98),Z3706⟩,⟨(R Z351 u103 103),(R u18 Z1305 18),(R (R (R Z2486 u108 108) u111 111) u128 128),(R Z3926 u76 76)⟩,⟨Z659,Z1525,Z2944,Z4041⟩,⟨(R Z825 u76 76),(R u39 Z1854 39),Z3327,(R Z825 u76 76)⟩⟩,⟨⟨(R u65 Z129 65),(R Z1179 u95 95),(R Z2325 u111 111),Z3774⟩,⟨(R u65 Z441 65),(R u59 Z1361 59),(R u115 Z2630 115),Z3954⟩,⟨Z713,Z1546,(R Z2989 u60 60),Z4070⟩,⟨(R u82 Z906 82),(R u98 Z1943 98),Z3460,(R u82 Z906 82)⟩⟩,⟨⟨(R u65 Z237 65),Z1222,Z2356,Z3856⟩,⟨(R u107 Z554 107),(R u124 Z1427 124),(R u53 Z2710 53),Z3978⟩,⟨(R (R Z776 u95 95) u111 111),(R (R Z1657 u95 95) u128 128),(R (R u124 (R (R Z3120 u108 108) u123 123) 124) u128 128),Z4134⟩,⟨Z970,Z2052,Z3540,Z970⟩⟩,⟨⟨(R u39 Z309 39),Z1264,Z2377,Z3902⟩,⟨Z633,(R Z1494 u95 95),(R u127 (R u115 Z2837 115) 127),Z4012⟩,⟨Z793,Z1746,Z3221,Z793⟩,⟨Z1037,Z2096,Z3620,Z1037⟩⟩⟩,⟨⟨⟨Z88,(R u82 Z1114 82),(R (R (R (R u107 Z2219 107) u108 108) u111 111) u123 123),Z3739⟩,⟨Z400,(R u82 Z1323 82),(R (R Z2539 u97 97) u117 117),(R (R Z3936 u56 56) u76 76)⟩,⟨Z665,Z1530,Z2948,Z4047⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R (R Z1899 u97 97) u103 103) u117 117),Z3339,(R u18 (R u1 Z833 1) 18)⟩⟩,⟨⟨(R (R Z189 u66 66) u76 76),Z1184,Z2330,Z3808⟩,⟨(R u65 Z449 65),Z1381,(R (R u115 Z2641 115) u123 123),Z3961⟩,⟨Z723,Z1552,(R u124 Z2995 124),Z4076⟩,⟨(R u82 Z912 82),(R u98 Z1950 98),Z3465,(R u82 Z912 82)⟩⟩,⟨⟨Z247,Z1226,Z2361,Z3868⟩,⟨(R u107 Z558 107),(R Z1441 u76 76),(R (R (R u53 Z2726 53) u55 55) u61 61),Z3983⟩,⟨Z781,(R u34 (R u1 Z1668 1) 34),(R u127 Z3153 127),(R Z4145 u56 56)⟩,⟨(R u18 Z984 18),Z2056,Z3589,(R u18 Z984 18)⟩⟩,⟨⟨(R u39 Z319 39),Z1274,Z2381,Z3909⟩,⟨Z645,(R Z1499 u95 95),(R Z2906 u128 128),Z4020⟩,⟨Z797,(R u115 (R u107 Z1792 107) 115),(R Z3225 u128 128),Z797⟩,⟨Z1052,Z2109,Z3639,Z1052⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z1151 u31 31) u55 55),Z2241,Z3759⟩,⟨Z405,(R u82 Z1332 82),(R u98 (R u82 Z2577 82) 98),Z3942⟩,⟨Z669,Z1535,Z2958,Z4055⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1910 34),Z3427,(R u82 (R u65 Z859 65) 82)⟩⟩,⟨⟨(R u1 Z211 1),Z1211,Z2336,Z3823⟩,⟨(R (R Z509 u66 66) u76 76),(R (R Z1393 u95 95) u123 123),(R (R u115 Z2646 115) u123 123),Z3965⟩,⟨(R (R Z749 u31 31) u47 47),(R (R Z1628 u31 31) u64 64),(R u124 Z3004 124),(R Z4095 u56 56)⟩,⟨Z948,(R (R (R u39 Z1982 39) u47 47) u55 55),Z3493,Z948⟩⟩,⟨⟨Z282,Z1230,Z2367,Z3878⟩,⟨Z618,(R (R Z1470 u31 31) u61 61),Z2793,Z3988⟩,⟨Z785,(R u34 Z1720 34),(R u127 Z3166 127),(R Z4162 u56 56)⟩,⟨(R u82 Z1000 82),(R Z2060 u103 103),Z3596,(R u82 Z1000 82)⟩⟩,⟨⟨Z331,Z1285,(R (R Z2456 u47 47) u64 64),Z3917⟩,⟨Z650,Z1503,(R Z2911 u128 128),Z4027⟩,⟨Z811,(R u34 Z1803 34),(R u127 Z3254 127),Z811⟩,⟨(R Z1074 u117 117),(R u34 Z2128 34),Z3680,(R Z1074 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u18 Z1083 18),(R u98 Z2151 98),Z3697⟩,⟨(R Z348 u103 103),(R u18 Z1299 18),(R (R (R Z2482 u108 108) u111 111) u128 128),(R Z3923 u76 76)⟩,⟨Z656,Z1516,(R u59 Z2928 59),Z4035⟩,⟨Z819,(R u98 Z1838 98),Z3321,Z819⟩⟩,⟨⟨(R u65 Z126 65),Z1167,(R (R Z2302 u47 47) u61 61),Z3765⟩,⟨(R u1 Z426 1),Z1355,(R u115 Z2623 115),Z3947⟩,⟨Z695,Z1541,(R Z2964 u123 123),Z4064⟩,⟨(R u82 Z901 82),(R u98 Z1937 98),Z3447,(R u82 Z901 82)⟩⟩,⟨⟨(R u65 Z231 65),Z1216,Z2343,Z3850⟩,⟨(R Z536 u43 43),Z1411,(R u124 (R u115 Z2682 115) 124),Z3973⟩,⟨(R (R Z773 u95 95) u111 111),(R (R Z1654 u95 95) u128 128),(R u124 Z3112 124),(R Z4129 u56 56)⟩,⟨(R u115 Z962 115),(R u39 Z2016 39),Z3525,(R u115 Z962 115)⟩⟩,⟨⟨Z300,Z1235,Z2374,Z3897⟩,⟨Z630,Z1490,(R Z2801 u117 117),(R Z4009 u56 56)⟩,⟨Z790,(R u98 Z1739 98),(R (R Z3200 u61 61) u64 64),Z790⟩,⟨(R u82 Z1012 82),(R u107 Z2091 107),Z3617,(R u82 Z1012 82)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u82 Z1107 82),(R Z2166 u108 108),Z3733⟩,⟨Z378,(R u18 Z1306 18),(R (R Z2487 u108 108) u128 128),(R Z3930 u76 76)⟩,⟨Z660,Z1527,Z2945,Z4042⟩,⟨(R Z826 u76 76),(R u53 (R u39 Z1866 39) 53),Z3328,(R Z826 u76 76)⟩⟩,⟨⟨(R u65 Z130 65),(R Z1180 u95 95),(R Z2326 u111 111),Z3801⟩,⟨(R u65 Z443 65),Z1369,(R u115 Z2632 115),(R Z3957 u56 56)⟩,⟨Z718,Z1547,(R Z2991 u60 60),Z4071⟩,⟨(R u82 Z907 82),(R u98 Z1944 98),Z3462,(R u82 Z907 82)⟩⟩,⟨⟨(R u65 Z238 65),Z1223,Z2357,Z3857⟩,⟨Z555,(R u124 Z1429 124),(R (R (R u53 Z2721 53) u55 55) u61 61),Z3980⟩,⟨Z777,(R Z1658 u128 128),(R u124 (R (R Z3121 u108 108) u123 123) 124),(R Z4137 u56 56)⟩,⟨(R u18 Z971 18),Z2053,Z3542,(R u18 Z971 18)⟩⟩,⟨⟨(R u39 Z310 39),Z1265,Z2378,Z3903⟩,⟨Z634,(R Z1495 u95 95),(R u127 Z2841 127),Z4016⟩,⟨Z794,(R (R Z1770 u43 43) u51 51),Z3222,Z794⟩,⟨(R u53 Z1038 53),(R u107 Z2102 107),Z3632,(R u53 Z1038 53)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u82 Z1115 82),(R (R (R (R u107 Z2221 107) u108 108) u111 111) u123 123),Z3741⟩,⟨Z401,(R u82 Z1325 82),(R u34 (R u18 Z2551 18) 34),(R Z3937 u76 76)⟩,⟨Z666,Z1532,Z2955,Z4049⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R (R Z1901 u97 97) u103 103) u117 117),Z3351,(R u18 (R u1 Z836 1) 18)⟩⟩,⟨⟨(R (R Z191 u66 66) u76 76),Z1187,Z2331,Z3809⟩,⟨(R u65 Z450 65),(R (R Z1389 u95 95) u123 123),(R (R u115 Z2642 115) u123 123),Z3962⟩,⟨Z724,Z1606,Z2997,Z4078⟩,⟨(R u82 (R Z916 u66 66) 82),Z1955,Z3467,(R u82 (R Z916 u66 66) 82)⟩⟩,⟨⟨Z275,Z1227,Z2362,Z3873⟩,⟨(R Z559 u76 76),Z1447,Z2753,Z3984⟩,⟨Z782,(R u34 (R u1 Z1669 1) 34),(R u127 Z3154 127),(R Z4146 u56 56)⟩,⟨(R u82 Z997 82),Z2057,Z3591,(R u82 Z997 82)⟩⟩,⟨⟨(R u39 Z320 39),Z1277,Z2435,Z3910⟩,⟨Z646,Z1500,(R Z2907 u128 128),Z4024⟩,⟨Z805,Z1799,(R Z3226 u128 128),Z805⟩,⟨Z1057,(R Z2115 u97 97),Z3641,Z1057⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z1153 u31 31) u55 55),Z2276,Z3761⟩,⟨Z406,Z1341,(R u98 (R u82 Z2583 82) 98),Z3943⟩,⟨Z670,Z1536,(R Z2959 u123 123),Z4056⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1917 34),Z3434,(R u82 (R u65 Z862 65) 82)⟩⟩,⟨⟨(R u1 Z212 1),Z1212,Z2338,Z3830⟩,⟨Z512,Z1394,(R u124 (R u115 Z2678 115) 124),Z3966⟩,⟨(R (R Z750 u31 31) u47 47),(R (R Z1629 u31 31) u64 64),(R u124 Z3007 124),Z4097⟩,⟨(R u115 Z950 115),(R (R (R u39 Z1983 39) u47 47) u55 55),Z3495,(R u115 Z950 115)⟩⟩,⟨⟨Z287,Z1231,Z2368,Z3879⟩,⟨Z621,(R (R Z1471 u31 31) u61 61),Z2794,Z3991⟩,⟨Z786,(R u34 (R Z1729 u2 2) 34),(R Z3175 u117 117),(R Z4164 u56 56)⟩,⟨(R u82 Z1007 82),Z2064,Z3602,(R u82 Z1007 82)⟩⟩,⟨⟨Z332,Z1286,(R (R Z2458 u47 47) u64 64),(R Z3918 u76 76)⟩,⟨Z651,Z1504,Z2912,(R Z4030 u56 56)⟩,⟨Z812,(R u34 Z1810 34),(R (R u127 (R (R (R Z3263 u95 95) u111 111) u123 123) 127) u128 128),Z812⟩,⟨Z1076,(R u34 Z2131 34),Z3682,Z1076⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
