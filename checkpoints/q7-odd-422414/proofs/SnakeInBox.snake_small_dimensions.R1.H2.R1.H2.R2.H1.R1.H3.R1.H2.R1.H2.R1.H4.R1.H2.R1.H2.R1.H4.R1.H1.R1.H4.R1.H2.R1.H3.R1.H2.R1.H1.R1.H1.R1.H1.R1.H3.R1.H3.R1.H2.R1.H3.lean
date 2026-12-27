import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s2546965 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 133052584837166) (lf 90119) (lf 90119)) (lf 3288719401) (lf 120410953375891) (lf 2072701)) (node (node (lf 114910844690577) (lf 138553095848026) (lf 114910844690577) (lf 114910844690577)) (lf 101167352135830) (lf 12765570287955625000986) (lf 3424567)) (node (lf 1286173) (lf 1679561) (lf 1612345298024710182) (lf 3342701)) (node (lf 6715398561535624495238) (lf 14027432139) (lf 132507057856689) (lf 13825064984))) (node (node (node (lf 2617434119) (lf 1523779) (lf 2617434119) (lf 2617434119)) (lf 1080961229026328744) (lf 14832804051) (lf 210015311609918)) (node (node (lf 14161436819) (lf 136354877866086) (lf 14161436819) (lf 14161436819)) (lf 136901614297257) (lf 68725718605853) (lf 3293509)) (node (lf 1310870) (lf 118211393167559) (lf 62129453998121) (lf 3252619)) (node (lf 11879653513) (lf 12322848423038629232654) (lf 16443662547) (lf 10469531676))) (node (node (node (lf 2885902347) (lf 1876035) (lf 2885902347) (lf 2885902347)) (lf 133602945163411) (lf 52232641372183) (lf 3482023)) (node (lf 47832446984199) (lf 4094009373) (lf 6376087631) (lf 3408215)) (node (lf 1368227) (lf 7047028745) (lf 9150666052578913616040) (lf 3383707)) (node (lf 4094009387) (lf 14027448525) (lf 136905641320661) (lf 1523747))) (node (node (node (lf 774704907479523466) (lf 119861129461846) (lf 774704907479523466) (lf 774704907479523466)) (lf 12685058197) (lf 66526426882121) (lf 3260711)) (node (lf 84628054252200188107194376) (lf 4094107681) (lf 126459139874978) (lf 3408231)) (node (lf 30239724216359) (lf 99739700883462732043010058) (lf 110016824881924623227781164) (lf 119856431841296)) (node (lf 26941189349415) (lf 50033618231379) (lf 13872528070709319761976) (lf 16241680498)))) (node (node (node (node (lf 9518817198302440800262) (lf 12214362166) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 62125695688721) (lf 1089988771796639890) (lf 14020102025498824900668)) (node (node (lf 936845490254913676) (lf 1876074) (lf 936845490254913676) (lf 936845490254913676)) (lf 3825655861) (lf 121510733439131) (lf 3277117)) (node (lf 85837127663781805736280076) (lf 1876173) (lf 127558852821158) (lf 3441009)) (node (lf 1384489) (lf 14832771277) (lf 132506990739632) (lf 1875992))) (node (node (node (lf 11208417415) (lf 1523813) (lf 11208417415) (lf 11208417415)) (lf 1466419) (lf 16443449557) (lf 8658034801)) (node (node (lf 46731190542357) (lf 16643981418) (lf 46731190542357) (lf 46731190542357)) (lf 136351858458792) (lf 14832853197) (lf 3260747)) (node (lf 2214830105) (lf 127008023109831) (lf 136905372803303) (lf 3449251)) (node (lf 1400875) (lf 13960339658) (lf 1099011914909499570) (lf 10469810204))) (node (node (node (lf 11476770955) (lf 16241279043) (lf 11476770955) (lf 11476770955)) (lf 1482805) (lf 12617996333166656798742) (lf 3424537)) (node (lf 12282159239) (lf 103916399665309) (lf 14832771233) (lf 3539287)) (node (lf 10773348927599370633250) (lf 13490512009) (lf 1630362445917470762) (lf 3506559)) (node (lf 7315365933) (lf 16174948559) (lf 136905641074869) (lf 14362001443))) (node (node (node (lf 43431850270731) (lf 14362165334) (lf 43431850270731) (lf 43431850270731)) (lf 31339772796967) (lf 66526426767385) (lf 3309867)) (node (lf 1270030489893355530) (lf 11806492702015303909424) (lf 860261) (lf 3539303)) (node (lf 56628540203047) (lf 120410416439435) (lf 1135039063399366828) (lf 9664544784)) (node (lf 11142112670088899674150) (lf 50033618214931) (lf 136904835801273) (lf 16912769148)))) (node (node (node (node (lf 1204363) (lf 12214640694) (lf 1204363) (lf 1204363)) (lf 7583703081) (lf 5973385299) (lf 16980549853)) (node (node (lf 3422773267) (lf 16242221170) (lf 3422773267) (lf 3422773267)) (lf 66524279136281) (lf 14698569931) (lf 3440961)) (node (lf 6936696433977169445004) (lf 47834058006599) (lf 1908841) (lf 3359091)) (node (lf 7046832169) (lf 14832738445) (lf 1990771) (lf 16241279000))) (node (node (node (lf 13745036271623) (lf 16107651184) (lf 13745036271623) (lf 13745036271623)) (lf 11289650596080848748562) (lf 9003002018649834406036) (lf 3187075)) (node (node (lf 116560313360530) (lf 138554572243056) (lf 116560313360530) (lf 116560313360530)) (lf 102816351084699) (lf 14832803997) (lf 3457359)) (node (lf 1319069) (lf 963883583378350214) (lf 136904835915945) (lf 3219847)) (node (lf 102816082665643) (lf 62127843434573) (lf 66528306159669) (lf 131951865233436))) (node (node (node (lf 13624500363) (lf 119860592590926) (lf 13624500363) (lf 13624500363)) (lf 7852204085) (lf 118211661586583) (lf 3522845)) (node (lf 963870385950048390) (lf 1135011022429913244) (lf 14765719712) (lf 3473755)) (node (lf 1417385) (lf 15638143177) (lf 68727060930667) (lf 9663963152)) (node (lf 12684992683) (lf 14027432081) (lf 9298276040562678857908) (lf 1876131))) (node (node (node (lf 44531361898509) (lf 138552827412566) (lf 44531361898509) (lf 44531361898509)) (lf 11437260579666835849238) (lf 16711885015) (lf 3506479)) (node (lf 14698127515) (lf 11806492700915523780640) (lf 1908965) (lf 3342697)) (node (lf 100617059377319) (lf 119860593516682) (lf 62129722695761) (lf 138548129792016)) (node (lf 97318524510375) (lf 102158438002440724053245970) (lf 136904768684216) (lf 113261375242286)))) (node (node (node (node (lf 1105927) (lf 131953610063926) (lf 1105927) (lf 1105927)) (lf 132503030849681) (lf 7852499029) (lf 1139544861982818492)) (node (node (lf 12013723795) (lf 16913309820) (lf 12013723795) (lf 12013723795)) (lf 8120639529) (lf 1810525) (lf 3178821)) (node (lf 8117414157133615890572) (lf 56630151012359) (lf 66527500755017) (lf 3506547)) (node (lf 12416524455) (lf 43435743043599) (lf 1666395641519816754) (lf 10940022812))) (node (node (node (lf 1138699) (lf 13825065027) (lf 1138699) (lf 1138699)) (lf 133602945179827) (lf 52232775720983) (lf 3293443)) (node (lf 30238247673863) (lf 846779546229620890) (lf 139103053717661) (lf 3162451)) (node (lf 319523) (lf 5973286983) (lf 9150666052579048063176) (lf 3441021)) (node (lf 837765199746654370) (lf 62127843434513) (lf 68727597867061) (lf 11677319203))) (node (node (node (lf 42333143965709) (lf 131955220676686) (lf 42333143965709) (lf 42333143965709)) (lf 12685058227) (lf 118211594469526) (lf 3309861)) (node (lf 48929945329673) (lf 516143) (lf 1859683) (lf 3514795)) (node (lf 1876141) (lf 50033081294923) (lf 68726792478765) (lf 12483428368)) (node (lf 15906250925) (lf 132505178546321) (lf 66527500640313) (lf 1335402))) (node (node (node (lf 82209907429036952849072140) (lf 14630600794) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 101717107859607) (lf 1117012018962530504) (lf 3277107)) (node (lf 12550627467) (lf 811075) (lf 57731273252903) (lf 3457387)) (node (lf 100617059360903) (lf 6241787981) (lf 13577380161132188991536) (lf 11677319192)) (node (lf 11812593830) (lf 118211795902611) (lf 1990875) (lf 15369355310))))) (node (node (node (node (node (lf 548871) (lf 136351119769646) (lf 548871) (lf 548871)) (lf 62125695688745) (lf 133605092909203) (lf 68727329366109)) (node (node (lf 792721505079361672) (lf 15435874405) (lf 792721505079361672) (lf 792721505079361672)) (lf 101167352037526) (lf 12765570287955624935450) (lf 3473719)) (node (lf 51129505521691) (lf 1745097) (lf 128108608643271) (lf 3285391)) (node (lf 8486285992611741450374) (lf 14832738507) (lf 132507057660081) (lf 14362001432))) (node (node (node (lf 4765048839) (lf 13825949774) (lf 4765048839) (lf 4765048839)) (lf 1080961229026328720) (lf 16443416787) (lf 8658067577)) (node (node (lf 7748434236364146507923) (lf 138553901154406) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 101717040857256) (lf 68725718556701) (lf 3342661)) (node (lf 1261718) (lf 127007486189767) (lf 108807456308923179341512744) (lf 3375481)) (node (lf 15637815465) (lf 114912858300615) (lf 16309313747) (lf 113260167282716))) (node (node (node (lf 5033385995) (lf 15435874371) (lf 5033385995) (lf 5033385995)) (lf 6863008549520194945170) (lf 12617996333166656897094) (lf 3547567)) (node (lf 12282159251) (lf 8389107757) (lf 6376054863) (lf 3424599)) (node (lf 1400995) (lf 14027399367) (lf 59930565173323) (lf 3408255)) (node (lf 7315234859) (lf 132505178595533) (lf 136905641320629) (lf 1523875))) (node (node (node (lf 918828892453707914) (lf 14362124374) (lf 918828892453707914) (lf 918828892453707914)) (lf 16443220149) (lf 48934106505241) (lf 3326247)) (node (lf 1269787) (lf 4094042145) (lf 133056209641634) (lf 3424615)) (node (lf 56628003282983) (lf 120410416455883) (lf 139104396091597) (lf 9664503824)) (node (lf 26941189349391) (lf 63228026200147) (lf 136905641238745) (lf 16643981347)))) (node (node (node (node (lf 1138823) (lf 113261912113206) (lf 1138823) (lf 1138823)) (lf 3288702993) (lf 1089990970819895442) (lf 14020102025498824769596)) (node (node (lf 936845490254913672) (lf 16107044965) (lf 936845490254913672) (lf 936845490254913672)) (lf 3825655849) (lf 14832853195) (lf 3350935)) (node (lf 85837127663781805736230924) (lf 1876181) (lf 1044962122311188646) (lf 3457393)) (node (lf 3825541159) (lf 15906513101) (lf 132506990543024) (lf 15435874328))) (node (node (node (lf 13355901063) (lf 1876154) (lf 13355901063) (lf 13355901063)) (lf 63225610018867) (lf 16443482325) (lf 1056889)) (node (node (lf 99516339626131) (lf 16912449642) (lf 99516339626131) (lf 99516339626131)) (lf 12685107379) (lf 16980353243) (lf 3359055)) (node (lf 2214830097) (lf 118211393151111) (lf 132506789404873) (lf 3473785)) (node (lf 58827026571307) (lf 13960339654) (lf 2007157) (lf 15369207836))) (node (node (node (lf 13624254603) (lf 16643981379) (lf 13624254603) (lf 13624254603)) (lf 4094074931) (lf 12617996332616565440534) (lf 3522841)) (node (lf 14429642887) (lf 103916399599773) (lf 14564335777) (lf 3359067)) (node (lf 1384611) (lf 14564335817) (lf 1630362445917274154) (lf 3539327)) (node (lf 7315234829) (lf 14027448465) (lf 9298276040563618513108) (lf 14362632278))) (node (node (node (lf 25839664226311) (lf 131955757547606) (lf 25839664226311) (lf 25839664226311)) (lf 30239992635415) (lf 14564384981) (lf 3391789)) (node (lf 10537361555) (lf 11806492702015303909408) (lf 893029) (lf 3211625)) (node (lf 56628003266567) (lf 119860593524939) (lf 1080994217999302828) (lf 131951059927056)) (node (lf 11142112670088899674126) (lf 63227757748243) (lf 136905574121688) (lf 100067235512366)))) (node (node (node (node (lf 1335435) (lf 15369420854) (lf 1335435) (lf 1335435)) (lf 7583703057) (lf 6241820755) (lf 16980484317)) (node (node (lf 5570453523) (lf 16643981413) (lf 5570453523) (lf 5570453523)) (lf 3825639449) (lf 14698569883) (lf 3473729)) (node (lf 8117288054694580748428) (lf 56630151028807) (lf 66528037642343) (lf 3391859)) (node (lf 7046897705) (lf 15906480269) (lf 64329148555347) (lf 16643981336))) (node (node (node (lf 22541666230281) (lf 16241868914) (lf 22541666230281) (lf 22541666230281)) (lf 11289920812058490978322) (lf 1761367) (lf 3227907)) (node (node (lf 1237015) (lf 136355683172466) (lf 1237015) (lf 1237015)) (lf 12550824107) (lf 16980353229) (lf 3490127)) (node (lf 1319057) (lf 1035941177416278150) (lf 136905372803273) (lf 3375485)) (node (lf 96218878664843) (lf 44535523155985) (lf 68727329415253) (lf 133051376877596))) (node (node (node (lf 909820593553113227) (lf 15369617486) (lf 909820593553113227) (lf 909820593553113227)) (lf 7852171285) (lf 118761685926086) (lf 3178789)) (node (lf 48929945346069) (lf 1135011022429847708) (lf 14765654176) (lf 3490139)) (node (lf 1482921) (lf 14564270217) (lf 62129722712141) (lf 10939924496)) (node (lf 15906218155) (lf 132505178579089) (lf 2039929) (lf 15435874339))) (node (node (node (lf 44532435656719) (lf 14630559834) (lf 44532435656719) (lf 44532435656719)) (lf 11437260579116744491030) (lf 136903762043081) (lf 3522863)) (node (lf 102814874558603) (lf 581699) (lf 1941733) (lf 3359083)) (node (lf 127005338443943) (lf 1679437) (lf 62129722695729) (lf 10469212184)) (node (lf 96768768688294) (lf 102158438020455122562727954) (lf 2072819) (lf 117659421818926)))) (node (node (node (node (lf 1543626759) (lf 133053121708086) (lf 1543626759) (lf 1543626759)) (lf 132503030833297) (lf 7852433429) (lf 1056863)) (node (node (lf 14161207443) (lf 15435907174) (lf 14161207443) (lf 14161207443)) (lf 8120639513) (lf 68725718605909) (lf 3195205)) (node (lf 10805797015) (lf 56630687883271) (lf 66527500754985) (lf 3277173)) (node (lf 11342766217) (lf 12322848423588720623686) (lf 1666395641519685682) (lf 95667980976156))) (node (node (node (lf 1812062219) (lf 14362001475) (lf 1812062219) (lf 1812062219)) (lf 102816485367955) (lf 52232641470535) (lf 3326211)) (node (lf 47830433718279) (lf 1548349) (lf 139103053652125) (lf 3277139)) (node (lf 352291) (lf 7047028807) (lf 9150666052579048063144) (lf 3473789)) (node (lf 783720904639398026) (lf 62127843418129) (lf 112434528969722038816768052) (lf 11678277678))) (node (node (node (lf 95117487743115) (lf 133054732320846) (lf 95117487743115) (lf 95117487743115)) (lf 16443154611) (lf 1777753) (lf 3326245)) (node (lf 84626873552489231146975240) (lf 4228309039) (lf 63229100089443) (lf 3162467)) (node (lf 1876149) (lf 58829174317131) (lf 68727060930637) (lf 9664225296)) (node (lf 15906349229) (lf 16174948497) (lf 13872528070710125199448) (lf 16107044899))) (node (node (node (lf 82209907429036952849072136) (lf 131956025983066) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 100617327796375) (lf 1794139) (lf 3309875)) (node (lf 14698111115) (lf 598083) (lf 1612345848116297798) (lf 3539307)) (node (lf 127005875364007) (lf 7315529805) (lf 13577380161132188794928) (lf 12214255640)) (node (lf 11745444006) (lf 133605361361107) (lf 1990843) (lf 126455514972206))))) (node (node (node (node (node (lf 548875) (lf 138550143057966) (lf 548875) (lf 548875)) (lf 3288719377) (lf 1089990970954121427) (lf 68726792364093)) (node (node (lf 936836693155217544) (lf 15436914790) (lf 936836693155217544) (lf 936836693155217544)) (lf 100617260679318) (lf 12765570287405265141786) (lf 3506487)) (node (lf 51129237020685) (lf 1876169) (lf 128108608413863) (lf 3375473)) (node (lf 8486322021408760414342) (lf 15906480331) (lf 132506789224625) (lf 14630469656))) (node (node (node (lf 11208302727) (lf 14362820694) (lf 11208302727) (lf 11208302727)) (lf 1080961229026295952) (lf 14295916693) (lf 8658067569)) (node (node (lf 15944596496403) (lf 16107044970) (lf 15944596496403) (lf 15944596496403)) (lf 136351858475188) (lf 68725718491165) (lf 3211591)) (node (lf 1318945) (lf 113812943986823) (lf 108807751456828358694338600) (lf 3408249)) (node (lf 15637881001) (lf 114363102478534) (lf 16309313715) (lf 117658213859356))) (node (node (node (lf 5033517067) (lf 868419) (lf 5033517067) (lf 5033517067)) (lf 8929043885775664726162) (lf 12617996333166656897046) (lf 3383707)) (node (lf 14429642899) (lf 8389107741) (lf 14832836817) (lf 3473751)) (node (lf 1466531) (lf 14564270279) (lf 59930564976683) (lf 3441023)) (node (lf 4094042157) (lf 14027448521) (lf 139104933028053) (lf 548899))) (node (node (node (lf 918828892453732493) (lf 15369683030) (lf 918828892453732493) (lf 918828892453732493)) (lf 9002857885867424759956) (lf 66526426882073) (lf 3162411)) (node (lf 50029725442067) (lf 3825606689) (lf 1876069) (lf 3457383)) (node (lf 56628540153895) (lf 113813212455051) (lf 139104396091565) (lf 15369109520)) (node (lf 26941189316623) (lf 63227623530515) (lf 136905641238713) (lf 16644333688)))) (node (node (node (node (lf 1204359) (lf 117659958689846) (lf 1204359) (lf 1204359)) (lf 7583703085) (lf 1089990970954113170) (lf 14020102025498287898684)) (node (node (lf 1204243) (lf 16108003440) (lf 1204243) (lf 1204243)) (lf 3825655833) (lf 121510733373595) (lf 3375425)) (node (lf 88521223397517) (lf 125358554317000) (lf 127558852591782) (lf 3482023)) (node (lf 7046766631) (lf 14027432077) (lf 132506722107568) (lf 868376))) (node (node (node (lf 13356032135) (lf 15436562534) (lf 13356032135) (lf 13356032135)) (lf 63225475784723) (lf 14832803989) (lf 1056881)) (node (node (lf 98966516703378) (lf 133057014022256) (lf 98966516703378) (lf 98966516703378)) (lf 12685107371) (lf 14832853149) (lf 3408207)) (node (lf 2214797329) (lf 127007486173319) (lf 132506789404841) (lf 3539321)) (node (lf 58827026554891) (lf 13893189830) (lf 68727597867123) (lf 126454307012636))) (node (node (node (lf 11476885643) (lf 16912449603) (lf 11476885643) (lf 11476885643)) (lf 7852171315) (lf 119311441748119) (lf 3244315)) (node (lf 14429905047) (lf 139100905906333) (lf 14765719760) (lf 3391835)) (node (lf 1417379) (lf 15638077641) (lf 1630361895557480490) (lf 9663873040)) (node (lf 90673421238059478307651596) (lf 132505178595473) (lf 9150688575524852891828) (lf 14630469667))) (node (node (node (lf 43431850270727) (lf 133055269191766) (lf 43431850270727) (lf 43431850270727)) (lf 11437260579666835947558) (lf 136903762043093) (lf 3359023)) (node (lf 10537361547) (lf 11806492702015303843872) (lf 958565) (lf 3228009)) (node (lf 56628540137479) (lf 113263389532298) (lf 1135037413527748780) (lf 133050571571216)) (node (lf 11142112670088899641358) (lf 63228026183699) (lf 136905574121656) (lf 12483674158)))) (node (node (node (node (lf 1335443) (lf 126456051843126) (lf 1335443) (lf 1335443)) (lf 132503030849709) (lf 7852433491) (lf 139104664527069)) (node (node (lf 10134659219) (lf 16644874360) (lf 10134659219) (lf 10134659219)) (lf 8120639541) (lf 14698504347) (lf 3522881)) (node (lf 8117414157133615939724) (lf 56630687948871) (lf 62129454243913) (lf 3424627)) (node (lf 7046766601) (lf 8707854109071898132620) (lf 64329148424243) (lf 16912449560))) (node (node (node (lf 40133852274697) (lf 16644522104) (lf 40133852274697) (lf 40133852274697)) (lf 102816619602099) (lf 52232775721043) (lf 3260675)) (node (node (lf 30238247673875) (lf 138554706460786) (lf 30238247673875) (lf 30238247673875)) (lf 12550824091) (lf 14832738461) (lf 3539279)) (node (lf 10805813393) (lf 1035945575462789254) (lf 136905372803241) (lf 3391869)) (node (lf 102815948431499) (lf 62127843434569) (lf 68727329415221) (lf 136349911810076))) (node (node (node (lf 15944059559947) (lf 126457662455886) (lf 15944059559947) (lf 15944059559947)) (lf 93091568025198314593337364) (lf 118761685926038) (lf 3195173)) (node (lf 48930482233367) (lf 1135011022027194524) (lf 14497218720) (lf 3539291)) (node (lf 1876137) (lf 15638012041) (lf 62129722712109) (lf 95667175669776)) (node (lf 12685025453) (lf 16174948553) (lf 66528306077785) (lf 15436374118))) (node (node (node (lf 44533509398543) (lf 15369715802) (lf 44533509398543) (lf 44533509398543)) (lf 101717107957927) (lf 16711885013) (lf 3162419)) (node (lf 12550627475) (lf 614467) (lf 2007269) (lf 3391851)) (node (lf 100616656707719) (lf 6241755211) (lf 62129722499121) (lf 286744)) (node (lf 96768768688294) (lf 120410953392339) (lf 2072795) (lf 119858445107246)))) (node (node (node (node (lf 2617368583) (lf 136351656640566) (lf 2617368583) (lf 2617368583)) (lf 132503030800529) (lf 102762974726248130400632852) (lf 1056831)) (node (node (lf 12013756563) (lf 131956831289446) (lf 12013756563) (lf 12013756563)) (lf 66524279021593) (lf 51133398294557) (lf 3227973)) (node (lf 10738679958) (lf 98530627489893313900199942) (lf 66528037642313) (lf 3309941)) (node (lf 15637749927) (lf 12322848423588720623630) (lf 1666395090623021106) (lf 100066027552796))) (node (node (node (lf 2885804043) (lf 14630469699) (lf 2885804043) (lf 2885804043)) (lf 102816619585683) (lf 52232641470487) (lf 3350935)) (node (lf 47832447000599) (lf 4094074909) (lf 9298154428528259072156) (lf 3391829)) (node (lf 417827) (lf 5973352521) (lf 8855486620552901755048) (lf 3539325)) (node (lf 837764100167843978) (lf 62127843385361) (lf 112434676557187076642734132) (lf 12214255651))) (node (node (node (lf 95118293049483) (lf 136353267253326) (lf 95118293049483) (lf 95118293049483)) (lf 12685090997) (lf 66526426882133) (lf 3162407)) (node (lf 84628054252200188107210772) (lf 4228358201) (lf 106993846205060452603936802) (lf 3309923)) (node (lf 1026919682631073954) (lf 58829979639883) (lf 68727060930605) (lf 113259361976336)) (node (lf 8707709976289488486540) (lf 8855378520966094717072) (lf 13872528070710125199416) (lf 16107462768))) (node (node (node (lf 82209907429036952849055752) (lf 133055537627226) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 828762948696850582) (lf 52233044189259) (lf 3391797)) (node (lf 14698373275) (lf 630857) (lf 1612345848116297766) (lf 3178861)) (node (lf 127005338427527) (lf 7315628109) (lf 13577380161131920359472) (lf 1523736)) (node (lf 1450033) (lf 133604958691475) (lf 1794235) (lf 11677810734))))) (node (node (node (node (node (lf 548883) (lf 12483739702) (lf 548883) (lf 548883)) (lf 7583703087) (lf 981902380739747986) (lf 14020102025498824900700)) (node (node (lf 936845489248239752) (lf 868453) (lf 936845489248239752) (lf 936845489248239752)) (lf 1515577) (lf 14832853203) (lf 3522871)) (node (lf 85837127663781805736280084) (lf 1745101) (lf 127558852821190) (lf 3408241)) (node (lf 8486322024707295297670) (lf 13758980237) (lf 132506990739664) (lf 827416))) (node (node (node (lf 13355786375) (lf 14631256154) (lf 13355786375) (lf 13355786375)) (lf 1080961228892078224) (lf 14832836821) (lf 1056893)) (node (node (lf 29139004497941) (lf 16241279082) (lf 29139004497941) (lf 29139004497941)) (lf 136351858475176) (lf 14832853205) (lf 3342663)) (node (lf 18143888220177) (lf 127008023060679) (lf 108807751488355205353373736) (lf 3424633)) (node (lf 15637749897) (lf 114363102478534) (lf 16309182643) (lf 119857237147676))) (node (node (node (lf 10403029131) (lf 16107044931) (lf 10403029131) (lf 10403029131)) (lf 8929061900174174208146) (lf 12617969311018801217558) (lf 3457297)) (node (lf 118209782145171) (lf 11658900734476825231388) (lf 14832836769) (lf 3490135)) (node (lf 1859747) (lf 15638012103) (lf 1630362445917470794) (lf 3473791)) (node (lf 7315267629) (lf 132505178595529) (lf 139104933028021) (lf 13825761358))) (node (node (node (lf 25839664226315) (lf 126458199326806) (lf 25839664226315) (lf 25839664226315)) (lf 1499191) (lf 66526426865689) (lf 3244331)) (node (lf 50029725442059) (lf 11806195463340117327904) (lf 827491) (lf 3506535)) (node (lf 30239724199943) (lf 120410282221707) (lf 132507057627309) (lf 126453501706256)) (node (lf 25841409253391) (lf 63228026216531) (lf 136905641107641) (lf 16912449571)))) (node (node (node (node (lf 1335431) (lf 119858981978166) (lf 1335431) (lf 1335431)) (lf 3288670225) (lf 1744981) (lf 16980549869)) (node (node (lf 3422740499) (lf 16241279077) (lf 3422740499) (lf 3422740499)) (lf 8120639543) (lf 14832853147) (lf 3408193)) (node (lf 121506840682651) (lf 1630279) (lf 127008761233574) (lf 3539313)) (node (lf 3825606697) (lf 15906611405) (lf 1085497268139327664) (lf 16107044888))) (node (node (node (lf 891803995751907463) (lf 1523818) (lf 891803995751907463) (lf 891803995751907463)) (lf 63225610002451) (lf 16443416725) (lf 3162371)) (node (node (lf 116558702747794) (lf 136355548954736) (lf 116558702747794) (lf 116558702747794)) (lf 12685107355) (lf 16980353237) (lf 3440975)) (node (lf 10805813393) (lf 127008023044231) (lf 136904835915977) (lf 3187075)) (node (lf 10994466657705893576714) (lf 1712209) (lf 66528306159701) (lf 10469851164))) (node (node (node (lf 13624369291) (lf 117661569302606) (lf 13624369291) (lf 13624369291)) (lf 4094107701) (lf 119311441649815) (lf 3391773)) (node (lf 118209782145159) (lf 851282596235411612) (lf 120960776274080) (lf 3440987)) (node (lf 1482915) (lf 14027399305) (lf 1941613) (lf 85771570872336)) (node (lf 11879686315) (lf 16174948557) (lf 9298262528114529304756) (lf 14631067738))) (node (node (node (lf 43433863553039) (lf 136353804124246) (lf 43433863553039) (lf 43433863553039)) (lf 11437260579666835947542) (lf 14564384969) (lf 3457327)) (node (lf 12550643867) (lf 11806492702015035408416) (lf 1876195) (lf 3309929)) (node (lf 88858040197222780681601030) (lf 119860459298954) (lf 1974385) (lf 136349106503696)) (node (lf 11142112669538808283150) (lf 102157552558725185994768402) (lf 136905573990584) (lf 11677491246)))) (node (node (node (node (lf 89070240874630) (lf 12214681654) (lf 89070240874630) (lf 89070240874630)) (lf 132503030849705) (lf 6241853525) (lf 139104664395965)) (node (node (lf 10403111059) (lf 16912449637) (lf 10403111059) (lf 10403111059)) (lf 3825541145) (lf 990912328639266970) (lf 3547567)) (node (lf 8117414155484147122316) (lf 47834057990151) (lf 62129454243881) (lf 3473779)) (node (lf 11879653543) (lf 1695823) (lf 1666395641519816786) (lf 10469269532))) (node (node (node (lf 109962438189190) (lf 16912957564) (lf 109962438189190) (lf 109962438189190)) (lf 100617462112403) (lf 52232775721031) (lf 3285391)) (node (node (lf 47830433718291) (lf 138555109113976) (lf 47830433718291) (lf 47830433718291)) (lf 12550758555) (lf 16980353181) (lf 3211601)) (node (lf 1335331) (lf 5436416071) (lf 136904835670185) (lf 3416479)) (node (lf 102816082649227) (lf 44535523123217) (lf 68727597867093) (lf 138548935098396))) (node (node (node (lf 24740957921293) (lf 13825294414) (lf 24740957921293) (lf 24740957921293)) (lf 12416622771) (lf 118761685827734) (lf 3260709)) (node (lf 48932092846103) (lf 516151) (lf 120960776274080) (lf 3318163)) (node (lf 1482925) (lf 1663051) (lf 68726792478797) (lf 100065222246416)) (node (lf 11879686285) (lf 14027399313) (lf 66528306077753) (lf 868387))) (node (node (node (lf 44531361882121) (lf 126458467762266) (lf 44531361882121) (lf 44531361882121)) (lf 101717107957911) (lf 16711885001) (lf 3195187)) (node (lf 14698111123) (lf 680003) (lf 1892455) (lf 3441003)) (node (lf 127005875314855) (lf 7315497035) (lf 13577380161132188991568) (lf 1335320)) (node (lf 11812593834) (lf 133605092925651) (lf 2072763) (lf 11677769774)))) (node (node (node (node (lf 4764852231) (lf 138550679928886) (lf 4764852231) (lf 4764852231)) (lf 797232803100295312) (lf 14564368595) (lf 778303)) (node (node (lf 14161240211) (lf 133056342933606) (lf 14161240211) (lf 14161240211)) (lf 136901614297269) (lf 51133398229021) (lf 3260741)) (node (lf 1310874) (lf 98531217821732469624815622) (lf 66528037642281) (lf 3342709)) (node (lf 12416589993) (lf 12322848423588720590862) (lf 16443662563) (lf 12483526684))) (node (node (node (lf 5033287691) (lf 827459) (lf 5033287691) (lf 5033287691)) (lf 133603213631667) (lf 47834326425623) (lf 3449251)) (node (lf 47832446984211) (lf 8389107765) (lf 6376087639) (lf 3359063)) (node (lf 811043) (lf 7047094345) (lf 9150634525732254580904) (lf 3359103)) (node (lf 1417261) (lf 12396716465226540220488) (lf 139104933028083) (lf 12215148598))) (node (node (node (lf 112710479093899) (lf 138552290541646) (lf 112710479093899) (lf 112710479093899)) (lf 16443187381) (lf 48934106603545) (lf 3211559)) (node (lf 84628054252200188107210760) (lf 4094107697) (lf 106994141352965631956762658) (lf 3359079)) (node (lf 1368103) (lf 50033081278475) (lf 62129722466349) (lf 117657408552976)) (node (lf 1433647) (lf 1728595) (lf 13872528070710125068344) (lf 16241279011))) (node (node (node (lf 97317584773261) (lf 136354072559706) (lf 97317584773261) (lf 97317584773261)) (lf 101167352135846) (lf 12765570287955625001034) (lf 3359031)) (node (lf 8043618171440365453450) (lf 11953940565911115726914) (lf 1612345848116068390) (lf 3244397)) (node (lf 127005875298439) (lf 7315496973) (lf 132507057856721) (lf 548888)) (node (lf 3288719405) (lf 133605361377491) (lf 138554707230906) (lf 131953073193006))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1d5245cc3ff08a5 0x13ea45dc213040e 0x1e3a45ec2f305f2 0xd2c18648bf8536) (w 0xeb41a183a89183 0x231645d857c9187 0x1a34463c7410dbd 0x232e3a0868c9193)) (q (w 0x1c9a34ac6430d29 0x233e34888cd8e52 0x1c2639387290e11 0x19b2468c21305dd) (w 0xb5c3f548d38e82 0x144c2ed48d585b2 0x191439f862091af 0x236e3a0872291b3))) (q (q (w 0x1c8a46ec7410e7d 0x235c27d88df918e 0x190437248e18a26 0x1c8a472c50111c7) (w 0x239e31088dd91ba 0x232c33648e991ae 0x236e46d867e8cdb 0x2302475c19d0a81)) (q (w 0x23be1d588ed8702 0x1cfc478c7410e09 0x23d6180836e91e7 0xbba47bc16903d1) (w 0x1d2431048f9840e 0x23f618783aa91f7 0x201a47fc15f0509 0x23bc1d6490185ae)))) (q (q (q (w 0x231628988c491df 0x15f2481c2d90fd9 0x4cc09049058bb2 0x19d63978674920f) (w 0x9b2484c0cd0245 0x141429f490b851e 0x97c2e8490d868e 0x16341c585888ba3)) (q (w 0x80c28f8578921f 0x244601280368407 0x244e1a1834b08ad 0x15e236fc8f10dbd) (w 0x154428985e10e12 0xf0c18649158c46 0x162248bc3430666 0x153c2a8887b042a))) (q (q (w 0x90e12b82429233 0x161a48dc5290b11 0x107c476491d8792 0x247e0bd850891db) (w 0x5a490c3c909a9 0x191439949238f96 0x249e38686b0924b 0x1aca494c3d509a9)) (q (w 0x19c633886b38db2 0x1a3a340c63f0d01 0xbb4495c7350e6e 0x24be3a086ca925b) (w 0x1cca3e7c7cf002d 0x12fc4384931925e 0x1fa400b49339102 0x1f0e3e18016926b))))) (q (q (q (q (w 0x1a8a49bc0eb01da 0x24e632d82ff0c7a 0x12bc49dc3c50619 0x24f626884d50966) (w 0x24ea49fc3290749 0x1d14310493b8952 0x12cc257830c8e8b 0x130426188609283)) (q (w 0x2516320866e9287 0xc324a3c69303da 0x12fc40749498782 0x12fc43a494b901a) (w 0x1f4400b494d90ca 0x19fa4a7c30d0fa3 0x233c2ef467f8e82 0x254e33f868c92a3))) (q (q (w 0x1ca4361495584e2 0x255e3a086be8d87 0x1efc00b49598e46 0x19bc38687468f7f) (w 0x19ca337c1ed0c42 0x1b0c35746438c86 0x256e147886e8ce7 0x1cd24aec17b0509)) (q (w 0x232c35f495f8e6e 0x258607c811e8d7f 0x195c11986370cf1 0x21943e5815c8467) (w 0x1f2e34c82fe8c6f 0x1fa644c87e902b9 0x18f60a4863d0cb5 0x115232dc0fd0245)))) (q (q (q (w 0x51414249638802 0x3d43e749658282 0x48a4b3c0fd01f2 0xb5c3df496981f2) (w 0x25b607c80f512d7 0x4724b7c9250d55 0x25ce061897181ee 0x25024bac7410d55)) (q (w 0x1cdc366497787aa 0x12044bcc6c10d9b 0xc341e784cc92f7 0x17c42e285331282) (w 0x18ac437497d8bde 0x217c1e488b092ff 0x260e2df85ea9303 0x2616435852910cd))) (q (q (w 0x13fc4c3c8e30d89 0x262e14385ee9313 0x14324c6c7290d5d 0x5ec0fd498f82f6) (w 0xea419a80511323 0xf9c43b49938756 0x232c39f4995913e 0xb1439fc62105da)) (q (w 0x265e0db81fa9197 0x26663cd82c51009 0x266e3d782c51155 0x5a36fc6df0af9) (w 0x259400b47bb8f76 0x1f1e3e3801692cb 0x11524cec1b703ed 0x5040c1499f87f2)))))) (q (q (q (q (q (w 0x16241a6853e8307 0x1b643a449a18b16 0x13c427a85ec8e93 0x269611e82809347) (w 0x269e1a583510b19 0x1bca4d4c6410e15 0x26ae39186f38e82 0xa924d6c32d0755)) (q (w 0xbba152c2a702a6 0x251c17742a7840a 0x251e30f861b040a 0xdba38ac7290e29) (w 0x26be1d583ad0702 0x87a3a0c7410e21 0x24ac17549b1833e 0x251a4dac60b1367))) (q (q (w 0x24ac30549b782d2 0x26ee3a087049373 0x1782388c9250e21 0x18fc39c49258e46) (w 0x15b231fc7270c16 0x257c392472789e6 0x26fe2ee8607137b 0x194c4e0c72f0c5d)) (q (w 0x6b44e1c1490012 0x16bc2ef49c58356 0x272639b8712938f 0x1b824e5c7410e45) (w 0xbb2389c7130e6e 0x19b417649cd858a 0x18bc004466d83d6 0xd0c19a462f8c62)))) (q (q (q (w 0x273e4af87068c63 0x166a4e8c02b0755 0x236c2f049d38b5a 0x18c41d448db84e2) (w 0x27561b48631875a 0x1e4a4ebc1cf0379 0xc324ecc28d051e 0x16b430549db878e)) (q (w 0x277e059812293bb 0x1a0a4f0c1690a01 0xa3c17746838c82 0x2796289892493c7) (w 0x1aaa4f3c5130bc1 0x190434946ab91e2 0x1c2e17786418e16 0x9ba478c4290b99))) (q (q (w 0x1be24f4c2eb12a6 0x7540fb49eb8e1a 0x65c0fb49ed83a2 0x1a0e34186e493df) (w 0x1022372c7370de9 0xf1c1d546f58846 0x160e2c1856a93e3 0x1ae24f9c54f0b0d)) (q (w 0x27d634c86b98e5e 0x217a4fbc51109f5 0x129c49d49f98b5a 0x27ee26884d51277) (w 0x1f0a4fec3c90999 0x186c46849ff81ee 0x8143b548d18c3e 0x11942f04a018ffe))))) (q (q (q (q (w 0x77c1038a009407 0x280645d8a00940b 0x18324f3c61b13cd 0x255c3824a078aa2) (w 0x282e01481229413 0x1154190846b0619 0xd141994a0d88b2 0x115a507c45908aa)) (q (w 0x15ea508c46f0642 0x1ca43714a138aa2 0x60c0cc8280942b 0x286619483ac942f) (w 0x116250dc4a90619 0xc3250ec029005a 0x244c22a8a1f884e 0x55c11349138712))) (q (q (w 0x23b647684569443 0x161c2c581a30a7d 0x11ac237830c9447 0x289e1958458944b) (w 0xc32514c13109a5 0x5441544a2b88ee 0x28be5128456945b 0xc32518c8df09f9)) (q (w 0x97c2e74a338842 0x286a51ac5eb0be2 0x11942ef4a37894e 0x88a51dc5ad1473) (w 0xa8a111c22502a2 0x1a0c1384225833e 0x16ac2f5468389fe 0x14442f84a3d8a22)))) (q (q (q (w 0x14f2520c287147f 0x290e2f585ef034a 0x89c0cf81a30be1 0x29160fc81fb0366) (w 0x2522523c9eb0a95 0xf241d24949878a 0x1f3c25f89229493 0x29360cc81829497)) (q (w 0x5a527ca170509 0x130443a47778eee 0x1ccc3064a5190a6 0x270434c46458c8a) (w 0xc434cc2ff0012 0x37c05480a5006a 0x13f24e0c12701ba 0x1b7e28981690dbe))) (q (q (w 0x294e42e84c110fd 0x5a36fc61b0dbd 0x13043e3414b8296 0xf541864a558f9e) (w 0x17ac27a8a3494af 0x203c260880a94b3 0x1e04260878494b7 0x13541c484d094bb)) (q (w 0x214425f884e94bf 0xcd41d34a619286 0x299628885ec94c7 0x299e43284c310a5) (w 0x29a63e384c31245 0x134249cc9390291 0x12ac535c4d30696 0x215c261886894db))))))) (q (q (q (q (q (q (w 0x1d7c261875c94df 0x1fc426187f294e3 0x21ac261885894e7 0x209425f882694eb) (w 0x219c25f887694ef 0x1fcc25f87f494f3 0x1e0c25f878494f7 0x1fac146877894fb)) (q (w 0x1544250860c94ff 0x12fc43d4a818c36 0x4cc08f4a8390d6 0x138627784e0950b) (w 0xcc2543c09b01a1 0x8fc1424a89868a 0x17ac0d285ee9517 0x9bc4a982ee951b))) (q (q (w 0x8ce119814892a7 0x177a547c2370501 0x16b446ec62111ba 0x2a4e36687429523) (w 0x37a54ac62108fe 0x1a62019c033053a 0x143214ec35906be 0x11521acc34d0686)) (q (w 0xb14175435f88e2 0x25441754a978c4e 0x4d41ee49518c56 0xc1c18184cd09a2) (w 0x15b61c7856c9533 0x191623f86450d95 0xda365c5510a8d 0x1632013c0270692)))) (q (q (q (w 0xf8434c43498a52 0x14442c643e987d2 0xa6c17785e103fa 0x28ae23a8a2a9537) (w 0x15b252bc3cf14ad 0x2a762c6858703b2 0x11fc37c870d0da1 0xca422c46f98a9a)) (q (w 0x27be4f781fa953f 0x1c62550c04f0751 0x2a8e36985970db2 0x2a960bb852d0a11) (w 0x1b1a553c1970305 0x18823a4c6210e92 0x1cdc3a14aa98e86 0x181c3a1c6210e6a))) (q (q (w 0x1a8e35182fe9557 0x1332556c4650ef1 0x15fc2f54aaf875e 0x1fac14887789563) (w 0x1b1e36c86c69567 0x15da55ac3af0735 0x47a55bc8d70e12 0x1a5c3434ab9824a)) (q (w 0x1884137874b0d0f 0x2af61d785769577 0x2afe229802b08a9 0x1c343a3c7470c41) (w 0x2b0e1e483a89583 0x128439b87350c19 0x2b1609284d28e6b 0x2b1e55f833308a5))))) (q (q (q (q (w 0xa0a564c45b08a5 0x17c2565c02d0056 0x11c45214acd8542 0x2b4623884cc959f) (w 0x9fc14080290305 0x2b562118a4295a7 0x2b5e1c7838b0999 0x1de2479c8f30c41)) (q (w 0x2ab42214ad98536 0x2b7628984fa95b7 0x17c256fc19f0505 0x2b8629885090332) (w 0x14c4571c1770a11 0x1a7634e82fe95cb 0x2b9e2bb89cf0c0d 0x141c284802d0661))) (q (q (w 0x2bae196850e95d3 0x23ae28388eb0a1d 0x2662576c5290bd5 0x2662577c4cd096a) (w 0x2bbc1c484d10262 0x2bc60ce853c95df 0xee426b81350ea9 0x1a8417f4af3875e)) (q (w 0xa6c09482ea8d43 0x14040c6852695eb 0x11c45634af789f6 0x27d64fa82fe95f3) (w 0x1ffa369c6d90da5 0x2b1a36cc7fb11d2 0x2bf65398afb88d6 0x1ffa57fc0cd11a9)))) (q (q (q (w 0x1b8a580c7fb15ba 0x2b0435846e3931a 0x15f24c6c39b0d63 0x2a4c2404ac1875e) (w 0x109c26a4a938c42 0xc541cd4b0389a6 0x2c1e1948452960b 0x13f2584c5290b0d)) (q (w 0xa6c4a84b0b82be 0x2c3e14682ee961b 0x2c461d783cb1189 0x1382488c19b1221) (w 0x51412344e1828e 0x6060a08180848f 0x172a0c3c141030d 0x13d42e645cb89ea))) (q (q (w 0x173e27a85ce8b9b 0x912271c14709c5 0x50c0dc4245828a 0x6f60a181bc8373) (w 0x6120ddc1430375 0x13c448641858282 0x174627a85d0921b 0x14ea2b5c4f30ad5)) (q (w 0x13c429c453b89e2 0x14f6278853c8a73 0x15a22a0c4f10a81 0x13c429f456989e6) (w 0x90e0a282428a7f 0x275a478c4f511e1 0x18a446b49d78286 0x148e274852291af)))))) (q (q (q (q (q (w 0xd8218fc2f3063d 0x13a4292436185ea 0x149e27485268a4b 0x16ea2dec4ed0b79) (w 0x4f411845bb89da 0x5be09c816e8463 0xfca2b0c4eb0ac1 0xbdc1f743f385ee)) (q (w 0xfc617b83f087df 0xc720d7c13b035d 0x4fc26f431d85e6 0x4fe09f84dc89bf) (w 0x80a26ec4f30b05 0x18a447042038c52 0x238616b890a8b07 0x2712485c4b11531))) (q (q (w 0xbd414e49c58276 0xfa617b83e8853b 0x232a4bec9a312f9 0x18e400448cb8c4e) (w 0x18ee31d80088c73 0x22319c6330011 0x194c0a440098c6a 0x194e32a81488c6b)) (q (w 0x52232ac6570291 0x19ac0e641498cb2 0x95633e8254839b 0xbfa32bc69b05fd) (w 0x1af420e42ff8d3e 0x18863a58620883b 0x732327c7370c9d 0x1cdc12a41cd8e6e)))) (q (q (q (w 0x107639b841c84ab 0x191a324c7290c91 0x1a5c32546478e1a 0x194634b86508c97) (w 0x197232cc72f0db5 0x1cbc332465d8e5e 0x19ae39886768ccb 0x195a329c7310ca5)) (q (w 0x1c8437646578e62 0x18ce39086328cef 0x198233ec7210d39 0x1c0c35446618e06) (w 0x2638180088d2f 0xbfa32ac7030ca9 0x1b5c31c42ff8e06 0x1a6e36b86a08c73))) (q (q (w 0x18ea331c68b0cc5 0x50400b463b8d16 0x53e0a780168283 0x5a0a3c147002d) (w 0x50c00b4137826e 0x5160a280168287 0x5a0a6c14d002d 0x1f8400b468b8faa)) (q (w 0x1a7e3ee80168d3b 0x5a350c799002d 0x1f6400b46a98fca 0x5e3a980168d7b) (w 0x572007c00f02b9 0x540ae40138026 0x57617c84de802b 0x57209fc2f9027d))))) (q (q (q (q (w 0x139c09f415d89ce 0x137e27784e2827f 0x1372271c19d1219 0x18a446244dd8716) (w 0x1b6e00589928daf 0x1a6a376c98709f5 0x1b5a22ec46108ba 0xe92381c3af07a2)) (q (w 0xd74582470d861e 0x1ab2394c7f10e43 0xf24394472f8d9a 0x14fc2c64729875e) (w 0x1cc639381d902a2 0x17ec3f647379446 0x1d4e0668ab28e97 0x512012c0250305))) (q (q (w 0x2a5a3ccc013001e 0x1b3455447d58536 0x1f761ae8a948fb3 0x24e23f0c38f0b15) (w 0x146c49c433d867a 0x26c52745198a32 0x236434647e5801a 0x2436479857a918b)) (q (w 0xe824c9c3630751 0x158c5114a958ce6 0x2ace4bc84849533 0x1b4c24180e3023d) (w 0x1fc2582c35d11f6 0x7643934b13960e 0x1d1a58ac5870b1a 0x1ff43ff86cb13d6)))) (q (q (q (w 0x2c66109857a962f 0x12843224b1b8e0a 0xf2c45d857a963b 0xb0c31e4b1f875e) (w 0x2c8e01581209643 0x2bb2592c30f11d5 0xfdc5834b278b82 0x2cae47985769653)) (q (w 0xbba596c9a90af5 0x2bcc3cd4b2f918a 0x2cc604d840695e7 0x11e2599c1d91361) (w 0x9840584b35860e 0x4740898115012a 0x986358839c8227 0x12d41e8813509a5))) (q (q (w 0x2cde4e786088d63 0x4a454b4b398af6 0xbbc46785e09677 0x161c0fe8511167b) (w 0x3c3dd4b3f8b16 0x14325a0c013002a 0x2d0e187851102be 0xa025a2c00d01fd)) (q (w 0x2a725a3c2410186 0x15444864b498a52 0x2cd659a84cc921b 0x134a5a5c475164d) (w 0x1c443034b4d8792 0x16b426d85510b2e 0x2d3e06281428e23 0x2d462cb87150d5d)))))))) (q (q (q (q (q (q (q (w 0x2d4e0368319073d 0x1ca4397c72f08fd 0x1fc41ae84c107ce 0x257c37047298792) (w 0x1544580860716ab 0x24c42404b0189b6 0x181c4b7839a9263 0x112a4b7c55106ba)) (q (w 0x23ac08e830f0166 0x12042cb80e309b2 0x2c4a5abc7f907ce 0x2c4e3fa8a7b0982) (w 0x2d662a8835d0c89 0x13ec23f86d30dcd 0x2a5a5adc35d062a 0x153c2c54b5d918a))) (q (q (w 0x2d862a887fc96bf 0x16b43fd851315ce 0x2c944b74b638ffe 0x16b43fc87fd09be) (w 0x25be3ff88011006 0x255c497874116ad 0x1c443fe4b258e66 0x1ffc2d68b008e23)) (q (w 0x114c18787fd0ff6 0x1fec38883e70fe6 0x255c56d47118ffe 0x23ac303830f0e66) (w 0xf9c3fe84df0aa2 0x200440185ad0ff2 0x181a56dc7ff0e96 0x2bfc46c4b0196c2)))) (q (q (q (w 0x1c4456d87f308aa 0x16b43ff8b010e66 0x12643a588011006 0x1fac14885dc8e23) (w 0x1fec06685130ef2 0x29ec5898afd141a 0x2c0439c88cd0e22 0x108421384990ffe)) (q (w 0x200c2d684a70fea 0x12bc402874b1002 0x181a388c7f9061a 0x288c38a854f0e72) (w 0x1ff426d87290b2e 0x200c2d687f907ce 0x2b6e3fd874b1002 0x2c542b681510a7d))) (q (q (w 0x2b1c5abc3c91446 0x109c24c8adb0fe6 0x201425387f50842 0x1c443fc830d095e) (w 0x1ccc162860a95b7 0x1fc41ae847f125e 0x16b43f983e70792 0x2d863a588010932)) (q (w 0x11fc2cb85430c0d 0x24bc3a0854392be 0x1c962d687230e4a 0x14443928aad0bb5) (w 0xf9c3fe8b61162a 0x12c43cd84990fe6 0x200c2d684a70fea 0x12bc402874b1002))))) (q (q (q (q (w 0x2ab638887f9061a 0x12642648aff1609 0x1c8c3a985dc960b 0x2c542888aff11b2) (w 0x11543f887fd160a 0x109c56d8aad160e 0x16b425387f50842 0x20143a588011006)) (q (w 0x1c443fc830d095e 0x2c4c5ab8afc8ea7 0x12bc21387110ea6 0x1fe418684a70842) (w 0x257c162860c8e23 0x12641d785770e0e 0x1a5417847538aa2 0x183445d8aad8e7a))) (q (q (w 0xa1c40289990266 0x15443a984d5024a 0x201424c87ff0ffa 0xcd41d547538f36) (w 0xdbc582c00b15b7 0x1fc45b0c3a916af 0x1ff426d872916b6 0xf9c3a98aed0ff6)) (q (w 0x12c425784990fe6 0x1d2c40084a70fea 0x1c442f585110bde 0x1fe418684270856) (w 0x15dc355839a8ea7 0x1354099875496cb 0xd745b283af0772 0x2c1c3f887fd0aa2)))) (q (q (q (w 0x14443fc87ff1486 0x2d96229830f0bd6 0x13ec50a8aff0e89 0x2bb43fd87fd09b6) (w 0x114c22a830f16ca 0x12bc40284210ea6 0x1d2c40084a70fea 0x10ac38885eb0a22)) (q (w 0x1d4e3fc830d084e 0x95c12e82b90bfd 0x46c1d482a300a2 0x31406684d50f76) (w 0x115455f8a430792 0x1d4c53d8b1315fa 0x10ac3888a8d0bde 0x109c25384af0842))) (q (q (w 0x1c463fc830d0e96 0x12841628b250c15 0x1eea3a9c8030b5a 0x1b5a57ec0c90186) (w 0x182c3fd873b1352 0x1ffc25082c50ea6 0x47a36bc8030b5a 0xbba3a9c90301de)) (q (w 0x3bc3f64ad995b2 0x2c96496860a9627 0x2d962d684a1058a 0x1f543bc4b678256) (w 0xb14305873d0d2a 0x1f5609285ad0942 0x2da62888ae90ff5 0x177a5b5c29b1521)))))) (q (q (q (q (q (w 0x1284162863f8c7e 0x18ec3784b6d8b5a 0x2db43cd4b6f8a46 0x1de4232829b0262) (w 0x194c375852296e3 0x2a5c25089b896e7 0x16b4098879b1332 0x26e614d81250c02)) (q (w 0x110c2a389eb0d89 0xf9c1ae831509b6 0x235c4d586ca96eb 0x2b1a4d5c5ad09b6) (w 0xa6c3854b7787ea 0x4cc3bc8b111176 0x187c26884cd024a 0x13043f889fd0ffe))) (q (q (w 0x2de63ea879a8e17 0x1fb25bdc0c90241 0x2dfe4028b7d8bee 0x4c43cd4b8196da) (w 0x11945c0c29b1702 0xd744c64b838ef2 0x11541878aff0ffa 0x1fc45c187f308a6)) (q (w 0x2dc42fb8804931b 0x2bfc4794b719206 0x2c1c22a87fb1622 0x27f43ff8b830fe6) (w 0x13341d784d1131a 0x2c465c184d0931b 0xd74250872f0735 0x115c3fe8805061e)))) (q (q (q (w 0x2e164818aff0bee 0x1de45c289b916fd 0x13443f881310f36 0x26341ef84cd075e) (w 0x1c444018b110fe6 0x2c024dcc74b1002 0x38c2d684a11262 0x2bfc2fb8123100a)) (q (w 0x2cbc098879b1206 0x1ffc45d87790536 0x1fcc4dc89fd0796 0x200c4c683df1622) (w 0x494266874b1002 0x1fb2498c71109a2 0x26e63fa898d8bfa 0x2cc09049319262))) (q (q (w 0x1b3c36184451623 0x2e262d68804970f 0x4740718b870909 0xc4405980b7053a) (w 0x1fdc2218445062e 0x1fc43f983e70f72 0x2e1e2fb8b88853b 0x1c8c14d89030bbe)) (q (w 0x103c14e89570e92 0x11ac3bc845b1006 0x20043fc830d1262 0x156c49c429d8e96) (w 0x1b5c4024b898aba 0x1d4c481879b0bee 0x11ac3f9874b1002 0xebc3fc830d1262))))) (q (q (q (q (w 0x134c14e83c90796 0x4b459746d78e22 0x1ffc36b82130536 0xa741e583c90eaa) (w 0x1c4426987791006 0x2e044dc429d9372 0x24c422d8779053a 0xa763a588011006)) (q (w 0x1fec19484df11d5 0x11ac3f8870b13fa 0x1d2c3fa8a7b0982 0x200c38887f9061a) (w 0xb14586429d853a 0xa764c6829c8daf 0x2ba2385cb330b0d 0x1ca43fd87538a52))) (q (q (w 0x1ca63a588010866 0x2e1457f83df08a9 0x1e6c25087290fe6 0x1ff426f88050262) (w 0x240c09985f707ba 0x1fe418684750e96 0x17ba394c7f1075e 0x2a5c30582870b56)) (q (w 0x4c43cd84a1058a 0x49446c868d0e66 0x11d426884cd0e52 0xa7438887f9061a) (w 0x266439a472996fe 0x2c7c09887070f36 0x17dc3fe88050aa2 0x23cc58f47359206)))) (q (q (q (w 0x1ffc39a87fd0aa2 0x1906320857c8e6b 0x1cd45bf48f385de 0x1334268872913fa) (w 0x1fe418684750e22 0x1422394c9b9053a 0x14a457080cd0302 0x2b1c22a8abf09be)) (q (w 0x4cc3fa83dd07ea 0x1d2c3f88a730982 0xc3423a84cd09a2 0x24b454047358ff2) (w 0x15f2496c61f058a 0x257c4d4860b147a 0x1284176868f0d26 0x24c63cd88051332))) (q (q (w 0x24c2320c64105d9 0x1fd409888bb16fa 0xebc26881250c3e 0x27f43ff84cd0796) (w 0x1ca439a898d08ea 0x1fe41868711053a 0x1f92388ca5f053b 0x2b1c20587298142)) (q (w 0x49445d8ad88e6b 0x2c6c4ba839a8fcb 0x23ac1dc8551061e 0x24c61ae87f90ffe) (w 0x2bbc305829b1559 0x12641c7858b03fa 0x16b449883cf099a 0x1ff426f88050e6a))))))) (q (q (q (q (q (q (w 0x17dc3bc87550fe6 0x240c46a813316e2 0x200c3f8829d060e 0x1c44092874b1002) (w 0x4d43f247358fea 0x18843cd86950fcb 0x7f45b247d58faa 0xe3c25a858b0f36)) (q (w 0x1f543ff83cf099a 0x1c4439a8b7f024a 0x200440187f5053a 0x2a8c23f47118e96) (w 0x176c26d8b688e6b 0x137c1ae87250e6a 0x1fc43f983e70ffa 0x1ffa392c8010b5a))) (q (q (w 0x176c5808511153a 0x1b3c49788cd0e66 0x1cd624c86010ff2 0x120c0718aff0239) (w 0x1c943fe835d0e6a 0x1fc414e84990712 0x16b4388845b0fea 0x1c96401874b1002)) (q (w 0x1fc4250896f16c5 0x44a39ac8031002 0xf3c39a879b1626 0x1c9426983af071a) (w 0x1fd414e83070e96 0x14442c3472596fe 0x1f565b587788e6b 0x116c3a588011006)))) (q (q (q (w 0x23ac38187fa9263 0x1acc382839b061e 0xd743ff88fb11b2 0x1ff426f83af079e) (w 0x1d2c40187f909a6 0x24c4402829d0966 0x1c443fa87f10e4a 0x1c963fc8b408e07)) (q (w 0xc7a1f8c9f507e1 0x12ec186431f803e 0x18f438044b98972 0x1c062a886068977) (w 0x115c229809b0815 0x25be28889f29263 0x161a539c4df0a0d 0x1622551c3470686))) (q (q (w 0xe6a56cc58b069a 0xe8218fc39d063e 0x2bbe18b84490036 0xdb2580c30f0a0d) (w 0x24c1f7436d870a 0x115a049c5990b2e 0x19dc37f43ef861e 0x2c36034863a8cef)) (q (w 0x24a589c63d0de1 0xe431749f593ea 0x2cce2d687009637 0x2d0628783470a11) (w 0x115a39ac73509f5 0x1a341774b63865e 0x2dae04e828096d3 0x163a5b8ca5709a5))))) (q (q (q (q (w 0xf3c59a4b7f8a9e 0xf9c3ee4b35853a 0x2cd424c84a90fea 0x20043f9829d0ffa) (w 0x12645c18b70966b 0x26343fa83e70fba 0x1fe459a83030ffa 0x2cd640087f31006)) (q (w 0x2cd25c0c3150885 0x11e43884b358e96 0xe5c14e83070bfa 0x4c45bc47118fda) (w 0x2ccc3fe4b799006 0x2de453584991707 0x1fb438885fd0fea 0x2cd43ff8aa912be))) (q (q (w 0x1c4640188051002 0x2bd23eac45b0fa9 0x1c4257ac79b1332 0x2bd43bc47118e96) (w 0x15da3f2c7e515eb 0x134259ac3b10ab6 0xa725bccb7108d6 0x2e1626683d5079e)) (q (w 0x2e143ff87e509a1 0x200431086950faa 0x2bd23eac803100a 0x2664305873d0d2a) (w 0x16b43ea8499095a 0x1f9640188051002 0x2bd618183431261 0x1c0e381846f1251)))) (q (q (q (w 0x2e1618183271261 0x181c0fe851116fd 0x23344af82ef0bba 0x18843a28aa90d2a) (w 0x49426487790536 0x16b438883970e06 0x126440188051002 0x2aa44af8b828e07)) (q (w 0x1f5424c87030ffe 0x201440188010fca 0x14ac58a47038e96 0x2df438147118602) (w 0x1f5611f827e8e07 0x2d8a3f2c5ab0bd9 0x32c22b4b638196 0x2e0e1a38a3496ff))) (q (q (w 0x1424283802d0301 0xa0c12b82469717 0x3240bf8b8d850a 0x2e4622d85ee971f) (w 0xc325c9c5330619 0x141a5cac47308da 0xd145744b978a5e 0x10ac51a4b998a0e)) (q (w 0x2e762948aed1737 0x230621383891181 0x2e7e18185331469 0x60258dcb1b0f95) (w 0x142c014819904f2 0xa7c2f6450b88ae 0xd3451a4ba18b8e 0x19940d74ba38606)))))) (q (q (q (q (q (w 0x1c542cb46658c6a 0x8f41424ba58e8a 0x2ea614f85ee974f 0xa725d5c5311599) (w 0x2b425d6c303060e 0x173a5d7c3810706 0x2bca5d8c53d02a6 0x181a579c4990942)) (q (w 0x15dc57987dd0b26 0x236458b87050e66 0x15444dc835d1002 0x144429487fd0ffe) (w 0x2eb438187f9146a 0x24c43f94593900a 0x1cd4579c30f062a 0x1b9452b85470a9e))) (q (q (w 0x1d145548b17142a 0x20142c987fb09b6 0xd74400847b0ff2 0x164e5d689b90ffa) (w 0x15f426683d11175 0x164c4a0829d155e 0x1ffc46c87050ff2 0x1c0c28885290a5e)) (q (w 0x2abc580839a9177 0x1acc1f387dd0932 0xd7445d880111f6 0x2abe26f87fd1372) (w 0x25041878ab515a1 0x2abc3f98b850a16 0x11ec3fc88fb0d66 0x26e43fe835d09be)))) (q (q (q (w 0x1c0c45d85f10b26 0x2bdc33b85608a17 0xcfc1bd85710386 0xe6c27d85470a9a) (w 0x2aa43598a150dca 0x136c57988fb0e8a 0x164c300850b0ff6 0x1fdc3fe835d175a)) (q (w 0x26e423d87030ba6 0xf9c5c0437b9002 0x1a622c9c7490a17 0x4c43cd80e7093a) (w 0x2dc18880e3023a 0x111422184850166 0x1acc36386d315de 0x1ff41ae87dd11f6))) (q (q (w 0xdcc3f9877907ce 0xdec22d8a2b08e2 0x1fdc3fc88011372 0xdee38187b90fde) (w 0x45a33bc5c31751 0x238c27d46998162 0xdee3a5837a8e07 0x47a3dcc3570e19)) (q (w 0xca428347f7825e 0x26e626d84fa9177 0xeaa557c5c90bdd 0x17145214ab58656) (w 0x108c1864af38606 0x14d4294818295ef 0x2c5e2e2830c9603 0x2e0618183211261))))) (q (q (q (q (w 0x1a925d4c0c7153d 0x84431e46a58cae 0x1c742dd4bb3841a 0xe0c50f471d8d36) (w 0x2ede1a383a4976b 0x100c5dcc0c708a9 0x2ef61c285869777 0x2c524edc3c313b5)) (q (w 0x2efe18683c70a66 0x16325e0c40308a9 0xca41d54bc3833e 0xeb4027811e978b) (w 0x1cc61c28730978f 0x288a5decbbd1629 0xd1c58a47318e62 0x2f261e383010756))) (q (q (w 0x17825e5c3831465 0x19e411848e791ce 0x2f3e29488ba979b 0x2baa5e8c33f09f5) (w 0x107c2054bd382fe 0x115c04d8b0697ab 0xd444754bd78652 0x1b1c38c4bd98a0e)) (q (w 0x2f762d5859a97b7 0x17b25cbc323172d 0x11125efc5310542 0xf9c2214be187ce) (w 0x1b662d686d897c7 0x20025f2c5ad12a1 0x2524514474b8e96 0x1fe41bd87f1175a)))) (q (q (q (w 0x2fa6061811c97cf 0xeaa4f2c8d913c9 0x252426a8beb868a 0x1fe41bd87f1175a) (w 0x2f9e5f384b5053a 0x2fb623f89790895 0x2f8a5f3c13117cd 0x1d261d5830f0e92)) (q (w 0xca44018a230db1 0x1fc45d6894908e2 0x1b6622d87f906f6 0xeac36c854f1555) (w 0x11c423788030b5a 0xdec3f88bad1292 0x20143fa84a10ff2 0x1fca36ccbe70f36))) (q (q (w 0x252422d86d90e92 0x1fe41bd87f1175a 0xe0c1d446d98fea 0x1b6426684bd0e93) (w 0xdec3f88bad1292 0xe921bdcbe70ff2 0x26341bd46d98916 0x263619186d886f7)) (q (w 0x200a1bdc37b0e95 0x2df41bd474b88ca 0x2f9e30a85ea86f7 0xdea5f7c5c70bdd) (w 0x25021bdc8050c4e 0x2fc626a84d308ee 0x1cbe1ae872f0e41 0x161a1bdcb7d06f5))))))))) (q (q (q (q (q (q (q (q (w 0x141a5f9c30d071e 0xf045154bf58a52 0x2fe621485ce97ef 0x2ce25fdc2630bd9) (w 0x16dc5c44b398c3a 0x26c0a04bfd8b72 0xcac22b4bff8052 0x300e07587be9803)) (q (w 0x1dea602c29b1039 0xb1440f4c078252 0x115c20f88ee9813 0x2e22605ca270656) (w 0x300a606c51d0a3e 0xafc1754c0381da 0x9443054c0f852a 0xc32608c2bf05d6))) (q (q (w 0x1334609c4b50962 0x7fc1008148982b 0x5400987be982f 0x30243ce4c199026) (w 0x306e2d685969813 0x7da60cc00f1831 0x8540fb4c1d8432 0x32c06287be983f)) (q (w 0x308e20f84069843 0x30964f7818503f5 0x25ee5f183e712f5 0x7ea50dc4271435) (w 0x1422613c1f913ae 0x4c408f4c2982e6 0x2cc2616c0ef1857 0x255c4924b31883e)))) (q (q (q (w 0xc5454a850a924b 0xf9c559850a952b 0x12144bc84429567 0x3e407a87be92f3) (w 0x232646484fc985f 0x9a60cc8131831 0x30c604280890342 0x2cf610385131679)) (q (w 0x144c2f088df09fd 0x6740c248df8536 0x30d60ea858a9867 0x1cd261bc01101a1) (w 0x2e6c2f5473591c6 0x28d45d88a429737 0x26ee4dd85769763 0x912389c7130b2d))) (q (q (w 0x2ffc22b4c3984b6 0x57c46d4c3b88a6 0x30f6283850f0a22 0x30fe0a882151341) (w 0x1522620c58503ed 0x27ac2bc84fd03c2 0x310e30d89a911c6 0x27a2622c64303d5)) (q (w 0x8a430f861b051a 0x254e146895293d3 0x115a623c95505dd 0xcac5138c4997aa) (w 0x312e04c8144944f 0x30940c281510379 0x3136612804d184e 0x313e0fd804d184d))))) (q (q (q (q (w 0xbaa476c8ed0755 0xca4612495592aa 0x25c6062897098a3 0x254a629c401141d) (w 0xa0a4a9c61f0c36 0x27644aa4c5582f6 0x20924aac61f0c36 0x5040fd4c578bfa)) (q (w 0x32c6054c598286 0x14450c818498b7 0x31760fc81f70332 0xea419480511849) (w 0xa346234c5f8756 0x143c0ce818098c3 0xf343b04c638a0e 0x3196103820510f6))) (q (q (w 0x288c633c3850751 0x234248bc91718d3 0x9c1d54c6b825a 0x472013c08b034e) (w 0x8144a94c6d818a 0x1e0c062877698df 0x31ce194850e98e3 0x318a63ac0fb023d)) (q (w 0x3ec4ff4c778652 0xa0263cc0fd13ff 0x60c0a98199048e 0x58c4e14c7b971a) (w 0x136c2cb416382d6 0x16ac59b857882d7 0x2cde2f885ef0a22 0xc7617986a50639)))) (q (q (q (w 0x1df2352c5fd0eb1 0x144427e4c7d8bfa 0x32062fe880698ff 0x27242cd4c83901e) (w 0x1b7e10486de990b 0x2212643c64303d1 0x322627784f11176 0x2a7a587c207161d)) (q (w 0x23b61948a1911da 0x270a645c3650751 0x2232646c2f909ce 0x323e27884f30b0e) (w 0x161c551835108ad 0xd441a384569923 0x153437286e09927 0x9741514c958a02))) (q (q (w 0x17b264bc5ef151a 0x16b42ee4c7f98fe 0x326e2fe87c29933 0x32761fc842708a9) (w 0x327e06480c31245 0x48a61bc00b186d 0x3246254ca1993e 0x382651c28304fe)) (q (w 0x26f43044ca5814e 0x32a626f850e994f 0xeaa655c32513e1 0x14a42844cad868e) (w 0x186c05e8c60995f 0x29f41028cb18c3e 0x12fc09281330ec2 0x32c60968cb09967)))))) (q (q (q (q (q (w 0x32d626a84b11291 0x32de25f8cb10f09 0x47c04b89d10f9d 0x1d841e5812114c2) (w 0x32cc25f8a61196e 0x2a0c013858c996f 0x8141038c650ec2 0x12fc5308cb703fa)) (q (w 0x25c52540279966 0x2984196811f0242 0x32ce2fd8a7698cb 0x29e4632850f09be) (w 0x3196013815f02d2 0x134a65bc28d0f09 0x1a5c1b04cb9976a 0x153435d80670aae))) (q (q (w 0x27141f9866d0a92 0xc3c26c8879088e 0x16dc288850d0a12 0x177c2f08be50b72) (w 0x12fc41e887308ca 0x233434686f312ae 0x187c30d82ef0d22 0xd45c44361840a)) (q (w 0x37406f8a830836 0x17bc2f6845b0a52 0x1f3443985ab049a 0x1adc1df43f3907a) (w 0x19c03c8b890cae 0x37c4e08105006a 0xd625284a301ba 0x118c4fe8b891505)))) (q (q (q (w 0x29844a1803508b6 0x12fc41e87cd10e6 0x21f201ac4a30932 0x8ac03cca770bf6) (w 0xfcc01a860a820b 0x2a0a01ac4bf0c36 0xefe28885290af2 0xd430485ab0bda)) (q (w 0xb141b0887f020a 0x2f44a984bf1286 0x1a44324868f12be 0xbbc34986471352) (w 0x81430f861b051a 0x41630d83be806b 0x29da1b0c5f310f9 0x8bc03c43bf8bee))) (q (q (w 0x254c1df8881006a 0x1d8453e8205017a 0x49409881330f4e 0x59c0b08a7918ca) (w 0x12fc013815f02d2 0xd611e8a76804f 0x3fa0b3c0c30502 0x4841408131056a)) (q (w 0x59c3e780291416 0x12fc013880f1946 0x24f45fb8bf0804f 0x3240618a4a82cf) (w 0x21f42d6888087e7 0x1a5e4b38a768cdb 0x32a235bc3f30241 0x1f3c53b832d0bf6))))) (q (q (q (q (w 0x5a453c811f012e 0x48453e8cb102be 0x252c25f8a61040a 0x30c41d34a0b8d6e) (w 0xa9451583830722 0x1d841e584d509a6 0x12fc530894d1416 0x134a1c8c6b7004e)) (q (w 0x21e235bc4d117ee 0x17ac2e288811426 0xf24541857d0a22 0x49417786931352) (w 0xebc30f8027050e 0x186c0998761040a 0x253453084bf1292 0xe0c1b74a0b8722))) (q (q (w 0x282c26683a91863 0x164426f4a0b94c2 0x7b40af850918cb 0x186c177868d11a6) (w 0x1d841028287024a 0xe4430f84bf0266 0x1e40138a0b0bd2 0xd41424079897e)) (q (w 0x29e40b4880f07e6 0x234c0f6815f00f2 0x1d8410282ef0d1a 0xa1c092861b0266) (w 0x12fc1c8861f004e 0x48c07a8a76806b 0x19c4e080b300f3 0x20f43e68873006a)))) (q (q (q (w 0x192453e81310f4e 0x1d8410282ef0d22 0xa1c092861b0266 0xe4422d861f004e) (w 0x25345058a2b06e6 0x9341184035897e 0x21f426d859d0b2e 0x19ec09180ff0bf6)) (q (w 0x10f405e80b70c72 0x1f3443989c10166 0x1f3c00c87a7107a 0x6b40f5467b897e) (w 0x29e443c867b00ce 0xdcc01a87cf135a 0x282c22d84cb1456 0x29f40988a61129a))) (q (q (w 0x1924346874111a6 0x1d8410282ef0d22 0x49430d84bf0266 0xe4430f8027050e) (w 0xf24385858c806b 0x292c12084de80cf 0x14242868285065a 0x6b61528a6107e6)) (q (w 0x6b40bf80791495 0x19c5418b3d14f2 0x11941f985e10a22 0x233401a887f054a) (w 0x29f410282ef0d22 0xe4409281330ec2 0x187c30d8027050e 0x9e0ef84bf14c2))))))) (q (q (q (q (q (q (w 0x15ec317855f0c69 0xeec01880a7014a 0x186c4e080df01ba 0x1e634b8122806b) (w 0x119428f80350166 0x20f43e6887310fe 0x1e9c01380390016 0x1a443248a7d0262)) (q (w 0xa1c17786931352 0x1d8410281250c36 0x6b630f84bf0266 0x6fc1a08ca50291) (w 0xa8437880130a4a 0x203c31d8639053e 0xd405e80b70176 0x12fc41e87cd10e6))) (q (q (w 0xd062e982870072 0x1a8c02c83bb00f9 0x29405d83918c76 0x148407080df0152) (w 0x1f344398341032a 0xa1c01c84bf107a 0x294035839081c3 0x6540c680db03da)) (q (w 0xaf4085406b8c3e 0xdf42af80d90ca6 0x1641dd857b00fa 0x1ac29286eb0cae) (w 0x38422f84630872 0x253427b81ad0ba6 0xe441e87cd10e6 0x29f409887a7004e)))) (q (q (q (w 0x1a3c327868d11a6 0x191c4d486910c92 0x186c14382ef0d26 0x4cc3b08205024a) (w 0x73202cc61f097e 0xb040d580570aaa 0x298a03ec20500d7 0x2534515847706ca)) (q (w 0x36a06cca610016 0x1dc31d81ed0042 0x42c083809100e2 0x18f405382bd04aa) (w 0x1a3c327868d11a6 0x186c17786910c92 0xd2010c61f040a 0x2a422f841d087a))) (q (q (w 0x16ac24c80210d46 0xeec06c85eb099a 0x1f34439857b163e 0x29f401c81df107a) (w 0x1a4c4d486910c92 0x2984013887900fa 0x49430d82ef0d1e 0x4cc3b0861f040a)) (q (w 0x8625f81310f4e 0x1c621e84351381 0x16ac2f584cb01b1 0x1c42f9887d02d6) (w 0x842a985511266 0x145c28a887f10f2 0x21cc02c8a790a26 0x9c01c883d0f9a))))) (q (q (q (q (w 0x1d0453e81310f4e 0xbbc34886490d1a 0x814092861b050e 0x2a0c30f84bf0ec2) (w 0x29840ef813300ce 0x110421b89c08043 0x13ec26d887880b3 0x28ac2f0887e80e3)) (q (w 0x24cc4a084cd08b6 0xc8c1b288790aa2 0x253430d83ab0752 0x17cc499407794c2) (w 0x1c443c887d0aa2 0xeec02c807714f2 0x842bc857d075e 0x1f3443980671506))) (q (q (w 0x9c01c81df107a 0x29f409887a714c2 0x1924466868d118e 0xbbc34989a90d22) (w 0x814092861b050e 0x187c25f81330ec2 0x24cc03883608043 0x15e42a9855100b2)) (q (w 0x20f43e6887300b3 0x29f409887a70072 0x1a44324868d118e 0xa1c17786931352) (w 0x1d8410281250c36 0x84288861f0266 0x19e01384bf10f2 0xf241d583471609)))) (q (q (q (w 0x9c27b80671506 0x280a033c02114c2 0x2b0403b40718c36 0x1de29481051506) (w 0x19c53c807110fe 0x23344d480210a22 0xa1c17786910d26 0x494013861f0c36)) (q (w 0x4cc3b0820514fa 0x186c03b4021897e 0x186c02c40678a22 0x12fc41e87cd10e6) (w 0x14cc56d40598072 0x16454180778792 0x21fc0338a7910f2 0x233432489a900e2))) (q (q (w 0x1a343488693118e 0x2c30f861b05de 0x1e9c0928a61004e 0x1d841028a7d0262) (w 0x16628884bf0266 0x4a033c3470669 0x185430b85c703ba 0x12c18684bd0a6e)) (q (w 0x10ac1d3836500a2 0x253406c84cd0bde 0x12e005806714c2 0x257c16285510c11) (w 0x290c38388810b56 0xf14265857d15e6 0x88c02583af1292 0x186c43c80771506)))))) (q (q (q (q (q (w 0x4cc530800b129a 0x12e28881310f4e 0x171434a89cd1101 0x132c2be85ef0e1e) (w 0x187c30d83af1292 0x10ac2664077824a 0xd941868a2b0bde 0x14bc54180770752)) (q (w 0xa6c43f804b0a52 0x77c4a6851100b2 0x4c43d38a61004e 0x4cc3b0820514fa) (w 0x28aa025c021097e 0x17c426580599916 0x845308027129a 0xc45b740778096))) (q (q (w 0x37c01a82fd014a 0x277c01989c101ba 0x1f3443984f71542 0x119401c84bf107a) (w 0x151c0d58c8c8067 0x29401889f30a96 0x277c06e80df014e 0x2a0c3188aa106ae)) (q (w 0x29e4289851b10f2 0xe400587cd0066 0x4c43d38a61004e 0x1a3437984650096) (w 0x1c434989a90c92 0x186c1778691119a 0x4cc3b08205024a 0x1dc43f829b0c3e)))) (q (q (q (w 0x91a018ca7d097e 0x17cc30c828104b2 0x277c499880f12ce 0x153c5fe80b3017a) (w 0x147c28e8b1f006a 0xc41e484c91506 0x26a403885df0b56 0x1a4434988cd0c92)) (q (w 0x21fc232829b05de 0x29f4102802100ee 0x4c409987a70ec2 0x21cc30f861b024a) (w 0x77c25f883d0f9a 0x9c01c80110016 0x1a5c08f402194c2 0x12fc01380210016))) (q (q (w 0x9e1a283348043 0xcd2018c0ed023d 0x2f1c0268c371322 0xce08f81210016) (w 0x1f3c01ac02b135d 0x48408f80970066 0xf1425f802114f6 0xac3e7403394c2)) (q (w 0x25c01983ab1542 0x298425f8121023e 0x11dc25e84cc8067 0x2a0c58484788097) (w 0xe142a88335099a 0x152c18083070706 0x7ec0d4887906de 0x19fc379827102be))))) (q (q (q (q (w 0xd5c30f8a970d1a 0x252c14680b30752 0x29ec1d5802b07e6 0x1e9c53e802114c2) (w 0xcc09284bf0262 0x1dc1df893280ef 0x1f615b81fa80ef 0x48c1d58967005a)) (q (w 0x298453d807714ee 0x2a0a03bc4bf0042 0x21fc551846511be 0x13342f884bd0c26) (w 0x29e40338303068a 0x57c13c817b0db6 0x14409181fb186e 0x1dc005804f06ca))) (q (q (w 0x186c1d483ab061e 0x4c4530802114f6 0x1de0198a7d097e 0x119417788cf13cd) (w 0x2a630f861b0536 0x21fc2f8827900f1 0x5ec29e8a790152 0x32c4407817102f2)) (q (w 0x4940108a7b02be 0x84c26583c514fa 0x298403b83c91506 0xcc25f81330ec2) (w 0x67c26585f080f3 0x7ec0e782270346 0x1dc1e480330266 0x298453d807903f2)))) (q (q (q (w 0x17dc16740d98042 0x153c5fe89330c32 0x177c2bd851d0b56 0x1a4c46689a900e2) (w 0xa6c23282ef0d22 0x54c0c480d910fe 0x7ec0fc81cf044e 0x1324541821300f2)) (q (w 0x29f403b83af0792 0x49409881330ec2 0x20f40108a7b0066 0x186c25f88730f9a) (w 0x270a010ca610c3e 0x41a019c05500ae 0x166202ac0e5014a 0x14cc2c3405789b6))) (q (q (w 0x1e618a839e80ef 0x19ba06cc3b90af9 0x3bc08e40db82d2 0x37e31688b081bb) (w 0x12f2070c6250aed 0x41626684d5021e 0x42e0d786390cd1 0x2244009800f0d39)) (q (w 0x4c00787c2821f 0xb6c3f641ad9056 0x50c0a081f4839b 0x20ba0eec013001e) (w 0x17ec122425586ba 0x540ee42458572 0x1224210840a83bb 0x12845568a0685fb)))))))) (q (q (q (q (q (q (q (w 0x17721a0c2c50256 0xe2c3934361994e 0xcc21bec5890b1a 0x6640fa43919682) (w 0xc3c287441d833e 0x10f647286d08873 0xa12203c421080d 0x159461f4441813a)) (q (w 0x157e41580148a43 0x11c4154461781ea 0x283423589168c77 0xa7c41a88df1062) (w 0x20ac3be882d0c2e 0x116c0cc815f0c3a 0xa140bd8333061e 0x116422a8345013a))) (q (q (w 0x18ea30bc0cd013e 0xa140cc861702ae 0x259404f8455013a 0x41230bc903019a) (w 0x126426641058be6 0xd0c082840a8c9f 0x115c19983010606 0x240c0bd8a0f0022)) (q (w 0x41630b80fb019a 0x20dc1ae82c51639 0xe542a785f3105e 0x102c26584c7144a) (w 0x209c4118105083e 0x283c1ef882b0f3e 0x13c008861f0c3a 0x48407d804701da)))) (q (q (q (w 0x240c0bd80cd0c2e 0xaa456a8948820b 0x1154113815702b2 0x7dc04084cb0792) (w 0x5ec0828aa11186 0x484027804d1206 0x4160cc80cd0c2e 0x18ec5678c930bd5)) (q (w 0x4140fd89028c77 0x1632082c617009a 0x2ab44ee461794ae 0x41608289088ca7) (w 0x240c32bc179184d 0x201a082c1050016 0x2e44e041cd839a 0x19ee1ae839a8cdf))) (q (q (w 0x46234bc0eb18d9 0x46625a84d3071a 0x25b2082c1051201 0x414090811f0196) (w 0x1c2e07a8c6c8dd7 0x1bae09080cd0dd5 0xa8c12b825d0571 0x46c4b581b7083a)) (q (w 0x1bac08280cb019a 0x28740168c48883b 0x3f42fd81fb0dd7 0x3e44b582b70246) (w 0x237e082841d0246 0x5e414282b103f5 0x3e446f8965122f 0x1076082841d0246))))) (q (q (q (q (w 0x48a46fc2d70ead 0x107407a896b818a 0x32c091441d820a 0x270e54682a292db) (w 0xa124e6c0cd12c9 0x33409049f382f2 0x282e0bc81fa9407 0x48a531c3f90619)) (q (w 0xb643924a7b81ea 0x2ab615781228e4b 0xae407c86eb12c9 0x9d40668a7b155a) (w 0x17ec2fe841d11aa 0xad44844aad820a 0x23540668285020a 0xa12556caad083a))) (q (q (w 0x242446a4ac18566 0x41455682b7083a 0x107c2fd840a820b 0x206a20ec45908ae) (w 0x27e442d4aad8bf6 0x2b562d688a693f3 0x2c763b885ad0ed9 0x12f258fc5ad10f9)) (q (w 0x9125b7c4d114be 0x20525fec2b90132 0xb5c40a4c3f89b6 0x31b616b879c9893) (w 0x30bc090802900f9 0x17dc40f4c8d91aa 0x329e0148120994b 0x323608f82d71919)))) (q (q (q (w 0x13bc18284f115d1 0x32ee16b880e9963 0x12f265ec2d7103d 0x29ac65fc3010606) (w 0x126422d84d09983 0x33160be81f89987 0x331e1e883d70619 0x2bc2664c02903f1)) (q (w 0x332e2f685ef06a2 0x10a41818af10be1 0xcf2666cccb0b9e 0x7140c7824f06f2) (w 0x15e430486070aee 0x6640fc433d8c4a 0x144c2bc4ccf833e 0xe6a669c20719a3))) (q (q (w 0x1c42339c4430ce6 0x982388c30314ae 0x1332130c4c106ba 0x9742f64cd594ae) (w 0x120a66bc5c70c32 0xf641864cd986ba 0x13442158b6e87b3 0x1b8e37184fa99b7)) (q (w 0xcca389c71309f5 0x33762058931001a 0x2cae31285511655 0x17a40d283510a81) (w 0x3386298850899bf 0xc3233ac6750c69 0xf2c1d44ce38a5e 0xb440ab82d299cb)))))) (q (q (q (q (q (w 0x12e4166861885a3 0x136c472874685a7 0x339e1f38bec8973 0x33a641a84650ef9) (w 0x33ae005802d1875 0x1aa2676c34d0a81 0x2682677c77708ca 0x114a0edc15903b6)) (q (w 0x5e40174cf1890e 0x11045f4402f8192 0x28412344418186 0xd34620853c99e7) (w 0xc0c18383dc9883 0x1c8267bc4cd19eb 0x136c30f83e716a2 0x3dc07d814099f3))) (q (q (w 0x33f612d827e99f7 0xd9e2548367092d 0x33fe2298347158d 0x91a5aacb5509f9) (w 0x266141827f0132 0xc1c257856b0c31 0x34064c384fc8ad7 0xf9c5f08bdb0b39)) (q (w 0x68c0ce81f897b7 0x48c0628c589a07 0x34160fd807d036e 0x242407c80f512c9) (w 0x31041d54d07819a 0x25ac0a54c4180ce 0x30940c282b7036e 0x34162ff8d051a0e)))) (q (q (q (w 0x3426180836f1185 0x2692685c53506f9 0x25a40a049a58186 0x3d40a04d0d94f6) (w 0x10f42424d0f81f2 0x10f630f835d09b6 0x1352688c2d71019 0x11bc50d4d13944a)) (q (w 0x130c52d880d1a2b 0x8268bc813072e 0x76426e40218866 0x11362268b3089bb) (w 0x15b217ec09f05f9 0x13c4578456d89e6 0x2cc60668c9e95e3 0x1e62509c6251425))) (q (q (w 0xf1c03b4799802a 0xf1e31189dc80ef 0x2f824eec625140d 0x5642904a07897e) (w 0x2f8606789f28a43 0x1c820d6c55f0359 0xd2c57a455f8982 0x142e260850a8e43)) (q (w 0x2faa57ac305173d 0x188c6074b9f8696 0x327e4848ca0981f 0x334a650c12f0241) (w 0x188c5b64cd38c52 0xfc617b83f096db 0x2e3a579c30b15e5 0x13b438e4b8f801a))))) (q (q (q (q (w 0x164e26085928e3b 0x317a62ec00b18b9 0x4ec0854c5f8016 0x2c3e16b8b0e8217) (w 0x31ba31fc61d0c7d 0x268c6654c6f825a 0xb4e0ac82d29997 0x23a2685c1511a15)) (q (w 0x188c54848e98c52 0x2b9e3128ae69523 0x2d92577c4c315dd 0x18944964b658c46) (w 0x2d9e3118b66925b 0x2e224dac6271369 0x13045594b8989d6 0x25e625f89789567))) (q (q (w 0x30325f6c4bf17d9 0x189c6084c0d89d2 0x318616b8c609823 0x14620b1c13902c5) (w 0x18b41a0451989d2 0x19ce26186728683 0x2d6a59ec2d91679 0x18ac59f4b5b8986)) (q (w 0x2cde3128b36967f 0x2cd254dc62b1535 0x12fc5f14b358c4a 0x34662398b8097c7) (w 0x2cca20ec5fd0839 0x18b45874b338c52 0x1f7626087dc961f 0x2a524bdc4bf12f5)))) (q (q (q (w 0x130c3974a958986 0xd0610983408e5f 0x2dd2673c4bf19cd 0x18b459e4b758986) (w 0x31064f78c40967b 0x1236027848d06dd 0x26d268dc1791719 0xf1c40e4d1d858a)) (q (w 0x348626d84fc9a3f 0x24e25a2c00b1689 0x34962aa8d238aa6 0x30ce01685051865) (w 0x13fa693c3010e4d 0x30c5474d29862a 0x34ae0af81f8951f 0x283a54ac35d1529))) (q (q (w 0x41414089650142 0x91c00681829a5b 0x13c427985889a5f 0x34ce18a86729a63) (w 0x34d642f83151145 0x268269bc33308ad 0x14fa69cc17b02e2 0x257c4ee4d279a4e)) (q (w 0x34f60758be89a77 0xa1269fc17b1995 0xcd26a0c0c30482 0x18c26a1c9af1a12) (w 0x1340fb4d4580a2 0x14245a085409a8f 0x352602681f28a83 0xc5428989250891))))))) (q (q (q (q (q (q (w 0x52492c61f0c3a 0x144c45b4a8f951e 0x2dac5f44d4b9146 0xf742664d4d8186) (w 0x353e18183070842 0x17b2292cb130a49 0x5e40a04d518a52 0x32462c4d539946)) (q (w 0xd142664d558186 0x17b412d82809aaf 0x227c28988b29ab3 0x357600a8c589ab7) (w 0x9f60bc80c904f9 0x3c00980150d51 0xe442874d5f912a 0x2dae0618b6a8723))) (q (q (w 0x35866a98d550246 0x48a6b1cae5044d 0x16b44384d658186 0x16141d44d6790da) (w 0x15326b4c5090722 0x4141404d6b86ba 0x35be2d585a89adb 0xda6b8c42308a9)) (q (w 0x138c1d5435586aa 0xf9c2cb44e383f2 0x35d625a8a249ae7 0x154426d8b550c11) (w 0x119c18e4b558c3a 0x22442d688989aef 0x16b40874d79912a 0x4c00a86a9126a)))) (q (q (q (w 0x51a6bdcd79001e 0x13bc0078013002a 0x35fe0bd85409afb 0x5026c0c2350f31) (w 0x108c2e74d83802a 0x1db41dc885a9b0b 0x22c42d688ac9b0f 0x1ed4250887e9b13)) (q (w 0x1ecc250887c9b17 0x363e0e086649b1b 0x992344c6550d11 0x108c13240af815e) (w 0x16b440e4425884a 0x10ac5d84d919036 0x14f41a68bb69b27 0x365628985dc976f))) (q (q (w 0x41c05280a70065 0x273c50940338212 0x26a450940a593ba 0x1f540148280814f) (w 0x360414047d5847e 0x36060148175139f 0x115422c8345143d 0x365e2328a06943f)) (q (w 0x36661a6834b0be1 0x173e11f82350b9d 0x8f415c80970501 0x16b42898b549b37) (w 0x36761f38b5a96ab 0xa02693cd2706f9 0x5ec13f4d9f818e 0x368e02883a89b43))))) (q (q (q (q (w 0x1d0e3118743078d 0x17c26d2c3c90b19 0x236a6d3c5ed17f2 0x236e1488465017a) (w 0x35a26d4c0cd18a9 0x26440fc8c2700a2 0x35a626f8b8f02f6 0x36ae47d86b30741)) (q (w 0x11bc6d6cbb50751 0x13143c48a5d14fa 0x10845838a7c9b5f 0x1e244a4893b1182) (w 0xc326d9cbc51b63 0x29f425384a9131a 0x36c63c48db11b66 0xeaa6d9c48b0751))) (q (q (w 0x84c4964db58642 0x36e647e84fa9b6f 0x814176868d118e 0x2e6c2888d050ef2) (w 0x186c3c4859109b6 0x18046d8878b0c3e 0x4cc3a68ab5058a 0x135409281310ee6)) (q (w 0x34166d98a7d08e2 0x1e446ddc5fb0ef9 0x1d32682c78d1a0a 0x494099878f1b6e) (w 0x32fc1d484d50e62 0x18046d887890ee6 0x1e146828daf0f1a 0x4c426a4d059b66)))) (q (q (q (w 0x34166d98daf1a0a 0x311e30f861b188d 0x1e546d7cdb51281 0x1e246d98a7d1a0a) (w 0xb1410986409a0b 0x190630f861b0256 0x2b3c3b987930a26 0x12c43a68a7d0f2a)) (q (w 0x24ec4a0878f0856 0xf141e489490796 0x36c43c58d05075e 0x28942294d058f12) (w 0x26d26d8c7830f12 0x36c26d9c2c513b2 0x129c1868343090e 0x130c52e87890952))) (q (q (w 0x48a6d8cd050f02 0x1e0c52e848908a2 0x36f668287810986 0x13546d9c1251b65) (w 0x36fe30f87930b5a 0x14443c783b90c81 0x1d346df8a3515ea 0x115c066877b150a)) (q (w 0x12241ff87911b7a 0x129c18684ad0ee6 0x289425587951b62 0x1e0c3c48a5d0952) (w 0x126468287810986 0xa1c0928d1c87ff 0x17ac2f884d50b56 0x16b42fc87908913)))))) (q (q (q (q (q (w 0x1e4c30f84d51b66 0xd1c066877b0912 0x36c41ff845308aa 0x1dcc1868a250f2a) (w 0x129c25484ab0f06 0x1e0452e84c3095a 0x12643c4861f1a0a 0x10cc0658c7087ff)) (q (w 0x4c00786bc8913 0x50a638c889002a 0x1f1a682c015001e 0x214c00a8013001e) (w 0x21540b4880a9b63 0x36f603788229b67 0x2e2a6cec4db1b39 0x17dc3e14dbf8a52))) (q (q (w 0x370600a8013001e 0x20b44138a951049 0x21da54ac82f1066 0xd745594dc389b6) (w 0x371e4a084d09b8b 0x216a519ca33157d 0x5a43414dc980de 0x372e0de81f68d07)) (q (w 0x4c00b4dcd8016 0x54007868a9b9f 0x43a6e8c8850026 0x19c41ce410f802a) (w 0x321c310467183d6 0x20740b488a0990f 0xd0c1a588b89ba7 0x375e21485d09bab)))) (q (q (q (w 0x17aa6ecc20705d9 0x336a6edc4f509e2 0x22ba66dc4d10c22 0x2cba6eec62d0c56) (w 0x26946a94ddf851e 0x28b26f1c99d1bc3 0xafc5904a2d82ae 0x126422d84ce9643)) (q (w 0x16ec5d9871e9bcb 0x5842914de784a2 0x37a62c8809882c3 0x1a8a575c17d15d5) (w 0x340c2a04deb8a3a 0x175c3044ded8a12 0x19d411845d78af2 0x37be4f585488ceb))) (q (q (w 0x2ffa6f8c17903f1 0x1d044fa4bff86d2 0x37ce1b483a893eb 0xdf2670c17319c1) (w 0x18da6fac91b03a6 0x13526fbc217042a 0x107c23c4df98796 0x13442588cc69bf7)) (q (w 0x12644fe4dfd89aa 0x380607181229bff 0x1e0a701c21301b1 0x2d2c52b4e058252) (w 0x264e1e089929c0f 0x16f2704c9490999 0x197431a45bd882a 0x382e29986168cbb))))) (q (q (q (q (w 0x2dc65b8847509a1 0x383604b8c3701fd 0x149a707c6291b29 0x384627e85010676) (w 0x162c4d3838f0619 0x384e5158928934f 0x134c26a84b51455 0x16642de859c9c2b)) (q (w 0x4fc2d885988b7b 0x134a70bc6dd0292 0x2d3270cc13307b6 0x269a5a6ca610262) (w 0x179c26849a7884e 0x16342b38b929c37 0xf4c1ec4b938b16 0xf660bd81f887a7))) (q (q (w 0x332e665825b1999 0x17ba70ec4db0b39 0x2e842e3853d06a2 0x2b8e0d28ae29c3f) (w 0x384225dc4bb0ac1 0x9fa710c63d0de2 0x1822711c25904ba 0x14445854a3d947a)) (q (w 0x38960b880989617 0x28aa713ca2b09a1 0x295c70a4e2987a2 0x29c3494e2b8962) (w 0x1ecc2d687b6814f 0xbcc17b844a9c5b 0x7940fc837a9c5f 0xb1a0f2c1fd02be)))) (q (q (q (w 0xb143d142c78d12 0x38c618a89e08d13 0x38ce40a85291031 0x173a286c5310a19) (w 0xa343a64e358856 0x30143bd4e378eae 0xb643bc4c0593b2 0x38ee103873e9c73)) (q (w 0x2e2a682c0131a09 0x8743cc4e3d832e 0xc5425c421b8436 0x22440874e3f82d2) (w 0xdb6028836c821f 0x1fea720c14104fd 0x1fd43f888010a16 0x1ec416288b09c87))) (q (q (w 0x391e31786fc9c8b 0xbdc41e87dd1089 0x392e0bb80989c93 0x393627684e90bb5) (w 0x3912727c5290be1 0x373a728c2eb11f2 0x17ba6e7c00f002a 0x5147204e538b8a)) (q (w 0x395600583329c83 0x395e31582071bbd 0x17ba71dc62d1c75 0x19340744e598b9e) (w 0x27dc2f840e98c66 0x215c2a888588c67 0x1e8c1648db08c9b 0x30641478d5e93ef)))))))))) (q (q (q (q (q (w 0x3c00a869e9833 0x20f449c4e5b8026 0x9272ec8730f9a 0x57c21c40258336) (w 0x397e2a88ae68337 0x3412730c5631611 0x5a46904e63839e 0x20c46ca88349ccb)) (q (w 0x3c3e74e67905a 0x396a734c0150026 0x21d47344e5b911a 0x2fbe14f8bee9cd3) (w 0x1d826e7c7651b9d 0x7b2735c85100de 0x21ec3b08e6b0412 0x39be326885e9cdb))) (q (q (w 0x21c44378d670c15 0x45421680b09ce3 0xb450741118222 0x143a216c28308b2) (w 0x115a739c27908a2 0x2a444564e7597b2 0x322473a4e779162 0x2ffc49f4e758652)) (q (w 0x23ac6768b07170a 0xca464488bb17b2 0x259249fc54109ee 0x39d25ffcb8d02fe) (w 0x54c7254e7589ee 0x39e627885069c97 0x24c273bce77115d 0x39ee1948b070846)))) (q (q (q (w 0x360a73ec32908ad 0x23ba6c1c013001e 0x144c42a4e7f8652 0x23c46b885cc9d03) (w 0x3a0e296837c9ae3 0x2a26015844f1511 0x33364d18ccd0131 0x34be5698d2f0131)) (q (w 0x2aaa56ac55115a9 0x17f43c24e858aa2 0x5dc0d185089d0f 0x39040bf8ca282ef) (w 0x2ffc04f81229947 0x1db25ffc0cd08aa 0xad40914dc99b92 0x1232744c17f050a))) (q (q (w 0x69c1aa448d8706 0xd562f98bc8834f 0x1c426b6c0cd1ad9 0x130c03c4711860a) (w 0x19ee260867a80f3 0xc2701c62d1c05 0xa7c6ac4e8b825e 0x23e631688f89ab3)) (q (w 0xa9a668c62919a1 0x34c44d042a785b2 0x2e8e1828ba29343 0x1492696c0cd1a59) (w 0x107c6a7452589d2 0x199609d86649a9f 0x382a6c7c13b1b1d 0xb6c06d4e0b8606))))) (q (w 0x395e16d8e5681b7 0x1a0a25dc4eb0975 0x188c1b0468385b6 0x377e16b8dde86c3) (w 0x38fa5c9c1591725 0xe3f8986 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,14794586003383372562438),(7,1026919682631073927),(9,1026919682631073931),(10,1026919682631073939),(11,657604719695413264),(16,14630510679),(18,126455515504777),(19,1035947225669755014),(23,891813343278465159),(24,10738704523),(25,25942769225118331704186684376394212782683042488326),(26,981898528354812039),(37,623997043475837962836552261788),(42,703177750965524787600633831443),(43,13651113095330943262770),(44,9187505488733369131147),(51,1049465171377447046),(53,1032476148866230692937556271121),(56,113643491624267574021652505),(59,1121528814205788361),(60,12322888959833724805134),(62,102816082608283),(73,916177787583101432530488442964),(76,8929061902373466046630),(82,37783101309053563100954672),(83,11843372707404541722672),(84,299615645461923308780518637593),(87,604178819176509683061008597138),(108,111225898279992691517685777),(109,38689426680315922522431502),(110,102815075901590),(111,138554572284028),(112,13577366650333306880080),(116,19948530528354027813552134),(130,14429921343),(133,19948973322278186973741062),(135,1089970077414260850),(136,56826155070416369027793036),(137,8117522243524672831628),(140,923341288442667156),(155,80273610948643),(159,194620672491619),(160,91819019944070),(161,94018043199622),(162,98416089710726),(163,124804368777350),(164,14905419600110310195234),(165,92918531571846),(166,95117554827398),(167,99515601338502),(174,194621209362531),(176,891350682082698669771368816679),(177,2089335797133173826439968242941962),(179,1139547610224910496),(181,13651113095330943262802),(183,10846928735012546469894),(187,1040455771018895529),(192,819750800968704134),(193,1035923583082487942),(194,1035927981128999046),(195,1035927981531652230),(205,127008760193063),(211,15637487750),(214,102266662387880),(215,1342097980676988938),(220,102266259734699),(221,95669055742090),(222,102266125508746),(230,102266796621887),(237,74962293182682366792278184),(238,8412526042313250930856),(242,423372453121941519),(257,13577348635934796931113),(269,8892357563211104788625),(273,131953275027600),(274,101717040857265),(280,1378131176279400466),(281,282280554021248159845097685010),(289,837771247731761298),(290,56826413423925238221193362),(291,1089973376486105234),(298,102260688937035),(304,38689574240771459292577806),(318,828762948696924295),(334,918844286824349742),(338,16644513974),(339,11806492698715896414225),(355,307039355139001662269479469084),(360,138551150198940),(361,9335151509361906786461),(382,133055739748507),(383,14794739153262386675778),(398,247614002861602096447494873094),(399,6775131975356348764950071230414920),(414,34714767393885933500583382057903757640672481845282),(416,37783101309053011734274065),(420,1121528813870252208),(426,133606837706953),(428,127007620407462),(431,136903627784342),(432,37783396497499936803749944),(435,986403780873633931),(438,130305953980587),(445,95663820357678),(446,1135039612819210412),(456,8523413693231168536710),(479,139102852399199),(483,14020088512500852293692),(489,1085492868750647441),(492,127005875372207),(500,2028466291749516060052333485178886),(503,118761685434439),(504,282280555275775397087943393298),(505,8043744287073070301279),(511,14831837208),(515,995415378779332754),(526,968382784086392978),(530,7859263338288086687922),(534,69521167673662056447795350),(540,127008760971335),(542,19109822912278910582534009236425588762),(544,100616455323795),(550,119861331779735),(558,122408203798455938494070850),(580,118207634554904),(582,14832722075),(604,316947410622438425180156444710),(605,307042983687456028022492430370),(622,15906513073),(623,1982691),(624,1884387),(625,9150634513636217192623),(645,103367400792108542938767439),(646,1121523314097201318),(652,2454431560583041301546289728946210),(656,9335169526511208620205),(657,13282160193960348811304),(658,297137347494716228791800496162),(659,13282196226605859799080),(668,1117024664621465800),(669,1117024664621465768),(670,1080992019110232232),(671,1117020816129196200),(672,9150666051479267508390),(673,4650209049288385189583074884517069763633700946),(687,100949254004974105169363023),(688,13429788193594314162220),(692,138554573168812),(693,9335151511561802580140),(694,138554371711148),(705,36574286196931022469922886),(713,316947410474810426097557692478),(733,13724918087124272185396),(734,921139219441970303187357696050),(741,1135043461982863572),(742,1117027414004367540),(743,9298262511619103187123),(744,1135043461982617785),(747,63145794043468081231188187460934246448),(779,1085495068847669424),(784,237503102304318),(791,14351864145614343323654),(792,1035945575932575878),(793,108208048306936699987705926),(794,14315123789751604543522),(795,963869287847886934),(796,14942159955973048975366),(797,41377170871029538056008484258011480214),(798,15089887040847405711394),(799,309521584107447415906389950520),(800,37783101295544413486030865),(801,3547439),(802,2596457946921700691196017059119164),(803,3481873),(804,3449113),(805,3547417),(806,1080977168656080974),(807,14497218653),(808,3547421),(809,2596457950851484368177613502808096),(810,14794739135668052885538),(811,837770147750035591),(812,3187043),(813,14698373270),(814,10884029392041627942946),(816,3285287),(817,3350823),(818,30225064158939170161885194),(821,3219763),(822,9298249004114326233178),(823,25577393810342749760629556947743772732714110763015),(824,1906744597028558015456429025345550),(825,26599578134329822517215302),(826,247604330274331943912413085714),(827,1121529912375042229),(829,12322906976431257542726),(830,14647165200672710262850),(831,3383607),(832,3449143),(833,31435871654542306642878486),(835,3547447),(836,927827293534535741),(837,1035908187906162790),(842,3547457),(843,118208238690451),(844,544757697290793402271590924428),(845,14942313105852063088706),(846,1089951383434608754),(847,1080944184179867760),(848,702641815480746012),(849,15052993570294320398402),(850,14698020880),(852,1116972981198831736),(853,3023183),(856,13758603409),(857,3514703),(859,1121521666306465952),(860,3187027),(862,80273610948714),(863,2810177),(865,3449175),(867,3514711),(869,13356005721448725102666),(870,3416411),(873,3514715),(875,309521584107429387212148678681),(876,995415928132460742),(877,64685206127272410331078795),(879,2454451367624186462040841685164049),(881,1508763056686776390),(882,3416427),(885,73148055835466941607329927),(886,1544791853705740358),(889,3383659),(890,1103514963975757970),(892,264948790558054204299589271594),(896,114852675792886373922201692),(897,1914087023150121030),(900,3088753),(901,118210050654355),(902,114363102478407),(904,138554640228553),(905,35063091988392191936053318),(906,3449203),(910,297140974714950986839901093940),(912,1089990971021205705),(914,810743601982406719),(915,138554371571884),(916,1035943925054292115),(919,264950301641537240492568870991),(920,623996742093014362358575358152),(922,128457260727661745998151750),(923,623996742093014362358575366344),(927,4722789855323505426464),(928,3383667),(929,37783396492988639789695036),(930,230906032537662),(931,233105055793214),(932,121509995208909),(933,9150368735829206351897),(937,75264524642109967228846280),(955,80273610948632),(972,1026919683100868776),(988,114363101438023),(989,783706608773414958),(991,819735405792378934),(993,102264380407942),(995,927821796849270862),(997,14315123807345938333762),(999,981864992377716826),(1000,125903880405126),(1002,1094477526137757831),(1004,190773858123838),(1006,38689574245281106435366974),(1008,1085489020191482032),(1010,136904768422005),(1012,1135006073687965820),(1019,10537353361),(1116,1094495120471548102),(1117,1044962122311327951),(1118,196819561537603),(1119,131949516423225),(1120,125359158403281),(1121,13893189833),(1122,176480206962750),(1123,3383655),(1124,1445712661903589414),(1125,4612109390880442679325),(1126,3449209),(1127,3088705),(1128,11806425166162566578193),(1129,3383599),(1130,12215238719),(1131,13872496542763753201752),(1132,227057741840446),(1133,316949223900415307494430392345),(1134,38690090862203211029659704),(1135,100065222320144),(1136,1396182408629731366),(1137,3481959),(1138,1914086473058533414),(1139,38690090808160015501213752),(1140,36574286196931022201487422),(1141,74962256293719262832951494),(1142,1040456872678252694),(1143,1026940026280861894),(1144,1117027414004408500),(1145,316946806048744553038756577312),(1146,119860392173706),(1147,91277699689437103546294314),(1148,11806425148020624842784),(1149,235304079048766),(1150,13960339527),(1151,100617260548135),(1152,12483739711),(1153,12483674175),(1154,911162559004888571988586995760),(1155,1228945),(1156,14429905050),(1157,1080982672120594589),(1158,316950433158366405036788400176),(1159,132506722082992),(1160,13423141001),(1161,8412710711340798976150),(1162,309521583996834513706558095408),(1163,6899906538516851638407),(1164,574470071142725062103885766746),(1165,1121528814205984944),(1166,132506990739663),(1167,1044962122311065775),(1168,132505648357536),(1169,963850593868234838),(1170,2454451367623817491130021256298518),(1171,3481935),(1172,132505648308384),(1173,3121473),(1174,309519165923780305768411299869),(1175,3383643),(1176,8929206035155875692742),(1177,1135026967227105375),(1178,1134987379708313724),(1179,102265118744710),(1180,2028448957264014187371642338213922),(1181,1026942225773895887),(1182,1139536064547512480),(1183,5030636817228700979763500968902807),(1184,139103523545288),(1185,119861129502799),(1186,3481903),(1187,28714054462873773724016654),(1188,125358554357967),(1189,981902378725531702),(1190,125908712865887),(1191,7822338331537795268742),(1192,36574286084318489246892064),(1193,28714017582901922745229334),(1194,74956905967727230408982550),(1195,3383639),(1196,3088727),(1197,1117010361103884343),(1198,1040432131183337622),(1199,3416445),(1200,12550668427),(1201,986407080079573139),(1202,824241204979908742),(1203,102814740168794),(1204,12550586507),(1205,14429667475),(1206,14429667463),(1207,132505110683753),(1208,120410952958099),(1209,120408805474451),(1210,3383631),(1211,1139543212178514129),(1212,27506309415048039130251290),(1213,34760011924706101771681818),(1214,1139547611097399480),(1215,136353804197974),(1216,1135022013384884302),(1217,1139547611231748312),(1218,9187528005075795230806),(1219,2941271),(1220,1544791853705510950),(1221,136905573990457),(1222,8523391177981945307337),(1223,1044962120432017583),(1224,127005875364010),(1225,14698537165),(1226,8929260079443331440723),(1227,102816082608267),(1228,1135002774078464046),(1229,138548934950973),(1230,102816149790859),(1231,972895731307430035),(1232,9150670557827942449320),(1233,16711983288),(1234,102816686727315),(1235,8892357585753643548848),(1236,3481969),(1237,309521584070648513799190675530),(1238,127007553347719),(1239,119860660584586),(1240,833263249520951440),(1241,14056995479007869206560),(1242,37783211921947516931080224),(1243,255044362147287244147764895758),(1244,13208386729564038815814),(1245,13688060625574446301264),(1246,3121529),(1247,316950433453554850310979813432),(1248,3122240455364105195389349438561857214248787978),(1249,9187577545776107536564),(1250,2170465435547780508135207559380998),(1251,113643749955256794804297784),(1252,3416435),(1253,3088755),(1254,968374534997622918),(1255,68915671629080378624770198),(1256,114363102060679),(1257,13651153631026661179442),(1258,8486488679886424727686),(1259,102266461053066),(1260,16643465271),(1261,1085492868750647503),(1262,14020088508102268911676),(1263,1261591),(1264,13208332681418425950255),(1265,96718788480622847085379616),(1266,316949224232528776009641082936),(1267,113643491664804369251631160),(1268,54102935579374876742590486),(1269,3481963),(1270,12685009069),(1271,11745444009),(1272,132505044328646),(1273,824256600088952967),(1274,562165746292053944971454513336003915743298),(1275,62266653421680964301078556),(1276,9298248997517256466510),(1277,1026941126060925088),(1278,132505916866767),(1279,120409006760070),(1280,131953073455153),(1281,14429905056),(1282,131951059410991),(1283,12618090910408166268950),(1284,3023191),(1285,100617059385479),(1286,8412683686994054316182),(1287,8486470663288824971398),(1288,118211393167510),(1289,13577366650333239574576),(1290,3449191),(1291,69519986937908557633470598),(1292,127008023109834),(1293,1026942225773961416),(1294,118211594215559),(1295,8412710711340798935190),(1296,1080963428250878096),(1297,74962293209726508034818248),(1298,125358889951436),(1299,73148055835488931839885447),(1300,14765654173),(1301,136904500256972),(1302,16644513965),(1303,1026938926232289430),(1304,1697914241036337190),(1305,68916926151810173283926151),(1306,76171514204269013838266580),(1307,125359158419656),(1308,113643749955257344492765209),(1309,930969599781064652067789275161),(1310,940909693458729988911014944828),(1311,136903694680169),(1312,136903694032953),(1313,75264635363109006095352008),(1314,75264487681039784630943883),(1315,1914089222441615402),(1316,132505044336838),(1317,8043744266731232739423),(1318,1035929630799093894),(1319,8486326530506415587462),(1320,125908712800351),(1321,1117012568180719711),(1322,8043708237934213775455),(1323,132506453704913),(1324,9298280542513307254996),(1325,981897980679020598),(1326,119860592631832),(1327,14497194144),(1328,119861130412127),(1329,8412683687543608770707),(1330,136905573728361),(1331,125908444364895),(1332,7896134285344537362527),(1333,14765596832),(1334,139102919401632),(1335,117661569466463),(1336,963883579619401744),(1337,133056478109894),(1338,1080981572138434655),(1339,119861130248287),(1340,1035947775424774239),(1341,12550586515),(1342,119861129502744),(1343,100067235536942),(1344,940872212958198064136441004061),(1345,1080983771698561119),(1346,1261713),(1347,963886330949066886),(1348,119310837670039),(1349,1094477526070509718),(1350,136905573990569),(1351,8412544060559849750675),(1352,37783396492988639521259576),(1353,38689094629935189986885658),(1354,599232500292496182946831130638),(1355,11806479191216153165853),(1356,626472622171585122908373622984),(1357,7626978365443625745080110457028633),(1358,9298244508218461757648),(1359,1040449725517127830),(1360,114363102093451),(1361,132506990485703),(1362,1085494518957400233),(1363,1035925232752582790),(1364,228707009282110),(1365,38690238436163497690366014),(1366,102816551944246),(1367,1121515068766748853),(1368,9187577559523492823249),(1369,284757342233196325944452268058),(1370,118211460325511),(1371,2596448045819939095722619451408464),(1372,1261601),(1373,38689094494807957900247062),(1374,13577744960948678787176),(1375,118761685926023),(1376,842273747109200022),(1377,16174932170),(1378,14765654049),(1379,8486475169637500305608),(1380,118211594469465),(1381,109413756493959),(1382,1121523865061089449),(1383,75264635363109006095343816),(1384,136903963369680),(1385,8486331036855090659496),(1386,8928787148157150437485),(1387,15906570445),(1388,132506990485680),(1389,8486466158589753491590),(1390,13208413754460270772294),(1391,824256049930616982),(1392,1121523315976634537),(1393,1040455771153162409),(1394,1121523315976364201),(1395,37783212016548400826384464),(1396,8560329705974331457736),(1397,1040455772629491847),(1398,1121530463808970968),(1399,103375480398456633684475911),(1400,1080992019110232231),(1401,9335174029561080512725),(1402,9298280542513911234761),(1403,1103507267192979656),(1404,9187514494833246453960),(1405,8486470664938361307336),(1406,824254399454986286),(1407,118209178165311),(1408,9187564044322335940742),(1409,14295892128),(1410,8486466158589753491595),(1411,1040450275608510671),(1412,1121528814205984976),(1413,1612416770911297634),(1414,1012658830855501803807421095942),(1415,11806425144171730042905),(1416,1310743),(1417,13318999609771288756258),(1418,1135039612819472588),(1419,9335174032309725266120),(1420,13577380161132188794897),(1421,2819502548305685706285523610517510),(1422,9298248963432396005392),(1423,8929205985121787617370),(1424,15089999657227509891106),(1425,13355974791),(1426,316950433268979297891106816032),(1427,9187573055923462799573),(1428,8966158070098450620623),(1429,37783101309060161110409278),(1430,15680308985535077679152),(1431,4722789855323236991008),(1432,100615448510550),(1433,114852565094406983399596124),(1434,13577366650333038239821),(1435,616559428347343398083389521968),(1436,309520072839564486373655674928),(1437,11806479191216153141273),(1438,36574175471422334782791712),(1439,596758433233301074223443673120),(1440,127008761258150),(1441,127000640020519),(1442,981886983818403975),(1443,133603012305043),(1444,76171514199764864455123152),(1445,1121529914053157077),(1446,8892321555307155398751),(1447,968367938263400582),(1448,1508769654561849426),(1449,100949106390483070995275783),(1450,2535600816706752625042968336105510),(1451,569518312424587249826945130696),(1452,21270183513565901537836806884918157372),(1453,2170475350252355925755882562535503),(1454,38690238337059014570147869),(1455,132505111232621),(1456,69521278372141998269890760),(1457,127008090284167),(1458,309521584070549409864685453341),(1459,309521584070549409864685428753),(1460,15200693611577592905760),(1461,101167351947411),(1462,37783396492986990253768733),(1463,9298140916629864972444),(1464,1121528813669023904),(1465,2271889873848535090615370251567138),(1466,284758853980834210783664201807),(1467,69521315274641193637101768),(1468,1085492869287567520),(1469,12282232967),(1470,16979968046),(1471,118761685827719),(1472,8929206035155875651785),(1473,623997044361353740367232049351),(1474,8929264583050610270409),(1475,6899865976430840930350),(1476,2535581007851665260734022372622370),(1477,8560329705972183711912),(1478,8929061901822569136274),(1479,1089998115900416135),(1480,136905573728345),(1481,9187564032779745624237),(1482,1121521666105204940),(1483,1121523315976560841),(1484,8560329705974532849870),(1485,76171514204269013838307544),(1486,623997044361412295409798979800),(1487,14564319433),(1488,1139547610493149365),(1489,9298280542512233455817),(1490,38689906390261073732845630),(1491,842273746773524627),(1492,8523364151436311453843),(1493,1121523315305275561),(1494,117109666349102),(1495,136903627743435),(1496,5111783787408652626005325860470984),(1497,15089945614031377539106),(1498,1026942225639629000),(1499,8855486620551492485288),(1500,972895731106373779),(1501,1094493471136735379),(1502,1135039612819472587),(1503,76171514199763214113824972),(1504,1094493471136465043),(1505,1085495067505270953),(1506,127008023118031),(1507,113812742340747),(1508,138554640031945),(1509,1026942225236975816),(1510,1801469541252227090),(1511,9187564043226314367183),(1512,13208332681419164295238),(1513,1040455772629557383),(1514,1089990971155439762),(1515,1040450275608486035),(1516,74962256293719262833090758),(1517,284755831186615783449415794710),(1518,1666466560019677234),(1519,1121530463137489065),(1520,968374537145409671),(1521,12618090910408166268998),(1522,309521584070535899066608844832),(1523,9335174027911947329752),(1524,100616052621459),(1525,119310971953353),(1526,27808651550416138681237526),(1527,1139547609419407541),(1528,1139547610224918688),(1529,72846340947973834312122568),(1530,1121528813870399686),(1531,1121521666105155791),(1532,1135041812513890484),(1533,1121523863249158325),(1534,56826413423925238221193367),(1535,73148535455342848378331274),(1536,972895730904776839),(1537,819741454247182390),(1538,16644489273),(1539,100059182276637),(1540,1135007172124975158),(1541,1026938926433222791),(1542,2535600816102142132265419658395682),(1543,11806479223652149010464),(1544,114859759342597480827494432),(1545,125359158263965),(1546,1026939476256555165),(1547,14905419600110645796898),(1548,9150404814659709632569),(1549,13651153631026661310546),(1550,132502896590993),(1551,132502896615594),(1552,968373985577353270),(1553,981904030141407378),(1554,1035927981598785670),(1555,102266326794378),(1556,1044962122311000233),(1557,1286298),(1558,1532061),(1559,842273196279382070),(1560,121510666264714),(1561,128106460790951),(1562,1085497266528559277),(1563,117659959222411),(1564,1103514961828012178),(1565,972895730300936330),(1566,38386042693122816755359914631568482326),(1567,8486321992267675230262),(1568,70428415458710187276583046),(1569,8620303888645783627377463232553007),(1570,15975159617400802197518),(1571,28714054498908068703895574),(1572,126456051843135),(1573,98416425255046),(1574,8486340043504388104326),(1575,102266326794395),(1576,64987400652649227045126278),(1577,69521315270132641979064454),(1578,1040432681274695830),(1579,14698594390),(1580,96217066455174),(1581,125358755668103),(1582,64987400589598832329089163),(1583,7933036814229268979851),(1584,38687655585709916623675414),(1585,8523413684433464967302),(1586,1859699),(1587,130306088231117),(1588,614091105752709606742278381768),(1589,11806425166162566520849),(1590,100066027626524),(1591,28714017582901372519628817),(1592,98967590600810),(1593,1040455773166624934),(1594,14698152075),(1595,69823804979453883109982342),(1596,14698111110),(1597,599232499111764944048062873734),(1598,1794072),(1599,108208048433037489554079782),(1600,14698332214),(1601,12214550582),(1602,1878064824006098994),(1603,38689094494803559316799526),(1604,125908511481958),(1605,114363102503051),(1606,102816552321087),(1607,15369633904),(1608,8892393611251523592342),(1609,128107534688406),(1610,32342566145363964701524006),(1611,1121530462130905270),(1612,113643749973274493660758072),(1613,120406322266246),(1614,995413729444282515),(1615,100615649837142),(1616,10537320593),(1617,1040432681274458250),(1618,102816552026166),(1619,11208491143),(1620,133056410730662),(1621,132505044328583),(1622,128107064975561),(1623,1121528813870399654),(1624,127008962691278),(1625,133605294260319),(1626,8412710711890353062045),(1627,119852807692343),(1628,8412692693093528961184),(1629,119858981978175),(1630,138550679928895),(1631,1135028616763613340),(1632,1135026966354985116),(1633,10738180185),(1634,127005405601927),(1635,125358554357905),(1636,96768768532615),(1637,5111783787408652626005323712716967),(1638,5111783787408652625982233968566452),(1639,12416573609),(1640,13577348635934797389872),(1641,13577348635934797389871),(1642,1085492869287575764),(1643,9335174027362191507637),(1644,104576031423286146071388186),(1645,1103501769970024604),(1646,4908912642396202648349303235002568),(1647,131957033476281),(1648,1121523315976298665),(1649,9187528014429429596364),(1650,13893189777),(1651,34760011924705551143452694),(1652,136351924822103),(1653,118761685573767),(1654,1117024664621293736),(1655,9150242661980829327447),(1656,995415928669397190),(1657,1089987120784113843),(1658,1080981022584717456),(1659,8855428066060157960336),(1660,2353044272575195520487022754652223),(1661,120407731691654),(1662,1103483076057931942),(1663,8597218685024632193230),(1664,1544791853705740326),(1665,15637799081),(1666,1026919682631098536),(1667,118210050842758),(1668,119860660609162),(1669,1135044011469701289),(1670,102815545606278),(1671,102815545647238),(1672,117659958689855),(1673,1026938926500774048),(1674,1026942225773961431),(1675,8154438261760695328822),(1676,9187568539678377894089),(1677,73146875099735434166681735),(1678,37783211921947516662448157),(1679,940909389972882971943957397558),(1680,13208386729564038815782),(1681,153825742750172195952898288667683769876514),(1682,18777556488058129388781529378379333666),(1683,623996742093045888653330841768),(1684,13208337187767973437478),(1685,11812593703),(1686,69521167655635010467184703),(1687,599232499111769452597506064552),(1688,16175112368),(1689,31133086873891927057096778),(1690,9298194954321929101383),(1691,69521204589668203077222534),(1692,614091105974070521880817033383),(1693,15385147569556775731260),(1694,100616052646035),(1695,75264635363083714307678375),(1696,133602945056915),(1697,8486484176286797348998),(1698,8486466158037581258886),(1699,96768768565387),(1700,792729752825979019),(1701,9298276032309361516649),(1702,101167351988371),(1703,1080981022718935184),(1704,1121530463808970936),(1705,828762948495360138),(1706,100617059229834),(1707,120960239345863),(1708,1121523862846480534),(1709,9150675058121249792105),(1710,68915413334124902462079110),(1711,1116991675178483832),(1712,101167352111242),(1713,616566683636709930837038432400),(1714,12282183827),(1715,9298249001915302977622),(1716,73148904457777767224107183),(1717,13355924648408021327914),(1718,118209782366271),(1719,1094498968359288949),(1720,9150688575523980214422),(1721,13651113095330339184727),(1722,1026942225639727261),(1723,20106601897586539520666268628722851846),(1724,1135043461781430389),(1725,76171477310752275358351477),(1726,124806650757288),(1727,74962256293718160435437736),(1728,68915671629080378624761991),(1729,1026919682631073959),(1730,1135041812513841332),(1731,8929151952371149840465),(1732,9298249016208954138736),(1733,9150566931049000927325),(1734,8929206002164486258781),(1735,30225396227355194209665034),(1736,9150675031733708955702),(1737,41875732793879927379801613684080050376),(1738,113643749955257346237980728),(1739,103367622207080622914215958),(1740,136903225057464),(1741,6936818046012461760659),(1742,284758551638698843234070356047),(1743,968375087236792467),(1744,1040432681274720431),(1745,114363102224523),(1746,132506722099376),(1747,9298280542513306992820),(1748,1040449723772100783),(1749,38689094571379048176926734),(1750,8412710712440176369864),(1751,9335079443522538569935),(1752,927840490828922958),(1753,8486430115490425069607),(1754,118211460325577),(1755,309519165923780305767337533457),(1756,13208805619304965660770),(1757,1990680),(1758,927843780973961231),(1759,75264524642109965081100456),(1760,1139536062131306664),(1761,8486484121854260568154),(1762,284758551601751309691831050266),(1763,1139536064547455136),(1764,8929151952371149299727),(1765,837766299459616906),(1766,837766299459616903),(1767,810742502202146832),(1768,1035926881885814886),(1769,9150620988537844391975),(1770,1094495120404390089),(1771,1135043461982658745),(1772,96718788444594050401951776),(1773,16711983320),(1774,16644964481),(1775,4722911470105294929952),(1776,842274297670393994),(1777,842274297670402223),(1778,114359947468889),(1779,2434178864865948503441732438204450),(1780,6863017558368784269427),(1781,1010195646232350740450671951938),(1782,9150666051479267565734),(1783,1914089222441812010),(1784,100617126535303),(1785,120410483581067),(1786,76171514199765414411894955),(1787,8892294512816187367510),(1788,118761148645521),(1789,1117012018962522312),(1790,1026939473034977425),(1791,132505648357469),(1792,1228827),(1793,1657386792259280913),(1794,117653515804701),(1795,9187573055923462897873),(1796,1026941675816779983),(1797,1121528813668868272),(1798,65894353213230434428870807),(1799,13872496542763753201720),(1800,891425031574052344718489354278),(1801,9187564041575570415776),(1802,1121521665500774557),(1803,549957784193497929607120731413282958934050),(1804,16175038609),(1805,1121531012155121824),(1806,13651108587333000773682),(1807,626472924366146514227314466984),(1808,487304290122605574901487157182466651111458),(1809,103916131229862),(1810,73146875104243433854066857),(1811,1121521666306441376),(1812,1121521666105155729),(1813,9187564041576710930589),(1814,9298248970029465772060),(1815,1540282755446235158),(1816,108202661326189092844003375),(1817,9187527987483609186358),(1818,9298262516566905512115),(1819,100065222270992),(1820,11677458456),(1821,4169387533112218869792),(1822,70126220951324129169359015),(1823,2596433187819015547555592005935151),(1824,828762946549137542),(1825,6937183316949163745137512682283054),(1826,1135039057962598461),(1827,13466420430076284846086),(1828,8043356927472504954942),(1829,8929264565456276480169),(1830,1693423836756484184),(1831,1121528813870317752),(1832,6490995067489639504845258354974752),(1833,1139547609419653304),(1834,1035941177416278155),(1835,4464621024276342235168),(1836,623997043402050974995499638963),(1837,1080962878159519856),(1838,539769061058762446553242501160),(1839,37783212016547851070570576),(1840,9335174030110903369933),(1841,1026919682966642856),(1842,108203104088588605979025455),(1843,931005871798895159291025457208),(1844,981883686357368922),(1845,8043708236831480209423),(1846,6125881977415719326687508350492710),(1847,1135039061318017102),(1848,7707939646129764596837884078243900),(1849,69823804979456082334638231),(1850,74962256293718162583183510),(1851,5111781311528573523746344162279480),(1852,127008962789574),(1853,74055635715979087561023695),(1854,1040450275608486038),(1855,8523422702080295076047),(1856,8486430081957669707854),(1857,9298244507665215881385),(1858,316950433269073898224575283262),(1859,12550094872),(1860,1040434330541932679),(1861,10537279627)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2546965,get4 s2546965 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2546965 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x332a6d5c4c11b55 0x49c0194ccb9346 0x23e616c88f88067 0x2e8a66cc4c119b1) (w 0x12fc5ed4ba38696 0x2f6e3158dde897f 0x269a486c6251219 0xb6c71f49a79a62)) (q (w 0x3a2407c89649bbf 0x38fe066870b023a 0x3a2606480c30285 0x33407e86eb1a0d) (w 0x3a360e98d048dd7 0x10b2747c1cf0375 0x150a216c28119e6 0x20922a1c6cd1392))) (q (q (w 0x12ac2664cf38bf6 0x3a4e26d84be9d23 0x3a5626a8b0308f1 0x1e7a74bcce91049) (w 0x53a74cc8270942 0x129c52b4e9b98ea 0x239c5488d4a9d3b 0x281c18a88769d3f)) (q (w 0x2fac74a4ea18892 0x15446684ea389aa 0x38be717883a9d4b 0x20d2753c23d0289) (w 0x245e64ea98bfa 0x2f36232878e8013 0x3a7e4738e9f1ab5 0x3aae43384650f15)))) (q (q (q (w 0x2682756c33d0bb9 0x12847164d279a4e 0x182458f860d0c12 0x39de74f8e76963f) (w 0xc720edc1db1a4d 0x102a011c4fd0046 0x5e4683431d9a9e 0x3a7e06681050506)) (q (w 0x35ec2ee85131ba1 0x37cc35e4d7b9cb6 0x15f42a8864d075e 0x3abe2898cd101b2) (w 0x3892758c0450cc9 0x2e2419e4e2582a6 0x39d40ce893e867b 0x20d249fc8bb18e6))) (q (q (w 0x12844284e758bf6 0x12a4388830c9d67 0x100c5d44eb5894e 0x3ade0bc8cfa9753) (w 0x367a75cc5f5104d 0x6c46824ebb847a 0x3afe67d811e9d7b 0x7e2760c05103ed)) (q (w 0x9046cf4ec382e2 0x258e06389629d8b 0x2e9a763c29b1679 0x285c5454ec98186) (w 0x4bc5f44a17847e 0x3b3616c87fe9d97 0x2e263eb88451711 0x3b3e14280a11719))))) (q (q (q (q (w 0x1a82768c5f71061 0x1e42769c0f501de 0x164463d4ed58536 0x3dc59889649daf) (w 0x52c0a782a89db3 0x17cc6eb4edb9c82 0x3e43544dd78b52 0x3a2c3544edd81ea)) (q (w 0x3b8618a885a9dbf 0x231616c88c5054d 0x102c181841f1a6d 0x3b8e2fb88b49a6f) (w 0x192772c5f710e1 0x57c47240658786 0x38761f38e1c91cb 0x281c2248ee1113d))) (q (q (w 0x34de69b8a0e9dc3 0x3b0a54cca990619 0xf0c54c4ee7842e 0x5c40fa4ee9860e) (w 0x136c4164eeb842e 0x56410f8d309ddb 0x3bc602786309ddf 0x3b6621980fb1db1)) (q (w 0x35aa6ebcdd71b3d 0x17f46134ef389b6 0x3fa77bc00b1deb 0x130c4114ef98262) (w 0x12541d64efb904a 0x3bf60068b8d005a 0x3bfe77d85f90192 0x310a780c13316f5)))) (q (q (q (w 0x1a3c349895f147a 0x186c162855105da 0x28f626d82070c3e 0x1152621c5fd1dfd) (w 0x310c06784710926 0x3bfe01689ae9887 0x2094781c2b5050a 0x840058a6107e6)) (q (w 0x4c40904f059886 0x3400580ff1e0f 0x3c2e15a82849e13 0x11c422b802d1e12) (w 0x310e6218f05019e 0x310c782c0c90245 0x3c361b18a2a9887 0x3bea787c0a90f01))) (q (q (w 0x17e477e4f118bfa 0x324788812301fa 0x3c4e0cf82269dfb 0x3c5645b80a90f29) (w 0x10d621a84370e25 0x7e40fd819f1d79 0x28742498908886f 0x124e067800d171a)) (q (w 0x1e7a50ec2c517c9 0x20cc41b8be5058a 0x17e42494ebd8c3e 0x1782249c5fd1dfa) (w 0x231c46684fb1aee 0xeec1de868d0d22 0x144c10988f311a2 0xef614d861f0c36)))))) (q (q (q (q (q (w 0xf241b78ee90e61 0xef45418ac31956 0x29e42fd886d09b6 0x21bc4a1894d0032) (w 0x3c043af88631886 0x21a453e8121024a 0xfcc5308c9f1e12 0x250e24980210016)) (q (w 0x3c244a1817f1e15 0x2c1f98021193e 0x3c2448443f38926 0x124e1f980cf0926) (w 0x250e43b84c110a9 0x3c2a513c00d144d 0x17ec2494c438dd6 0x21ec26088589aef))) (q (q (w 0x3c2626087609dfb 0x19b64fc84c10cd9 0x35dc4848c430925 0xfce1f980cf001a) (w 0x119417786bf088d 0x111e30f861b0536 0xe92249c0fb0245 0x1afe1fb84511292)) (q (w 0x186c289829b11e5 0x17045674c438c3e 0x17e40668cb29aef 0x3c5e4a084cc9e17) (w 0xf044a483f71419 0x11c423585d09e33 0x100c5dd8ec50b52 0xa6c1a045d18482)))) (q (q (q (w 0x376c44488991abe 0x22343c487ab0eca 0x56c0aa815910ea 0x2a840998f190996) (w 0x2594484812101da 0xfcc2f984e10ba2 0x17462fc8cb31e16 0x28b278dc8d10eb1)) (q (w 0x7dc11381570c76 0x241c0918ccf009a 0x169c2d08a4f0502 0x2944507840312ca) (w 0x17e46598f0b0ba2 0x1ccc75645d187e6 0x1bdc37988cd0e0a 0x186c4d586cb08ce))) (q (q (w 0x18ee26d85510a26 0x28365088a631419 0x176c18783df1591 0x1d044668add02d6) (w 0x186c3998739118e 0x298e599851309b6 0x222444c8d79112a 0x2b26442888d1122)) (q (w 0x298a756c3df02d5 0x11bc5c04a638b5a 0x2bcc4a48f169703 0xea44d48abc9e17) (w 0x26ac46b83570e56 0x144c2a8861b08b6 0x35e42a88ab691af 0x144c30d88891132))))) (q (q (q (q (w 0x2af62438cfe956f 0x3c760fe81f71401 0x186c2a889bb02d5 0x26ee261878082d7) (w 0x21bc78fc4c310b9 0x1a742d688d69e43 0x1a7c35486bd0d16 0x10ec0b548d7926a)) (q (w 0x133421a8583075e 0x235c2d6851309b6 0x1aa435e868b0d3a 0x5ae49a869f1246) (w 0x5aa21ac0f71ac9 0x17d41f9843513aa 0x122c318416b8ba2 0x48a0b5c3f302d6))) (q (q (w 0x160e066843b9db2 0x21720b5c3f302d6 0x1aa626188551e1e 0x315a46bc0f70245) (w 0x47c09282130d52 0x3ec5428a7114ea 0x5ac1f9843514d2 0x326a0b5c3f30b06)) (q (w 0x1aa621a83f313aa 0x11c4249896312c9 0x5ac1f986a9019a 0x27565d183dc92c7) (w 0xcca62bc9631e21 0x376c22b83f51706 0x315c0668471141e 0xfcc2fa816b12c6)))) (q (q (q (w 0x24b4499416b8ba2 0x84c2fb87a512c7 0x1d7c41281250262 0x21a47788a85023e) (w 0x2a0c010886107e6 0x3d46b24b8382d6 0x2e0c1f98923104a 0x372a5c1c16b0042)) (q (w 0x241c0b88a2d044e 0x2745b58a4f050a 0xfcc4b28d6501ea 0x2ec262bcb83019a) (w 0x11547858a430846 0x33462b84711bb6 0x17445c1816b1702 0x108c30c85fe98af))) (q (q (w 0x89c0ea840b03b2 0x132c26481f708aa 0x31ec09983a913de 0x341c090804f009a) (w 0x33462b80111212 0x5ac2e883f31706 0x315e30885ea9707 0x34dc63dc09f1211)) (q (w 0x2e0c53080cd141e 0x5ae1f985d102d6 0x1746235846f1531 0x1cc639884f11779) (w 0x1cde58a84f10e6d 0x2e0e1e484710ba1 0xc84511838f0e6d 0xd445de4c9b8756))))))) (q (q (q (q (q (q (w 0x20926e5c3a90e62 0x1aa41df4ed98bee 0xcd41808b14877f 0x2db2354c3ab00ce) (w 0x21845a687a50536 0xfcc3544b4d8042 0xefe1df816b0792 0x10ee06683f30875)) (q (w 0x1aa627884f30b0d 0xf243548b831e2d 0x11c46348a249707 0x33450883c90d52) (w 0xea2634c16b077e 0x27f4785c4551796 0x33450886a918d2 0x5ae0b583c9077e))) (q (q (w 0x1b5a1dfc2c512a1 0x21743c087a30b5a 0x2094261885b10be 0x1b5e30f81250262) (w 0x1b5c41284651e3d 0x25cc63a8a688daf 0x284653083f30996 0x1b5e41286d71375)) (q (w 0x3bec0b585fd14c1 0x31c62949bb82d6 0x121c67f8a9c94d3 0x31a621d89ba98a7) (w 0x33fe41184c1104d 0x3c3e44084c110bd 0x341c0b58c6919fd 0x32420b5c9bb07e6)))) (q (q (q (w 0x125a4ddc9410c26 0x3b6a634c3691542 0xc8c6fd8c69086a 0x31a473c8bd898d3) (w 0x324678683a897b3 0x137c1f984cd17b2 0x17f4415816b0bf2 0xfcc63483aa97b3)) (q (w 0x31a65ec816b13fa 0x14a42c681d9043d 0x137c5528c691612 0x38642fe85f91ad2) (w 0xc325ecc16b17b2 0x122c1d283231056 0x129c254816b0bfa 0x258c4344bd997b2))) (q (q (w 0x20943af85f70426 0x49409881330f4a 0x3a8c4b1c02110c2 0x3d44124c6997b2) (w 0x36b2525ca4b17d2 0x134c6348dfb88ee 0x2f644a6896309aa 0x247c2b3821e98d3)) (q (w 0x2c242948a2b0b1a 0x24cc5528b4d10de 0x17ec2fb84df10da 0x386422d8a7d104a) (w 0x21ac0b5894d099a 0x159e5ec802118d2 0x17dc6b38d1d1265 0x1e94412829b0bf6))))) (q (q (q (q (w 0x187c092813114fa 0x21bc7518b4d8042 0x159c24c8bd90042 0xe3c3098b149cf3) (w 0x39e458485291e3f 0x84634886b0ace 0x29822b3c16b17b2 0x159e2b38bd99e22)) (q (w 0x2f5c61d814718e5 0x2f140b54bd78652 0xc9c6784c3b8ace 0xfcc2c1856698d3) (w 0x1a6c0d581489cf3 0x1d82788c83910ae 0x3c42791c4c10772 0x4ec26089c70b62))) (q (q (w 0x7b40f48e6d1b92 0x147c72685df0c3e 0x3bf430d85e10a3a 0x1fc426087f49e23) (w 0x28040af8f111e4b 0x1784288891f0a12 0x1a3434888d3119a 0x3c9e26f816b0c36)) (q (w 0x33fa784cf090eb9 0x23447938f298bf6 0x29741b9829b1e12 0x116c51281250266) (w 0x294477e84cd09a6 0x39e42b38ad114a6 0xbf44844f279876 0x159c06684c708aa)))) (q (q (q (w 0x159c06681211e4e 0xbf661d8e791e52 0x39e63d184c10f4d 0x3c9e2fd8e990c19) (w 0x2544347866d12be 0x3c3c73c82c5152e 0xa6c59f854f0ac6 0x187c30d8a5314ba)) (q (w 0x4c40928ad11876 0x2de42668a2508b6 0x160c17e86a90ace 0x26d2795c56707e6) (w 0xb14529866d0536 0x131c73c83ff173a 0x126430f81250262 0x38fc2ff4f2d9e1e))) (q (q (w 0x26ec75a8c3b1e5a 0xbf43548f2b019a 0xa1261dc16b0ace 0x115422b85a70a0a) (w 0x38fc2638a029c7f 0x3cac4dd8c3b153a 0x5ac3548567019a 0x12ac75a42fd85fa)) (q (w 0x24fc73985ee8acf 0x289459449bb960e 0x30ee27b8c891292 0x162448f8a2d1361) (w 0x13642a785110502 0x165c30485dd0452 0x1d044af88cd13a6 0x1a34347869110fa)))))) (q (q (q (q (q (w 0xa6c4da8a970942 0xb145768a530cda 0x39e452e83df0846 0x2894092813108aa) (w 0xf3c1ed8a5716f2 0x33417e861f0c36 0x10ec7878a5102d6 0xbf4265812093a7)) (q (w 0x31ec2054a2d819a 0x274c268813319ea 0x10ec516845505fa 0x36f44a349d3819a) (w 0x2eb457688350536 0x442058d4f0846 0x3b3c0af817b17fe 0x49430d89d30bee))) (q (q (w 0x4840998f0914ba 0x10ec0b58a2d08aa 0xbf409084c9019a 0xca4517443b819a) (w 0x33421d83c11912 0x10ee17e816b09ee 0x274e21d8a1105f9 0x29d43d1864110bd)) (q (w 0x209428885290986 0x4cc5d18ae914e2 0x134436b84df0262 0xebc0b585f50bfa) (w 0x274c21d8a6105fa 0xd341a18a7293a7 0x274c25484a7061a 0xbf40b58a6714c2)))) (q (q (q (w 0x337c28449d38876 0x3a6c1238ebf04fe 0x274c0b583c907e6 0x132c4b984df0bfa) (w 0x111c3be4a1185fa 0x2b8c7254447906a 0xf245008446945b 0x20c2223c2fd0796)) (q (w 0x17bc288828711e6 0x186c50084470bd6 0xf2c1e483af0c3e 0x111e1ef89d305fa) (w 0x111c0bd8a451afd 0xeb424b830f0dea 0x124c07d83690166 0x49417e83cb0792))) (q (q (w 0x10ec50884d1104a 0x274c2fe84df145a 0x17f41f987c302d6 0x123c08f4435886a) (w 0x10d617e84350992 0x258c08f80f914ed 0x274c17e83c91506 0xfcc525843b086a)) (q (w 0x10d4541802112c6 0xbf44e983c90876 0x33fc21ac5f907e7 0x3c6221dc3f30bf6) (w 0x10ec41280cd1912 0xfcc17e84f70bf6 0x5ae0b584350042 0x187c30d89b30c11))))) (q (q (q (q (w 0xd8e1b18a2485fb 0xfce4428ab71119 0x9bc2ee82291add 0x2af221ac61f0c36) (w 0x2254186443b8a5e 0x1faa223c47108de 0x1e7440a8817147a 0x206440f881b103a)) (q (w 0x26f4599496382d6 0x224444a88891af6 0x5540ac888d1132 0x131467849b382b6) (w 0x129c254830d0686 0x22242898e5e937b 0x226444a8d79110a 0x122c5db49d3911a))) (q (q (w 0x2f1464d45378a6e 0x28be19089409423 0x290a4dfc61b137d 0x2c1c5214a3d9b26) (w 0x125a525c4210856 0x5ac4034a7198f2 0x49475e883494e7 0x17f453989d90262)) (q (w 0x29de2fa84d308b6 0x227c3d68a1d1145 0x36247228950943b 0x2ade09881250c3e) (w 0x2adc4f388cf1e35 0x29da467c133024a 0x19b41df4a778bf2 0x2cfa1dfc61f1e1e)))) (q (q (q (w 0x134c092861f0ac6 0x2ffe7918822957b 0xdc263cc04700c1 0x27b463c8395009e) (w 0x2ffc2bd854f0c32 0x84c098861b0bee 0x49446886931352 0x48c26981331e12)) (q (w 0x113c0af8f111e4a 0x137c1b988eb0a12 0x250c34688d30426 0x16ac2f0851113ce) (w 0x234434888cd0bbe 0x39e41df8abd1dfa 0x4945288a250262 0x186c22d81331e12))) (q (q (w 0x29dc52d89d914a6 0x3c9a1b8c4d302d6 0x257c1628b3f0a9e 0x187c7878a970d1e) (w 0x4942f9861b1cf2 0x3aca475c4d30262 0x186c2bd860d1e46 0x2af42a88b88957b)) (q (w 0x84c16285b70b72 0x43374abd9e12 0x2af42f98f0e8003 0x17842ef851f0a3a) (w 0x1a4c4af88cd1352 0x3bf4468868f0d22 0x3c244ec837111d6 0x29dc52d8a531cf2)))))))) (q (q (q (q (q (q (q (w 0x134c09281310266 0xdc622d816b0c36 0x1a4c1dc82131659 0x254417589f9163a) (w 0x1d32337c61f0c36 0x32c09048eb8256 0x5ac68b880a94ef 0x1cdc5648a1a957b)) (q (w 0x474059844f187a 0x186c2fc848f09be 0x131c24c845b0c3e 0x111c1ff82910956) (w 0x2542247c46b0952 0x35e43d582c50252 0x21e239bc61f1132 0x19342a88ac98982))) (q (q (w 0x392441c464d9dfa 0x1f5a596c61f0c36 0x3bf25c4cc0d13ba 0xe3c5968b89167e) (w 0x18344a885b90b6e 0xb1424c868f12be 0x2a5c34888cd0bc2 0x12d473c861f0252)) (q (w 0x29444a08f0f144a 0x294c148861b08b6 0xdc455e83ff091e 0x12d6564885686e3) (w 0x19ba55ec16b1809 0x187c162895115aa 0x34924a8c133024a 0x177c4e3857b0b62)))) (q (q (q (w 0x23344d4851f0a3a 0xee4348869311e6 0x1dc442f821318d6 0x22ac3f3884d112e) (w 0x186c55b8951116a 0x2b2609981250c3e 0x154409f8093114d 0x1f2c17e86590d72)) (q (w 0x4fe27485d50a26 0x2b542d68d870aed 0x4fa32cc61b0bba 0xee4053413f908a) (w 0x1dcc3d7821318d6 0x1ec43db87a30e9e 0x2b561b884cc8d73 0x26d4596c1290f11))) (q (q (w 0x1eac2fc82c51af2 0x129c256830d1132 0x187c56a84990952 0x2c725c4c5f5157a) (w 0xbf42ea89f91c06 0x19be09981250cde 0x19b23e8c9710fa1 0x49430f89b51e52)) (q (w 0x5ac52d828f09aa 0xb1456a849914a6 0x3c5c7878c151cf2 0xdc65c48a5106e2) (w 0x2982054c2130151 0x217a4b8c3710bf2 0x17f436b4ad58986 0x28dc26985f50daf))))) (q (q (q (q (w 0x25c41b88a6714c2 0x25c6232878086e3 0x1e743ab83411031 0x1d263a483709713) (w 0x254c4078b89102d 0x312c1148c5f1402 0x28cc22a85a90166 0xc2c210842b1422)) (q (w 0x1d245e284bd09c2 0x4cc26383ff180a 0xdc40b581250262 0x4a4096874e8e93) (w 0x2e266d684d492a7 0x113c1098ca10ec9 0x396c25e83ab122a 0xc2464488890d52))) (q (q (w 0x2e240ad815502b2 0x301426a845b1606 0x1d261b8816b0e92 0x1d245c4c5fb106d) (w 0x4946028a968e93 0x2cea5ffc16b0c3e 0x1cf434a83ff180a 0x22bc3da82c513ba)) (q (w 0x22dc4548a111826 0x5ac30f8749112a 0x1d262f9849906e2 0x116c30f8c67167d) (w 0x5ac2698c05024a 0xdc43a484cd144a 0x21dc540889a9677 0x257c466883113ce)))) (q (q (q (w 0xb145ff868f0d22 0x1eb410989149503 0x2a043d8874f0f5e 0x11ac22d85fb1cfe) (w 0x5ac60281330262 0x133426983711676 0x323a48acb890e92 0x22643d587650682)) (q (w 0x39d2540c8751112 0x4cc0988a81122a 0x5ac3a484d3180a 0xd0443e47498be6) (w 0x16b458e8d89114e 0x144c4df49159c5a 0x39143d787ad0aa2 0x187c48a89b5058a))) (q (q (w 0x231c0b684fc922b 0x352c26d868d077a 0x1dc445888a311a2 0x22d444b881f1156) (w 0x28441ff893f122a 0x137c21983970932 0x30140998131024a 0x1cc41d4489782d6)) (q (w 0x1db24dfc3710e63 0xd5c3b487711356 0x1cb434a83a911a2 0x28744df8ab713ce) (w 0x133422d846b1cfe 0x4c40998c05112e 0xdc40b5861f024a 0x36b426948978e92)))))) (q (q (q (q (q (w 0xdc444b89ab89aa 0x11ac73f8a22912f 0x284430684cd0a9e 0xd0434788af12be) (w 0x1dbc4ec82c517fe 0x4c409987b51b16 0x207443f83710c36 0x225c45488b702d6)) (q (w 0x2a0244bc3711356 0x204c098813313b2 0x1aa44d949ab82d6 0x134c24c83ff0522) (w 0x22544098bc51356 0xdc40b5861b112e 0x1ac0a448978e92 0x147c4e385b10d36))) (q (q (w 0x1d9c44f87fb0a3a 0x17843d688430fa6 0x23342ef89e71c9a 0x2804177868f0d22) (w 0x3132035c61f0c36 0x113c62c812301ea 0x5ac1d58c5f0656 0x226c76387fc9357)) (q (w 0x2712035c06b0f1a 0x13f405a822b0a2e 0x136c63081e904da 0x1dbc4508dd30002) (w 0x22a445987930f6a 0x20743f1884b1126 0x234c33f88c70c92 0x1a34348806b1006)))) (q (q (q (w 0x3b444d58a0105de 0x39fc1b98b83180a 0x289409281310266 0x3c5c269845b08d6) (w 0x5ac30f861b1282 0x644b874906e2 0xef40b680b918c1 0x4cc3c487650426)) (q (w 0x204c272861b024a 0x28c42f0406b82d6 0xffc3fc829102d2 0x1354269845b1356) (w 0x223426d851300d6 0x22445e28b83110a 0x444a88131112 0x5ac30d8749112e))) (q (q (w 0x61b88433072e 0x24520b6c0c51781 0x1ec4458887b0942 0xef63d8876b0256) (w 0x192608f848d0751 0x1e3a3a4c8eb0ee5 0x2c7a44bc76b025a 0x1d3a475c61b058a)) (q (w 0x187c58e87711a3a 0x26fe0628a0c9367 0x22644ec8d791a39 0x4942fc87ab1026) (w 0x135424c84ad146e 0x5ac30f8e91099a 0xd8c1d449c78002 0xd8e4e3800106e2))))) (q (q (q (q (w 0x1ac10f858d1119 0xe5c44489ab09b6 0x22140ac81550866 0x4cc27784f11176) (w 0x17e4247889109a6 0x271c1b188951026 0x6000837102d6 0x40108b4d10dd)) (q (w 0xd8e26684d50932 0x225423285f90e6d 0xd8c7488a3710ca 0x13540988c0507fe) (w 0xd8e000816b099a 0x1e92247c0011965 0x21bc098895b16da 0x252c1b1845b1d2a))) (q (q (w 0x123c436816b10c2 0x48a247c0010042 0x5ac1b78aa1186e 0x123c2fb893290cb) (w 0x123e0008021104a 0x2ffc3b849338bf2 0x1cb414e8695054e 0x14442c085e109c6)) (q (w 0x187c30d8b3f177a 0xc1c099812508b6 0xd8c1b8800108f2 0x207a271c16b180a) (w 0x14240af82711b22 0x23342ef85e10a22 0x1a3434880b30cfe 0x138c55b8f1b0246)))) (q (q (q (w 0x186c2fe84950f3e 0x4cc09881250c3e 0x29c426f816b180a 0x423c841f135a) (w 0xdc451b84d31266 0x138e1b1845b091e 0x372c50e85fd119d 0x49422d861f09c6)) (q (w 0x134c60283630262 0xdc451b893302d6 0x17d42478ea9091e 0xc2c23c4371891e) (w 0x6000836306e2 0x310c46389b91b0d 0x31ac10985130d1a 0x250c1878aa31dfa))) (q (q (w 0x184c5c28931096a 0x298423783030be6 0x130443e43639e12 0xd8c65f437190b6) (w 0x297409281310266 0x294c55e84cd09aa 0xd8e0008a6108de 0x2d32247c0011b6a)) (q (w 0x84247886f0932 0x13045f584cc8983 0x123c751800106c6 0x11bc634436386c6) (w 0x130610980a4891f 0x22c47228d890c15 0x3abc701885e89c7 0x257c4d484e30a26))))))) (q (q (q (q (q (q (w 0x186c177868f0d26 0xb14052472d8c3e 0x217445b88a90772 0x1ae409282130e5a) (w 0x5ac60281330262 0x1cb64d9876e814b 0x3144168831014a 0x121c6298a1f157e)) (q (w 0xc1418085f90bfa 0x4cc09881251d22 0x123c24c816b180a 0x41b1846f099a) (w 0x123e1098c42814b 0x423780a509a9 0x1b5e2fc86d6814b 0xd8a467cad510e1))) (q (q (w 0x1e8a36bc0a50dae 0x1b5a499c7a50986 0x1a3a36bc3630bea 0x26ae53a895b9a76) (w 0x18a4dcc12907fd 0x18e042808b03ae 0x216a4e3c5f906c5 0x26d24f3c86d0986)) (q (w 0x24cc1628abd1372 0xd8c30f8499095a 0x134c0528f210b5a 0x233c36b89c713ce) (w 0x436b8a6d014a 0x116c32740a586c6 0x46da80a48c9f 0x1e9405487ac8daf)))) (q (q (q (w 0x4c409282c51c8a 0x4cc09882c50e9e 0x22c41098f148153 0xb144ee49b99146) (w 0x2944c680009423 0xd1c36c498d86c6 0x2940008305153a 0x1c236cc3630956)) (q (w 0x359c6c488cd1ab6 0xbac4da86910b5a 0x49430f861b0152 0x21c2038c16b180a) (w 0x4944d980711372 0x5ac60281330262 0xb144ad8bfe80e3 0x22dc3da88a9115e))) (q (q (w 0xffc4c686d900e2 0x1b5c1b184990956 0x23ba038c9c70262 0xc0c03884cd068a) (w 0x1c60528001060a 0x5a054c2c505f9 0x217ec777025a 0x1c426a80a5173e)) (q (w 0x2034261880a8003 0x17e4794407182d6 0x17bc12185a8814b 0xea2121c5c107ee) (w 0x90c25e8363975e 0x13840b6813102d6 0x131c00080a5178a 0x1c043d740a58bf6))))) (q (q (q (q (w 0x1a3c1628e4512be 0x187c30d82ef136a 0x2dfa0b6c131024a 0x29467946d78656) (w 0x2b4467940a58042 0x2960008021014a 0x20641628551166d 0xa1c14688170f3a)) (q (w 0x5b6098816b02da 0x56c0aa82a31345 0x17cc2fc80a48db3 0x10841878930814b) (w 0x250c57c84db09f6 0xdc425a864d173a 0x29845cd85111e1e 0x1a3c4af860d14a2))) (q (q (w 0x231c24c82c50c36 0x187c7878a970d1a 0x5ac52d828d1cf2 0x4c42638125197e) (w 0xd1c62b495b87fe 0x256c25789411262 0x256e2638a5114c2 0x1b645cd843b146d)) (q (w 0x5ac263895b0956 0x2bd44d582ea8877 0x29bc51b82c5051a 0x10ec49988cf00e2) (w 0x4c4092861f0c36 0x12ac1ff84c70932 0x40b586d912b6 0x14a45cc4071814a)))) (q (q (q (w 0x1c45688bd88877 0x2ebc1b740718002 0x40b583a918be 0x55c4d8858a9267) (w 0x17bc30682a30a9e 0x26d434785ab12be 0x187c30d82c5152e 0x4cc092800102d6)) (q (w 0xa9a4adc4c70932 0x232626d81691192 0x1ebc3d987ad0f36 0x20124c6c61b0e9e) (w 0x22d445588a31192 0x186c4c6895b0ee2 0x14440998131024a 0x1b645cd8535173a))) (q (q (w 0x131c052800102d6 0x207c4ad879c9193 0x2e6c29a81311192 0x294000816b0db2) (w 0x81459248c9898e 0x1e743ab85ab058a 0x29fc14685ef103e 0x186c49988c9050e)) (q (w 0x4cc09881250c3e 0x346478b83ff0932 0x436c8071014a 0x28f2464c4c702d6) (w 0x346478b88c9178a 0x1b642638071014a 0x2192464c16b0002 0x232403883a90706)))))) (q (q (q (q (q (w 0x28dc297853690cb 0x2efc26380a51736 0x12a4253816b0db2 0x403888650956) (w 0x21963548bbe8a6f 0x20bc4188a11106d 0x136c6dc48c98f3e 0x2c242c38a790a22)) (q (w 0x231c4af860d0a9e 0xd04346868f1506 0x186c25082c5152e 0x218403881250c3e) (w 0x4c43d280a510da 0xa3409980210ebe 0x2b4453e816b1296 0x21a477280010a6e))) (q (q (w 0x14dc5688021104a 0x65c68540a58002 0x24ce6df85290a12 0x1df24adc0bd0ef9) (w 0x1b64648498d851a 0x14dc266807102d6 0x2982038c0a50002 0x11c4269894d1bf6)) (q (w 0x296000807109aa 0x11c42698a67146d 0x403884d508ee 0x14de32484d28003) (w 0x6052800100e2 0x3472038c0f919fd 0x17ec33680a58c3e 0xf6c784812719fe)))) (q (q (q (w 0x39e44a08f0f0932 0x296c52e82911826 0x45288a5302d6 0xf740388a848c93) (w 0x244c0628a550c92 0x2984519830d0842 0x41c48a51098a 0x1c4794872080e3)) (q (w 0x123a038c00114c2 0x2842247c001075e 0x19342bb870712be 0x17ac57685111dfa) (w 0x39e4210842b15f2 0x2504609830d1e1e 0x294425a83af0c36 0x41c484c50932))) (q (q (w 0x114a2bbca6100e2 0xd341a185eb0b42 0x1c42bb87210c93 0x1c65308001098a) (w 0x23c05c80690c5d 0x6544708c4700f6 0x39a41248149031a 0x1f2c34d81fd042e)) (q (w 0x1f3442889190b12 0x11a42508511107a 0x153c27585570ab2 0x23ac1df83c70bba) (w 0x186c79483710cda 0x3c240b58a5b075e 0x294452b840f07b6 0xb1452e81250002))))) (q (q (q (q (w 0x5260988e791e1e 0x251c4db86ef02c1 0x11a441e8e6b0d36 0x2d9c2ee84eb0aae) (w 0xdc433688eb077e 0x3c941028cff0bf6 0x257c46686470292 0x1a3c34886930cfe)) (q (w 0x186c7878bff0d1a 0x3c242b78a530c3e 0x294452b840f07b6 0x4c473c81250002) (w 0x5ac52d89d914ba 0x5862fb8cfe8293 0x29445308b790292 0x84c0538c6a8293))) (q (q (w 0x297478489d9014f 0x296c00083af0266 0xebc05343bf82d6 0x4a405440a78002) (w 0x331c0538f088153 0x414884d108d6 0x5ac52d8a5114c2 0x294c78783bf14ba)) (q (w 0x12d403881491dfa 0xfdc57c414982c2 0x17c20b0c471164e 0x2b8429485c90546) (w 0x7e479243bf95da 0x161427e815f02d2 0x136c21185eb0a22 0xdc41df894315f2)))) (q (q (q (w 0x231c52b816109be 0x2a5c053868d1dfa 0x294425a80010c3e 0x3c240988e79024a) (w 0x11c4268828d0266 0x2984038814914ba 0x18622bbc16b14b6 0x171464b864d9562)) (q (w 0x19b6000816b14ae 0x17cc383c4df15c1 0xf741c58cd70546 0x84c47985110be2) (w 0xebc09281331e12 0x296c52e828d0002 0x15dc787866d1dfa 0x134430d861f14a2))) (q (q (w 0x1c40a48a6108e2 0x3ab457c47cd82d6 0x17ac2d587cd1286 0x23cc34685110e82) (w 0x19b477e821318d6 0x15dc78785f306e2 0x4940998f09051a 0x52423884d114ba)) (q (w 0x41d7861f0c36 0x296c52884b514c2 0x3c3a038c07102d6 0xa1c52e85f3014e) (w 0x3c240a48d990e42 0x1c41ea83d71dfa 0x1c60008a61096a 0x32240908bcb0d7d))))))))) (q (q (q (q (q (q (q (q (w 0x13241e284f7160e 0x20620a4c001098a 0x20dc5d680a718de 0x17ec114811f189a) (w 0x108421580b30b52 0x5ac30d89491e32 0x131436b84c90792 0xdc60a484e10002)) (q (w 0x2254644848f1119 0x41e4812d06e2 0x27a21b8c16b180a 0x1d3c05985a9058a) (w 0x3c64210842b12a6 0x1d943b889491826 0xf141e5816b0eae 0x123c44d44b58002))) (q (q (w 0xdc445488a50aef 0x41e484b5025a 0x526038814909c2 0xf2c1e483bd115d) (w 0x22a21b8c00100e2 0x23cc6a580a7122a 0x254c1b8872d0426 0x5ac30f861b180a)) (q (w 0x1c41e583c9075e 0x274c60983bd8002 0xebc0a484df127e 0x424c83c50792) (w 0x1fe20a4c3ff00e2 0x15f40fe820903f2 0xc3c56e88c70e0a 0x17cc448893109b6)))) (q (q (q (w 0x1d9445d8513030a 0x22546448889111a 0x12bc277815509e2 0x131436b8149127a) (w 0xebc0b5861b0992 0x1c400083cb0792 0x41e08c3a8293 0x29c2bb88a88413)) (q (w 0x186c10988f31a96 0x301400083af0c3e 0x144c21a43ff82d6 0xffc3ab876f0ece) (w 0x1a34348867f119a 0x4942fd88311e36 0x403883cb0792 0x13440b58c0509c2))) (q (q (w 0x289478c83f70166 0x52400083c11292 0x29a21ac0710412 0x226444687650522) (w 0x10d444a88131112 0x1c41e583c902d6 0x49447944358002 0x3014289821309a2)) (q (w 0x1e4c3c5874d0f1e 0x5ac30f861b144a 0xf2c1e483c1075e 0x10d43c482090002) (w 0x1d3a21ac14900e2 0xffc3b087710942 0x4940988371077a 0x301400080710796))))) (q (q (q (q (w 0xc41b843bd82d6 0x403883c90d3e 0xffe09683fe86e3 0x1d9c531847d0c75) (w 0x1d8c3b8876d163a 0x1d443ad87690ec2 0x24fc1e583ff0ede 0x1c41e4843509be)) (q (w 0x1b5c1b843ff8002 0xffc4468a25137e 0xf040b58c05077a 0xf2421a84df127e) (w 0x111a1b8c00100e2 0x116c2358a2507e6 0x137c49f83c1075e 0xd021dec0010792))) (q (q (w 0x1dec3a6878f13b2 0x1dcc3ca87850f1a 0xf2c1e4816b0262 0xdc4268800100e2) (w 0x5240388435077a 0x1c41e4883086e3 0x144c41a43bd8002 0x1d621f9c82d077a)) (q (w 0xfcc47983ff8426 0xf2c1d7861f0c36 0xef4092800100e2 0x17cc26f893f0bee) (w 0xdc460280710792 0x123a1b8c00102d6 0x22343b28789025a 0x11ac51284471912)))) (q (q (q (w 0xf241e0837109a2 0x52403880010796 0x3b940538a7c8293 0x5ac412894b051e) (w 0x1d7c1e48a8310d2 0x401080710796 0x526010814910de 0xdc607a80f90d3d)) (q (w 0xef600083af0dbd 0x46c02882b91061 0xa8c4768a1904ae 0x17bc5468c97159e) (w 0x128414680a50b56 0x49409887b10f1e 0x1a7c0b58819078a 0xf046ed89bf0792))) (q (q (w 0xfce23886d70002 0x10d62388ddb1495 0x21ec1f98ed11301 0x252421a84d1072e) (w 0x41e483c51bb6 0xfce0a4847100e2 0x144414381fd11e5 0x31dc28385ef18ba)) (q (w 0x8245eb84df1cf6 0x5ac30f861b0652 0x134409286d7075e 0xf146ed8949086a) (w 0x11c403880010792 0x1d9a104c3f30292 0x1eb4451889b1b6e 0x4c409283cb10ee)))))) (q (q (q (q (q (w 0x376c4a4843509a2 0x1c400083c9078a 0x8241f9814908e2 0xa34162877288fb) (w 0x1c3c34a88d105da 0xebc30f861b1426 0x2eb2247c2130002 0x31840af8169148a)) (q (w 0x12d630d89350f2a 0x21e43d784a102d9 0x84c25a848f0f1a 0xf044df86d70796) (w 0x10d42688131024a 0x115405985ab07e6 0xf141048a430846 0x11c46ed89490792))) (q (q (w 0x11f400080710292 0x154414680a882db 0x1da43b8874d0e9e 0x134409883cb02da) (w 0x16ac1f98949086a 0x376c1e282091486 0x403883c908e2 0x6dc61240a98292)) (q (w 0x2a44b187bf02db 0x1b5c2e9816b0bfe 0x4c409283c1137e 0x82421a84d11aee) (w 0x376c4a483c9078a 0x4038814908e2 0x376c4a4820915e6 0x403883c908e2)))) (q (q (q (w 0x304c35b40a98292 0x82600083c50262 0xfce109812b1259 0x1e9221ac36f0759) (w 0x5244a6820907e6 0xf2454183cb0ebe 0x2184434800100e2 0x209477280210152)) (q (w 0x20d2010c0210152 0x142428888331932 0x2554348815f119a 0x49430d82c517fe) (w 0x17e426f816b180a 0x29cc098879f0042 0xfd422a85fd0166 0x8400084cb14ae))) (q (q (w 0x2a62fc802080e3 0x1ec05a80b91619 0x634107819512aa 0x1a6c35186ef0a46) (w 0x11a423385dd094a 0x191c5648d8909c6 0x1a44349895f119a 0x39143c78bff0d1e)) (q (w 0x1f6c423888b0f62 0x1c442c8819115e 0x4c409283af0c36 0x2a427b816b180a) (w 0x8409986a50002 0xf545bb8a5680e3 0x27d203dc0010996 0x119c052868d094a))))) (q (q (q (q (w 0x36245ff84db08d2 0x1e3c456889d1592 0x22bc423888b0f62 0x8423d807100f6) (w 0x301409881250866 0x20ba038c0a902d6 0x84038807b8bfa 0x33ec4ef895480e3)) (q (w 0x148c5b18509031a 0x177404984db110a 0x1d0446686ef0d76 0x1a44234869b05fe) (w 0x1cdc25184a50d1a 0x1e2405282c517fe 0x22244488d790f56 0x13c442088951026))) (q (q (w 0x2a426f807109ca 0x49409884cb180a 0x11ec000816b0c36 0x2de2038c4330042) (w 0x24e00083d5146e 0x1ec43b5812b0149 0x126425384ad198e 0x3c408a40a58002)) (q (w 0x225c5f282bb1c8a 0x11ac5128cc7071a 0x362405284d108b6 0x206445788ad051e) (w 0x40b5861f0126 0x1c603880210152 0x1c4049c5fd1055 0x17f441b40718042)))) (q (q (q (w 0x1c60108071014b 0x205ac34308a5 0x128c09f4115937a 0xf1c28e855b0aa2) (w 0x11ec32c89510cde 0x1ae416281250042 0x4fe2b781330262 0x526454848f0edd)) (q (w 0x4944038833027e 0x1a3c4af868d0e82 0x1a4c4d48691119a 0x5ac60286b917fe) (w 0x17f42b781330262 0x4fe03884330042 0x1db445380a70f21 0x26a41ff8a12832b))) (q (q (w 0x186c2d685df0e56 0x1e4a104c001075e 0x3014104876f014e 0x654417820982d6) (w 0x116c2358cc705ff 0x17f408a84d1180a 0x456010800102d6 0x452053c0a70ef9)) (q (w 0x20dc03880a9027e 0x1f42054c0210bfa 0xf740998c7514ee 0x15bc05483050612) (w 0x17d4010800100e2 0x24ec00040718042 0x125c08d89fa8153 0xfd422a84530746))))))) (q (q (q (q (q (q (w 0xf141e0830d144a 0x8408ac0a90002 0x32c626413f80e2 0x1fe408f812101fa) (w 0x221426d806b077a 0x1d942fc810f1176 0x22544098889111a 0x13bc0aa815909e2)) (q (w 0xf241e5813f02b6 0x40b58071072e 0x2e8a035c4330042 0x42558a371baa) (w 0xc32038c4711bb6 0x125c5d783dd077e 0x5ac57c84550236 0x4cc6ed81150002))) (q (q (w 0x456238807109a2 0x295c09fc5fd1061 0x2e8c08a83f51bb6 0x842fc84df0002) (w 0x1eba1d1c06b08e2 0x29cc3ac8641091e 0x4c409283af0bfa 0x28d428884d10266)) (q (w 0x2e8c08a83f51bb6 0x1c42fc84df0002 0xe8c03584710042 0x84c14688f2877b) (w 0xef440f87710f2a 0xfd451a85110746 0x187c30d8ba3022a 0x376c00083af02d6)))) (q (q (q (w 0x4cc09285f909be 0x11c4010807109a2 0x1ae01085f500d6 0x2b9a038c2c50981) (w 0x141c2d684c31d02 0x17f426f89e7104a 0x28dc1a1834d0bf2 0x299c52b8a750aa2)) (q (w 0x29bc25588cf094e 0xebc24c802100d6 0x4560358f210002 0x24ea1d1c88d0619) (w 0x8408a83bd8126 0x1ac5ec41158002 0x41e4813e87e7 0x1d3209fc3f30042))) (q (q (w 0x16b451c878d014e 0x233403588250c36 0x30140928f1b0d22 0xfcc1e5813f02d6) (w 0x52440e40a78002 0xfcc1e58195014e 0x17f42fc813f0002 0x301409881250042)) (q (w 0x842fe883702d6 0xfcc1e582fe814f 0x17e4147813f0002 0x134422d80210bfa) (w 0x206a0a4c115014e 0x5ac0a488170412 0x4fc00083f30796 0x116c01085fd0bf2))))) (q (q (q (q (w 0x20d408a80a709a2 0x17f441b80210bfa 0x29e01085f50042 0x20ba035c06b1df5) (w 0x4c40928759091e 0x20c441b816b100e 0x403583cb0792 0x1b6403580a90d6e)) (q (w 0x17f4053802102d6 0x601085f50042 0x20d2010c0f91509 0x162c0fe806b97b6) (w 0x3c7459740a78002 0x276416b80a71bba 0x38fc40340a78002 0x2a62fd85f3153a))) (q (q (w 0x234c49784811cd9 0xa1c0af82ef0d1a 0xa041428d6d06f6 0x37744038f1d1322) (w 0x17ec24c80a70152 0x12f418485a707be 0x42f984550842 0x1a3c4af88c8814f)) (q (w 0x23e472282e68153 0x29141bd8a050152 0xa1c0828e3f1866 0x29c57685ef0bd6) (w 0x2c0268ad70666 0x10842d080ff097a 0x32fc22a84570806 0x49409881330236)))) (q (q (q (w 0x17ec2f9849909aa 0x3272053c00101c6 0x4565b780ff018a 0x48409fc0cb0f85) (w 0x526264811501d6 0x1ae000806b100d 0xdec0b5c2050eb1 0x65600081fd03ee)) (q (w 0x1ac104c9530e91 0x13407683db032a 0x2a4177406b9202 0x17ec48085f30932) (w 0x81c41840a99bba 0x7f40fb837b032b 0x1e7a17fc0011202 0x2a41f9c77d0252))) (q (q (w 0x334602806b05fe 0x524076804d0242 0x29c26485fb0be6 0x2a600088d880d7) (w 0x52631486231161 0x22ac42f8cd91101 0x140c066824285ff 0x17ac008891308a6)) (q (w 0x45421081611aee 0x1924609830d19b6 0x13241c4806b1bb6 0x1ae2fd85f3014e) (w 0x17ec09180c5027d 0x189c5ae40a780d6 0x49460288370f3e 0x42fd89010be6)))))) (q (q (q (q (q (w 0x1e7c1a08830822b 0x209c4178759106e 0x48c0668114827f 0x20dc465879e822b) (w 0x12f456b858b03fa 0x4942f98cbf02c2 0x240403581150992 0x4fa0b0c0010bf6)) (q (w 0x584403898d150a 0x4fe03585f30bf6 0x16841998e3f0bd5 0x4fc066845508ae) (w 0x29c005806b022a 0x1ac08f85f3197e 0x1f62035c06b1856 0x1e9a053ccd90002))) (q (q (w 0x201a08ac7850252 0x269c0fe8a0317b6 0x11c441a84c71182 0x20ac2378c1307e6) (w 0x240209fc0010bf6 0x1cf434a8a971406 0x1e7c14d813f1192 0x304c41a877d07e6)) (q (w 0x1264238846f098e 0x17ec2f988371056 0x170c576406b80d6 0x5861c487e0827f) (w 0x2d62121c5351599 0x376c52143338002 0x11f61ae86ca8683 0x2172247c5131c05)))) (q (q (q (w 0x18ac43f44a38c56 0x3fc72a8456894b 0x250225ac909019a 0x301417744bd88de) (w 0x189c31588b68983 0x1ddc010874c8987 0x254a263c1290256 0x1dcc35080f9150a)) (q (w 0x131e3858a77098e 0x2bea264c68910bd 0xb646ec44e38842 0x140e313888089cb) (w 0x1392291c3b900e1 0x5a43ab45779256 0x54474145a18ece 0x14360b9850c8b4f))) (q (q (w 0xcbe197817d0a1d 0x37a2bbc57713b9 0x6dc0a140df8c4e 0x22740b488188c37) (w 0x18ee21583408c3f 0x1352320c0010e89 0x2f6a323c3d70266 0x2cb43d546498002)) (q (w 0x131e09284c68cb3 0xa02336c0011525 0x138c66e444d889a 0x2172271c06b158e) (w 0x35d45c2466f93f2 0x31c0a1467f9826 0x110a344c28517c2 0x424144438002))))) (q (q (q (q (w 0x120600084808907 0x112223fc00108fd 0x422544498002 0x111600084448897) (w 0xe72242c0010909 0x41cf439d8002 0xe6e000839a873f 0x232a1d0c0010741)) (q (w 0x432246918002 0x1a960008a908c8b 0x237235bc0011575 0x431046b98002) (w 0x1aee0008aa88c43 0x1d1a35fc00111f5 0x418f46d78002 0x1b7e0008b52863f))) (q (q (w 0x1be21bdc00106f5 0x459546ef8002 0x12e600084b88df3 0x23a2395c0011749) (w 0x4338472d8002 0x1cde0008aaa8ce3 0x243239ec0010e85 0x439f47438002)) (q (w 0x1d160008c868e7f 0x79206dc00101b5 0x472b41e58002 0x1d260008e3a8e8f) (w 0x27923a8c0011ced 0x474247638002 0x1f360008ea08ecb 0x38ba3e8c00111cd)))) (q (q (q (w 0x42a147d98002 0x1f8600088c48a87 0xfa2000c0011dc1 0xe841d9806900da) (w 0xece18a835d0abe 0x162c1d4838516ad 0x30cc0fd43e98792 0x17dc41948419ac2)) (q (w 0x222e31388b5110b 0xdea271ca3709c5 0x112244bc06f03ee 0x189c43848c58d8e) (w 0x228c37684429193 0x1aa478646ed9a6a 0x31e2465c3c90752 0xe5403f81d7021a))) (q (q (w 0x189c40f410d8b16 0x234631388a2919f 0x16a2469c9890885 0x13bc52b444d889a) (w 0x2376313889891b3 0x17ec470c627106d 0x1dc2474c5f311cf 0x23ae313885f00de)) (q (w 0x1b8e18a86e30741 0x112a479c62710bd 0x23a444548f987be 0x896112858e91f7) (w 0x2b6c1d4800b1861 0x239e473888a921b 0x114a489c6271155 0x1dc248aca491796)))))))) (q (q (q (q (q (q (w 0x28dc26649198c4e 0x24b626585ee9257 0x361249dc47108a5 0x250e5768e4f04be) (w 0x19fa4a3c4ab0e41 0x97c151467f895a 0xefe26f83be9297 0x3c2a4a6c3cf1cc1)) (q (w 0xf641bd4951819a 0x254e17684e503fa 0x25560e784df1ac5 0x258e14f8cfd0bdd) (w 0x11dc62a802b0661 0x14365d582a10a1a 0x73c50584df0721 0x32a20e7c17b07b2))) (q (q (w 0x26424c0c17f065a 0x25560bd81f912aa 0x13524c4c5fd1065 0x8dc6cf49ab934e) (w 0x26d6063899e9367 0x15e24dbc0cf1801 0x14cc57b49b9947e 0x1eca4dec5f10bde)) (q (w 0x271e45a89bf858a 0x38924e9c2130ed9 0x17dc5de49e5833e 0x27a62008a9e93cf) (w 0x2bb24fac5651869 0x7641a449f98b8a 0x1ca450749fb9612 0x64c2924a0f801a)))) (q (q (q (w 0x257c35d45258af2 0x287e34a8620943b 0x28c63d98c2d1065 0x1d22519c7910252) (w 0xb14272474985b2 0x28f609880dc946b 0x1961d4806500a5 0xa040bc823d0281)) (q (w 0x256451c4a3f8506 0x89a4accd970b5a 0x93433a4a438266 0x143a33ac59d0b2e) (w 0x5f46864a4982f6 0x294603e81229497 0x3bfc03e4a539496 0x296e1e489fa94ab))) (q (q (w 0xece2af83b70765 0xede0e1824d0cc9 0x3d43ea86eb0505 0xf9c3364a5d8196) (w 0x29861f384848cdb 0x2e62531c4db16b5 0x29b62948a6789be 0x28ac1e781311c29)) (q (w 0x29be06f88dd0986 0x23bc091802b00cd 0xe14584847501c6 0x237451583cf177a) (w 0x29c626180df08e2 0xf9c53888fd12f1 0x239c1ab8f0d0a06 0xf3c23888c908b6))))) (q (q (q (q (w 0x37c46e84c31456 0x130c51583cf0752 0x22aa4bcc0df11ba 0x228c28886ed09b6) (w 0x140c584858707ce 0x116c4738a1b071e 0xf3c23888c908ee 0x37c46e84c31456)) (q (w 0xf9c469438f92f2 0x7ec24b815f0a06 0x87c00880490812 0x14d40eb807f00c2) (w 0x4342c583950a22 0x116c47385910b0e 0x134c23888c908ea 0x23742618a2b079e))) (q (q (w 0x294281404981be 0x153c47388ab16ea 0x11c44648d350092 0x116c1c788a30986) (w 0x29b4537897911e6 0x11c406f88e70b22 0x1582024c9790986 0x15340e1803d1c8e)) (q (w 0x1b1c3728aef0a8e 0xfac37386e10d66 0x144437684fb0dc6 0x239c45584db0b0e) (w 0x1f9c1b9845b0ade 0x228c1ab88f3109a 0x1241c28b091a6a 0x37c46e8a2b079e)))) (q (q (q (w 0x25e426184711192 0x1861e783aa8093 0x27f2024c6270091 0x164402488dd1736) (w 0x1fe26180df11ce 0x16445ce83c91219 0x1fc2998a3711ce 0x37c4fe88dd0986)) (q (w 0x298c489407f8092 0x14cc51b850307ce 0x23cc4648a9d0a22 0x2e74468849900fe) (w 0x239c2c888dd099a 0x29626180df0092 0x436009800f1ab9 0xc3c18a8bf511a1))) (q (q (w 0x23cc46484c301be 0x17f4470438f80fe 0x19ea313c50307d7 0xfac28183e716a2) (w 0x232402485eb0b56 0x136c1c783af11e6 0x164426f875311a2 0x244c03f80a507aa)) (q (w 0xfae26180df11ce 0x1b9c359867b0c4d 0x23cc1f5851109f6 0x234426d838f075e) (w 0xf542c884df0ea6 0x239c489807f014a 0x50203fc4c301be 0x225c67585ff036e)))))) (q (q (q (w 0x1874475837b03f2 0xf6c48c88e70b22 0xfe41fa83c911e6 0x295c21185eb0b0a) (w 0x124261807f11ba 0x58c08540a581be 0x70c048824d0632 0x22f427e804109d6)) (q (w 0x151c2cb859d09f6 0x272450a84851ad6 0x1ab435786cd0dca 0xe72048c35d09b6) (w 0xebc1ae8091014a 0x140c1ef88d111e6 0x108c2f5851107ea 0x239c2c88af515f2))) (w 0x237406f8a570792 0x244c02484c300fe 0x123 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,846824135369716858559388114966),(4,163424407602926079720237907974),(7,1026919682631073927),(9,1026919682631073931),(10,1026919682631073939),(11,657604719695413264),(16,12550545547),(17,487301631484064890391735115939970007236679),(18,126455515504777),(19,1035947225669755014),(23,891813343278465159),(24,10738704523),(25,3166841946425577600608726120151796729356886022),(26,981898528354812039),(36,16913211521),(37,623997043475837962836552261788),(42,703177750965524787600633831443),(43,13651113095330943262770),(44,9187505488733369131147),(48,132505044361414),(49,62871669612204502599942280),(50,4888573282713417055802934101672075),(51,1049465171377447046),(53,1094496220117393614),(56,37783101309053563100700689),(59,1121528814205788361),(60,12322888959833724805134),(61,1794154),(62,102816082608283),(63,16913186945),(72,138553901850753),(73,1876187),(76,8929061902373466046630),(83,38689574245281106233901082),(84,27717009470),(87,604178819176509683061008597138),(90,972895731106586825),(108,111225898279992691517685777),(109,4722830383871055749134),(110,102815075901590),(111,16913399937),(112,13577366650333306880080),(116,19948530528354027813552134),(130,14429921343),(133,19948973322278186973741062),(134,1026919682832433320),(135,1089970077414260850),(136,56826155070416369027793036),(137,8117522243524672831628),(138,119857237147681),(140,923341288442667156),(155,80273610948643),(159,9187573055923462799541),(160,91819019944070),(161,94018043199622),(162,98416089710726),(163,124804368777350),(164,138554572284025),(165,92918531571846),(166,95117554827398),(167,99515601338502),(174,194621209362531),(176,132505983885488),(179,1139547610224910496),(181,102264245461039),(182,8486344547104015343750),(183,10846928735012546469894),(187,1040455771018895529),(192,819750800968704134),(193,1035923583082487942),(194,1035927981128999046),(195,1035927981531652230),(202,131953877983279),(205,127008760193063),(211,15637487750),(214,102266662387880),(215,1342097980676988938),(220,102266259734699),(221,95669055742090),(222,102266125508746),(230,102266796621887),(231,73148535446330701119873197),(237,76171477306276164662591656),(238,8412526042313250930856),(242,34088149114895),(257,13577348635934796931113),(260,10470162465),(269,8892357563211104788625),(273,131953275027600),(274,72846488539933673860284596),(280,1378131176279400466),(281,282280554021248159845097685010),(289,1121528812863414441),(290,56826413423925238221193362),(291,1089973376486105234),(298,102260688937035),(304,38689574240771459292577806),(318,828762948696924295),(334,918844286824349742),(338,16644513974),(339,11806492698715896414225),(355,307039355139001662269479469084),(360,138551150198940),(361,9335151509361906786461),(382,657604719695413281),(383,104581381537576550012780570),(398,73148867505741176723619984),(399,827042477460455760500823244872),(407,1040455773166362759),(409,2596457948433337581060219975884860),(414,2329668603827925542803029412029136331589442111276283396130),(416,9187577558973267247304),(420,1121528813870252208),(426,133606837706953),(428,127007620407462),(431,136903627784342),(432,37783396497499936803749944),(433,1121514518675579085),(435,986403780873633931),(438,130305953980587),(440,1080966725309087856),(445,11677450286),(446,1135039612819210412),(456,8523413693231168536710),(461,1504246261309063238),(462,1504246261309063182),(463,1504246261309030414),(464,1504245711217672206),(465,1080980472493310064),(473,55497439296893703018447289698933293073),(475,289710916110942006585965477898),(478,121510733422799),(479,75264561580636859834998966),(483,14020088512500852293692),(489,1085492868750647441),(492,127005875372207),(500,72846267115957694573904048),(503,118761685434439),(504,282280555275775397087943393298),(505,12483526689),(511,102264245985329),(515,995415378779332754),(526,968382784086392978),(530,7859263338288086687922),(534,4908912641489139218137072927146134),(538,981898531912073354),(539,8412557572458780418214),(540,127008760971335),(541,75264524642109967430238414),(542,19109822912278910582534009236425588762),(544,100616455323795),(545,1540279456911474758),(546,1540279456911474710),(547,977399330868134008),(548,1540279456911376406),(549,1540278906820018198),(550,604188189753717388217981264050),(558,122408203798455938494070850),(574,109412398870107956041179215),(575,1558296054712647754),(576,1558296054712647706),(577,1558296054712582170),(578,1558295504352788506),(580,118207634554904),(582,14832722075),(583,13577348635934461648913),(585,14698070155),(593,136353267327054),(594,136354072633434),(602,38219726978965011745184819119075328146),(604,38689869460746876463071270),(605,307042983687456028022492430370),(606,1139536064883138775),(607,34760233285634986286137366),(608,96723215973956399000846368),(609,16913465473),(611,118210050621473),(612,1135020366264647741),(622,15906513073),(623,1982691),(624,1884387),(625,69521647338553068435914952),(626,11806492730052850343968),(645,103367400792108542938767439),(646,75264155630656302175609001),(652,2454431560583041301546289728946210),(656,9335169526511208620205),(657,37783101309053563033591825),(658,4103511361042210295020694892911508331650449442),(659,13282196226605859799080),(667,13960339616),(668,1117024664621465800),(669,1117024664621465768),(670,1080992019110232232),(671,1117020816129196200),(672,9150666051479267508390),(673,8458081755156015649691427482067026),(687,100949254004974105169363023),(688,13429788193594314162220),(691,1085494519091929307),(692,138554573168812),(693,9335151511561802580140),(694,138554371711148),(699,316950433158366403935934472224),(705,120410953146502),(713,316947410474810426097557692478),(720,8486322008206566809616),(723,1135039612752101545),(733,13724918087124272185396),(734,921139219441970303187357696050),(741,1135043461982863572),(742,1117027414004367540),(743,9298262511619103187123),(744,626472622171585122908977684688),(747,63145794043468081231188187460934246448),(779,1085495068847669424),(781,842269349062525062),(783,8855473083357954695207),(784,28992077886),(791,14351864145614343323654),(792,1035945575932575878),(793,108208048306936699987705926),(794,14315123789751604543522),(795,963869287847886934),(796,14942159955973048975366),(797,75264487744115471537578184),(798,15089887040847405711394),(799,309521584107447415906389950520),(800,28186771518),(801,3547439),(802,316950432973831408656149200956),(803,14497161361),(804,66524144861216),(805,3547417),(806,626472924513770026206316077244),(807,13959405657),(808,3547421),(809,2596457950851484368177613502808096),(810,14794739135668052885538),(811,837770147750035591),(812,15369207841),(813,14698373270),(814,10884029392041627942946),(816,3285287),(817,3350823),(818,30225064158939170161885194),(821,3219763),(822,38689869393186286123597850),(823,9298276038911934242894),(824,198094285300995605387404460046),(825,26599578134329822517215302),(826,61479127529774408629065690526653890578),(827,1121529912375042229),(829,12322906976431257542726),(830,14647165200672710262850),(831,8929264588548503953565),(832,3449143),(833,31435871654542306642878486),(835,3547447),(836,64986515114354248252702858),(837,1035908187906162790),(840,562984041503260701),(842,3547457),(843,118208238690451),(844,544757697290793402271590924428),(845,14942313105852063088706),(846,1089951383434608754),(847,1080944184179867760),(848,702641815480746012),(849,15052993570294320398402),(850,4612231017210124419128),(852,16175112400),(853,3023183),(856,13758603409),(857,3514703),(859,4722645736836559159318),(860,4722911482202137542712),(861,27918336062),(862,80273610948714),(863,28723642430),(865,3449175),(867,3514711),(869,13356005721448725102666),(870,3416411),(873,3514715),(875,28455206974),(876,16711983286),(877,64685206127272410331078795),(879,12322888955985366491143),(882,3416427),(885,73147945028910507017592978),(887,32342381650910976496189482),(889,3383659),(890,1103514963975757970),(892,4612194984016132833342),(896,114852675792886373922201692),(897,1914087023150121030),(899,1121529363626131625),(900,3088753),(901,118210050654355),(902,114363102478407),(904,138554640228553),(905,35063091988392191936053318),(906,3449203),(910,297140974714950986839901093940),(912,1089990971021205705),(914,810743601982406719),(915,138554371571884),(916,1035943925054292115),(917,4722888963654916128830),(918,4464634545523806371902),(919,264950301641537240492568870991),(920,76171477306276165937914056),(922,128457260727661745998151750),(923,4722929496601989447742),(926,4612231017210392854588),(927,576494841190809632),(928,3383667),(929,4612194984014522073136),(930,4722645732437975711782),(931,544997681010171936),(932,62126433886240),(933,9150368735829206351897),(936,41875712504042078660114793303865016376),(937,75264524642109967228846280),(945,38690090848697359949873208),(946,38690238436166247341850686),(955,80273610948632),(972,1026919683100868776),(988,114363101438023),(989,783706608773414958),(991,819735405792378934),(993,102264380407942),(995,927821796849270862),(997,14315123807345938333762),(998,846820508149126327687409426454),(999,981864992377716826),(1000,4722911475605067776056),(1002,1094477526137757831),(1004,188030850195478),(1006,38689574245281106435366974),(1008,576491541783379985),(1010,136904768422005),(1012,1135006073687965820),(1019,10537353361),(1056,8597079055841312981130),(1074,76171514199754417752367308),(1090,16980525170),(1093,16241401970),(1099,6494019569317285339151),(1116,1094495120471548102),(1117,1044962122311327951),(1118,196819561537603),(1119,131949516423225),(1120,125359158403281),(1121,13893189833),(1122,1932092624492609558),(1123,3383655),(1125,1121528813065019599),(1126,3449209),(1127,138550679969846),(1128,138553901195366),(1130,12215238719),(1131,14698070163),(1132,132506386596049),(1133,316949223900415307494430392345),(1134,16913309825),(1135,100065222320144),(1137,3481959),(1138,1914121657766395974),(1139,16912490610),(1140,1990785),(1142,1040456872678252694),(1143,1026940026280861894),(1144,1117027414004408500),(1146,119860392173706),(1147,91277699689437103546294314),(1148,1540347076876484630),(1149,1056882),(1150,13960339527),(1151,100617260548135),(1152,12483739711),(1153,12483674175),(1154,911162559004888571988586995760),(1155,1228945),(1156,14429905050),(1157,1080982672120594589),(1158,69521389070624137638699208),(1159,132506722082992),(1160,13423141001),(1162,596756015861705102674863128774),(1163,6899906538516851638407),(1165,1121528814205984944),(1166,132506990739663),(1167,1044962122311065775),(1168,132505648357536),(1169,963850593868234838),(1170,2454451367623817491130021256298518),(1171,3481935),(1172,132505648308384),(1173,1026941126060933320),(1174,1121530461661102241),(1175,3383643),(1176,8929206035155875692742),(1177,76171514199764864320585902),(1178,1134987379708313724),(1179,102265118744710),(1180,2028448957264014187371642338213922),(1181,136903627784390),(1182,1139536064547512480),(1183,74962330121229603585056975),(1184,139103523545288),(1185,76171514204273961841918163),(1186,3481903),(1187,9335142493917321765065),(1188,125358554357967),(1189,134702591033512),(1190,1139547611097522381),(1191,7822338331537795268742),(1192,564567459035628941741416579255),(1193,792351447360810974626846310432),(1194,75264561576133257992724624),(1195,3383639),(1196,2596457950851484363688857282224150),(1197,102260420304919),(1198,1040432131183337622),(1199,3416445),(1200,12550668427),(1201,1121515066753458342),(1202,824241204979908742),(1203,102814740168794),(1204,12550586507),(1205,14429667475),(1206,14429667463),(1207,132505110683753),(1208,927808049665204302),(1209,120408805474451),(1210,3383631),(1211,1139543212178514129),(1213,34760011924706101771681818),(1214,1139547611097399480),(1215,136353804197974),(1216,1089998117309702279),(1217,1139547611231748312),(1218,9187528005075795230806),(1219,2941271),(1220,16242139250),(1221,136905573990457),(1222,12482715703),(1223,1044962120432017583),(1224,127005875364010),(1225,14698537165),(1226,8929260079443331440723),(1227,102816082608267),(1228,1135002774078464046),(1229,138548934950973),(1230,102816149790859),(1231,972895731307430035),(1232,9150670557827942449320),(1233,16711983288),(1234,102816686727315),(1235,1085489020795486384),(1236,3481969),(1237,1085489020191244448),(1238,127007553347719),(1239,119860660584586),(1240,833263249520951440),(1241,968375087236817043),(1242,972895731307700371),(1243,972895730905047175),(1244,911199132516133065542171721776),(1245,40546362808845060489775204407403012247),(1246,75264524628593670587252920),(1247,1089956880120168509),(1248,3122240455364105195389349438561857214248787978),(1249,9187577545776107536564),(1250,2170465435547780508135207559380998),(1251,1135040157474242621),(1252,3416435),(1253,3088755),(1254,968374534997622918),(1255,68915671629080378624770198),(1256,114363102060679),(1257,1089950282312196145),(1258,623997044361407779714067169424),(1259,102266461053066),(1260,16643465271),(1261,1085492868750647503),(1262,14020088508102268911676),(1263,1261591),(1264,13208332681418425950255),(1265,96718788480622847085379616),(1266,8929061901823307538601),(1267,1085495067505418427),(1268,8523382168583599734931),(1269,3481963),(1270,12685009069),(1271,11745444009),(1272,132505044328646),(1273,824256600088952967),(1274,1139543210836074669),(1275,62266653421680964301078556),(1276,9335174030110903435477),(1277,1121528813870252205),(1278,132505916866767),(1279,120409006760070),(1280,131953073455153),(1281,14429905056),(1282,131951059410991),(1283,12618090910408166268950),(1284,3023191),(1285,100617059385479),(1286,8412683685344585105555),(1287,69521167655635012883234963),(1288,14020088508102268911645),(1289,13577366650333239574576),(1290,3449191),(1291,73450729886136376067539078),(1292,127008023109834),(1294,25569525822),(1295,21542993982),(1296,1080963428250878096),(1297,74962293209726508034818248),(1298,125358889951436),(1299,8929206034605582499975),(1300,14765654173),(1301,136904500256972),(1302,8929264587446643253417),(1303,9335079443522538561735),(1304,16241279004),(1305,16241279009),(1306,96718788498665282604367901),(1307,125359158419656),(1308,113643749955257344492765209),(1309,930969599781064652067789275161),(1310,12550643862),(1311,6899911046515867697290),(1312,136903694032953),(1313,1080961228892078241),(1314,75264487681039784630943883),(1315,1914089222441615402),(1316,1040455772025577647),(1317,1040434330005201046),(1318,1035929630799093894),(1319,8486326530506415587462),(1320,102816082608278),(1321,127006143799446),(1322,65894094963313153764573319),(1323,132506453704913),(1324,9298280542513307254996),(1325,1121528813870244013),(1326,7932942225992777425031),(1327,14497194144),(1328,12765664862997775466522),(1330,136905573728361),(1331,8929269093797130322126),(1332,69521315270132644193656966),(1333,14765596832),(1339,14429716615),(1341,12550586515),(1346,1261713),(1347,963886330949066886),(1348,119310837670039),(1349,1094477526070509718),(1350,136905573990569),(1351,8412544060559849750675),(1354,599232500292496182946831130638),(1355,11806479191216153165853),(1356,626472622171585122908642083016),(1357,7626978365443625745080110457028633),(1360,114363102093451),(1361,132506990485703),(1362,1085494518957400233),(1363,1035925232752582790),(1366,102816551944246),(1367,1121515068766748853),(1369,284757342233196325944452268058),(1370,118211460325511),(1372,1261601),(1376,842273747109200022),(1377,16174932170),(1378,14765654049),(1379,8486475169637500305608),(1381,109413756493959),(1384,136903963369680),(1385,8486331036855090659496),(1387,15906570445),(1388,132506990485680),(1389,8486466158589753491590),(1390,13208413754460270772294),(1391,824256049930616982),(1392,1121523315976634537),(1393,1040455771153162409),(1394,1121523315976364201),(1396,8560329705974331457736),(1397,1040455772629491847),(1398,1121530463808970968),(1399,103375480398456633684475911),(1400,1080992019110232231),(1401,9335174029561080512725),(1402,9298280542513911234761),(1404,9187514494833246453960),(1406,824254399454986286),(1407,118209178165311),(1408,9187564044322335940742),(1409,14295892128),(1410,8486466158589753491595),(1411,1040450275608510671),(1412,1121528814205984976),(1413,1612416770911297634),(1415,11806425144171730042905),(1416,1310743),(1417,13318999609771288756258),(1418,1135039612819472588),(1419,9335174032309725266120),(1420,13577380161132188794897),(1421,2819502548305685706285523610517510),(1424,15089999657227509891106),(1425,13355974791),(1427,9187573055923462799573),(1428,8966158070098450620623),(1432,100615448510550),(1433,114852565094406983399596124),(1434,13577366650333038239821),(1436,309520072839564486373655674928),(1438,36574175471422334782791712),(1440,127008761258150),(1441,127000640020519),(1442,981886983818403975),(1443,133603012305043),(1444,76171514199764864455123152),(1445,1121529914053157077),(1447,968367938263400582),(1450,2535600816706752625042968336105510),(1451,569518312424587249826945130696),(1455,132505111232621),(1456,69521278372141998269890760),(1457,127008090284167),(1458,309521584070549409864685453341),(1460,15200693611577592905760),(1461,101167351947411),(1462,37783396492986990253768733),(1463,9298140916629864972444),(1464,1121528813669023904),(1465,2271889873848535090615370251567138),(1466,284758853980834210783664201807),(1468,1085492869287567520),(1469,12282232967),(1470,16979968046),(1472,1089990971021189321),(1474,8929264583050610270409),(1475,6899865976430840930350),(1477,8560329705972183711912),(1478,8929061901822569136274),(1479,1089998115900416135),(1480,136905573728345),(1481,9187564032779745624237),(1482,1121521666105204940),(1483,1121523315976560841),(1484,8560329705974532849870),(1485,76171514204269013838307544),(1486,623997044361412295409798979800),(1487,14564319433),(1488,1139547610493149365),(1489,1135044011537080521),(1491,842273746773524627),(1492,8966158069548157690003),(1494,117109666349102),(1495,136903627743435),(1496,5111783787408652626005325860470984),(1497,15089945614031377539106),(1498,1026942225639629000),(1499,8855486620551492485288),(1500,972895731106373779),(1501,1094493471136735379),(1502,1135039612819472587),(1503,76171514199763214113824972),(1505,1085495067505270953),(1506,127008023118031),(1507,113812742340747),(1508,138554640031945),(1510,1080930438539321431),(1511,9187564043226314367183),(1512,13208332681419164295238),(1513,1040455772629557383),(1514,1089990971155439762),(1518,1666466560019677234),(1519,1121530463137489065),(1521,12618090910408166268998),(1522,309521584070535899066608844832),(1523,9335174027911947329752),(1524,100616052621459),(1526,27808651550416138681237526),(1527,1139547609419407541),(1528,1139547610224918688),(1529,72846340947973834312122568),(1530,1121528813870399686),(1531,1121521666105155791),(1532,1135041812513890484),(1533,1121523863249158325),(1534,56826413423925238221193367),(1537,819741454247182390),(1538,16644489273),(1539,100059182276637),(1540,1135007172124975158),(1541,1026938926433222791),(1542,2535600816102142132265419658395682),(1543,11806479223652149010464),(1544,114859759342597480827494432),(1545,125359158263965),(1547,14905419600110645796898),(1548,9150404814659709632569),(1549,13651153631026661310546),(1550,132502896590993),(1551,132502896615594),(1552,968373985577353270),(1553,981904030141407378),(1554,1035927981598785670),(1555,102266326794378),(1556,1044962122311000233),(1557,1286298),(1558,1532061),(1559,842273196279382070),(1563,117659959222411),(1564,1103514961828012178),(1567,8486321992267675230262),(1568,70428415458710187276583046),(1570,15975159617400802197518),(1572,126456051843135),(1573,98416425255046),(1575,102266326794395),(1576,64987400652649227045126278),(1578,1040432681274695830),(1579,1139547610493460696),(1580,96217066455174),(1581,125358755668103),(1583,7933036814229268979851),(1584,38687655585709916623675414),(1585,8523413684433464967302),(1586,1859699),(1590,100066027626524),(1592,98967590600810),(1593,1040455773166624934),(1594,14698152075),(1595,69823804979453883109982342),(1597,118211661455507),(1598,1794072),(1599,108208048433037489554079782),(1600,14698332214),(1601,12214550582),(1602,1878064824006098994),(1604,125908511481958),(1605,114363102503051),(1606,102816552321087),(1607,15369633904),(1608,9187505489833484746959),(1609,128107534688406),(1610,32342566145363964701524006),(1611,1121530462130905270),(1615,100615649837142),(1617,1040432681274458250),(1618,102816552026166),(1619,11208491143),(1620,133056410730662),(1621,132505044328583),(1622,128107064975561),(1623,1121528813870399654),(1624,127008962691278),(1626,8412710711890353062045),(1627,119852807692343),(1628,8412692693093528961184),(1629,119858981978175),(1630,138550679928895),(1631,1135028616763613340),(1632,1135026966354985116),(1633,10738180185),(1634,127005405601927),(1635,125358554357905),(1636,96768768532615),(1637,623997044361407791257462661287),(1638,5111783787408652625982233968566452),(1639,12416573609),(1640,13577348635934797389872),(1641,13577348635934797389871),(1642,1085492869287575764),(1643,9335174027362191507637),(1644,12765628834750780792858),(1646,4908912642396202648349303235002568),(1647,131957033476281),(1648,1121523315976298665),(1649,9187528014429429596364),(1650,13893189777),(1651,34760011924705551143452694),(1652,136351924822103),(1654,1117024664621293736),(1655,9150242661980829327447),(1658,1080981022584717456),(1659,8855428066060157960336),(1660,2353044272575195520487022754652223),(1661,120407731691654),(1664,1544791853705740326),(1665,15637799081),(1666,1026919682631098536),(1667,118210050842758),(1668,119860660609162),(1670,102815545606278),(1671,102815545647238),(1672,117659958689855),(1673,1026938926500774048),(1674,1026942225773961431),(1676,9187568539678377894089),(1677,73146875099735434166681735),(1679,940909389972882971943957397558),(1680,13208386729564038815782),(1681,153825742750172195952898288667683769876514),(1683,76171477306276163790143656),(1684,13208337187767973437478),(1685,11812593703),(1686,69521167655635010467184703),(1687,599232499111769452597506064552),(1688,16175112368),(1689,31133086873891927057096778),(1690,9298194954321929101383),(1691,599232500292500697545736077446),(1692,614091105974070521880817033383),(1694,100616052646035),(1695,75264635363083714307678375),(1696,133602945056915),(1697,8486484176286797348998),(1698,8486466158037581258886),(1699,96768768565387),(1700,792729752825979019),(1702,101167351988371),(1703,1080981022718935184),(1704,1121530463808970936),(1705,828762948495360138),(1706,100617059229834),(1707,120960239345863),(1708,1121523862846480534),(1709,9150675058121249792105),(1711,1116991675178483832),(1714,12282183827),(1716,73148904457777767224107183),(1717,13355924648408021327914),(1718,118209782366271),(1720,9150688575523980214422),(1721,13651113095330339184727),(1722,1026942225639727261),(1724,1135043461781430389),(1726,124806650757288),(1727,74962256293718160435437736),(1728,68915671629080378624761991),(1729,1026919682631073959),(1730,1135041812513841332),(1731,8929151952371149840465),(1734,8929206002164486258781),(1735,30225396227355194209665034),(1738,113643749955257346237980728),(1739,103367622207080622914215958),(1741,6936818046012461760659),(1742,284758551638698843234070356047),(1744,1040432681274720431),(1745,114363102224523),(1746,132506722099376),(1747,9298280542513306992820),(1748,1040449723772100783),(1749,38688983890914605919617038),(1751,9335079443522538569935),(1752,927840490828922958),(1753,8486430115490425069607),(1757,1990680),(1759,75264524642109965081100456),(1760,1139536062131306664),(1761,8486484121854260568154),(1762,284758551601751309691831050266),(1763,1139536064547455136),(1764,8929151952371149299727),(1766,837766299459616903),(1767,810742502202146832),(1768,1035926881885814886),(1770,1094495120404390089),(1771,5030639288877022623496438497558675),(1773,16711983320),(1774,16644964481),(1775,316947410622438421332469669935),(1776,842274297670393994),(1777,842274297670402223),(1778,114359947468889),(1779,2434178864865948503441732438204450),(1780,6863017558368784269427),(1781,1010195646232350740450671951938),(1782,9150666051479267565734),(1783,1914089222441812010),(1784,100617126535303),(1785,120410483581067),(1786,76171514199765414411894955),(1787,8892294512816187367510),(1788,118761148645521),(1790,1026939473034977425),(1791,132505648357469),(1792,1228827),(1793,1657386792259280913),(1794,117653515804701),(1795,9187573055923462897873),(1796,1026941675816779983),(1797,1121528813668868272),(1798,65894353213230434428870807),(1799,13872496542763753201720),(1800,891425031574052344718489354278),(1801,9187564041575570415776),(1802,1121521665500774557),(1803,549957784193497929607120731413282958934050),(1804,16175038609),(1805,1121531012155121824),(1806,111829881547431942942285874),(1807,626472924366146514227314466984),(1808,487304290122605574901487157182466651111458),(1809,103916131229862),(1810,8929061902373466005673),(1811,1121521666306441376),(1812,1121521666105155729),(1813,9187564041576710930589),(1816,108202661326189092844003375),(1817,9187527987483609186358),(1818,9298262516566905512115),(1819,100065222270992),(1820,11677458456),(1822,70126220951324129169359015),(1824,828762946549137542),(1825,6937183316949163745137512682283054),(1826,1135039057962598461),(1831,1121528813870317752),(1832,6490995067489639504845258354974752),(1833,1139547609419653304),(1836,623997043402050974995499638963),(1837,1080962878159519856),(1838,539769061058762446553242501160),(1841,1026919682966642856),(1842,108203104088588605979025455),(1843,931005871798895159291025457208),(1844,981883686357368922),(1847,1135039061318017102),(1848,7707939646129764596837884078243900),(1854,1040450275608486038),(1855,8523422702080295076047),(1859,12550094872),(1860,100616790794378),(1861,10537279627),(1862,1067478468093370536),(1863,97318457401482),(1865,284758551601751309691830812694),(1866,1117010369292337312),(1867,136353804664921),(1868,981886983818158173),(1870,1085492869354709201),(1871,968376736504209471),(1874,111225787635561995961163824),(1875,842273747645841542),(1877,1035945570160394329),(1880,30225912736189258144243752),(1883,986388935453499547),(1884,16980066394),(1885,968376736571383955),(1888,111612242813067),(1889,100617126535337),(1890,1094492919300546707),(1892,102816619479187),(1893,824245053807550609),(1894,131953073193023),(1896,16980508784),(1897,842258351731556380),(1898,133049028067385),(1899,569508639874179046496250413171),(1900,16980295766),(1901,1116993322700849286),(1902,1116995522328051832),(1903,9150292205975515480184),(1905,133053457334386),(1907,132503433502889),(1908,626472622171585122908306514120),(1909,1085468127255675049),(1910,1035930176594993251),(1911,1085493415955988624),(1912,8486466158036507517062),(1913,109412029908202684592807978),(1914,120408268652682),(1915,120408268652679),(1916,8043618174189144522890),(1920,12282110087),(1921,539804425939497384437208924295),(1922,12282183815),(1923,1286294),(1926,9187505489833484738763),(1929,1080965627274166416),(1931,1139536064547520712),(1932,8966144558749409992854),(1934,131952805019697),(1935,1085497817895248080)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2546965 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x250c22a80cd077d 0x1fc47385910122 0x237452b84c30092 0x317c1bd409181be) (w 0x233c1518683029e 0x234430e8951018a 0x2ad45cd85350a22 0x2e742718915061e)) (q (w 0x239c2c88af511ba 0x108422a80b301be 0x133421585ef050e 0x124261807f0122) (w 0x53e1b1830c814b 0x13345ce84e3014a 0x1fc57a88dd0122 0x130c02488e70b22))) (q (q (w 0x18441ca404981be 0x1aa46d7407f86ca 0x24602483c913fa 0x12ac2f98b811281) (w 0xeaa052cddb13fa 0x28bc6ee8ddb1292 0x37746ed8949099a 0x15aa06fc0490122)) (q (w 0x26ec1518c9702ae 0x2c1c1fb8a8d09be 0x2bcc73e85c50bde 0x37c0488ddd0092) (w 0x37e4fa821e8123 0x2a620b1c4710121 0x11ac23786a91cfe 0x2440b18ddd0792)))) (q (q (q (w 0x18ac41a40918092 0x250455183aa82c7 0x37744fe83c90d52 0x18ac45943638092) (w 0x27f43098362871f 0xe8a1b1cddd0092 0x17142f543958c5a 0x6f40058d448747)) (q (w 0x15940e88618877f 0xfae1e486a883a3 0x2d82261c1f506f5 0xd242c685630a66) (w 0x243430c44eb8b16 0x14cc29485810bca 0x14cc5f3450389d6 0xfac4fe894100ee))) (q (q (w 0x396a03bc04906c6 0x32b42f543638c5a 0x18b476880488ad7 0x377203bc0770c4f) (w 0x18ac454468388ee 0x1bb63158d5e8dc7 0x1da3f3c5f50091 0x17dc0b148c9973e)) (q (w 0xe52468c049119f 0x18b476848d38782 0x186246ec0491586 0x161c2f1853501be) (w 0x1241e1856309d6 0x37e3f380770122 0x22541e48ee916ad 0x232404880491bba))))) (q (q (q (q (w 0x238631588dd0fce 0x17a44eb88410755 0x13ac06f85870bee 0x2ed40488b050fce) (w 0x28ac1c280491192 0x3b4446e88e100ee 0x18b4647862d0092 0x13ae1e488d281bf)) (q (w 0x232403b847501be 0x17cc1c740df91c2 0x1f9e23a88d0871f 0x24423c484180ee) (w 0x24642088c900ee 0x28ac4a6862d1061 0x17dc04880df00ee 0x1aa41b140918092))) (q (q (w 0x2440ad815502b2 0x210446484ea8123 0x4cc048c09101bf 0x11d41ca830917e2) (w 0x377406f80490d06 0x18442b5894086c7 0x37741b184cd1bb6 0x386406fc0df0092)) (q (w 0x1dc5cf89410122 0x1de02480df07d6 0x1b12048c6d319b1 0x2dd4285854f0e6a) (w 0x121206fc4db062a 0x34ac27e436387da 0x136c6b586f7142a 0xfae51586e2872b)))) (q (q (q (w 0x13ae03b8a2b0945 0xe542b5c1a903ed 0x18ac51588a0872b 0xe5451584a48c57) (w 0x17d42f983eb1116 0xf3c69884eb0092 0x18ac2948162872b 0x162428885f7072a)) (q (w 0x58e1e780491a62 0x2e6433983150c55 0x222c26f83e706ba 0x17d42f98825094a) (w 0x56c51283eb0bee 0x1dc02484a30dda 0xe561e783af08b6 0x37441ae83e71a65))) (q (q (w 0x17d421d8c711cd2 0x335c76c88d91b62 0xe5447d847108ea 0x58c2c28215042e) (w 0xebc22d80770092 0x13cc5154163898a 0x299a1cac3cf02c6 0x15fc1c780770b22)) (q (w 0x13cc0248395144a 0x25fa1c7c3cf02c6 0x18ac474888b16ea 0x28942fa84a5071e) (w 0x153c27583eb072a 0x116c024816309e6 0x5547774163879e 0xe3c3f38a56871f)))))) (q (q (q (q (q (w 0x23420b1c3db02c6 0x37c417438f9456 0x2cc140880e872b 0x1b1c1738449051a) (w 0x13ec37486e70d2a 0xe5443c878509b6 0x96415d861d062a 0x13f44c3800085cf)) (q (w 0x388c140815f0166 0xb9c411425984b2 0x37c73442e780ee 0x20b41738db118e2) (w 0x178c2f4861913ea 0x4940fe85110346 0x158c5f8858b0b0e 0x137c1c7843b0966))) (q (q (w 0x17dc2fa86a9104a 0x12444588d108e2 0x17cc0b1845b00ee 0x134a06fc6270092) (w 0x17aa0b1c133198e 0x191c6e342e78c1e 0x1854112438f8266 0x12dc09884d0844b)) (q (w 0xfae4948dc6872b 0x295c66a85e50449 0x171c06f8ddb12fa 0x25f44e180490b8a) (w 0x1012112c0df0092 0x15fc78b440599ba 0x20b2251c4f30a66 0x2f9c66a44a58bee)))) (q (q (q (w 0x37c31384f30946 0x189c25183a30092 0x3352251c04901be 0x18441d185eb09ea) (w 0x17ac02480df0c4e 0x13d452b44eb81be 0x17944be457f9612 0x2b420684308bc7)) (q (w 0x225c3b040ad896a 0x1b9c359855f00f2 0x187426d831509f6 0x26d4412882f105a) (w 0x89416781d1015a 0x16142fb85f504ba 0x133466a8619075e 0x1dc2f7838f1282))) (q (q (w 0x13c42888591072a 0x13ac2f185290a66 0x37c31388fb0946 0x2b602488cf0092) (w 0x1c1a06fc7530ecd 0x15fa0e8c5351306 0x48a112caed13f2 0x17dc4114431813a)) (q (w 0x2b403b80490947 0x158c5cb894e8093 0x35f400a8013001e 0x128c4ed89fb1612) (w 0x27e40e884f50b8e 0x2a45b4400f95da 0x2b6173858680ef 0x1b9427d87b90a8d))))) (q (q (q (q (w 0x1c9432086bb142a 0x17cc08784db03ba 0x15942c08c711ba2 0x144435480490a9e) (w 0x3702087c0ad0a6a 0xb9e05685350d52 0x14cc2f289410c31 0x171403f830c896b)) (q (w 0x1fc25a85ee80ff 0x27d40a6858b03ae 0x2b4299810f05ce 0x2ee4281407f8d52) (w 0x17dc2fa80990e52 0x2662c58aa70be6 0x2644be85350545 0x27d4056821500fe))) (q (q (w 0x1fe087858b05ce 0x17d404cc90d13f9 0x1fc55a80ad0a66 0x43e1f3848080ff) (w 0x9742fa80a50a05 0x2b403f85c70bde 0x20cc673882680ff 0x2b61f3844a814b)) (q (w 0x3e1e4800f00fd 0xdea03fca1f05d5 0x2c21a42e791aa 0x2e3225acb01005a) (w 0x1f82275c00d0192 0x3c25144f5825a 0x2ba41a185068947 0x1dc4d489048a07)))) (q (q (q (w 0x1b1c225457f8dae 0x183e50e86088bc7 0x1aea308c20700ed 0x249c36b4615990a) (w 0xf6c4d58e188c4f 0x1e9461688248c57 0x291c36b46839c0a 0x1ba6296858c8dc7)) (q (w 0x17c2376c25d17f5 0x1b5a383c5eb1296 0x1894307472593d6 0x23c119460f8aa2) (w 0x9b413882bf011f 0x83434a868705d6 0x8ce03b86210422 0x1e92394c17d03f5))) (q (q (w 0x1e0c1468a97185a 0x3444412880d0d06 0x2a476c88710d1a 0x185a39ac0491a22) (w 0x14ae4a084af0a56 0x384230bc19116e5 0xa4435c426984d2 0x35445fc8e4e8ec3)) (q (w 0x1f9e05487228f73 0x1d12371c35d0dc5 0x1bc06d480d82d2 0xb2c16481dc9083) (w 0xf9c1ae84848593 0x222e407880b102e 0x157a44bcc8d100d 0x1c8c54d48c98c4e))))))) (q (q (q (q (q (q (w 0xec435148cf8d1a 0x84c39f48d1876a 0xbc414b803291a7 0x1afa46ec4a1058a) (w 0x238618a88c5918a 0x2ed239bc5ad0e6d 0x11c42714345868a 0xc8c1d548e795a2)) (q (w 0x48c0bc83708647 0x1da475c28311d3 0x23a421b48f383fa 0xa1444688eb046a) (w 0x267434f48e991d2 0x23ae47480c30192 0x9e44cb8e8903f5 0xdc415c490591d2))) (q (q (w 0x23a450581fb04f6 0x244e5428226921b 0x9fc0b888eb03aa 0x241448682ab055e) (w 0x23a40db8e888557 0x116c31942ab8556 0x136c32088e1142a 0x17dc6d342af862a)) (q (w 0x23a615588308c67 0x23ae45584a10f5d 0x20d2392c7250a99 0xb1439f4905851e) (w 0x24560248076921b 0x52e0a6814b0441 0x22ec50c85851d81 0x2682110c0cd18be)))) (q (q (q (w 0x7a248cc1510aca 0x17d41b7494b840e 0xbe42a38844929f 0xa343c8495185ea) (w 0x25fe05e879092f3 0x29aa2ddc4190b75 0xa3413849838262 0x269e46089a69343)) (q (w 0x14f418183511cb1 0x26d611a823f1b4e 0x7d44ddc2150f31 0x173a4e1c2351dd6) (w 0x11c42f78e3519ee 0x8fc3cc89b5039e 0x9dc4d189c3046a 0x213a0e7c27b036e))) (q (q (w 0x216c42b88551c3a 0x107c2f749b590a2 0x284a4ebcd850812 0x4d471349f5840e) (w 0x2b2505cc130d62 0x32475340ad862a 0x25245fb8af29437 0x287e1e483aa943b)) (q (w 0x21e2517c1b71385 0x442523c87d00ae 0x8f4165805d0262 0x14d43cc8a1b01f2) (w 0x9dc4d1823f1b4e 0x3a4c3fa405d846a 0x20043f987fd0ff6 0x1d9c470875e8223))))) (q (q (q (q (w 0x23844ca844494c7 0x1a0c102869094cf 0x298c53388710f4a 0x19043618715136a) (w 0xd9c030811105b2 0x116c024830d150a 0x2cc114805d08ea 0x14cc11e89d701f2)) (q (w 0x2c033827b145e 0x268c6d38a1b019a 0x8fc13b82350f72 0x1864ca859a80bb) (w 0x14c1e685fd06d5 0x3e410d805b010e 0x1e640da800b034e 0xf9c6e4405b846a))) (q (q (w 0xc5452380790896 0x1e4030889e80f3 0x21b402b886880c3 0x1acc4da8061130a) (w 0x190435f86c30e2a 0x2eb41d782d90bfa 0xc1c02d84cd13fa 0x17bc2d58e350b9e)) (q (w 0x1ee429a804900ba 0x8d411f82291b4e 0x268c517856f0166 0x286c066827b04ee) (w 0x132c1d540578bee 0x2c01380f9023e 0x17c202dc0cd1436 0x15f4722405d80ce)))) (q (q (q (w 0x30b42f885f70a22 0x841d78a050e7e 0x2a4382805d0756 0x2c13b804905b2) (w 0x8607c811f024a 0x334088805b00ae 0x2cc13d8a1b132e 0x1afa02dc229047e)) (q (w 0x1ec202ec04905b2 0x1862be88b10d22 0x33402b80211435 0xeaa010c05b08b6) (w 0x2eb42f8894900ce 0x841bd87f90c3a 0x2c13b805b08b6 0x9ec50d8997019a))) (q (q (w 0x2a438280608043 0x28141d782d90092 0x173c71a8bad099a 0x144402b82770bde) (w 0x2fdc02c405b8092 0x4946168a8500b6 0x17dc4cb80f9023e 0x8fc26f850909e2)) (q (w 0x8650d827b0042 0x281c02cca091c05 0x227c43b88550ece 0x13ec26d876880b7) (w 0x1b144d488e31c06 0x215a030c7cd062a 0x18603088511d26 0x21f43b680590001)))))) (q (q (q (q (q (w 0x16602d806110b6 0x1862cd83e7148d 0x2f72033c7cd10a1 0x116c38285ef0e82) (w 0x1d9c4ca805b1c06 0x16e44e889f10aa 0x7cc0d185f7039d 0x3e4542827b036e)) (q (w 0x380c3f840799436 0x1aec16c80790eaa 0x18438b89c91352 0x12407c8a850b56) (w 0x286c01086330a22 0x8fc114823504ee 0x17bc22d8058810f 0x18cc288805b010e))) (q (q (w 0x286c07c8a85046a 0x2cc13b80570042 0xaba02cc229047e 0x22943ff885905b2) (w 0x16c02480590556 0x2a1411a86330a22 0x15c0108a1b01f2 0x8a411f80b304ee)) (q (w 0x380c355855e80b3 0x21f4456876d1b0e 0x16c02c88a710b6 0x18cc28880f9150a) (w 0x9dc50d80570042 0x8a411f82350166 0x8426f800b0722 0x8fc13d8a1b019a)))) (q (q (q (w 0x1bc03c87f280b3 0xee43828975073a 0x21843af835d1c06 0x164434886b109e) (w 0x8454286330a22 0x15c13b8235047e 0x17f450d80f9019a 0x17bc211840a8043)) (q (w 0x11d4729405797aa 0x16e162874e80b3 0x1e60ac8e0713f5 0x3542043c3b9073d) (w 0x19da088c29f0b86 0xa7c11c85c3089a 0xe440058c26839f 0x10a452b421b82f6))) (q (q (w 0x34c46a88e4f0692 0xabe05e8448847b 0xac0db8c51186d 0xf362fe89ae86d7) (w 0x7e44ce8cc90281 0x113615681f68853 0x170e07a8a5518b1 0x25c09045cf81fa)) (q (w 0x3c0c3dd4633823e 0x3f407c80f515fa 0x200a33bc7eb0fda 0x369c15d87ff16aa) (w 0x5440ce82b906fa 0x60c526827b02a6 0x2004402815f154e 0x1fec3f687fd0bf6))))) (q (q (q (q (w 0x200c4a4804a8d57 0x25645d6829d0262 0x1fe430e827f050e 0x1fd42fd8801100a) (w 0x1de43f980b30bfa 0x1443558365023e 0x32457e80cd0c62 0x12fa025c7ed0246)) (q (w 0x12c11480210e96 0x2cc06687f30ef2 0x20043fd84db0246 0x17f43fa87fd0bf6) (w 0xa6c4ac404b8fda 0x843f987791006 0x187409189090166 0x4c408e44bf8fda))) (q (q (w 0x25645b680b30f36 0x201430e84650536 0x252464546ab9002 0x2e5c3fc8bad053a) (w 0x48c57e86ab1006 0x12fc6b687f30ef2 0x200426f87f50096 0x1fb430e85fb0bfa)) (q (w 0x1fc45be8677100a 0x201a025c2d70fd6 0xb64025429d8bee 0x25a452a8c2e8097) (w 0x89a25fc5fd0246 0x206233bc2b913da 0x1aae1d783c900e2 0x339c3df80c50e69)))) (q (q (q (w 0x27441ab830f06d6 0x128435583a90756 0x4cc09887570f3a 0x207c40784bf0166) (w 0x17ec2fb85fd1036 0x201c4058897102e 0x355a1b5c04b05ae 0x355436d84bf997e)) (q (w 0x1aae23d83ab019a 0x27f40bd8d6d004d 0x2d144188c27013a 0x1ccc50885c301fe) (w 0x2a842468483125e 0x11ec355812301c6 0xd5c1d581010c02 0x245c4b340ff8752))) (q (q (w 0x3adc413448d8246 0x48c550848d184e 0x1b6c6f984be891b 0x3fc24680cd1aaa) (w 0x3fe1d581010c02 0x123443c8df31aa9 0xcc10788dc897f 0x1b5400c86950ca2)) (q (w 0x3d43c6848318b2 0x1aac4b4812301c6 0x20bc44387d7108a 0x404300861d0256) (w 0x12fc1d48357058a 0x3fe07f876901fe 0x26044ae809d0285 0x350a095c1231322)))))))) (q (q (q (q (q (q (q (w 0x316407b809d1ada 0x9f2241cd550246 0x6c41588227033e 0x5e40fd81f9184e) (w 0x257213ecd550246 0x9f462c8483013a 0x20c204ecd550246 0x1c63ac882f00e2)) (q (w 0x265c4f7827b0ced 0x25a421480f9036e 0x274008807104fb 0xdac07f83af0792) (w 0x4413e40718096 0x209418788f881ff 0xeb424b80b312ae 0xda424987051212))) (q (q (w 0x3a641098a1301f6 0x3fc3ac882f1062 0xdac02583af0792 0x27f407f427d8932) (w 0x3344c88827004e 0xeac2468da31be6 0x12c1b5800b04fa 0xf24246427d8932)) (q (w 0xdac13e8d55013a 0x40403884a10096 0xc407c879e80e3 0x2f24582409d823e) (w 0x6dc07f89910792 0x355404e81310f3e 0xdac0388601019a 0x5e403e409d8096)))) (q (q (q (w 0x25a407a86a10203 0x48c09081310f3e 0x12c1b58071013a 0x2762e7812280e3) (w 0x48c0bc8ef71689 0x4ac24181210262 0x27604e88370be6 0x17cc6b68157048d)) (q (w 0x26441e48335044e 0x20dc1d688c313de 0x13c6a3804d1542 0x274005801112d2) (w 0x25542a0409d8246 0x365a095c17b145a 0x17c2123c5131a02 0x91c41a827d9456))) (q (q (w 0x3104413815f04f2 0x1441b4836503f6 0x4ac416863109b6 0x355406480b31062) (w 0x334412877d1056 0x4ae26f8833105e 0xc3c5cf8dff0149 0xeac6f986db06ae)) (q (w 0x17cc09583c90752 0x3340598837104a 0x192095c09d1aaa 0x264462083c913ce) (w 0x26740db80ff042a 0x35540958c2d01f2 0x1c404e80c9019a 0x3bc2032c04b06d6))))) (q (q (q (q (w 0x264477840718016 0x3346aa8a85009a 0x12c03289070192 0x40462c406586d6) (w 0x12c1b5882301ea 0x208c4b4812300ca 0x265c411409d80ca 0x27406480c30f8e)) (q (w 0x3fe032804b06d6 0x116c23285ef10b9 0x150c376866e8203 0x281c12c86c10a22) (w 0xf9c13184a10202 0x136c4288db113ee 0x217c42b85fd13da 0x9ec13c85f70572))) (q (q (w 0x216c42a80ff02e2 0x3e40db85fb1322 0x32406187c70f02 0x3a7c427809d0166) (w 0x12c1b580651046 0x113c013404b8c3a 0x27676181dc80cb 0x3fe1d683810755)) (q (w 0x2a4382857d1061 0x2bc447a8bb68203 0x134c5cf89408257 0x7761e486a9127a) (w 0x2a2a123c0210505 0x9fa12cc02d0056 0x14d42c64247848e 0xe0607e8f0486d7)))) (q (q (q (w 0x5d60ba82a1048d 0x3e1cb8b95001d 0x111a214c4f31d19 0x3e4769444788d6) (w 0xc8e1e283228907 0x3b2a182c3051c15 0x34534448d81d6 0x139631684e4897f)) (q (w 0x23da2a0c1b3183d 0x11d41d142db85b6 0x150e3168a348747 0x252a2e1c6231475) (w 0x34c44d345cf85b2 0x19de3548a228cdf 0x12a354cddb1735 0x249402546ab99f2))) (q (q (w 0xcce31283328db7 0x185a2bbc6250aed 0x10f4025461789d2 0x18963128764887b) (w 0x37f2316c62d12a5 0xb64728412f825e 0x1d2e6ed8bb08e83 0x23720a4c1490ea1)) (q (w 0x12417647518252 0x19601580648ecb 0x1cda3b1c6290ec5 0xa7c70f47378c46) (w 0x1bae07a86ea8f33 0x5223dcc0c7141d 0x7fc30b41498ba6 0x127c24e869a8c2f)))))) (q (q (q (q (q (w 0x127e2f98884893b 0x18544e480611329 0x1856146807e80c3 0x1fae3be829b1069) (w 0x169e0c081970b4d 0x15fa3f8c19715bd 0x2414403457f8426 0x1e7c16288368ff3)) (q (w 0x21ae10b89ba909f 0x37e2452c3150885 0x33041e58ce51972 0x230e09880309163) (w 0x133246ec3c91b45 0x22d247bc67708de 0x23045f948f99b1a 0x109c31d4905884e))) (q (q (w 0xdae10b836a8c77 0x18d248bca010e7d 0x63c3068c11038e 0xeaa492c2ed05d6) (w 0x285a190c32113b6 0xf5c50547d58faa 0xf6c485493d9c2a 0x344c51283cb198e)) (q (w 0x232c49546b18d62 0x24ae78f85869217 0x90476285e70b51 0x2ea42708dd71776) (w 0x100e5dd82410806 0x179e29489051739 0x138a4a5c5ab1aa1 0x2a5a4a9c4711242)))) (q (q (q (w 0x255631086951316 0xf9c5f180d70895 0x25d670d861892b3 0x26161a685850a79) (w 0x17dc1138a0b059d 0x13c42f2861904ba 0x331c11342cf8346 0x16426681a309e2)) (q (w 0x14a42788941059e 0x12408042cf8a5e 0x40648087070a22 0x26142f28da90435) (w 0x1aac416421b82a2 0x1dc41788271066 0x101457c85e5904a 0x86c2f8891f050e))) (q (q (w 0x7f402482230202 0x17d42d585f702a2 0x20409283af09be 0xc1c2e6830109a2) (w 0xf040ab85f30c32 0x4060ea81d9099a 0x5441a68b1719d9 0x12c260421b82b2)) (q (w 0x188434a8049072e 0xe8c09281fd0092 0x12c30c81010436 0x13440408cf5072e) (w 0x10160ea81d9099a 0x22a2355c00b135d 0x9f24c5c81713c6 0x55c20285cd0546))))) (q (q (q (q (w 0x86c2f9815902a2 0x76430c84cd0202 0xa1c2f242a383aa 0x1734186827d0e42) (w 0xebc2d5815902ae 0x348c45444058092 0x145c28a87e31096 0x15f42bd84e90a26)) (q (w 0x173645f88ae8a2b 0x228431e85531bd5 0x64c42187d31136 0x15f42bd851509d2) (w 0x245439f824f0b9a 0xe5c02586d71352 0x10142078cf50746 0xa8c0248223123e))) (q (q (w 0x6fc0fe81010436 0x137c2fa86190bee 0x20409283af0be6 0x7540ec84cd09a2) (w 0xaa469784c08203 0x5440ab86210d2a 0x86e0248903024a 0x2ba45c580cd1ae1)) (q (w 0xf541e483a30436 0x40466a8585042a 0x5640a8815703fa 0x17cc26f85f70c32) (w 0x7540ec84cd09a2 0x12bc0ac8ce28203 0x208a0ecc1010966 0x1d9a10dc5f70756)))) (q (q (q (w 0x1240fe80d90266 0x1b444d484d5113a 0x86c1ae8d9d08fe 0xd1c29989850a22) (w 0x54424c81d91282 0x7661f381590202 0x76410dc5f7105d 0x7642fb882683b3)) (q (w 0x76624f81010956 0xd1c0ec89311db1 0x17cc25781591282 0x40462b81010956) (w 0x7661ae839c8203 0x233a070c55101c1 0xebc26b422388ca 0xe8e4f585468547))) (q (q (w 0x13ea202c3b91631 0x4a43c940238046 0x13a62fc806a89af 0x2bd22bdc29b0ee5) (w 0x17ec3b645cd8b22 0x1c860d88c1e8bcb 0x1d9a2f2c3e70bc9 0x161c58485111b3a)) (q (w 0x2e8c39780de8fc7 0xf1c3b787e3075e 0x1914497854f0e66 0x1db426f83e708fe) (w 0xd7430083970bf6 0x179419940df8ebe 0x3a7c3af80df0ed6 0xb6446f87590eaa))))))) (q (q (q (q (q (q (w 0x37e16280490942 0x62e0c9818b09f9 0x205a0c9ceed105d 0xb435545e5987e) (w 0x28a2355c1fb184a 0x2a84091472f9826 0x1f8e37885268eab 0x22fe1e583c91409)) (q (w 0x129c4a484ab10c9 0x29ec41648658952 0x237e41689690d16 0xb143a8820f0065) (w 0x129445140338942 0x1b5434a86510066 0x226c071835d090a 0x2a2c0918877132a))) (q (q (w 0x237c00c81790702 0x4843b381310f5a 0x1f4c4218883120e 0x3a7c433804b0092) (w 0x20b416c87fb0f16 0xa6c3b140199892 0x228c16287ac8067 0x1d462fd8980894b)) (q (w 0xc96192834d0755 0x14cc04c47638a7a 0x17f42f487630792 0x2b0a04cc751034a) (w 0x26429d853f11ea 0x6943a885fd0016 0x5d409582468133 0xc9429c412b8016)))) (q (q (q (w 0x3fc25a412b8256 0x6961238179005a 0x21cc4478d7310c5 0xfa2192c4ed09ce) (w 0x694684853f0346 0x26400587510256 0x1a443d340998bfa 0x2dea095ca611102)) (q (w 0x281403b81a5824a 0xa1c1cb80490096 0x7e40d88f12896b 0x12d41bd817903f6) (w 0x1aea25ac3970096 0x3a94453406180c2 0x139e44f88b3116a 0x17f40058acb135d))) (q (q (w 0x13b61e484b5896a 0xea42c3838506dd 0x2642fe800b09da 0xa1204ccf01096a) (w 0x65403b43858192 0x1b1c22244b58092 0x14e6092807689db 0x195a29dc00d1a35)) (q (w 0x11c44db46578016 0x2dec77c8f048ea3 0x32423b1c00d0016 0x2643b18b7b0996) (w 0x1d4404c882b0ea2 0x7f46f88a0090e7 0x1cfc2fa884e91bf 0x1241cb804b11be))))) (q (q (q (q (w 0x2643b181311e02 0x237e5bd81250ea2 0x376c46f886513f9 0x1d4404c876310e6) (w 0x5b6005816c8ea3 0x213a3b1c1531441 0x105c30348658bf6 0x2c8435185b70d72)) (q (w 0x2a4399868d05d2 0x2a438285790a3a 0xa642ec833c8d73 0x3243504295852a) (w 0x92c70b42998186 0x17746ca851f181a 0xa542ae85ad0c52 0x1ccc38a855b0d36))) (q (q (w 0x190439e87370e0a 0x1e843cb87a90152 0x92e2d686250c52 0x16b4314857b0bbd) (w 0xa563da86290fce 0x1dca19ec4690ee5 0x1c8c19e824b08ce 0x1ed431482950152)) (q (w 0xdd418f87a28497 0x1d3c35386a30796 0x13042bf8c0f1766 0x1e843cb87a904ce) (w 0x119c35f86b30d1a 0x2a43918d9508d2 0x134409285ad0c52 0x1dcc23284cd075e)))) (q (q (q (w 0x1a9422d824b0932 0x247a14ac7b50af6 0x1e743a0879b09be 0x14442688125052a) (w 0x1a942ee87ad08b6 0x1a34391857b1b2a 0x1804314856f0152 0x12643da85ad0b22)) (q (w 0x170c3b9424b8496 0x2d2c46c42958af6 0x360c6be8cae863f 0x31dc0148c0a867b) (w 0x2f14035437598e6 0x276c4608b2888cf 0x17c2234c06b08ce 0x2b1a28fc5351786))) (q (q (w 0x2b045c640b5816a 0x32a41c8800d0056 0xf1c401455b89be 0x1ffc49785290e66) (w 0xd74250833308fe 0x18043fe879b1332 0xac5288b8e8abb 0x15ee0bd8a490722)) (q (w 0x15fe16b8aad1201 0xa1c3f5894b1061 0x1ccc1788a110c16 0x35ac37d86f30d2a) (w 0x20bc3cf8e9907e6 0x7f44c881a9036e 0x3240a381f910ca 0x1364025861d08f6)))))) (q (q (q (q (q (w 0x18040bd84df1a82 0x13642d2895c89b3 0x240a26cc57f09be 0x13642ecc8010bf6) (w 0xb642ec44d985b2 0x1a860828da88bb3 0x2574353c2571cc5 0x26440158ae303f2)) (q (w 0x13c435083911596 0x17640bd8a49123e 0x12c1cb857f09b2 0xe5c350857a89b3) (w 0x1c443ff457f8096 0x1ff42ae833315d2 0x12843f983e7072e 0x15fc30089990f36))) (q (q (w 0x12c16c84d90b22 0x143c56583908abb 0x341a350c04b072e 0x414066828302fe) (w 0x16442bf89030aba 0x13642c884df09b2 0x240452988d48abb 0x2d3c1c846f38aba)) (q (w 0x143c0fd802b036e 0x207460286528df7 0x141c54487068ca7 0x1d3c282893a8e9f) (w 0x26740fe865300ae 0x11ec08280c50f7e 0xb1425081250c3a 0x1bec0b9817d18da)))) (q (q (q (w 0x164464684df0de6 0xe5c48082d709b2 0x15e2ae88d50096 0x24bc5fa87331a3d) (w 0xccc23f830f1032 0x15c39a83e717da 0x137c1ae86f30166 0x31b425082c5102e)) (q (w 0x12c26c85910aba 0x4c4646405785ae 0x15fa26cc0571202 0x15fe2fd855d89be) (w 0x1f0a329cc2d1205 0x110408f80ed16f6 0x194c0bd857f0262 0x1a9a02bc05709b2))) (q (q (w 0x7e46a982850fe2 0x3240bc882b03f6 0x3ae07580ed0f86 0x30aa076c1311a79) (w 0x3ae616890101d6 0x1a2c18883171635 0x2cc06180c919ce 0x15430585b30032)) (q (w 0x1b5449786510e66 0x191423f81290aae 0x2654250835d0f16 0x12943d6889f1136) (w 0x219c42188830fa6 0x15c025861d08f6 0x17ec3008e9f01d6 0xc5e4ef8bec8623))))) (q (q (q (q (w 0xa6c2ab84630e39 0xbc4306860b0892 0x1abc34a895f0d86 0xecc30e86b50d5a) (w 0xae44f682d50492 0x7ec0fe876d04f6 0x1a740db899d150a 0x48c05980c30192)) (q (w 0xf9c1f0888f0fbe 0x18041ae831705ee 0xb1425085fb01d6 0x12c18883150252) (w 0x22a453284fe8767 0xf1c0af82790b56 0x238c4af81fb0c16 0x1af436286c1036e))) (q (q (w 0x2cc06180c90896 0x48c02583150c3a 0x17ec1d988a707ce 0xece16284a10622) (w 0x19d40c5820f05e1 0x238c38a80df00aa 0x1b3c60e86950ca2 0x6a40e186d50da2)) (q (w 0x1bbc23f86450556 0x128416b861d0666 0xd7426d8129058a 0x2c2c2c440558096) (w 0x57c63f40df83ea 0x388c12e82631ce2 0x8d434782b912be 0x37c0fe8df705e2)))) (q (q (q (w 0x238c4f585470a9e 0x3a7c43684db0c3a 0x18bc18c8c9481bf 0x7d431a866502be) (w 0x7f410780e70b6a 0x1cec1788cd90c16 0x187406f86930da2 0x20ec43182c505b2)) (q (w 0x17ec43684db0f92 0x148c155835d0622 0x180474f88690942 0x6dc64f418b8096) (w 0x1a4c10582f083eb 0x17ec30e80df0316 0x7d41ae82c50622 0x21a425085230556))) (q (q (w 0x37e02586011d3e 0x35ac2a385590cc9 0x144427e86e10dca 0x8d40af82b90dda) (w 0x354c6fb82470072 0xa5c4d28de310de 0x37c143829b0526 0x128416c85230556)) (q (w 0x12c1ae84db0252 0x1f24434805507da 0x17ec436831110c6 0x1d7c3c18e9f03ea) (w 0xd7418b40559d3e 0x12c3c8878d07ce 0x37c250877281bf 0x7ec47286c481bf))))))))) (q (q (q (q (q (q (q (q (w 0x2cc14c844b036e 0x1ecc1f384db0246 0xc5406f83b30f5e 0xc442fd80eb0096) (w 0x37c02a87a481bf 0x15674f80eb150a 0x3e4241829913e5 0xa140bc8d0e81bf)) (q (w 0x7d618a8ce68317 0x1af434e835d1662 0x12840c580b30192 0x3d407c82b501be) (w 0x12c2fd831100aa 0xc5439a405581d6 0x57c0168501083a 0x336436888e314a2))) (q (q (w 0x12c40d88170bca 0x31b42508057102a 0x30bc07a80e301d6 0x48c2fd805505ae) (w 0x7d4610873481bf 0x205c1ae85fb1036 0x128406f80b302da 0x12c02a881518da)) (q (w 0x156075805705ae 0x1fac2d485ab0c7d 0x8e41ef8e97106a 0x43418b80a5039e) (w 0x20947738541062a 0x2cc066811b1aaa 0x20ac480804b08f6 0x1fac0e785fe814b)))) (q (q (q (w 0x7f436a869505e2 0x48c0718d4719b2 0x11ec7738541021a 0x20ac480804b0c3a) (w 0x146438e40df909e 0xdfc0e5833f09b6 0x1834305841b04a6 0x4242af850109fe)) (q (w 0x249c4718733020e 0x1b54368892f0ca2 0x12c18a861d19b2 0x72e1d7896e8213) (w 0x34b44128e010211 0xe5c613815f02f2 0x12c41087c1105a 0x240441680a501be))) (q (q (w 0x213c23d8e990f3e 0x494075860100aa 0x15c270804b06ba 0x148c0998758814b) (w 0x1e7c02580a51062 0x3ac02a847b1d32 0x112a052c055105e 0x1944361810701a6)) (q (w 0x25ec24086d50d9e 0x57c62740d387ce 0x47c071882f0212 0x1e7c41087c107e6) (w 0x3ac427847b1d32 0x18040528a03104a 0x15c02a882d1202 0xc5c1ae87fc80ab))))) (q (q (q (q (w 0x2bfc3f9831507ce 0x1e6c25087fb0096 0x48c02b805505b2 0x1762052c0550bb2) (w 0xc5406940df80aa 0x41452e40d38096 0x1eec06f80d30fe6 0x29407180f501f2)) (q (w 0x266425087790252 0x1fec17386010f36 0x154481805705b2 0xb9c48487f280af) (w 0x15432940a585b2 0x4d4358405580ae 0x2de474e8d1280af 0x37e07c869c81a7))) (q (q (w 0x21f447d88f9014d 0x57c1478232814f 0x200448f85091036 0x1be410385111ab6) (w 0x137c44787df0e86 0x84c3a140eb9166 0x24f470a876d075e 0x1a5c34e41079122)) (q (w 0xfc2084ca771d16 0x1f7431280e5082a 0x4243d988f9014e 0x11ec47d888f0866) (w 0x42609988b500aa 0x15424d83e10fb9 0x299c6f28cd88467 0x48408f80b301c6)))) (q (q (q (w 0x1a6c36e815d09ee 0x4cc084886d0466 0x11f41d883b51b0e 0xebc4478849072e) (w 0x1afc36986c708f6 0x23ec02a86d713d6 0x4d44e94109916a 0x20046f188328467)) (q (w 0x206c70c876d040a 0x1ecc54b8287051a 0x49445684990262 0x22d4310869503fa) (w 0x162a129c79111f6 0x153c2d588b3125a 0x183430582870536 0x1aec129807f12be))) (q (q (w 0x1e440fe812511f6 0x22d409887b3058a 0x4cc3b68213115a 0x21f402a88b484bb) (w 0xa6641985fd0bee 0x37c08f42b58c42 0x12a47098a3681bf 0xd14490431196e2)) (q (w 0x4cc67283ab1c32 0x26ac269433387b6 0x366c5bd80de867f 0xaec6e481a90266) (w 0xa6439f81ed03d2 0x12415a86431466 0x20cc123815f1002 0x22cc146881b050e)))))) (q (q (q (q (q (w 0x22a06fc7910536 0xf6c1a48133004a 0x81c10288ad0eda 0x20cc12380df03fa) (w 0xa3414d881b1166 0x963c88801050e 0x22e0fe81330c55 0x184403b876d115a)) (q (w 0x28cc1cb8025054e 0x12440082b50d2a 0xccc45640258532 0x224415386110eda) (w 0xad434a8a330532 0x22c206fc8010092 0x7a60998167127a 0x1a7416288c30f65))) (q (q (w 0x22440b38d4d116a 0xb1477141678ea2 0x59c09887b31066 0x7a43b682050e7e) (w 0xa3414d881b1166 0x9442d80df050e 0x1e4451982991122 0x964c488010092)) (q (w 0x9206fc1f106f9 0x24343d94167933a 0x7f42fb8c2b116a 0x3e447d829902ce) (w 0x185440d41679466 0x23ec14c80c30f22 0x312c51982b90576 0x7a60b3869d012e)))) (q (q (q (w 0x194227852908f1 0x2ef418383831c12 0x34241e483a906de 0x1db41d78b18856b) (w 0x152c1ab8ce50752 0x26bc15a88ad0aa2 0x6a40b388a71122 0x1c142fe88b503d2)) (q (w 0x23ec36b89eb0152 0x57215ac2990bee 0x18e43e586dd0626 0x103c034806d0c5e) (w 0x295c0ec867b0eda 0x21243ef83af07b6 0x1eca0aec891111e 0x7f439f82c51856))) (q (q (w 0x155c456815d0b16 0x35ac371854f0aa2 0x229c51982b510b6 0x59c34e8097011a) (w 0x21f445a81e90352 0x27ac35f86b30bfa 0xa642fb88fb0dae 0x91c4bc881a811b)) (q (w 0x1dc1438ed51166 0x9414c8cc903fa 0x12404680291466 0x25e1488270811b) (w 0x48c61680e3014d 0xf6440d40a78532 0x59e0fe82ec82bb 0x49414c825d05d9))))) (q (q (q (q (w 0xa64310869511f6 0x119415741e991f6 0x59e14c816684bb 0x140a157c55f10d9) (w 0x257215ac9fb0a52 0x1444d742ed84ae 0x94403f4313875a 0xcce5d98b210c1e)) (q (w 0x2e9a1a2c5291be9 0x11c4727437f82f6 0x1dc1438ed51166 0x21b451982990092) (w 0xed4292438383fa 0x1c1415f82c31daa 0x1cfc03b87430aa2 0xa643ef88a70152))) (q (q (w 0x7f442d84f71466 0xe0c47d88b5115a 0x2244419808d11da 0x1374167438390da) (w 0x24fc23883ab0202 0xb3e26f83291176 0x5721c1c8850705 0x22cc28887d10522)) (q (w 0x28942388791121e 0xe0c14c889108b6 0xece012886d11f6 0x229c2ff808d014d) (w 0xecc4fe885b1312 0x23441940a7910a 0x2e14186842108aa 0x29c2b381610cde)))) (q (q (q (w 0x29e1c1886d1122 0x257c4ee867f137d 0x224424c88a70d76 0x23ec45a886d0532) (w 0x58605388ad110a 0x229c1ef87dd10b5 0x20cc04684551cfa 0x21f447d886d0532)) (q (w 0xe0e4c4888511f2 0x41c1d782331425 0x133a083c29915a2 0x3ac1d78d87026a) (w 0x1b5c4d48107127e 0x21b4519829909be 0x22b444288fb116a 0x229c1c18161014e))) (q (q (w 0x3ac084885a820f 0xa6426f88a7127e 0x221447d88b51466 0x41c23880a7115a) (w 0x20cc2fe887d10da 0x19bc4948c12814f 0xd246d2850281d7 0x25fc13841078a52)) (q (w 0xa640af86210d0e 0x7e44bc8049014e 0x29e012815d004a 0x25e40468c551035) (w 0xa6403b8833050e 0x29c0fe8a33004a 0x304c4e340a78092 0x1db2084c8911282))))))) (q (q (q (q (q (q (w 0x3841098d5b1c52 0x29c14c88910e86 0x59c5af40e1875e 0x250408488b50c1a) (w 0x12451988910932 0x22d454b8a3082bb 0x28cc3c8828d110a 0x23ec14c80a90d1a)) (q (w 0x116c467879082c3 0x1e420b3ca330532 0x224451588b30066 0x116c053889f0532) (w 0xc042b186768067 0x22cc76a81488707 0xa64053845b110a 0x27742dd860e8293))) (q (q (w 0x1f7c19982df0e3e 0x221445a8a33111e 0xa6402480a90e66 0x2346ac8da68667) (w 0xccc2bc88330a22 0x1c141438293052e 0x58440d80490152 0x221445a85510532)) (q (w 0x8cc3d942978ba6 0x1e4414b82ef152e 0x2a434688a70292 0x1245198299115a) (w 0x273a0a4c885116a 0x16345c9808d0bd2 0x224403b81fd1066 0x206c0248a330532)))) (q (q (q (w 0x11d4012836b02c2 0x153c129860c852f 0x22d40fe82df0b16 0x1ccc14b856f110a) (w 0x52414c80490152 0x8d434c425389a6 0xa0400880f300be 0xb140468a3f0f66)) (q (w 0x94c39f88330576 0x28ac23a8297050e 0x28cc01282991122 0x22d40b0881b0092) (w 0x17e2698149110a 0x22cc26981670291 0x12414c80a900be 0x22cc054816680bf))) (q (q (w 0x1cfa079c0490532 0x7f407984770212 0x12451982990cde 0x277445340f380be) (w 0x2a418087330212 0x126407988ad0066 0x22d4024829900be 0x3844534033910a)) (q (w 0xa6445680a90e0a 0xcc44288b50092 0x20cc06e87b280bf 0xa6c059868d152e) (w 0x22cc3c888e10152 0x2de45b8885b10da 0x132c460805f0792 0xa64448845b0066))))) (q (q (q (q (w 0x124053889f1466 0x34da019c885116a 0x3aec22b85fd1596 0x1ecc16281e880bf) (w 0x37644288b50262 0xa1c02f82af114d 0x3a74084887d00fe 0x224404680dd09a2)) (q (w 0xcc053889f1466 0x206c02486bf0d66 0xf541d7829902c2 0x37641983c910b6) (w 0x20cc0468c931629 0x1a340ae8301110a 0xa6402480a90e66 0x38601980dd099a))) (q (q (w 0x88c45985330d51 0x574070886d0f22 0x1a3439980dd099a 0x12451982990152) (w 0x26e206ec033110a 0xa1c45384e70aa2 0x221445a8a3300ee 0x22b405487050066)) (q (w 0xa6402480a701ba 0x1ecc119893c81c3 0x224451f8287152e 0x221445a8a33004a) (w 0xa6402480a90d1a 0x37445682130eda 0x23604681611036 0x126409a8a110f65)))) (q (q (q (w 0x1be41d784cd09aa 0x2674453808d1ab6 0xcc44288b5004a 0x12405380a90e66) (w 0x84c3b681fd0532 0x20cc06e88ad01c2 0xf6411c886a804b 0xf942ce40339b42)) (q (w 0x1bfc317867d045a 0x15cc2b084bb0dfa 0xfc00f81c70322 0x34840f787450676) (w 0x1b5c47186210c86 0x1c941bb86bb1392 0x1c3456e403f89b6 0x12c31486d711c6))) (q (q (w 0x11ac3c487811292 0x1462046c4710f26 0x18242a4824f0382 0x1c8c39989eb0bb6) (w 0x1cac05486d70826 0x16b431186a50e6e 0x3ba433b87950a9e 0xdcc3c4877f0eea)) (q (w 0x29e3c584db0f26 0x14540fe81e10985 0x6a40e1815f066e 0x1c9427e8add0a8e) (w 0x1c1447189eb0046 0x1b5c2d885af06ae 0x144c396808d0152 0x136c053878f0c52)))))) (q (q (q (q (q (w 0x1e1c3c58dbb004a 0x1e4c237845b0866 0x12c512837308e2 0x11ac3c487811292) (w 0x1e042358e7f0f1a 0x17cc3ca40238f12 0x1e5402a8784811b 0x29e3be85f70bfa)) (q (w 0x37603789070e99 0x3741bd891f1809 0x141c1878a891b56 0x2a439185db0a22) (w 0x16b4352862306ba 0x9426f87950f0a 0x116c2fd85f70bfa 0x1e341cb84710f26))) (q (q (w 0x9206ec0a70046 0x3743be40e18bf2 0x3ce2d6860e81bb 0x16dc3518bb319a1) (w 0x1cb41da870504a2 0x154437c80a90fa2 0x116c3c3877f0eea 0x1e343c48a2506e6)) (q (w 0x1e4c28986290046 0x23406e878b08e2 0x1e52046c0a70f1e 0x29c39685ad0bee) (w 0x11c43c9878f08b6 0x3743c5808d004a 0x3742e8408d8efa 0x11ac0468a5708e2)))) (q (q (q (w 0xd741d141098f12 0x1e1436b854f09b6 0x17f40538677004a 0x188c3c6878b0bf6) (w 0x8c23787930f2a 0x11ac0468a5701ba 0x11c4084877d0f12 0x2362fd80248047)) (q (w 0x24c206ec7930b5a 0x12b42588aa30bf6 0x153c16287731826 0x1e2424c86070c16) (w 0x4263ca86230046 0x301406685fb00bd 0x4c43b98a97050e 0x42426889fd024a))) (q (q (w 0x188405486950e66 0x1e4c31180dd0046 0x17e3be80a70f2a 0x128406ec1310ee5) (w 0x4243ee878c8213 0xfd41ef878500aa 0x134466a80b50092 0x1e54011878915a2)) (q (w 0x2bd205ac78100be 0x1e2405a84e309d2 0xc8205ac05f0046 0x2552084c7890606) (w 0x27f41cb804b0856 0x8c4908049024a 0x4246098773029e 0x17c05a89fd0792))))) (q (q (q (q (w 0x17e3ca80230f12 0x11a205ac3c91789 0x159c49841099172 0x133422984210212) (w 0x5262a787368213 0x15409281fd16c9 0x53c0a4858a829f 0x1540128b9d0f26)) (q (w 0x28dc3b9878508ce 0x126408483271826 0x1e543c484cd09aa 0x1cf2084c02300be) (w 0x52602a84a1058a 0x37401287930f2a 0x53e313867a81bb 0x114c0aec30f0f1a))) (q (q (w 0x188c06e8b790842 0x17c05a87810f26 0x1e2452b83af0046 0x3763ca80550212) (w 0x250c229804902b9 0x1e043ca805501ba 0xebc011805f016a 0x31f43c240dd8212)) (q (w 0x53c3c240dd81ba 0x188c3c0878d0bf2 0x1e4c229830f014e 0x295c06e8b2707ee) (w 0x17c05a8109075e 0x17e01187890f2a 0x17e02f85f70ef9 0x1df43bd8e9f1c71)))) (q (q (q (w 0x96418e40a785ae 0x1e243bb8c5b0702 0x8c22a845700be 0x1dec066890712d2) (w 0x2d429c870a816b 0x28fc1438049014e 0x1e3c483874d0426 0x1dec066896900be)) (q (w 0x1aa409284c0816b 0xebc28884cd09aa 0x3762a887430af2 0x26743a68489120d) (w 0x1c1406e81fd0426 0x1e3431080a90d2a 0x8c2fb85fb0f2a 0x124053805f0f1e))) (q (q (w 0x1e0205ac0b504ce 0x81c024832b1082 0x17c3c7877b08ae 0x3760118b630f16) (w 0x37452e82870c21 0x124053805f0f1e 0x3bc26380b50ef2 0x48c24480f50eee)) (q (w 0x1c2c3bb40dd8912 0x3743a6813314ee 0x1e52084c96101bb 0xb142f782450b8e) (w 0x1dc39f82870576 0x1dec32487930092 0x81c00880a70046 0x8e3b9805f0f1e)))))))) (q (q (q (q (q (q (w 0x1bc338835d1d0d 0x29c02f878f0772 0x2864406878a80ef 0x1443c680770f02) (w 0x341c3bd80230352 0x1d3408481250262 0x37400580f9150a 0x1e3c05a8779040e)) (q (w 0x8e02480a700be 0x1df203bcdd5146d 0x84c3a640a78046 0x37626d847c816b) (w 0xe244ea894707b9 0x1e14232887e8213 0x576224844b07ce 0x5861f584bd16f1))) (q (q (w 0x24aa0b3c4c512e9 0x16442ff419186a2 0x7a62fb884c83c3 0x7be29f834713e1) (w 0x1cd2116ce3d0a11 0x8ce22d8471140e 0xeb211cc5f71d71 0x124310424f809e)) (q (w 0x22ba129c68704a3 0xeac1e483570d96 0x1b5c18789eb075a 0x12c45084db0972) (w 0x33b212cc049072e 0xa5e28383ab0b0a 0xebc3a183c9115d 0x7dc0fe83970096)))) (q (q (q (w 0xa662fb88b71152 0x1b4c221864f08fd 0xea41ab86bf0d8e 0xca443783e70532) (w 0x57c12c8297061e 0x22a426f81f703f6 0x17ec45b887f004a 0x12c4f785f70bfa)) (q (w 0x21fa12cc049072e 0x98602488a904c2 0x151c3ee86030e55 0xd7402a86d713d6) (w 0x2f440a742978092 0x42c33383190cfa 0x28541ae8725035e 0x23da14cc0490c82))) (q (q (w 0x33641308499075e 0x21bc14c8041007a 0xa5c1f683e707c6 0x22bc2a785570ab2) (w 0x1b4c4f580dd0a8e 0xd7435f86d70e4a 0x136c45b887f00aa 0x9445485f70bfa)) (q (w 0x224c42588a10bf6 0x12412c885d03be 0x27ec09f833c84b3 0x15f417287d0827f) (w 0x2a4382851d076a 0x15441b42618092 0x12435f42af904e 0xf9c2d6872a85bf))))) (q (q (q (q (w 0x1bc6d942e58092 0x16a401243198b42 0xc862c885ca863b 0x92193c5a30049) (w 0x167c01243298b4a 0xbbe02482ee8657 0xba2178c04905e1 0x164420542e98092)) (q (w 0xcde2df80248667 0x17821a3c0490bbd 0x1242ed43778092 0xe2602485dc8703) (w 0x921d1c3f70049 0xff401243b387f6 0xf562c88408876b 0x181a1ecc5910819))) (q (q (w 0x12430443df8092 0xf8e024860a87c3 0x9211fc23f0049 0x90401243e58b82) (w 0xbae02482ea8483 0x23c21f8c5910de9 0x164452c43f78b22 0xff602486b687f7)) (q (w 0x1902054c0490151 0x12435d44098092 0x103602486d68817 0x92207c0490fb9) (w 0x16445c7441b968e 0x119e2c88ba28857 0x3462234c0490b25 0xd54012447d8b22)))) (q (q (q (w 0x12062c88b8c86ab 0x1d2a244c04918c1 0x12425c44a98b22 0x12c6024872a895b) (w 0x35e206cc04901b1 0x16446b444b98b22 0x12f602488da8977 0x2a52261c0491471)) (q (w 0x12439f44c58b22 0x13662c88cca899f 0xa9a26fc0490e89 0x164472142a78092) (w 0x36e02480da89c7 0x399a273c0491bbd 0x164466644e98092 0x13fe2c88d2e89fb))) (q (q (w 0x1f42216c5910859 0x164471245158092 0x14962c886ea8a3b 0x2299c0490fc1) (w 0x164451340018b22 0x14fe78c80248a73 0x28b22acc5911a6d 0x1ac012455f8b22)) (q (w 0x130602484c080d7 0x13aa2b0c5911285 0x12433644eb8b22 0x159e2c889e48ac7) (w 0x30e227ac04909e9 0x12447045738b22 0x15f602487248af3 0x23222bfc0490dc5)))))) (q (q (q (q (w 0x124462458d8092 0x44608880248b27 0x26d22cfc5911b4d 0x1e401245a38b22) (w 0x16962c88bd480f3 0x922d4c0490e81 0x12448b41cf839e 0x16ce02488d28b5f)) (q (w 0x101203fc04900fd 0x12438044058092 0x16de02487608b6b 0x92201c4030049) (w 0x12449245bb8faa 0x1706024898a8b7f 0x922e3c04911e5 0x16442f345cb90ca))) (q (q (w 0x15762c8855c8ba3 0x1822ecc0490c21 0xc92030c5910092 0x164429d43258b22) (w 0x15ee2c8857a8a77 0x1ae218fc31f0049 0x16442ad45db8092 0xb3e2c882ce8ab7)) (q (w 0xfa019c0330049 0x1240a7403f8092 0x1de03b8024829f 0x422024c0490bad) (w 0x4fc01241098b22 0x30c2188284804b 0x10c60928914827f 0x34528802d0839)))) (q (q (w 0x15465e441d8196 0x353c19945919976 0x203c02a881e8667 0x21e402a88aa8baf) (w 0x177e05487328bbb 0x154250809105bd 0x17862fb89348123 0x3d420e80f918b1)) (w 0x179e366840a8bcb 0x17944b5841d18b1 0x17ce146807e8bd3 0x2fcc0a90e45))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,846820507706404471567714803734),(4,163424407602926079720237907974),(7,76473745654666871608828108),(9,1026919682631073931),(10,1026919682631073939),(11,657604719695413264),(12,126453904359487),(16,1121499123834839191),(17,14429937688),(18,616566985868173859837609050226),(19,1035947225669755014),(23,891813343278465159),(24,10738704523),(25,72846304054465343981478002),(26,981898528354812039),(31,11327920130544305618217787722030965290764719144994),(36,7708226811039945284971416212938800),(37,639039),(42,8389353535),(43,125358755258513),(44,139104932765880),(45,702640715096104976),(46,3506223),(47,16174997528),(48,69521277930738099442663474),(49,62871669612204502599942280),(50,126458401448087),(51,6937153602761000305435512970862614),(53,995415378846400626),(56,1035945575932190859),(59,8412710713540157775986),(60,1121528813869965426),(61,1794154),(62,102816082608283),(63,34088887451680),(67,12322933991431280402446),(69,16174424113),(70,1532018),(71,282280554021248159845097685015),(72,4612167953620597448730),(73,1876187),(75,93696215411453014768295958),(76,963884132261617799),(78,8412539555311223431340),(82,95667847086143),(83,1761304),(84,3383358),(86,103367400792108542871592982),(87,604178819176509683061008597138),(90,79172420902936),(105,8892357584653997670560),(108,13577312602188029493265),(109,463901001410535438),(110,896306371617738378730550288463),(111,76171219011296498371879079),(112,1794162),(116,19948530528354027813552134),(117,8892357585750891692189),(118,12282208403),(121,37783396492999086156791868),(127,13893214406),(128,1139547609419358381),(130,14429921343),(131,9187564043226314358960),(132,616566683267725524062543413363),(133,19948973322278186973741062),(134,1026919682832433320),(135,12765664863547799822362),(136,9187564043223428407410),(137,8117522243524672831628),(138,119857237147681),(140,923341288442667156),(149,470992670922397623931455498364110084767770),(151,125358822367377),(155,80273610948643),(159,12282282131),(160,91819019944070),(161,94018043199622),(162,98416089710726),(163,124804368777350),(164,563016481593057309),(165,8855234388181939994758),(166,95117554827398),(167,3948013103325702045758),(174,103372308143959300899389462),(176,1139543212178464928),(177,125359091253393),(179,626472924218514028586713161888),(181,102264245461039),(182,1035930730847658123),(183,10846928735012546469894),(186,1121499123834757255),(187,1040455771018895529),(192,819750800968704134),(193,1035923583082487942),(194,1035927981128999046),(195,1035927981531652230),(197,6899906540167461298326),(200,1085489020795486409),(201,126456320385123),(202,131953877983279),(205,127008760193063),(210,12282028065),(211,15637487750),(214,102266662387880),(215,1342097980676988938),(220,102266259734699),(221,95669055742090),(222,102266125508746),(229,132498466873425),(230,102266796621887),(231,9187496482082192269426),(232,9335174030110903435433),(236,12322906976431257542670),(237,76171477306276164662591656),(238,139104395845792),(240,138553096355955),(242,34088149114895),(244,12550373443),(247,9150670556178675261608),(250,284757342270103324890753482774),(257,13577348635934796931113),(260,10470162465),(269,2072682),(272,596756922740532746384017907851),(273,1020135437826175645975656529945),(274,9335174030111239102680),(278,8560329705972183736494),(280,1378131176279400466),(281,103372345032980684209872918),(284,2072666),(286,1121528813870055600),(287,102816619585650),(288,100617327632498),(289,1121528812863414441),(290,56826413423925238221193362),(291,1121499123901980838),(293,74959156763271189135605788),(295,113812742299787),(296,3539006),(297,2547774),(298,102260688937035),(300,9150620991290315456632),(302,12618117929805699014681),(304,36574175403863393710882849),(308,59822521210098784730594229708680224808),(318,1121523865866567864),(330,113644782990942621395509276),(331,37783175096033157212422223),(332,80076315231497168894443141128726044007945438394204170),(334,16980033590),(337,120960775880785),(338,16644513974),(339,1441182670238515217),(341,1080966727188471920),(343,138553096355903),(346,75264524642109967228846253),(355,307039355139001662269479469084),(356,68915745429563624255717533),(359,76473413568230401200496755),(360,138551150198940),(361,9335151509361906786461),(365,11142297321521979711530),(367,3506238),(370,37783396492990838746046526),(371,12215238702),(372,1441185969646010416),(373,1441185969646010400),(374,8523229028602338467990),(375,1441185969377509408),(376,1441184869865881632),(382,657604719695413281),(383,104581381537576550012780570),(386,136905372541104),(392,1121528813669015712),(393,119860660584619),(395,46547038665948186133741638),(396,69520835506133846053937167),(398,1099002567986659442),(399,9187564043226381426802),(400,1135043461982617715),(401,15503843529),(402,1666451723256750181),(403,15235440754),(404,15235178610),(405,16443531378),(407,1040455773166362759),(409,72543592907666668718784627),(411,139104933027954),(414,75264524642111064458494120),(415,132505111232672),(416,9187577558973267247304),(418,9298280541963484004523),(419,1693419988130136120),(420,1121528813870252208),(426,132505044328562),(428,127007620407462),(431,136903627784342),(432,37783396497499936803749944),(433,12765664862996902658067),(435,986403780873633931),(437,1121528812326477993),(438,130305953980587),(440,1080966725309087856),(442,69823878815974173573562542),(443,1693419987324829752),(445,11677450286),(446,1135039612819210412),(447,8523238035801190350995),(448,1693419988130267224),(449,9335169526511208890573),(450,100617260679303),(452,1693419988130267192),(455,139103523504273),(456,8523413693231168536710),(458,16980312221),(461,1504246261309063238),(462,1504246261309063182),(463,1504246261309030414),(464,1504245711217672206),(465,118211795902578),(473,120410819158130),(474,117112149532786),(475,289710916110942006585965477898),(478,121510733422799),(479,8486466158038588162219),(483,14020088512500852293692),(486,113812742561930),(489,1085492868750647441),(490,963886882650996851),(492,981902380672106611),(495,1711436585663037532),(496,1711436585663037500),(497,1711436585662906428),(498,136905641074802),(500,72846267115957694573904048),(501,1139543212178473120),(503,118761685434439),(504,1103499570611110003),(505,12483526689),(507,1117027412326383731),(509,9298280537014675341427),(510,279253966913945622),(511,102264245985329),(513,968387731620257906),(514,1657386792527716369),(515,995415378779332754),(516,3440702),(517,3407934),(518,3473470),(519,3948017612972844769342),(525,101167351881842),(526,118210050777223),(530,7859263338288086687922),(532,130304208887976),(533,1040433780785995891),(534,4665486585323319638737845700706419),(536,88514847244336),(538,981898531912073354),(539,8412557572458780418214),(540,127008760971335),(541,75264524642109967430238414),(542,2332742054721546701964535277076506),(544,100616455323795),(545,1540279456911474758),(546,1540279456911474710),(547,119311441690744),(548,1540279456911376406),(549,1540278906820018198),(550,103916399624367),(558,122408203798455938494070850),(563,1135044009322422387),(564,34760417753075723381891134),(574,9187460451637516640371),(575,1558296054712647754),(576,6863013045421294633075),(577,102814740168732),(578,1558295504352788506),(580,2029358041783033077782),(582,100615851237521),(583,13577348635934461648913),(585,14698070155),(590,122407429003680743806222365),(591,2072690),(593,1139547611097399374),(594,1135033560404377661),(596,623997044287575771271648575603),(598,4243233078742872473638),(600,522480785270915134),(602,8855274858999894630432),(604,1135043460908097651),(605,72846303991416048709918835),(606,36573843357957120254591001),(607,8486488680436113793171),(608,11807033199941420187680),(609,13872496542762007986201),(610,569518312424488120049822457870),(611,118210050621473),(612,1135020366264647741),(615,34088887386144),(619,136347495178269),(620,623997044287575753677247668339),(622,15906513073),(623,279249568330498086),(624,1884387),(625,6937153602761000571161634881069102),(626,1441214007192444960),(627,34760565381070958293868591),(628,113648177709826069249294392),(629,837770147146031219),(630,1932092624492707862),(634,30789479899153),(638,5111783786803820583133962007117939),(639,569508639911113083534869594227),(641,8560329705974331482318),(645,103367400792108542938767439),(646,75264155630656302175609001),(650,544992735422562360),(652,2454431560583041301546289728946210),(654,6863017558368448749683),(655,1121528812863619241),(656,9335169526511208620205),(657,37783101309053563033591825),(658,7932942225441947869299),(659,13282196226605859799080),(661,9335137995816125046960),(665,30789479956497),(667,13960339616),(668,8043748803866770071667),(669,6863013050369096867955),(670,1080992019110232232),(671,8412683686444298059890),(672,132502896615563),(673,11806479219253095694365),(684,569518312461471699435135221875),(685,69823362217050522556612723),(686,1040432130981519423),(687,8523413677836462268531),(688,76171514199764863649734771),(689,4243165518152533000218),(691,6863013051470286495859),(692,138554573168812),(693,11812593707),(694,138554371711148),(697,1103481976277581939),(699,37783101309053561758670880),(700,3800425643785434152982),(701,69823804974949733793914995),(702,481939041164967978),(703,3984978655114472964138),(705,120410953146502),(710,32342566113845914806902846),(712,138553096323135),(713,396364600662540310),(719,9298280537012527595635),(720,8486322008206566809616),(721,916145150349553544317935140914),(722,981904029939548275),(723,76171219006796747169390726),(724,96723363809133159824875552),(727,8855220860884745682976),(729,508940846780121105),(730,14020088509751939129436),(731,4464634531777159290905),(733,69520134538887693346193522),(734,921139219441970303187357696050),(735,64475265903537215234865255472750149664),(736,96723215973944304372940832),(737,113643639274792352479641625),(739,97310940266528),(741,138548935016509),(742,9298280541962477576307),(743,1360149213027319846),(744,623997044324473769616368795763),(747,1135026965079121974),(748,508940846511808544),(749,1393961290351289868872409633420785229786054690),(750,138553095700543),(751,3121214),(752,842253403929231484),(753,1932092074401251350),(754,118210050777243),(755,2842686),(756,118210050777226),(761,279256165937053721),(764,3088446),(775,4612208498113751007292),(779,277330306866150144393750110242),(781,842269349062525062),(783,8855473083357954695207),(790,96722588789153246166351904),(791,14351864145614343323654),(792,1035945575932575878),(793,1310867),(794,14315123789751604543522),(795,963869287847886934),(797,9187559539076595622088),(798,15089887040847405711394),(801,3547439),(803,14497161361),(804,66524144861216),(805,3547417),(806,626472924513770026206316077244),(810,14794739135668052885538),(811,102266863739015),(812,15369207841),(813,14698373270),(814,10884029392041627942946),(816,3285287),(817,3350823),(818,30225064158939170161885194),(821,3219763),(825,26599578134329822517215302),(827,9150670557827942711496),(832,3449143),(833,14362001441),(835,3547447),(836,64986515114354248252702858),(837,1035908187906162790),(840,562984041503260701),(842,3547457),(847,1080944184179867760),(848,69823804974937639165935679),(849,15052993570294320398402),(850,4612231017210124419128),(853,8486484172436829233322),(857,3514703),(862,80273610948714),(865,3449175),(867,3514711),(869,13356005721448725102666),(870,3416411),(873,3514715),(876,16711983286),(877,299615645461891783584133873686),(879,12322888955985366491143),(882,3416427),(884,1085494517749383337),(897,1914087023150121030),(899,1121523865061081256),(900,3088753),(901,118210050654355),(904,138554640228553),(905,35063091988392191936053318),(906,3449203),(912,132503701938349),(915,138554371571884),(916,127005338452103),(919,125358285848733),(920,76171477306276165937914056),(922,14362787926),(923,4612231017211466842174),(926,4612231017210392854588),(929,4612194984014522073136),(931,544997681010171936),(932,62126433886240),(936,136903090692231),(937,75264524642109967228846280),(938,114363102052491),(945,131953543487632),(946,1441185969645944864),(955,80273610948632),(972,76473745650164369345388712),(988,8486470661088258408595),(991,819735405792378934),(993,102264380407942),(995,927821796849270862),(998,846820508149126327687409426454),(999,981864992377716826),(1004,188030850195478),(1009,15053083657681976754216),(1010,136904768422005),(1012,1135006073687965820),(1013,16644522041),(1019,10537353361),(1020,136351925583929),(1063,138550948626493),(1093,856720401243530424248489656346),(1099,100066296062006),(1106,12618036865563303231567),(1112,76170739332917778520965265),(1117,1044962122311327951),(1118,196819561537603),(1119,114912857038895),(1120,125359158403281),(1123,3383655),(1125,1121528813065019599),(1126,3449209),(1128,123314603015258981840576578),(1130,12215238719),(1131,14698070163),(1134,132505044082827),(1137,3481959),(1139,75264118800223499019993288),(1140,131953677688944),(1141,1134992875118633051),(1142,1040456872678252694),(1143,1026940026280861894),(1150,13960339527),(1151,100617260548135),(1152,12483739711),(1153,12483674175),(1154,8892375604000712237256),(1155,1228945),(1156,14429905050),(1157,75264524628595319653392584),(1160,13423141001),(1161,1080961228892078234),(1162,34088618950688),(1164,9335169526511208628397),(1165,1121528814205984944),(1166,132506990739663),(1167,1044962122311065775),(1169,963850593868234838),(1171,3481935),(1172,132505648308384),(1173,132506722214096),(1177,76171514199764864320585902),(1178,1134987379708313724),(1179,102265118744710),(1180,2028448957264014187371642338213922),(1182,1121521662279524497),(1184,139103523545288),(1186,3481903),(1188,125358554357967),(1190,1139547611097522381),(1191,139101912785034),(1192,24294293571),(1193,616566985831280374439439040672),(1195,3383639),(1196,103367400738063147178860569),(1197,102260420304919),(1198,1040432131183337622),(1199,3416445),(1200,12550668427),(1201,1121515066753458342),(1202,824241204979908742),(1203,102814740168794),(1204,12550586507),(1205,14429667475),(1206,14429667463),(1208,927808049665204302),(1209,120408805474451),(1211,1139543212178514129),(1214,1139547611097399480),(1217,14765596829),(1219,2941271),(1222,12482715703),(1223,1044962120432017583),(1224,127005875364010),(1225,14698537165),(1227,102816082608267),(1229,138548934950973),(1230,102816149790859),(1231,972895731307430035),(1232,11437260579115939078166),(1233,16711983288),(1234,102816686727315),(1236,3481969),(1238,127007553347719),(1239,119860660584586),(1240,833263249520951440),(1241,968375087236817043),(1246,75264524628593670587252920),(1248,3122240455364105195389349438561857214248787978),(1249,596756014607177867081553363110),(1250,2170465435547780508135207559380998),(1252,3416435),(1253,3088755),(1254,968374534997622918),(1256,114363102060679),(1260,16643465271),(1261,1085492868750647503),(1262,14020088508102268911676),(1263,1261591),(1264,13208332681418425950255),(1268,8523382168583599734931),(1269,3481963),(1270,12685009069),(1271,11745444009),(1274,13577366650333239574575),(1276,9335174030110903435477),(1277,1121528813870252205),(1278,132505916866767),(1279,120409006760070),(1280,131953073455153),(1281,14429905056),(1282,131951059410991),(1283,12618090910408166268950),(1286,8412683685344585105555),(1289,13577366650333239574576),(1290,3449191),(1292,127008023109834),(1294,76473745650164372365517007),(1295,16174932166),(1298,125358889951436),(1301,136904500256972),(1307,125359158419656),(1310,12550643862),(1311,6899911046515867697290),(1312,136903694032953),(1313,1080961228892078241),(1314,75264487681039784630943883),(1316,1040455772025577647),(1317,1040434330005201046),(1319,8486326530506415587462),(1320,102816082608278),(1323,132506453704913),(1325,1121528813870244013),(1326,7932942225992777425031),(1327,14497194144),(1328,12765664862997775466522),(1333,14765596832),(1339,14429716615),(1346,1261713),(1347,963886330949066886),(1348,119310837670039),(1351,8412544060559849750675),(1355,11806479191216153165853),(1361,132506990485703),(1362,1085494518957400233),(1367,1121515068766748853),(1369,284757342233196325944452268058),(1372,1261601),(1377,16174932170),(1378,14765654049),(1379,8486475169637500305608),(1385,8486331036855090659496),(1387,15906570445),(1388,132506990485680),(1389,8486466158589753491590),(1392,1121523315976634537),(1394,1121523315976364201),(1396,8560329705974331457736),(1397,1040455772629491847),(1398,1121530463808970968),(1399,103375480398456633684475911),(1406,824254399454986286),(1408,9187564044322335940742),(1409,14295892128),(1411,1040450275608510671),(1412,1121528814205984976),(1415,11806425144171730042905),(1416,1310743),(1417,13318999609771288756258),(1425,13355974791),(1432,100615448510550),(1433,114852565094406983399596124),(1434,13577366650333038239821),(1436,309520072839564486373655674928),(1438,36574175471422334782791712),(1440,127008761258150),(1441,127000640020519),(1444,76171514199764864455123152),(1458,309521584070549409864685453341),(1461,101167351947411),(1463,9298140916629864972444),(1464,1121528813669023904),(1466,284758853980834210783664201807),(1468,1085492869287567520),(1469,12282232967),(1475,6899865976430840930350),(1480,136905573728345),(1481,9187564032779745624237),(1482,1121521666105204940),(1484,8560329705974532849870),(1488,1139547610493149365),(1495,136903627743435),(1497,15089945614031377539106),(1502,1135039612819472587),(1503,76171514199763214113824972),(1507,113812742340747),(1508,138554640031945),(1510,1080930438539321431),(1511,9187564043226314367183),(1513,1040455772629557383),(1519,1121530463137489065),(1521,12618090910408166268998),(1522,309521584070535899066608844832),(1524,100616052621459),(1527,1139547609419407541),(1528,1139547610224918688),(1531,1121521666105155791),(1534,56826413423925238221193367),(1537,819741454247182390),(1538,16644489273),(1539,100059182276637),(1540,1135007172124975158),(1541,1026938926433222791),(1545,125359158263965),(1547,14905419600110645796898),(1548,9150404814659709632569),(1549,13651153631026661310546),(1551,132502896615594),(1553,981904030141407378),(1554,1035927981598785670),(1555,102266326794378),(1556,1044962122311000233),(1557,1286298),(1558,1532061),(1559,842273196279382070),(1563,117659959222411),(1568,70428415458710187276583046),(1570,15975159617400802197518),(1575,102266326794395),(1578,1040432681274695830),(1580,96217066455174),(1585,8523413684433464967302),(1586,1859699),(1593,1040455773166624934),(1594,14698152075),(1595,69823804979453883109982342),(1597,118211661455507),(1600,14698332214),(1601,12214550582),(1604,125908511481958),(1610,32342566145363964701524006),(1617,1040432681274458250),(1618,102816552026166),(1619,11208491143),(1621,132505044328583),(1623,1121528813870399654),(1624,127008962691278),(1626,8412710711890353062045),(1627,119852807692343),(1631,1135028616763613340),(1632,1135026966354985116),(1633,10738180185),(1634,127005405601927),(1635,125358554357905),(1636,96768768532615),(1639,12416573609),(1640,13577348635934797389872),(1641,13577348635934797389871),(1644,12765628834750780792858),(1647,131957033476281),(1648,1121523315976298665),(1650,13893189777),(1652,136351924822103),(1655,9150242661980829327447),(1658,1080981022584717456),(1661,120407731691654),(1665,15637799081),(1666,1026919682631098536),(1667,118210050842758),(1670,102815545606278),(1673,1026938926500774048),(1674,1026942225773961431),(1680,13208386729564038815782),(1683,76171477306276163790143656),(1684,13208337187767973437478),(1690,9298194954321929101383),(1692,614091105974070521880817033383),(1694,100616052646035),(1695,75264635363083714307678375),(1697,8486484176286797348998),(1699,96768768565387),(1700,792729752825979019),(1702,101167351988371),(1704,1121530463808970936),(1705,828762948495360138),(1706,100617059229834),(1714,12282183827),(1717,13355924648408021327914),(1718,118209782366271),(1722,1026942225639727261),(1727,74962256293718160435437736),(1728,68915671629080378624761991),(1729,1026919682631073959),(1735,30225396227355194209665034),(1739,103367622207080622914215958),(1744,1040432681274720431),(1745,114363102224523),(1748,1040449723772100783),(1759,75264524642109965081100456),(1761,8486484121854260568154),(1762,284758551601751309691831050266),(1766,837766299459616903),(1767,810742502202146832),(1768,1035926881885814886),(1773,16711983320),(1776,842274297670393994),(1779,2434178864865948503441732438204450),(1780,6863017558368784269427),(1782,9150666051479267565734),(1783,1914089222441812010),(1793,1657386792259280913),(1796,1026941675816779983),(1798,65894353213230434428870807),(1799,13872496542763753201720),(1802,1121521665500774557),(1804,16175038609),(1806,111829881547431942942285874),(1808,487304290122605574901487157182466651111458),(1809,103916131229862),(1813,9187564041576710930589),(1816,108202661326189092844003375),(1817,9187527987483609186358),(1819,100065222270992),(1820,11677458456),(1824,828762946549137542),(1826,1135039057962598461),(1831,1121528813870317752),(1838,539769061058762446553242501160),(1841,1026919682966642856),(1842,108203104088588605979025455),(1847,1135039061318017102),(1854,1040450275608486038),(1860,100616790794378),(1861,10537279627),(1863,97318457401482),(1866,1117010369292337312),(1867,136353804664921),(1871,968376736504209471),(1875,842273747645841542),(1877,1035945570160394329),(1880,30225912736189258144243752),(1888,111612242813067),(1889,100617126535337),(1892,102816619479187),(1894,131953073193023),(1896,16980508784),(1899,569508639874179046496250413171),(1901,1116993322700849286),(1902,1116995522328051832),(1903,9150292205975515480184),(1907,132503433502889),(1909,1085468127255675049),(1913,109412029908202684592807978),(1914,120408268652682),(1922,12282183815),(1923,1286294),(1926,9187505489833484738763),(1934,131952805019697)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2546965 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c1a2fdc9cd0f7d 0x257c23889dd1c66 0x2d94250868f103a 0x203c40f879d0eca) (w 0x8c2448591102e 0x4944b480b31856 0x17dc04689ef023e 0x13dc4ce81fd0bfa)) (q (w 0x10742f28909184a 0x17a40db81fb02be 0x30141fe8c088047 0x2a1461587631aa2) (w 0x107461289690166 0x26742fe85f70b22 0x95c04685730452 0xae40088909048a))) (q (q (w 0x17a40db80230576 0x3b0462c40238bca 0x94c13842459432 0x7f46a381230166) (w 0x94e0af82d7122a 0x94c092803107e5 0x88416742538046 0x13dc64488ed048a)) (q (w 0x47a110c0110016 0x7ec0fe804d0862 0x91616b825303f2 0x2632129cc051229) (w 0x9143e142578046 0x8c062832f04ae 0x95e0bd855a848b 0xb3e20684db1bdd)))) (q (q (q (w 0xcbe025885510ae 0x27ac2bf8dc30a91 0x2424480441d881a 0x1b0c05688250863) (w 0x48c6b580b30dee 0x209c4168193009a 0x12260e981a9037a 0x156e0118d6d11a9)) (q (w 0x21c437b86c30159 0xd7402a854b1146 0x179622d8ad68a97 0x152437b86c30f9a) (w 0x152c430887709b6 0x156c4ef854f083a 0x17dc15b82b30e4e 0x6a42a7841d0912))) (q (q (w 0x64c2a4448983a6 0xf54218840d13d6 0x440268497060e 0x17d40de856d0e4e) (w 0x6a42a784890bfa 0x6a4197836d03a6 0xa6c1c444318a9e 0xb0c15f8519014e)) (q (w 0x16b439b83e10936 0x153c27988e71152 0x22ac44d87d7108a 0x1ccc20488cd10f2) (w 0x17f42fb85dd0152 0x133422d85b68587 0x22ac2ee85ad014e 0xb0a244c5fd0bee))))) (q (q (q (q (w 0xe2c1b983010862 0xb0e0e985f70e4e 0xb0c43485e508d1 0x17f439385dd10f2) (w 0x6a419781d30bee 0xb0e218889b0a9e 0x1c9c24b830707a9 0x440e985f50ada)) (q (w 0xb0c417449b809a 0x258c6bf42c38862 0x120422784290b02 0x247c524855f03f2) (w 0x6e40088c6502f6 0x12241c8443183a6 0x205c49985a71152 0x341c1c8444f98ca))) (q (q (w 0x11741c0448998ca 0x137c2d688cd182e 0x2ba445485110812 0x57c68388690ea6) (w 0x2a9421482490912 0xdcc1c5837b089e 0x177445581b70602 0x7842b687270ad2)) (q (w 0x74c0d4800b0436 0x211444382c318ca 0x1a2412b421b8fae 0x2ac08b425782f6) (w 0xa3c1b0899b0157 0x10a466285ad0286 0x144429685811152 0x31942a78509195e)))) (q (q (q (w 0x15a42b682ad056e 0x17dc39383931156 0x6f41598257102e 0xb0c10d81d30376) (w 0x23341478388822f 0x2ac47583df0e72 0x10a445485110b5a 0x5f40a0834506fa)) (q (w 0x205c08b81f102e6 0x15a4455839304ae 0xab4159856d0e4e 0x6f40dd85f7056e) (w 0x74c2a788790436 0xd1203dc07b0586 0xe22055ccaf03e2 0x37c28441178bf2))) (q (q (w 0x16b43fc811681bf 0x144441b8901106a 0x126c21880ab01be 0x31941b681e10ad2) (w 0x45e0e981b90586 0x7c60fc85810a11 0x86e411857f104d 0x6a42a7817b1202)) (q (w 0x74c0dc807b0586 0x86a0dcc1170bea 0xe4421889010bea 0x31940d4854f0372) (w 0x45c005807b0586 0xc8415280ae80f7 0x14b421485f7185a 0x319449985a70a12)))))) (q (q (q (q (q (w 0xab4008800b0586 0x1c9c18381b70566 0x74c03d85f70ad2 0x2be03d800b1a0e) (w 0x3194057875308f1 0xc1c18085690586 0x15b4393838b099a 0x1ee0e9807b0bee)) (q (w 0x20141bd80550fe9 0x99404a8122815f 0xadc15682b3054a 0x95c05583070642) (w 0x160466281430566 0x6ec06f852d0852 0x1c9c2b482c318ca 0x74c03d81bd0bee))) (q (q (w 0x153c10d882e80f7 0x127c07082af0352 0x73a03dc07b011a 0x1a32055c11109c2) (w 0x12b441640df8152 0x54c3cc4111905e 0x1b1c35082de822f 0x3194287830f17c6)) (q (w 0x17dc412849f08b6 0x240416f41b98472 0xc3c5f186c70372 0x209422d8c650a1e) (w 0x6e624f82390bee 0x6ee1a88d030a79 0x12c38c86c70a15 0x20b40c984b10b2e)))) (q (q (q (w 0x127c2fb85ab07ce 0x20b4732880683a7 0x102450a8257905e 0x1fb40a98de9039a) (w 0x14441a881bb0a7a 0x8e40dc81d30bda 0x127c2fb882508b6 0x48c12789ae8373)) (q (w 0xc3c41684691046 0xf9c22280b317c6 0x116c11c82df0d8e 0x17d424f85f7104a) (w 0x31940dc8cdf0a12 0x15c438141bb893e 0x229418a86730d8a 0x20b40c98b7506ba))) (q (q (w 0x6ec025882f1062 0xf9c0dc8cdf0a12 0x127c63285f7104a 0x16f20dcc45b0472) (w 0x11c40dc41bb8e36 0xa742fe85d68373 0x1a920e9c807039b 0x74c22d824f980a)) (q (w 0x201c2388ca5103a 0x1b1c5038c82855b 0x1cd40e9845b05be 0xb142df42b3855a) (w 0x39c08e862f024a 0x203c250856301c6 0x1dec05b80bb1902 0x1ef440882b30166))))) (q (q (q (q (w 0x1ccc346879d1012 0x1cd414e881f0152 0x44a05dc1d3055a 0x30aa073c30d071a) (w 0x2c4422240f181e2 0x1cd416f83e70d8e 0x203c44b845b08d6 0x44e05d813101e2)) (q (w 0x281c0e9c6c30811 0x2cc0658735053b 0x3c44078c030242 0x116c05d8131112e) (w 0x260c269811301ce 0x39e05d81311026 0x385440f824f1039 0x204c07388c1096e))) (q (q (w 0x2ec098889708b6 0x39e603879c8177 0x44e05d808d100d 0x204c097812d0ead) (w 0x39e089877b01ce 0x1342089cc2d100d 0x934004424f996a 0x4940ac83ea8013)) (q (w 0xace26b87b4855b 0xd441a5892b0c31 0xfdc2b282d3059a 0x64418642c382ae) (w 0x56446084270966 0x162428885148323 0xacc0c8861903aa 0xab422d83f70586)))) (q (q (q (w 0x127c16b856502ae 0x25dc5f8419193b2 0x5640c8812516e2 0x246c10a8dbe8323) (w 0x192441a415182a2 0x66c13842ad83fa 0x24643be80bd02ba 0x102434386c3055a)) (q (w 0x6442fa873504a2 0x127c63285f705ae 0x7620cdc267180a 0x9c4413891503ca) (w 0x103449382510d0e 0x79412942c385ae 0x57c287830f073e 0xfba0f2c40d124e))) (q (q (w 0x2cc413814f0996 0xb5c1338c050586 0xf2441142c3875e 0x1594156858b0586) (w 0x66c2fb81910bea 0x1cd20cdc5f7105e 0x14440f284bd02c2 0x24642c58589075e)) (q (w 0x15940ac8823055a 0x99c0cd8c6505ae 0x1df441a8191093e 0x5860cd81dd0bee) (w 0x162a0cdc1b303ed 0x16f20f2c565079e 0x18f438d86f104d2 0x9a6144828b0caa))))))) (q (q (q (q (q (q (w 0x17142578a2b0c99 0x162c15d81e5061a 0x9a42e3807f15b2 0x64c2048a150e2a) (w 0x54441487c1105a 0x127c63281610ba6 0x99c300856f0bee 0x6442b281bf02b2)) (q (w 0x804710415185ae 0x646146878a82c3 0x47a072c0e506c5 0x4940318085008e) (w 0x19641c78353198e 0x12cc32c89410412 0x432031c4b7095e 0x1c5420441e59a06))) (q (q (w 0x25741588990855b 0xb3614d85328587 0xcf2169c28d0a65 0x8547278aed04be) (w 0x7443834217842e 0x1af41ae87c683a3 0x3d44b3825f94c2 0xd162f3830781c6)) (q (w 0x26ba1a5c28f05d5 0xcb607e8edd065a 0x112c36486950981 0x26bc43f830f07ce) (w 0xcb619681230166 0x26bc18781d302b9 0x14a42fe832c83a7 0x68c31981251486)))) (q (q (q (w 0x7e42848c5903fa 0x2bac1cb804b132e 0x17f40ae41a398ca 0x301413886850d8e) (w 0x207476e81230166 0x164a196c3970096 0x5ce0b9870708b6 0x5ca1a8c5e305bd)) (q (w 0x12c07a81230166 0x5ce282830f072e 0x31641a9cc3712d1 0xc3c196817306c3) (w 0x68c0af8c6515d6 0x1614040876282e7 0xf341d5899d178e 0x5cc28384f103ca))) (q (q (w 0xdfc30d408198ca 0x2644c889971d12 0x17f40e9417382f6 0x2cc2e983970096) (w 0x20407a81230022 0x2baa040c1730e6a 0x5cc040836118ca 0x37e06f82e88103)) (q (w 0x37a0b9c5fd0b21 0x11340fe81a3980a 0x1fa0e9c1730576 0x5f460283451572) (w 0x68c0fe81f9133a 0x68e39a808102e6 0x1a041c482711039 0x2ba42888409119a))))) (q (q (q (q (w 0x9942d583210606 0x50411d8095054a 0x5cc5258c050166 0xd4c0be815f18ca) (w 0x17f421c815c812b 0x5cc39a84090d86 0xd7443f41e598ca 0x1704324812b0992)) (q (w 0x3f407781251116 0x1b34091812101c6 0x4ae12886950816 0x1cd409580b303c9) (w 0x2540fc81fd02e6 0xb1461687aa812b 0x30a2095c7e9021a 0x68c04a812b1a06))) (q (q (w 0x17dc04081d318ca 0x89c0158906812b 0x7e465783910a1e 0x4ae6328ce10102) (w 0x68e2bf8605081d 0x74e4078cb704e1 0x266a0f2cc2d0991 0x26843ca4265985a)) (q (w 0x68c13242a5903e 0x74c15283e703ca 0x57c39a84090d02 0x5cc52585fd0166) (w 0x8ec13987be8347 0x68c0d482b90452 0x5cc2048681068a 0x292c059817d02be)))) (q (q (q (w 0x10ec2e641a38e6a 0x4f449c41e58ea6 0x166c0e384170672 0xa741f083e30896) (w 0xdcc0e982a507ce 0x1c543618681061a 0x57c205895f0812 0x63c2f785ab0b92)) (q (w 0x924267807f050e 0x4f61a2811f024a 0x1a0422d829d03a5 0x68a0c7c0b30812) (w 0x14bc1fd41a38576 0x63c0d1813d0606 0x1f6461b85fd064a 0x57c0be8a4b0166))) (q (q (w 0x1b0c38a810d0256 0x1cd4632840919c2 0x2540408cb102e6 0x31942bd40958bee) (w 0x2ba040c081012a 0x17dc04080958bfa 0x4ae2ef89dc8103 0x1e2209ec29d10e9)) (q (w 0xb3a0b9c89508ca 0x17dc44c417d8aa2 0x20ac049887500aa 0x4f402789de8127) (w 0x26422d86311a86 0x12e414b885307f6 0xf9c25885f70fd2 0x222431b8dd109b6)))))) (q (q (q (q (q (w 0x5540ad8023123e 0x21d4278830b02b2 0x4f2027c4ef011a 0x26422d8a4f0166) (w 0x8a444a885307f6 0x136c70e82e5052e 0x1fa4278830b1ba2 0x102438a887507ce)) (q (w 0x5540ad81590c6e 0x376c0b9413d811a 0x141c1878be308b6 0x1b0c09e84f109de) (w 0x21d4049804f0812 0x5540ad81590c6e 0xfea027c889011a 0xc2c1848895088e))) (q (q (w 0x1284162873d09e2 0x13c0668a3d0f56 0x5640ad81550fd2 0x17dc049808d10ea) (w 0xf6c6e7404f9056 0x56c0fe82050b1e 0x13cc278815902aa 0x20aa09ec207111a)) (q (w 0x268c60c4173811a 0x5640aa815b050e 0x1fa42e18788831f 0x23340c7882b0bee) (w 0x13c36c88950812 0x56431b81730126 0x131a0aac15502b6 0xdec09e8649185a)))) (q (q (q (w 0x204c049882b0046 0x55402786d9112a 0x14ea027c82b0bfa 0x33c29c4093819e) (w 0x2342fe83d8827b 0xd641d9830c82ab 0x143c4e880ff18ca 0x28043b24159809e)) (q (w 0x309411081e082b7 0x31641d6805118ca 0x32c011845107ea 0x5ce02789490136) (w 0x34461b80291de9 0x5ce04d817307b2 0xecc0688c370069 0x252404d81730746))) (q (q (w 0x30dc21a4035809e 0x25241d983a30782 0x26c068802b009e 0x5ce02789490746) (w 0x31dc0c7c34104a5 0x26c1cb804b01a2 0x5640c741a398ca 0x26c1ec802b0052)) (q (w 0x68c1cb804b0196 0x108c1e483c5024a 0xdec4a4841f117e 0x5cc1cb804b006a) (w 0x107c21084d1009e 0xeaa014c04f1292 0xa44e88a8708a2 0x133424384068053))))) (q (q (q (q (w 0xd601480cd0136 0x308c20f83d501c1 0xa4066809b006a 0x127c2e585ae806b) (w 0x554427415987b2 0xe5c02585af0bea 0x4941cb804b02b2 0x108420f84d10262)) (q (w 0x13c4a483c90796 0x66c0bd83be82b3 0x5ce0fe8f1d03f2 0xf6424f884f099d) (w 0xe5c025863106d2 0x107c2688131024a 0x63e62c81550842 0x89c6f68567064d))) (q (q (w 0x5ec0d981f9148a 0x5540b9818f1322 0xf2420f815918b2 0x33401a83cb1292) (w 0x13c04d80290192 0xd6143827e8053 0x1a2c35e81690959 0x138418e409b8f7e)) (q (w 0x15e027805682ab 0x137c12883191889 0x5ce027830c82b3 0x25220c7c04f1281) (w 0x13c51241a3809e 0x74e0278a56838f 0x28aa110c04f11dd 0x13c5a4423b809e)))) (q (q (q (w 0x56027801484cb 0x2efa009c04f0025 0x13c5ca427f809e 0xa960278b78852f) (w 0x2fda172c04f17e1 0x13c60542e9809e 0xc260278cc68607 0x2a3a185c04f13b5)) (q (w 0x13c69c430d809e 0xc760278d808633 0x3412190c04f1c29 0x13c29f4325809e) (w 0xcb60278a0c864f 0x10da19cc04f1e19 0x13c51b4345809e 0xd660278d7486a7))) (q (q (w 0xf4a1b0c04f1825 0x13c0864363809e 0xdb6027838e821b 0x58a097c04f025d) (w 0x13c4de4163809e 0xb2602782c886e7 0x14aa1bfc04f1a25 0x13c7314381809e)) (q (w 0xe2e02788e68713 0x360a04ec04f0139 0x13c4e1438d809e 0xe4e0278a1c871f) (w 0x242a007c04f001d 0x13c482439f809e 0xece02788b0875b 0x9f21dfc04f12a5)))))))) (q (q (q (q (q (q (q (w 0x13c49e427d809e 0xf3602785d0878b 0xcf21bac04f06e9 0x13c704433d809e) (w 0xf56027872e87a7 0x34a188c04f0621 0x13c5b840d3809e 0x3ae02780ea87b3)) (q (w 0xca03bc04f00ed 0x13c0124033809e 0xf7e0278e2a804b 0x3452127c04f049d) (w 0x13c10b43e1809e 0x25e05e8096809f 0x1fc26784191bcd 0x91a095c60f0256))) (q (q (w 0x85e0ab829f063a 0xc7642685f71041 0xf8e17b82f91835 0x102438a8821011a) (w 0xbe42d684b087d7 0xa473e43ef85ee 0x15ac2be43f5960e 0xfde16b82f905ea)) (q (w 0x153c3248b091095 0xe6c4a883af00e6 0x102c35986e50742 0xb5c17a82f305be) (w 0xfdc0fe82190eb6 0x9c40928b1087ef 0x2c24425828f0c92 0x78c0f383af0a9e)))) (q (q (q (w 0x1b941d0839b12a2 0x102c2be86b30d0e 0xbd4179805d04a2 0x99c17382d705f2) (w 0x2020f3c83907ee 0x77c04684330e42 0xf8c4e5837687ef 0x116c288884b051e)) (q (w 0x20ec1fa88bb179e 0x79c2fb884d07ee 0x1dfa1f1c08d18ca 0xdd441d87d9017a) (w 0xf8c173805d0d8e 0x79c133808d18ca 0xd420f3c8451042 0x20ec173c2f705e6))) (q (q (w 0xfde551867687c7 0x13ec1cd81cb0a8d 0x103450a892713d6 0xbe417a82f30812) (w 0x21140f3884305ae 0x13ec288891c8397 0x153c1798409142a 0x12c20689eb0a8e)) (q (w 0x79c421884505f2 0x72e0e5883905ea 0x10344f586cb03d1 0x35606a877e83cf) (w 0x21120f4c47107e9 0x211c17c82f503ce 0x16720e5c2d70396 0x72c41041e7855a))))) (q (q (q (q (w 0x249c16c840c8397 0x101e046882087f7 0x101c17b82f903cd 0x1fc162831c83cf) (w 0xbcc1fd83a0863b 0x3341f143fb85ea 0x1d6c09981210166 0x202416c83fb00de)) (q (w 0x4bc3ad43e38396 0x116c18e85330f42 0xb6416f86c70886 0x1dfa18ec2f305ee) (w 0x1b1c221831d01ae 0xbdc17982e705be 0x93430b431d85b2 0x12c448a85d90a2a))) (q (q (w 0x212c3bf829b03ce 0x20ec1fa845b08e2 0xbe41f18839063a 0x101c17d82f70f8a) (w 0x202218ec4f705b2 0xc7409281cb1406 0x1b1c06a844287c7 0xbdc17982df05ce)) (q (w 0xf8c41d831d05b2 0x33447f40d58fde 0x10241148a150a02 0xb6417c82f303ce) (w 0x20243f780d51086 0x17ac42542e78396 0x22f422d85d50a22 0x1b1c2d58a150886)))) (q (q (q (w 0xbcc16f84b10812 0x101c16c82f705f2 0x20ec3f780d51086 0x19ac11840d585ce) (w 0x6340b782e78cbe 0x93450a8501117a 0xbcc0f384b10812 0xbdc003800305f2)) (q (w 0x101c06a81df0396 0x5bc2d882e6863b 0x22f42cb859d031a 0x1b0447189c90a02) (w 0x1dfc23284430d8a 0xc744108e9f1076 0xc17c82f31086 0x72c40482f7000e))) (q (q (w 0x101c42580d503be 0x3542ae840685cf 0x213218ec1cb1012 0x101c42585f707de) (w 0xaa21f1c2e7063a 0x8a430c8da11c46 0xab42cb859d0b56 0x157c0c78d7f03e2)) (q (w 0xfac4268c651682 0xb9c0bd831d07c6 0x101c17b82f91096 0x7c60e5880901aa) (w 0x140445e818d02dd 0x72c00182f905e6 0xd12001c0d503be 0x210c0bd8da1053e)))))) (q (q (q (q (q (w 0x8c433c86610006 0x1024114824d142a 0x1c17c81e70962 0x101c0e5880905ee) (w 0x1e41081f101aa 0x63433185710fc5 0xe6c280800312a2 0x1c5c49388e313d6)) (q (w 0xbd417987130b2e 0x101c17d82f705f2 0x16740c683b68007 0x140445e89510a9a) (w 0x1b0447189eb1392 0xbe417a82f30d8a 0x101c17b8005107e 0x1642280d503be))) (q (q (w 0x1674114818b0245 0x144427d88e30e2e 0x110c059845b0bd6 0xc2d580050fb2) (w 0xc7474f88431076 0xbdc17c82f3000e 0x20242e980d5080e 0x20e40f888210396)) (q (w 0x11fc30189508007 0x102c25886cd0dca 0x12c17b82f905ea 0x21342fe883d072e) (w 0xc20388210bee 0x85c0ba83248007 0x1e06389e8800b 0x3b3206ac12d054d)))) (q (q (q (w 0x127c157417591d2 0x35243e1418d81c2 0x14040af844109d6 0x47c417849f09b6) (w 0x280c41283151206 0x72e02582d7100e 0x13740ea81670201 0x1b1447182e50396)) (q (w 0x280c41283150892 0x59e02582d7100e 0x127c413835d03e9 0x134424c84ab105e) (w 0x2094025816708b6 0x2c4416b88071406 0x201c2ae849e82cf 0x10f20e5c90305ae))) (q (q (w 0x37a4413815f07ce 0x20bc6a9849f01f6 0x59c08f8d4d01c6 0x6b40e5882d062a) (w 0x280c41289030096 0x127a0b3c2d7100e 0x20bc41688271b8a 0x47c0e580e301f6)) (q (w 0x201c50188250096 0xc3422d8d5305ae 0x59c0ab8bef053e 0x59e16b88071206) (w 0x201c08f8b7b13fd 0x95455941e785ae 0x1344c8882d093e 0x3a5c06180c90f86))))) (q (q (q (q (w 0x280c412804b0242 0x38c0f382af104e 0x240c16b8807023e 0x59e0f382af02ce) (w 0x35ac07281c30215 0x1b4034835d16ea 0x1d644178193098a 0xb6409881330f3e)) (q (w 0x1b144f5847b0866 0x12c28586c10d9a 0x1a60b38003105a 0x1b6091853b13fd) (w 0x240c41382d7100e 0x1fac1e7827c81cb 0x153c4e08587050e 0x6a42a6854906b6))) (q (q (w 0x1404288815f03f6 0x192c47189eb09f6 0x1b24362882f0326 0x2cc6aa84490072) (w 0x1f0416b880701ca 0x12c41683151052 0x1d64098879f1206 0x396001877d0266)) (q (w 0x144c1bb87091c05 0x42e02588350fd6 0x1a541788239109d 0x8e441b41c38e1e) (w 0xee410981c31426 0x201c41781750096 0x16ac69f41c385ae 0x15443b18b3903f2)))) (q (q (q (w 0xb7411c883709fa 0x42c41781c3050e 0x4cc3ac82130772 0x20b409289030262) (w 0x1a407281750096 0x1a616b880702ce 0x8dc2fd84930ab1 0x35b4082853b085a)) (q (w 0x201c0258397019a 0x240a072c90305ae 0x1b616b880700da 0x15040b985c90359) (w 0x380c41885f50b9a 0x14441f8870506ce 0x14042f885ef118e 0xc54481815f04f2))) (q (q (w 0x1f0c08d804b104a 0xb5c40380c90186 0x42e0b381330eb2 0x258c0d685411489) (w 0x1f0c0c981330216 0x240c03680c30192 0x1a474b845b105a 0x201c0b380e5104a)) (q (w 0x6cc0f9406d85ae 0xb5c40380c30f86 0x4fc240410b9206 0xb5c40384eb0216) (w 0xc5c24e86688217 0x32540718041035e 0x118c085815f087a 0x4c4080879f0efa))))))) (q (q (q (q (q (q (w 0x116c18a882905b2 0x12c1ae81bf07ce 0x6b441781930006 0x1b441382af17de) (w 0x2094034845b1d2e 0x59c16b880701ca 0xaba034c18d105a 0x157403480e10396)) (q (w 0x240c16b880700d2 0x36a419486a080d3 0x5c42ae8ccf1b42 0x1a448182d7100e) (w 0xa8428e818c80db 0x240c16b880700d2 0x3a5c36d817481cb 0x33477387eb104a))) (q (q (w 0x1a40b882830166 0x20d448182d7100e 0x3b0c034410b905a 0x67c48182d7100e) (w 0x1a403680e50216 0x1b62fb809480d3 0x157404ac2d900d2 0x1b2072c069011a)) (q (w 0x1494052406d8046 0x33401182830b76 0x8e07280690866 0x1a2052c5f700d1) (w 0x17dc057410b8cb6 0x1fd44f58d6a815f 0x25a451f413f8d8a 0x2b20b3c069012a)))) (q (q (q (w 0x2520bac501130e 0x5d20c6c0691bc2 0x21c469a88a309b6 0x5d6025839700aa) (w 0x1b1c2248b9102b9 0x136c18a85010dce 0x98c0ba887710c2 0xae42ee89ed021a)) (q (w 0x6dc2fb85fd011a 0x394034804b031a 0x5c40af80b30046 0x8e0b3827b012a) (w 0x269401180f91aa5 0x632011c069012a 0x2540348023132e 0x259c02a85e08047))) (q (q (w 0x1a407a80f90192 0xf405b800881cb 0x112c70e85970036 0x1b0c38a83a11ad6) (w 0x1b44367892713d6 0xc1c1f3835d09b6 0x259c09b87770d7a 0x3d407c82d7072e)) (q (w 0xc025831500d2 0x1a40bc8a508013 0x62a004c0e50012 0x1a40728009047e) (w 0x6e16c80ae8013 0x1a407e800900d2 0x1a407e801a8013 0x32416180188037))))) (q (q (q (q (w 0x15ec345401980d2 0x4140258397028e 0x1a407a80f90046 0x234004801b0032) (w 0x294438400980d2 0x3f4004886100aa 0x26011810500d2 0x15443840199e0a)) (q (w 0x1a42fe88610bee 0x50a00dc023020a 0x1a40db80191d92 0x414040808c80ab) (w 0xb6403481b50046 0x138c26d813e814b 0x12c1cb808d0216 0xb643fd801b00d2))) (q (q (w 0x130c5c3808c815f 0x2cc22489570e46 0x2943fd8315015e 0x6c143804b08ca) (w 0x1ff40118e390352 0x6e02a82d900d2 0x200c150829f0025 0x1a416c81b50036)) (q (w 0x48a00dc0550046 0x2416c801b15fa 0x7ec04a400980aa 0x6468640098012) (w 0x1a4011800904f2 0x2603482d7039a 0xe84039807505dd 0x1034493835d029e)))) (q (q (q (w 0x6600482510d2a 0x94200dc00905bd 0x2405440238012 0x15600483fc8097) (w 0x352034c0090be5 0x5a404b4073851a 0x4cc0ad40758012 0x1a3440c88e917d2)) (q (w 0x3b4472280a900d2 0x2441880f50f1e 0x30b43d8878f0252 0x12cc26940959062) (w 0x240f640a586fe 0x2be00481ea8153 0x1d9205bc00905dd 0x2413740d58012))) (q (q (w 0x416004827081cb 0x9b2085c00905d5 0x2413941378012 0x51e0048690827f) (w 0x2a5a0a7c0031389 0x24352415b8012 0x5d6004840882cf 0x10320c5c0090815)) (q (w 0x24207418d8012 0x6be00186a2835b 0x11a20dfc0030c5d 0x241bd41c38012) (w 0x7360048be48397 0x12c20f3c0090959 0x2439e41eb8012 0x7c6004874283db)))))) (q (q (q (q (q (w 0x137a0fac009099d 0xc07442318012 0x8de004856281d3 0x245211fc0090c59) (w 0x242bc42518012 0x98e00188d084ab 0x1632136c0090af9 0x242d7426f8012)) (q (w 0x9ce00485b284e3 0x16da03fc00900fd 0x242ec42ad8012 0x1860048060855f) (w 0x176a125c0090495 0xfa161c0030012 0xa6201fc0030012 0x3ca001c0030012))) (q (q (w 0x2411140f38012 0x98600482608447 0x94a04dc0090135 0x240ac42538012) (w 0xa66004834a82b3 0xd420bec00902f9 0x2414e42d78012 0xb3e00482ce853b)) (q (w 0x44216cc0090839 0x2410d41118012 0x37e00480de8437 0x25a16ec0090969) (w 0x2409540978012 0x8c34381048013 0x4ae40c81cb0c3e 0xf6216fc04b0d19)))) (q (q (q (w 0xf241c942e787be 0x61e2d3818685d7 0x7d2177c84f0e91 0x159c11342f183fa) (w 0xbd6014849285e7 0x14e0d981d700a5 0xda425382f5092d 0x75c0d183a883af)) (q (w 0x79c3b341d786d2 0x75a17ac7690b42 0x309c0e541d781f6 0x81403780ae85ef) (w 0x3484471818c815f 0x6c2ca84ec85f3 0xa4405e82ad00aa 0xd1c2ca80e4855b))) (q (q (w 0x1b1c00d40e5851e 0x1e5414d88b685f7 0x33e0678302860f 0xb3a186cca718b1) (w 0x31540e5403f807e 0xbb61768c54862f 0x1ba20d7cbb3035d 0x263c0e5421d843a)) (q (w 0x120c49b879e863b 0x1dc409387b6868b 0x1ed4093876e868f 0x1edc12587b0824f) (w 0x115c2d284588497 0xd4609687588697 0x49453b435b814e 0x7ec0cf838886cf))))) (q (q (q (q (w 0x7b4093419f83f2 0x1dc1848109068e 0x126425380d3077a 0x4942688a5f09aa) (w 0x58c1044077814e 0x17d403b846b07c2 0x17d4078884f01e2 0x2240d0803680ef)) (q (w 0x49426a4037810a 0x49403584d281a7 0x1ed40f687b68213 0x12641ac884f0252) (w 0x11c409280a5158a 0x34e05380d30212 0x11bc0e38387006d 0x339426a8367024a))) (q (q (w 0x267a069c12501a6 0xd9c18487c3018a 0x1dc06983d1038e 0x3a2c1f9407786b6) (w 0x72a03bc35b00ee 0x4260fe80d383e6 0xe8c093c3e502a9 0x68610c81ca82ab)) (q (w 0x25820e3c3d1038d 0xbf20f9c077024a 0xd9c09280770e16 0x1dc02b84c685fb) (w 0x79a03bc1f305fa 0x9b200ec01d003e 0x72a00fc0410086 0x6c40e54041842a)))) (q (q (q (w 0x6c6503887e8087 0x1a0436180e50889 0x2f412a40e5919a 0x19e14e8066817b) (w 0x72a0f3cc1f0395 0x3940d841f386d6 0x157c6bf40e58d86 0x8560cf8c548363)) (q (w 0x2a20fbc1f70395 0xbb410a4195832a 0x213c03f421582f6 0xcc24f828704db) (w 0x1fe40b388368067 0x1fac1574167906a 0x6c60d881ca85fb 0xd1e4c88051184d))) (q (q (w 0x75c63980070281 0x173c3ed400797a6 0xb8402441398272 0x27d410183b10586) (w 0x20c441b8551040e 0x20a44118835105e 0x12602587330e0a 0x20bc41880f3106d)) (q (w 0x14ec0e540f3906a 0xb6616c832e85c3 0xc4e0e5831303f5 0x146c1678eb10a8d) (w 0x57c18c8d210a9e 0x77c417882903f2 0x1fa124c09d0492 0x7ec0e542cf8fd6))))))))) (q (q (q (q (q (q (q (q (w 0xc6660282ae83f7 0x1cc21adc6570395 0x21fa1b3c3c91792 0x209a1b4c8a1015a) (w 0xdae411882d015a 0x1dc341846104c1 0x393c02789b084c3 0x140c15a843b0692)) (q (w 0x2e846df404f8a52 0xd2410e833d0432 0x27e210cc52913f6 0x8641b1850308da) (w 0x147c01242198a52 0x876632891e804b 0x2fbc0bd819f1bd1 0x84610880b6856b))) (q (q (w 0x8421b1c2df047d 0xa7c4d942118516 0x319410c804e8517 0xdee23985cc8433) (w 0xab21bfc2a10a39 0x209441a877d19d2 0xab6156877c8713 0xf721c9c97110b9)) (q (w 0xfa1cdc4d314d6 0xc6c0a7403f82fa 0x145c117822b007e 0x5a412b813f0222) (w 0x201c41687c11052 0x5d450a8681105e 0x4fe1488376807f 0x1df2148c2fb06d5)))) (q (q (q (w 0xbee41a882d00ea 0x47c319830d189d 0xc3c5de83a4861b 0x95c41689e10a22) (w 0x134186431b8326 0x20d21d0c11f0d56 0x1ed209fc77d027e 0x24a41b04295852a)) (q (w 0x20d2152c2a506b2 0x72a156ce97055a 0x77c0c0417182e2 0x5e60bc81ca8303) (w 0x87a0fcc1f90395 0x6dc0e5421f83be 0x5ee0bd81ca836f 0x60a0d9c1b30395))) (q (q (w 0x77c4d8418383be 0xd864f681ca86b3 0x3b5a1d2cc250395 0x31640e543b183be) (w 0xef60ef8c62876f 0x72a1e8c1df18ed 0x1f40e543dd8a42 0xbe01781ca80fb)) (q (w 0x72a1efcccf0395 0x35540e543e19aa6 0xfae0ef8b0087c7 0x72a1f7ccc90395) (w 0x26440e543f1933a 0xfee62081ca87eb 0x72a1fec4bb0395 0x37340e544079b52))))) (q (q (q (q (w 0x102e0ef8ad28813 0x13fa206c1df1b7d 0x3bac0e5440f83be 0x106677381ca882f) (w 0x72a20ec1df1265 0x77c3dc441f8a1a 0x43608681ca8843 0x72a211c5410395)) (q (w 0xaac0e542c98592 0x109e0ef8e8e8557 0x72a0a5c1df0295 0x36840e5409d813a) (w 0xe3e1c781ca8853 0x61a138c1df04e1 0x77c1ba418783be 0x5b60b681ca86eb))) (q (q (w 0x72a116c1df0459 0x186c0e5425984b2 0x91612281ca885b 0x72a0cdc19b0395) (w 0x313c0e544318e52 0xbce17981ca8867 0x72a095c1df0255 0x67c0e5405380a6)) (q (w 0x77e17681ca833f 0x72a10ec21d0395 0xdfc0e540338066 0xad615a81ca85db) (w 0x72a124c2490395 0x8540e54347868e 0xc3618681ca842b 0x72a1bfc3a10395)))) (q (q (q (w 0x1dc34140938126 0xdfc0eb830c8397 0x9745a1809686ff 0x20d43be8ce9027e) (w 0x4fe15d81f4812f 0x241c54283ef126d 0x7f4109884f0eb2 0x14da1d0c07f04bb)) (q (w 0x2f441144358792 0x72c03b877d1d2e 0x3aa05ec125086a 0x1d9c3d68e190342) (w 0x2f43c5812d0252 0x20dc2d684e8817b 0x57c4ad81048253 0x1a1c12881fd03f2))) (q (q (w 0x10e64c684378046 0x1df209ac1350789 0xc8221dc84f00d2 0x93e098824f05d2) (w 0xfca174c1330765 0x38c441143b3878a 0x84c128443d905a 0x241c7068a848883)) (q (w 0x2b82221c0770412 0x7aa223c5311732 0xabc1f382870fca 0x1332224c831104e) (w 0x2634157444b831e 0x93c1f9444d9062 0x26341d08250889f 0xd461a8877c8743)))))) (q (q (q (q (q (w 0x11461f98125078a 0x1df43ac828d0881 0xafc6c744578266 0xa24106866488b3) (w 0x11422c807f03ea 0x17d441b817d0d96 0x64c41788310422 0x12c3468829105a)) (q (w 0xdfa106c18b0dca 0x115e418826708ae 0x12642ba813f0c31 0x7c01e8cd9073a) (w 0x10541f685ab0006 0x1b4c359859d0b32 0x3bcc0ba87150036 0x151c2a985550a9e))) (q (q (w 0xe0c586e506ba 0x12141ce841304c5 0x18f400f803d19b2 0x1554001822b0cca) (w 0x208c779835d0a8e 0x6c36986b308ae 0x20a43e0818b0dca 0x209c4178193105a)) (q (w 0x1a344188211041a 0x9cc3ac40038096 0x1144118ce508b2 0x5f436580dd06ae) (w 0x209c1088003106e 0x20b40c9882f1062 0x1b94025868d1052 0x292001c20d0316)))) (q (q (q (w 0x7e099836d038e 0x72c03b844f0559 0x38741358110807b 0x209c1488823062a) (w 0xf4022c82d105e 0x72c0ba87150bea 0x1fe409440a58006 0xecc3ac40dd906a)) (q (w 0x3742278823080a 0x20bc41888370aa2 0x12c391870504ce 0xe0528003024a) (w 0x296092826706fd 0x53c32a822f0375 0x6542e781c1003a 0x144c28b84e50512))) (q (q (w 0x20bc41882dd02d2 0x20a4416819304ae 0x12c34682670f82 0x1c5450a80230c86) (w 0x76300800302ea 0x53c2ce824d03d5 0x30405f85cf087e 0xfc0b489e10a2e)) (q (w 0x64c12b882f1062 0x190c1338829105a 0x5d438a8a150046 0x7600e81cb0006) (w 0xe641d783a71045 0x27d40ca830f06ae 0x20dc0b489e10d96 0x20b40c9882f1062))))) (q (q (q (q (w 0x8c321804b0e0a 0x62c3728175142a 0x1d62001c01d0006 0x10dc1098735003e) (w 0x99c41a87f90c92 0x27c199401d9062 0x7c1af81230bea 0xc63281e9048a)) (q (w 0x10e439a4003803a 0x3a2001c2670006 0x1114577803b017e 0x13441d7845b03b2) (w 0x11fc24c810309a6 0x209c1ae83e714c2 0x20bc01e85f51046 0x1acc0e581250f82))) (q (q (w 0x7600d86d30d8e 0xe8441840038006 0xa8c0f8403b8006 0x2ccc171845b0932) (w 0x99c41a80f302ce 0xec0258733024a 0xc41b8831105e 0x4e2001c03b08a2)) (q (w 0x1134001403b8276 0xfca01fc01d007b 0xb0a04fc1250642 0x1fe4599820306f2) (w 0x15441d7809f106a 0x20c441b820713ea 0x1c141338829105e 0xfc01e804b0e66)))) (q (q (q (w 0xc01186430076 0x1cd201dc49f0007 0x97414c403d812e 0x12c34688350c92) (w 0xf142028758807f 0x213c12781311046 0x1c1401f85d30012 0x20a43e080030096)) (q (w 0x20c401d88370aa2 0x4c41904009905e 0x7c43a483af109e 0x20d441b8207105e) (w 0x20c4004803b0e8e 0x2cd42dc81ae8013 0x144c707826119a2 0x20a43e088350ff2))) (q (q (w 0xfe02587230e0a 0xc241eb863b09a1 0x116c208803f013e 0x241c059825505ae) (w 0x208c18a84050eb2 0x494133882d06fe 0x20bc41888370aa2 0x72c01d804b0e0a)) (q (w 0x6a40fb403f8012 0x3840f8821b03fa 0x25c227809f075e 0x1c8c34386c7007e) (w 0x12c011801b0aa2 0x20bc001803b106e 0xe00481cb1062 0xebc669809f1069))))))) (q (q (q (q (q (q (w 0x12c2a881f10e0a 0x20bc416803b106e 0x20c400182070012 0xee42a2839c807f) (w 0x2be057840500de 0x24dc1dd87f70eb1 0x37c4d682c3109e 0x20d43fc80490406)) (q (w 0x7c438283af013e 0xec41b804b0aa2 0x240018207007e 0x1f04414882f1062) (w 0xc4186400384ce 0x6f40fb40098262 0x1df405c81bf0072 0x241c3ac820f0c6a))) (q (q (w 0x414117822b0166 0x7140fc815f026e 0x192403f868703fa 0xc0a88023003a) (w 0x1fe441a88290f82 0x1cd200ec49f04ce 0x1df43ac8075003e 0x14cc00e8267105a)) (q (w 0x740118687051e 0x1d641c08e188073 0x192429981fd0072 0x20d41478003003a) (w 0x12dc70c8350803b 0xc00e803987e6 0xee11582c6803b 0x57c0c281370312)))) (q (q (q (w 0x7f40e281f90812 0x1804133807f04a2 0xc41487c102a2 0x149a01fc0230d0e) (w 0x34840c4833b1626 0x10240af81850222 0xb0415e81fd03f2 0x5442b7807f04a2)) (q (w 0x20bc41487c10ba6 0x127c0ba8a15105a 0x1261338003003a 0x4dc0e282010075) (w 0x8c343807f04a2 0x6ac0ff82da8077 0xec15e816080eb 0x64c134807f04a2))) (q (q (w 0x174c30080030ade 0x28540b488290f82 0x190c03a81750e2a 0x20bc416801d0046) (w 0x8b40cc823c8077 0x2e62948509081a 0x263401d8049007d 0x8ec0e8403b893e)) (q (w 0x99c01d8529129a 0xa00ec01d0006 0x134200ec01d0072 0x213c0fe813101d6) (w 0x59c14c864908b6 0xc00e8267106a 0xee09882e68073 0x12c34680390876))))) (q (q (q (q (w 0xe2201cc003003a 0x49400180450622 0xe405281cb00ee 0xc6a01fc1750e2a) (w 0x99c0c9843d0792 0x740ba8a150006 0xfe01c81cb007e 0x9ba022c0411725)) (q (w 0x244274049875e 0x42a052c01d0532 0x20d401d884f131a 0x12c3468003014a) (w 0x80404740a5803a 0x94409b8105057e 0x1a1c025868d0216 0x5a403a898d0046))) (q (q (w 0x20bc4168837014a 0x190c01f87c11052 0x2f203ac01d0046 0x23e0018075024a) (w 0x2961ed81a1067d 0x208c04f8049104d 0x1260e5882f105a 0x49413382e70885)) (q (w 0xfc04780e100ea 0x1a1c17d403f8006 0xfc03a81cb0046 0x1262278048807f) (w 0x49401f80030622 0xa9401e403f80ea 0x20d414c884f0262 0x1c8c346803f04ce)))) (q (q (q (w 0x1b1c01186870096 0xf600e80030036 0x12c3918097007d 0x6c36380230d0e) (w 0x94201ec03d0396 0x1e41be81fd131a 0xf4294801d0072 0x140a01cc003007e)) (q (w 0x9941e6831f0792 0xe4092807707b2 0x7401e85290e22 0x201c001c003007e) (w 0xf8c46b83b6803b 0x66c04e403983ae 0xc34038811e807b 0x110201fc077024a))) (q (q (w 0x1d641887590fd6 0x75c189408f920e 0x40401e409785ee 0xcd204ec23b129e) (w 0xea404e8301175e 0x45c175810d0756 0x10041af409d86b6 0x9e4051409f818e)) (q (w 0xd0413e842f04ea 0x13341e984670a7a 0xce424a84910916 0xedc04f86311326) (w 0x2740f081d705ee 0x112a04ec2ed06b6 0x27e238847d05d6 0x7404e801f00e9)))))) (q (q (q (q (q (w 0x1c454280748147 0xd6c01c80a31a86 0x3ca038c01d013a 0x2404e8071109e) (w 0xc9c3aa4071803a 0x27620180cd076e 0x350c02882f103ed 0xe4427809d0c62)) (q (w 0xd6c038849f0012 0x6c2004c03f003a 0xca4214403f98ca 0xbcc113817707be) (w 0x7e41a381b319ca 0x740bd81fb05ee 0x2abc0b940098012 0xfda038c37b052e))) (q (q (w 0xeac1ab85470a9e 0xe3204ec3c91586 0x25c0f383fb1742 0x18c46a1802700a2) (w 0x25e00485f506b6 0x4341b2828b12c9 0x3fc02283a900ca 0x25c007846d0786)) (q (w 0x27f2007c35b0012 0x7bc03285870c26 0xe0c1b784190eaa 0xe41e48ac30756) (w 0x25e00e800906b6 0x25c1ad803903c1 0x3c2514097803a 0x1d44176803903c2)))) (q (q (q (w 0x740048397012e 0x4c020803c801f 0xe600480138832 0x5201ec3b5024d) (w 0xf4185804503e6 0x5607080ab0482 0xf6004849f06cd 0x3841db80ab0071)) (q (w 0x3c01e8751002a 0xbda007c01d0012 0x3c0bd81fb11ba 0x2062004c01d0012) (w 0x2400180e70632 0x243f582dc801f 0x47c49b83f2802b 0x4945bd8015024a))) (q (q (w 0x1dda007c00f002a 0xa9469e88250446 0x64c24f40398262 0x3c4178367013a) (w 0x73201ec18b0dca 0x213c41b8e970fd6 0x75c00385f50072 0x1e1e4803d0856)) (q (w 0x1fac3be84f50eb1 0x1c0f081dd0266 0x5463280090096 0x213c1674007803a) (w 0xf2438883d50073 0xf4003849f002a 0x10d40074007906a 0x1072003c007024a))))) (q (q (q (q (w 0x3e05d8c650946 0x5541d1827708a9 0x9fc14b83e50bde 0xe7c25185cc802b) (w 0xf61e483971196 0xcf4552832b17bd 0x11606583028083 0xa1c04bcb6b1ac9)) (q (w 0xf0c3aa409d855e 0x33420185fb002a 0x93c17740158ea2 0x2400380a39062) (w 0x3342248824817b 0x103c1d881d7033a 0xa1c04e8e411bd2 0x2441882dd0326))) (q (q (w 0x45c003801d0ea2 0x27605e8007003a 0x1c24f80a30011 0x88204ec09d0147) (w 0x128c04f8475004e 0xe5c01e875103c2 0x9e04e8007003a 0x127c1aa801515b5)) (q (w 0xf24013801d0ea2 0x560038003013a 0x1644ac81a311f9 0xabc11c82870efa) (w 0x1743638831017a 0x540f488250012 0x3862013c0a3000e 0x3c572821f1256)))) (q (q (q (w 0x14a4004800318ca 0xf241a4839714b6 0x3e0138007002a 0x35440cb832b195d) (w 0xeb470c8359043e 0x296c1a4800f004a 0xc8c01383c90a52 0x113c0038009002a)) (q (w 0x264118007800e 0x12040bd85830ab1 0x3e0038093019a 0x95200ac007097e) (w 0x3ec34587c719de 0x2a1405980c90186 0x544128075120e 0x23a012c01d000e))) (q (q (w 0x1d62013c01d019a 0x20d4411882d091e 0x26a4483803d800e 0xe4c000408f831a) (w 0x3aac3e6400190a2 0x574000831506d2 0x209404780b30127 0x9400d86c7004e)) (q (w 0x2f340e14027800e 0x9443d800f104a 0x25442c889d115e 0x96003801d004e) (w 0x560018015100d 0x5bc0e482930cb9 0x1b7c202825103ea 0x1df43ac82130772)))))))) (q (q (q (q (q (q (w 0x13ac28b89ff150a 0x4440c9815f09f6 0x20a44038823062a 0x26a400380030f82) (w 0x20940c688e3124e 0x1f1a00ac82d002a 0x2092013c7cf015a 0x241c05980cd0522)) (q (w 0x31ec1af408f800e 0x942007c00f019a 0x84c701845b1482 0x208c41387590386) (w 0x2760258705000e 0x209204fc0c905c1 0x74047800f013a 0x20c44168015004a))) (q (q (w 0x3b6a012c0e1002b 0x3b4018808f96f6 0x1fac1bb409d8262 0x144c48380cd1d2e) (w 0x1c8c41a882d007a 0x740c689a90096 0x16d449a403d9062 0xbc2d586bd0d3e)) (q (w 0xd341a784990bd6 0x5cc1cd83950686 0x2c415d81190476 0xf8467a828700fe) (w 0x3b409a80310642 0x12c39980070262 0x20c48880d2805f 0x4cc023804d1982)))) (q (q (q (w 0xffc418404d950a 0xa1c20d83e1009a 0x213c0fa807f03fa 0x13840e7802f093e) (w 0xf400e8025002a 0x25cc63a808e802b 0x3a5c59e40258266 0x20c441a882d0fd6)) (q (w 0x5400e81331406 0x15640168480805f 0x1c06684210696 0xbe0178074807b) (w 0xa1c17280590611 0x4d43a482af109e 0x540998831009b 0x13e4054402f805e))) (q (q (w 0x1d64701806f010e 0x26a40038823105a 0x6344a28927140a 0x564188015005e) (w 0xd8a017c01d007e 0x274017849f109e 0xbe418801d002a 0x213c24f81b90569)) (q (w 0xfe00a817b026a 0xc742f88a89062d 0x3641288511050e 0x1c41187590426) (w 0x8fc01f818d1352 0x74017804b0d1a 0x14c489403f802a 0x1a7c20f8433068e))))) (q (q (q (q (w 0x7e410a80c9019a 0x740bd803f012a 0x5600a8007005e 0x132017c83105fa) (w 0x2bc417403f8266 0x1acc01f80090eb2 0x6344a289a900ba 0x564188015005e)) (q (w 0x4cc323835309a1 0x11dc1a98162805f 0x822017c02f08ea 0x3a2c76d403f813a) (w 0x2dec1f9804d891a 0xc00a80e7024a 0xc01f80e680a7 0x8da01fc053002a))) (q (q (w 0xfa029c29d1986 0xfe00a81250766 0x69c23a83090109 0xda02cc5ed0bde) (w 0xf9419b83091982 0x390408f804700b2 0x2dec1e2802f1a9a 0x38c0598052806f)) (q (w 0xc22023c11f0242 0x14e1b682e508ea 0x5600a803f06a1 0x1c4118d291059) (w 0x14a410e801c807f 0x159419e4059802a 0x253411d8243044a 0x349a037c5291742)))) (q (q (q (w 0x77c15440758846 0x132041c0cd080e 0x6b2042c13316f6 0x7c412882f07ce) (w 0x7e00a8e190932 0x7c42783c7106d 0x12640038823104e 0x12c39980151c32)) (q (w 0x135405d8025010a 0xc00a813307b6 0x17d401c401f906a 0x922012c01d013a) (w 0x64c12881fd0416 0x543ac87eb105a 0xf740c689eb11c6 0x78400e8015003e))) (q (q (w 0x14b40414025804a 0x54012821d07fa 0xa9a012c835003a 0x7d201cc7590fd6) (w 0xe2041c84f02d6 0x7c01cc04b0d1a 0xc41db401f804a 0xc0738b7b1a7a)) (q (w 0x2941044025824a 0x49400a80250063 0xc547554025803e 0x6000815d0f9a) (w 0x1b1c00080b31e0d 0x1c03b81cb00ba 0x6012801f01e2 0x4215804d06a1)))))) (q (q (q (q (w 0x6001801f01ce 0x4b43b78b7b1dbd 0x49407680010f26 0x6001801f01ce) (w 0x7b44b98c751269 0x18c74a884f1982 0x49470c83db0932 0x5400180e700ee)) (q (w 0x96000801f0412 0xe00181a501cd 0x400180250565 0x2b43c54001803e) (w 0x19a001c7810f0a 0x5200fc01b0d8e 0x1202012c0010076 0x7404f8cfb01ee))) (q (q (w 0x4007801c809b 0x1360268122801f 0x162c24b842503a5 0x9ec1a9807b00a2) (w 0x7f40fc830503ee 0x108c086829f03ea 0x213c02683e30236 0x1c2fa831105a2)) (q (w 0x9400e82ed002a 0x144401f404d8002 0xc5406b8018807f 0xdac3be882f0386) (w 0x1c3ac8827105a 0x241c00cc01b0d8e 0x3c0268009104a 0x25f413c819e80a3)))) (q (q (q (w 0x1f3422d81e117de 0x2402680510166 0x5400e801b0d8e 0x3e00788250002) (w 0x3c018c1250061 0x402c8025002a 0x102c12d840e801f 0x13600a82430bde)) (q (w 0xa0c22d80b3003d 0x20a028c007009a 0x4012802f0bea 0x386400c402f801e) (w 0xf44128477031e 0xbc00a8009003a 0x6202cc001001e 0x2094004805906da))) (q (w 0x3c017801d007a 0x16ac01f85ec8013 0x2cc140822900c2 0x14422d815f003e) (w 0x213c03f8287009a 0xbc01e88250012 0x3c012818d11c6 0x2600e8001000e)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,16644522099),(1,846820508149536170096906666006),(2,9187320822454533054599),(3,1695930),(4,126456320385056),(9,1085468127590965294),(10,1966266),(11,657604719695413264),(13,428),(14,1523894),(15,69521278336062065973321750),(16,1121499123834839191),(17,432),(18,12483534963),(19,56828918895174176700687689473816453142),(20,14161666199),(24,132501620506657),(25,596756921264649077257536913440),(26,100617260679225),(27,9187307311654845423730),(28,1116994971833327648),(29,16712081565),(32,75264524642086325446869106),(33,102815948431406),(34,14430101639),(35,87968648486999),(36,1121522765683703841),(37,413),(39,75264524642109967228846224),(41,139104932331665),(42,30790016974870),(43,14429692049),(45,702640715096104976),(46,3506223),(47,16174997528),(50,126458401448087),(52,32989040082969),(53,995415378846400626),(54,14429937710),(55,1139547611097522359),(56,623997044324401698825708150899),(57,1441182120482643985),(58,623996742093014333768588156974),(59,1761313),(60,1121528813869965426),(62,102815478538286),(63,4026990624),(64,8523359635189950996526),(69,16174424113),(70,1532018),(71,1116993323640438922),(72,4612167953620597448730),(73,6937198172229635205747202488721430),(75,12349530259),(76,963884132261617799),(77,569507429583138232027809628207),(78,16644497565),(83,1761304),(85,9187564036076602826866),(86,103367400792108542871592982),(90,79172420902936),(91,175925618933792),(92,9187564043226314096687),(93,119309226369078),(103,118211393020039),(106,175925887369248),(109,463901001410535438),(112,1794162),(114,1042420474522404676952757035030),(130,1396146674501730326),(131,9187564043226314358960),(132,93469628833838),(135,12765664863547799822362),(137,12215099446),(138,119857237147681),(149,72544035498868365467181078),(151,14496800913),(154,16711393425),(158,8043748803868984664179),(159,12683968544),(160,91819019944070),(161,94018043199622),(162,98416089710726),(163,68722698223645),(164,563016481593057309),(165,8855234372788240302127),(166,95117554827398),(172,69520835506133846121111594),(173,1441220603993653277),(174,103372308143959300899389462),(182,1035930730847363118),(184,100616656707630),(186,420),(188,100616522227758),(190,4612203994514123972650),(192,819747502366441519),(193,1035920284480225327),(195,9298244480726576709679),(197,416),(198,424),(200,126450682765367),(219,102815813951534),(229,704545),(237,76171477306276164662591656),(240,138553096355955),(242,623997044324473768516387455091),(250,4026925088),(251,11812552750),(252,11812519982),(253,11409866798),(260,10470162465),(267,1121499123834855559),(268,76473745654668520809152627),(271,797231703320035375),(280,26391433527334),(281,103372345032980684209872918),(283,517964540790104090),(291,1121499123901980838),(293,9298276037809067155484),(295,16711803037),(296,3758489632),(297,136351656050720),(300,9150620991289979502638),(303,7018223798290547864202894191026202),(310,1135009371148189728),(312,1080943079433035808),(330,113648177331465971424747548),(338,132505580863645),(341,1080966727187955758),(343,62126165450784),(356,6973711529760827613230),(358,544961395582771217),(361,247723820176318481),(364,69521278336062067315662890),(367,321),(372,1135026966757605521),(378,69519949891265580780347408),(380,517972787999858726),(383,104581381537576550012780570),(387,138555109113913),(392,136905372688544),(402,98967590625448),(406,968387733029568659),(407,8486430078658799058986),(415,132505111232672),(418,10402971676),(431,136903627784342),(432,12684992558),(435,1135043461714329807),(440,1080966725309087856),(441,9187564034978970435768),(442,8523413693780991590447),(450,100617260679303),(453,9187514494833112236232),(455,72844680538322124657705006),(456,8523413693231168536710),(466,1035927981262946350),(475,80273610948654),(478,8523413684433464639535),(479,75264524637603618889466016),(488,69823804979453883109654575),(496,828762946549137454),(500,72846267115957694573904048),(501,9187564044321865908271),(503,96767157788718),(504,102816149495854),(506,127005875322926),(523,1085468126920122414),(525,101167351881842),(526,76171514199764864320585775),(531,97318255804463),(533,1040433780785995891),(534,842267148361449518),(536,127005002620974),(547,9187519004480456212649),(574,9187460451637516640371),(591,2072690),(594,1135033560404377661),(596,623997044287575771271648575603),(612,1135020366264647741),(620,623997044287575753677247668339),(627,34760565381070958293868591),(634,30789479899153),(655,1121528812863619241),(657,37783101309053563033591825),(665,30789479956497),(673,11806479219253095694365),(688,76171514199764863649734771),(697,1103481976277581939),(699,37783101309053561758670880),(719,9298280537012527595635),(721,916145150349553544317935140914),(724,96723363809133159824875552),(742,9298280541962477576307),(797,9187559539076595622088),(835,3547447),(837,1035908187906162790),(842,3547457),(862,80273610948714),(867,3514711),(873,3514715),(882,3416427),(906,3449203),(922,14362787926),(936,136903090692231),(955,80273610948632),(991,819735405792378934),(995,927821796849270862),(1063,138550948626493),(1093,856720401243530424248489656346),(1119,114912857038895),(1141,1134992875118633051),(1155,1228945),(1156,14429905050),(1169,963850593868234838),(1178,1134987379708313724),(1200,12550668427),(1203,102814740168794),(1204,12550586507),(1205,14429667475),(1206,14429667463),(1229,138548934950973),(1238,127007553347719),(1239,119860660584586),(1263,1261591),(1269,3481963),(1282,131951059410991),(1295,16174932166),(1325,1121528813870244013),(1326,7932942225992777425031),(1328,12765664862997775466522),(1339,14429716615),(1346,1261713),(1362,1085494518957400233),(1372,1261601),(1377,16174932170),(1379,8486475169637500305608),(1387,15906570445),(1409,14295892128),(1415,11806425144171730042905),(1425,13355974791),(1432,100615448510550),(1463,9298140916629864972444),(1469,12282232967),(1508,138554640031945),(1524,100616052621459),(1534,56826413423925238221193367),(1538,16644489273),(1558,1532061),(1559,842273196279382070),(1563,117659959222411),(1586,1859699),(1617,1040432681274458250),(1621,132505044328583),(1623,1121528813870399654),(1627,119852807692343),(1631,1135028616763613340),(1632,1135026966354985116),(1650,13893189777),(1661,120407731691654),(1697,8486484176286797348998),(1714,12282183827),(1739,103367622207080622914215958),(1745,114363102224523),(1804,16175038609),(1819,100065222270992),(1838,539769061058762446553242501160),(1847,1135039061318017102),(1860,100616790794378),(1866,1117010369292337312),(1875,842273747645841542),(1902,1116995522328051832),(1913,109412029908202684592807978),(1922,12282183815),(1923,1286294)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2546965 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x72c18880470229 0x540008009024a 0x33ec4844009804a 0x17d46328caf03ca) (w 0x24000842b000e 0x8640f0400f802a 0x158200cc015000e 0x334037835f08e2)) (q (w 0x7400780150032 0x384000c0010012 0x3e000849e8013 0x1d200cc09d0039) (w 0x7e420d83e102e2 0x7d403f81fd050e 0x6400a849f109e 0x11e2012c001003a))) (q (q (w 0x1354581800f197e 0x386409983db00d6 0x2400c80250072 0x1e00a8001000e) (w 0x1c00080190065 0x7d2003c01d002a 0x213c00380390116 0x400a849f0032)) (q (w 0x1dc1ed8e94800f 0x49400c800f1982 0x82400a8009000e 0xf82003c0070032) (w 0xec13640198836 0x2ac0098019050e 0x400e80e1093e 0xec0188015000e)))) (q (q (q (w 0xda00cc007002a 0xa1c10287590266 0x74024807f03ea 0x3c42780010032) (w 0x54003803b0012 0x3c03c8040801f 0x1c00e80090156 0x17dc000c0150002)) (q (w 0x260fe8252800f 0x2007c5fd0001 0x3f40004015846a 0x7607c80008033) (w 0x2012c2b10001 0xadc000402f81de 0xce07a80008063 0x201bc2b90001))) (q (q (w 0x10c0004039811a 0xfe0db8000807b 0x2020c1b50001 0x259c00040438596) (w 0x1266178000808f 0x2026cc2d0001 0x2ff4000405180fa 0x1861f8800080b3)) (q (w 0x2031c9690001 0xdc400040679dba 0x1be52e800080d7 0x203ac2c90001) (w 0x91c00040778556 0x86010800080f3 0x203dc38f0001 0x264000407d82da))))) (q (q (q (q (w 0x21612c80008107 0x2043c42d0001 0x2584000406d80da 0x20604080008117) (w 0x2046c2170001 0x1400040959d4e 0x1606780828003 0x266150817100f1)) (q (w 0x202a04fc4d900f1 0x28e40a880f1de6 0x21a052ce6f065d 0x48a000c03d0002) (w 0x350c016802b00a2 0x350a016c07d135e 0x1b403e89af1646 0x21e61b806280a3))) (q (q (w 0xd1402380910f8d 0x246019801d01c6 0x48c4d7802b1a85 0x1a2a03ec06d00fa) (w 0x18c04a4027804e 0x3a2409140a98042 0x25c1f0403f807e 0x7f409f8036812f)) (q (w 0x18603180610042 0x21dc440817d10f1 0xb1406a40ab90f6 0x2be089879d103e) (w 0x2ba051c0a3102d 0xa3405b40b185be 0xb6036802c816f 0x1b1c39a89df0125)))) (q (q (q (w 0x2f6036802d0036 0x2f4018800903ed 0x2ae4004c039001e 0x2cc04980388063) (w 0x14400d86c70242 0xc400c8009024a 0x1f2004c06d0e6a 0x1b40434031801e)) (q (w 0x7f405b80b080a3 0xedc05983ef0006 0x6c36387350246 0xc400780230d2a) (w 0x1c028c05100da 0x1a405684a480fb 0xc05180ab014a 0x48c1d280b30352))) (q (q (w 0x27ac00d86c7009a 0x340368735031a 0xc4007800700fa 0x14401c407d8072) (w 0x155c72e4051800e 0x8ac0b281c51102 0x4141288ef305b2 0x266c25284c900aa)) (q (w 0x118c22f8069051a 0x6a400f80030146 0x1cd409183a50166 0x8c343801b0d8e) (w 0x156036818d13d6 0x1a626480690f01 0x1c028800d00a9 0x3c03e80390076)))))) (q (q (q (q (q (w 0xb2006c0090062 0x23aa016c00d0032 0xc611b8a6106ba 0x22043d38cb702b5) (w 0x1b4c034803100a3 0x15601186950036 0x38c39a888b000e 0xb400d86d3005e)) (q (w 0xe4036800d0032 0x1342016cab9001b 0x241c24c80b30466 0x1cd408a8209046e) (w 0xbc071812500da 0x1b1c006802d0072 0x26004800f0036 0x3603a8043044d))) (q (q (w 0x76a016c1790281 0x10e15d81f503fa 0x2d2034c03f0011 0x82403f80d50536) (w 0x1dc01b82bb013a 0x240118695150a 0x7ea03ac069010a 0x1d404a806304f6)) (q (w 0x18e0048f0500d2 0xb40128e890509 0x18c012c01d0066 0x146a140758012) (w 0x1600e801900da 0xcc016807503f5 0x18e0048063003a 0xdc04e82090085)))) (q (q (q (w 0x1a420b8007150a 0x252021c00900c6 0x3c1402180150026 0x94009c0630012) (w 0x97c49140158012 0x5403d8385008e 0xb4002801b0da6 0x4c071801d0066)) (q (w 0x1b400480630072 0x18414380968027 0xaec006820900fe 0x26401f8a85006e) (w 0x22006c0090026 0x1fa00ac0130152 0xb540a68be9024a 0xaec04b8287053e))) (q (q (w 0x54006803b006e 0x24782803f000e 0x494030400d8026 0x4c01f800d023e) (w 0x9c598400d8012 0x94200ac0b30192 0x5448382090212 0xb4143801b0d8e)) (q (w 0xcc00280970002 0xe4006802f003a 0x60048013001e 0x16091836100b1) (w 0x401e84310299 0xf40028033003a 0x4036808102ae 0xf41fa40058072))))) (q (q (q (q (w 0x4002806d0102 0x365c3ca40018072 0x167a002c881116e 0x1e41f5818302a6) (w 0x1ac58787768013 0x36019801d0092 0x602009c2c50aed 0x1dca00ac391088e)) (q (w 0xa343ca878f0a86 0x51401b40258b52 0x3c4d740278286 0xae091802b005b) (w 0x30141e882af0255 0xf609180b318ca 0x201fc13d0105 0x139c3b440438172))) (q (q (w 0x564102875d0ece 0x61c1c840498146 0xf0c0384059800e 0xdc0208da3064a) (w 0x17bc2f885730a6a 0x14cc0fa82870576 0x19404d82f5040a 0x463283d1061e)) (q (w 0xcd40164041818a 0x75401b402d9792 0x1862c58427043e 0x5c0138205027d) (w 0x116c07240278002 0x2c434a802480c7 0x4a032ca050046 0x19400040138942)))) (q (q (q (w 0x1fc02d877080d3 0x1b6143805b8a66 0xe2c56383cf06e6 0x1a40c38caf0b9a) (w 0x2a140008c6508e2 0x301402d4069800e 0x4542806900e3 0x15c3b54069800e)) (q (w 0xa941468533055e 0x29c03481310226 0x9405740578002 0x36c0c84069940a) (w 0x16c71b8205015e 0x48a03ac0230d2a 0x15e02b807781a2 0x2dbc26883db0c75))) (q (q (w 0x24c00f845b09aa 0x1b1c6608331077a 0x4ba00fc7350036 0x7c089813500c6) (w 0x4cc08e80b3000e 0x1cd40ba800f18ca 0x2ba00fc00112d6 0x12402d81e3051a)) (q (w 0x6c36380750006 0x62c37280230d2a 0x30142d440038e6a 0x2cc0018059002a) (w 0x47c0988123000e 0x25ac0118695003e 0x46328057001e 0x1d7c1668782802b))))))) (q (q (q (q (q (q (w 0x8401b401f90de 0x57c11881a90246 0x94415d828700f2 0x22010ca0504e2) (w 0xec0f2800980da 0xde0008c650042 0x8143a6829b0edd 0x1c8c14a805b028e)) (q (w 0x14026803b8096 0x6c3638a850166 0x2a1400f800f0246 0xee01d83068093) (w 0x2a1400380370091 0x5600080151212 0x11c4229804100c9 0x540148001150a))) (q (q (w 0xa41b3803c8053 0x48c0458131000e 0x31940008375004e 0xa603b8015150a) (w 0x2b5c254851f00c1 0xcb41fc80a10782 0x44238835f08fa 0x3c1c007800700e2)) (q (w 0x319400080c506ea 0xde0148015150a 0x93c034841d0059 0x545428c650002) (w 0x1a5400380290022 0xcfa008c0370046 0x4c40fe8a05117e 0x44602805b04a6)))) (q (q (q (w 0x1c00a8a850002 0x296c552821e8023 0x31940108009020e 0x93c0008007150a) (w 0x51c002801e8013 0x6c3638a050496 0x141878a1e800b 0x22c059813102ba)) (q (w 0x1b1c00780270246 0x2400f80070036 0x5454280111212 0x160088d650002) (w 0x277c001400992da 0x47c0988065009e 0x1c007802b18ca 0x14542800b0002))) (q (q (w 0x4c402d40038012 0x30140038a85023e 0x1478280010006 0x27c14040039572) (w 0x29dc4458734800b 0x1b4c34a800d004a 0x64017805d0046 0x128442f400981c6)) (q (w 0x454018810f0f46 0x15405d400b8396 0x10741df84d50e6a 0x2c0048e1907b6) (w 0x3194071805d0da6 0xbc00c81331982 0x1af40488934801b 0x14c0068b7b001f))))) (q (q (q (q (w 0xcc00e80010266 0x17c39a400d8006 0x814058805500e6 0x1c02d80691c6e) (w 0x6407180230d2a 0xbc00682090002 0xd427a40118006 0x560a08777002e)) (q (w 0x24d403584a10a45 0xd1435e87c7002e 0x6e019801d008e 0xcc00e8ca30009) (w 0x6c064806d0006 0x160008003005e 0x1c019801d001d 0x5fc657400f8006))) (q (q (w 0x21a417c88668037 0x21e417c88768043 0x14442d180210062 0xa042cf815f0452) (w 0x1c54143807900de 0x1740ba805b0da6 0x64071808d0192 0x14007801b005e)) (q (w 0x341048011000e 0x46328003005e 0xbfc53b8090800b 0x266c66084991d2a) (w 0x2403f8e1907b6 0x301402e86d30016 0x4cc00c802f01c6 0x40998007011e)))) (q (q (q (w 0x140018033003a 0x5c01a85328013 0x7400081450282 0xc01782090066) (w 0x3610480708017 0xa1c037803b003d 0xbc006820900b6 0x24003800d0016)) (q (w 0xc0178001000a 0x1efc1698016800b 0x26019801d0eee 0x192005c03f0015) (w 0xbc00c82e90412 0x24d4009806a801b 0x1d4402383450d7a 0xcc00e8001001a))) (q (q (w 0x1400382e90412 0x3e001802f0032 0x1a540588a6100a1 0x17401181fd0da6) (w 0x1141f483570e6a 0x240218cab1586 0xba410480e30002 0xc0178019000e)) (q (w 0x266328005001e 0x243a881450029 0xba4019801d0002 0x640178005000e) (w 0xe1c04440098006 0x33941e5814b06de 0x74000813316f6 0x1400180330032)))))) (q (q (w 0x64000800d0016 0x600380050006 0x2e1e489ad06cd 0xd1449a814900cd) (w 0x74000800b008e 0x1c00280030066 0x390012 0x0)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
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
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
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
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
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
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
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
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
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
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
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
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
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
  intro h29 h32 h55 h59 h61 h71 h76 h79 h95 h96 h97 h112 h117 h125 h128
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2546965 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4031,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u32 Z1187 32),Z2103,Z3177⟩,⟨⟨Z399,Z4132,Z399,Z399⟩,(R (R Z1390 u95 95) u123 123),(R Z2299 u61 61),Z3575⟩,⟨Z671,(R u98 Z1735 98),(R (R Z2620 u55 55) u59 59),Z3817⟩,⟨Z964,(R u98 Z1932 98),Z2898,(R Z3928 u76 76)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4051 u29 29),(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1230 u96 96),(R u98 Z2148 98),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63)⟩,⟨⟨(R u65 Z452 65),Z4156,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1429,Z2339,Z3639⟩,⟨(R (R (R u79 (R Z775 u71 71) 79) u95 95) u111 111),Z1777,Z2666,Z3854⟩,⟨(R u82 Z1008 82),(R Z1984 u55 55),(R u125 Z2944 125),Z3947⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4088,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1277,Z2188,Z3335⟩,⟨Z532,(R u32 Z1514 32),(R u63 Z2396 63),Z3718⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1815 34),Z2699,Z3881⟩,⟨(R u18 Z1081 18),(R u112 Z2039 112),Z2994,(R Z3985 u29 29)⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4114,(R Z294 u66 66),(R Z294 u66 66)⟩,(R u82 Z1331 82),Z2231,Z3503⟩,⟨Z591,(R u32 Z1618 32),(R (R Z2537 u97 97) u117 117),Z3786⟩,⟨Z922,Z1874,Z2779,Z3908⟩,⟨Z1130,Z2065,(R Z3096 u59 59),Z4012⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4036,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1192,(R Z2114 u97 97),(R Z3199 u61 61)⟩,⟨⟨(R Z403 u71 71),(R Z4144 u117 117),(R Z403 u71 71),(R Z403 u71 71)⟩,(R u32 Z1395 32),Z2309,Z3602⟩,⟨Z695,(R u98 Z1740 98),(R (R Z2642 u119 119) u123 123),Z3828⟩,⟨Z970,(R u98 Z1942 98),(R (R Z2907 u119 119) u128 128),(R Z3933 u76 76)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4057 u29 29),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1235,(R u98 Z2157 98),(R u63 Z3269 63)⟩,⟨⟨Z472,(R Z4160 u117 117),Z472,Z472⟩,(R (R Z1446 u76 76) u96 96),(R u112 Z2357 112),Z3666⟩,⟨(R u32 Z789 32),Z1789,Z2678,Z3861⟩,⟨Z1023,(R (R (R Z2008 u71 71) u111 111) u119 119),(R Z2962 u123 123),Z3953⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4097,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1288,(R Z2195 u59 59),Z3434⟩,⟨(R u79 Z555 79),Z1532,(R u112 Z2476 112),Z3724⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1829 98),(R (R Z2722 u55 55) u61 61),Z3885⟩,⟨(R u18 Z1094 18),(R u112 Z2045 112),Z3007,Z3995⟩⟩,⟨⟨⟨Z304,(R Z4119 u117 117),Z304,Z304⟩,Z1343,Z2243,Z3524⟩,⟨(R (R Z639 u15 15) u29 29),(R u32 Z1628 32),(R u34 (R u18 Z2557 18) 34),Z3792⟩,⟨Z935,Z1893,(R Z2801 u117 117),(R Z3913 u117 117)⟩,⟨(R Z1151 u55 55),Z2077,Z3117,Z4016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4042,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u32 Z1200 32),(R u34 Z2119 34),(R u125 Z3209 125)⟩,⟨⟨(R u1 Z423 1),Z4148,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1404,(R u125 Z2319 125),Z3616⟩,⟨Z718,Z1751,Z2647,Z3833⟩,⟨(R u18 Z983 18),(R u98 Z1949 98),Z2912,(R Z3937 u76 76)⟩⟩,⟨⟨⟨Z146,(R Z4061 u29 29),Z146,Z146⟩,(R Z1256 u29 29),Z2166,Z3318⟩,⟨⟨(R (R Z509 u66 66) u76 76),Z4164,(R (R Z509 u66 66) u76 76),(R (R Z509 u66 66) u76 76)⟩,Z1490,(R u112 Z2368 112),Z3684⟩,⟨(R u112 (R u79 Z807 79) 112),(R Z1794 u97 97),Z2682,Z3868⟩,⟨Z1051,Z2014,Z2969,Z3957⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4104,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z1303 18),Z2211,Z3458⟩,⟨(R Z562 u76 76),(R Z1549 u96 96),(R (R u112 (R Z2484 u111 111) 112) u128 128),Z3738⟩,⟨(R u82 Z906 82),(R u98 Z1839 98),Z2755,Z3898⟩,⟨(R u82 Z1107 82),(R u112 Z2052 112),Z3017,Z4004⟩⟩,⟨⟨⟨Z357,Z4123,Z357,Z357⟩,(R Z1366 u59 59),(R u112 Z2255 112),Z3542⟩,⟨(R u79 Z648 79),(R u32 Z1632 32),(R u98 (R u82 Z2583 82) 98),Z3800⟩,⟨Z948,(R (R Z1904 u97 97) u117 117),Z2871,Z3917⟩,⟨Z1156,Z2088,(R (R Z3122 u123 123) u128 128),Z4022⟩⟩⟩,⟨⟨⟨⟨Z88,Z4046,Z88,Z88⟩,Z1218,(R u34 Z2134 34),(R Z3229 u128 128)⟩,⟨⟨(R u65 Z446 65),Z4152,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u32 Z1412 32),Z2329,Z3632⟩,⟨Z723,Z1765,Z2655,Z3840⟩,⟨(R u82 Z998 82),Z1971,(R (R Z2934 u59 59) u61 61),Z3942⟩⟩,⟨⟨⟨Z194,Z4079,Z194,Z194⟩,Z1265,Z2177,Z3325⟩,⟨Z520,(R Z1494 u95 95),Z2374,Z3697⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1801 34),Z2694,Z3876⟩,⟨(R Z1071 u117 117),Z2021,Z2978,Z3981⟩⟩,⟨⟨⟨Z262,Z4110,Z262,Z262⟩,(R u82 Z1319 82),(R (R Z2222 u111 111) u123 123),Z3495⟩,⟨Z580,(R u63 (R u32 Z1562 32) 63),Z2488,Z3763⟩,⟨(R u82 Z912 82),Z1854,Z2762,(R Z3902 u29 29)⟩,⟨(R u82 Z1115 82),Z2056,Z3091,(R Z4008 u117 117)⟩⟩,⟨⟨⟨Z377,(R Z4128 u117 117),Z377,Z377⟩,Z1375,(R Z2273 u76 76),Z3559⟩,⟨(R u79 Z658 79),(R u34 (R u1 Z1669 1) 34),Z2604,Z3806⟩,⟨Z960,(R u34 Z1916 34),(R Z2881 u55 55),(R Z3922 u76 76)⟩,⟨(R (R (R Z1180 u71 71) u95 95) u119 119),Z2094,(R u127 (R u125 Z3162 125) 127),Z4027⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4032,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1189,Z2106,Z3194⟩,⟨⟨(R Z400 u71 71),Z4141,(R Z400 u71 71),(R Z400 u71 71)⟩,(R (R Z1392 u95 95) u123 123),(R Z2300 u61 61),Z3577⟩,⟨Z675,(R u98 Z1736 98),Z2623,Z3823⟩,⟨Z966,(R u98 Z1936 98),Z2901,(R Z3929 u76 76)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4053 u29 29),(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1232 u96 96),(R u98 Z2151 98),(R u63 Z3265 63)⟩,⟨⟨Z455,Z4157,Z455,Z455⟩,(R (R Z1441 u76 76) u96 96),Z2348,Z3641⟩,⟨(R (R (R u79 (R Z776 u71 71) 79) u95 95) u111 111),Z1778,Z2670,Z3858⟩,⟨(R u82 Z1009 82),Z1985,(R u125 Z2955 125),Z3949⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4091,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1282,(R Z2191 u59 59),Z3339⟩,⟨(R u79 Z550 79),(R u32 Z1515 32),(R u63 Z2399 63),Z3719⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1826 98),Z2706,Z3882⟩,⟨(R u18 Z1083 18),Z2040,Z2995,(R Z3986 u29 29)⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4116,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u82 Z1332 82),Z2232,Z3506⟩,⟨Z618,(R u32 Z1620 32),(R (R Z2539 u97 97) u117 117),Z3787⟩,⟨Z924,Z1880,Z2793,Z3910⟩,⟨Z1132,Z2070,Z3111,Z4013⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4038,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u32 Z1196 32),(R Z2115 u97 97),(R Z3200 u61 61)⟩,⟨⟨(R Z404 u71 71),Z4145,(R Z404 u71 71),(R Z404 u71 71)⟩,(R u32 Z1399 32),(R u125 Z2310 125),Z3613⟩,⟨Z697,(R u98 Z1742 98),(R Z2644 u123 123),Z3829⟩,⟨(R u18 Z972 18),(R u98 Z1943 98),(R (R Z2909 u119 119) u128 128),(R Z3934 u76 76)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4058 u29 29),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1239,(R u98 Z2160 98),(R u63 (R u32 Z3271 32) 63)⟩,⟨⟨Z491,(R Z4161 u117 117),Z491,Z491⟩,(R u125 Z1480 125),(R u112 Z2358 112),Z3680⟩,⟨(R u32 Z791 32),Z1790,Z2679,Z3862⟩,⟨Z1027,(R (R (R Z2009 u71 71) u111 111) u119 119),Z2965,Z3954⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4099,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u18 Z1293 18),(R Z2196 u59 59),Z3439⟩,⟨(R u79 Z556 79),Z1534,(R u112 Z2479 112),Z3733⟩,⟨(R u82 Z901 82),(R u98 Z1836 98),(R (R Z2724 u55 55) u61 61),Z3886⟩,⟨(R u18 Z1095 18),(R u112 Z2046 112),Z3012,Z3996⟩⟩,⟨⟨⟨Z306,Z4120,Z306,Z306⟩,Z1355,(R u112 Z2250 112),Z3528⟩,⟨(R u79 Z645 79),(R u32 Z1629 32),(R u34 (R u18 Z2560 18) 34),Z3794⟩,⟨Z936,(R (R Z1899 u97 97) u117 117),(R Z2802 u117 117),Z3914⟩,⟨(R Z1153 u55 55),Z2080,(R (R Z3118 u123 123) u128 128),Z4017⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4043,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u32 Z1202 32),(R u34 Z2122 34),(R u125 Z3211 125)⟩,⟨⟨(R u1 Z426 1),Z4149,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u32 Z1406 32),(R u125 Z2321 125),Z3617⟩,⟨Z719,Z1752,Z2652,Z3835⟩,⟨(R u18 Z985 18),(R u98 Z1950 98),Z2920,(R Z3938 u76 76)⟩⟩,⟨⟨⟨Z158,(R Z4062 u29 29),Z158,Z158⟩,(R Z1260 u29 29),Z2170,Z3321⟩,⟨⟨Z512,Z4165,Z512,Z512⟩,(R u125 Z1491 125),(R u112 Z2369 112),Z3686⟩,⟨(R u112 (R u79 Z812 79) 112),(R Z1795 u97 97),Z2690,Z3873⟩,⟨Z1052,Z2015,Z2971,Z3958⟩⟩,⟨⟨⟨(R Z244 u71 71),Z4107,(R Z244 u71 71),(R Z244 u71 71)⟩,(R u18 Z1308 18),(R (R Z2217 u111 111) u123 123),Z3488⟩,⟨Z569,(R Z1550 u96 96),(R (R u112 (R Z2485 u111 111) 112) u128 128),Z3739⟩,⟨(R u82 Z907 82),(R u98 Z1840 98),Z2756,Z3899⟩,⟨(R u82 Z1109 82),Z2053,Z3071,Z4005⟩⟩,⟨⟨⟨Z362,Z4125,Z362,Z362⟩,(R Z1367 u59 59),Z2257,Z3543⟩,⟨Z652,(R u34 (R u1 Z1663 1) 34),(R u98 (R u82 Z2586 82) 98),Z3801⟩,⟨Z950,Z1905,Z2872,(R Z3918 u76 76)⟩,⟨(R (R Z1176 u71 71) u95 95),Z2089,(R u127 (R u125 Z3151 125) 127),Z4023⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4047,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1224,(R u34 Z2137 34),(R u63 Z3235 63)⟩,⟨⟨(R u65 Z447 65),(R Z4153 u117 117),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u32 Z1413 32),Z2335,Z3633⟩,⟨(R u79 Z751 79),Z1766,Z2656,Z3847⟩,⟨(R u82 Z999 82),(R Z1979 u55 55),(R (R Z2935 u59 59) u61 61),Z3943⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4081,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1267,Z2181,Z3327⟩,⟨Z521,Z1500,Z2375,Z3703⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1802 34),Z2695,Z3877⟩,⟨(R Z1072 u117 117),Z2027,Z2989,Z3982⟩⟩,⟨⟨⟨Z276,Z4111,Z276,Z276⟩,(R u82 Z1323 82),Z2223,Z3496⟩,⟨Z586,(R u63 Z1571 63),Z2499,Z3765⟩,⟨(R u82 Z914 82),Z1855,Z2767,Z3904⟩,⟨(R u82 Z1120 82),(R u112 Z2057 112),(R Z3092 u59 59),Z4009⟩⟩,⟨⟨⟨Z378,Z4129,Z378,Z378⟩,Z1381,Z2276,Z3560⟩,⟨(R u79 Z659 79),(R u34 Z1714 34),(R (R Z2615 u55 55) u59 59),Z3809⟩,⟨Z961,(R u34 Z1917 34),(R Z2883 u55 55),(R Z3923 u76 76)⟩,⟨(R (R (R Z1181 u71 71) u95 95) u119 119),Z2096,(R u127 (R u125 Z3163 125) 127),Z4028⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4033,(R u1 Z14 1),(R u1 Z14 1)⟩,(R u32 Z1190 32),(R Z2111 u97 97),Z3197⟩,⟨⟨(R Z401 u71 71),Z4142,(R Z401 u71 71),(R Z401 u71 71)⟩,(R (R Z1393 u95 95) u123 123),(R Z2302 u61 61),Z3578⟩,⟨Z689,(R u98 Z1737 98),Z2630,Z3826⟩,⟨Z967,(R u98 Z1937 98),Z2904,(R Z3930 u76 76)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4054 u29 29),(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1233 u96 96),(R u98 Z2152 98),(R u63 Z3266 63)⟩,⟨⟨Z460,(R Z4158 u117 117),Z460,Z460⟩,(R (R Z1443 u76 76) u96 96),Z2349,Z3644⟩,⟨Z777,Z1779,Z2671,Z3859⟩,⟨(R u82 Z1011 82),(R (R Z2005 u111 111) u119 119),(R u125 Z2956 125),Z3950⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4093 u117 117),(R u1 Z213 1),(R u1 Z213 1)⟩,Z1285,(R Z2193 u59 59),Z3341⟩,⟨(R u79 Z551 79),(R u32 Z1516 32),(R u112 Z2472 112),Z3721⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1827 98),Z2710,Z3883⟩,⟨(R u18 Z1087 18),(R u112 Z2042 112),Z3003,Z3989⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4117,(R Z299 u66 66),(R Z299 u66 66)⟩,Z1337,Z2233,Z3517⟩,⟨Z625,(R u32 Z1623 32),Z2541,Z3789⟩,⟨Z926,Z1882,Z2794,Z3911⟩,⟨Z1135,Z2074,Z3112,Z4014⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4039,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u32 Z1197 32),(R Z2116 u97 97),(R Z3201 u61 61)⟩,⟨⟨Z406,Z4146,Z406,Z406⟩,(R u32 Z1400 32),Z2311,Z3614⟩,⟨Z699,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2645 u119 119) u123 123),Z3830⟩,⟨(R u18 Z974 18),(R u98 Z1944 98),(R (R Z2910 u119 119) u128 128),(R (R Z3935 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4059 u29 29),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1245,(R u98 Z2161 98),(R u63 (R u32 Z3273 32) 63)⟩,⟨⟨(R (R Z506 u66 66) u76 76),Z4162,(R (R Z506 u66 66) u76 76),(R (R Z506 u66 66) u76 76)⟩,(R u125 Z1482 125),(R u112 Z2359 112),Z3682⟩,⟨(R u32 Z794 32),Z1791,Z2680,Z3864⟩,⟨Z1039,(R (R (R Z2010 u71 71) u111 111) u119 119),Z2966,Z3955⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4101,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z1297 18),Z2200,Z3445⟩,⟨(R u79 Z557 79),Z1546,(R (R u112 (R Z2482 u111 111) 112) u128 128),Z3735⟩,⟨(R u82 Z902 82),(R u98 Z1837 98),(R (R Z2726 u55 55) u61 61),(R Z3895 u76 76)⟩,⟨Z1100,Z2047,Z3015,Z3997⟩⟩,⟨⟨⟨Z307,Z4121,Z307,Z307⟩,(R Z1363 u59 59),Z2252,Z3536⟩,⟨(R u79 Z646 79),(R u32 Z1630 32),(R u34 (R u18 Z2561 18) 34),Z3795⟩,⟨Z937,(R (R Z1901 u97 97) u117 117),(R Z2804 u117 117),Z3915⟩,⟨(R Z1154 u55 55),Z2083,(R (R Z3119 u123 123) u128 128),(R Z4018 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4044,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1212,(R u34 Z2125 34),Z3220⟩,⟨⟨(R u65 Z434 65),Z4150,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u32 Z1407 32),(R u125 Z2322 125),Z3619⟩,⟨Z721,Z1763,Z2653,Z3837⟩,⟨(R u18 Z986 18),Z1955,Z2922,(R Z3939 u76 76)⟩⟩,⟨⟨⟨Z159,(R Z4063 u29 29),Z159,Z159⟩,Z1262,Z2171,Z3323⟩,⟨⟨Z515,Z4166,Z515,Z515⟩,(R u125 Z1492 125),(R u112 Z2370 112),Z3688⟩,⟨(R u112 Z818 112),(R Z1796 u97 97),Z2691,Z3874⟩,⟨Z1057,Z2017,Z2972,Z3959⟩⟩,⟨⟨⟨Z249,Z4108,Z249,Z249⟩,Z1311,(R (R Z2219 u111 111) u123 123),Z3489⟩,⟨Z572,(R Z1552 u96 96),(R (R u112 (R Z2486 u111 111) 112) u128 128),Z3741⟩,⟨(R u82 Z909 82),(R u98 Z1841 98),Z2757,Z3900⟩,⟨(R u82 Z1113 82),(R u112 Z2054 112),Z3085,Z4006⟩⟩,⟨⟨⟨Z363,Z4126,Z363,Z363⟩,Z1369,(R u112 Z2261 112),Z3553⟩,⟨(R u79 Z656 79),(R u34 (R u1 Z1666 1) 34),(R u98 (R u82 Z2587 82) 98),Z3803⟩,⟨Z951,(R u34 Z1910 34),Z2875,(R Z3920 u76 76)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2091,(R u127 (R u125 Z3153 125) 127),Z4024⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4048,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1227,Z2140,(R u63 Z3236 63)⟩,⟨⟨(R u65 Z449 65),Z4154,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1414,Z2336,Z3635⟩,⟨(R (R (R u79 Z773 79) u95 95) u111 111),Z1768,Z2664,Z3848⟩,⟨(R u82 Z1000 82),(R Z1982 u55 55),(R (R Z2938 u59 59) u61 61),Z3944⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4083,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1273,Z2183,Z3328⟩,⟨Z522,(R u32 Z1512 32),Z2380,Z3708⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1810 34),Z2696,Z3879⟩,⟨(R Z1074 u117 117),Z2030,Z2991,Z3983⟩⟩,⟨⟨⟨Z281,Z4112,Z281,Z281⟩,(R u82 Z1325 82),Z2226,Z3498⟩,⟨Z588,(R u32 Z1607 32),Z2511,Z3773⟩,⟨(R u82 (R Z916 u66 66) 82),Z1866,Z2768,Z3906⟩,⟨Z1126,Z2060,(R Z3093 u59 59),Z4010⟩⟩,⟨⟨⟨Z379,Z4130,Z379,Z379⟩,(R Z1388 u95 95),Z2278,Z3564⟩,⟨(R u79 Z660 79),(R u34 Z1719 34),(R (R Z2616 u55 55) u59 59),Z3810⟩,⟨Z962,(R u34 Z1922 34),(R Z2884 u55 55),(R (R Z3924 u29 29) u76 76)⟩,⟨Z1182,Z2100,(R u127 (R u125 Z3166 125) 127),(R Z4029 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z4034 u29 29),(R u1 Z16 1),(R u1 Z16 1)⟩,(R u32 Z1191 32),(R Z2112 u97 97),(R Z3198 u61 61)⟩,⟨⟨(R Z402 u71 71),(R Z4143 u117 117),(R Z402 u71 71),(R Z402 u71 71)⟩,Z1394,(R u125 Z2308 125),Z3579⟩,⟨Z694,(R u98 Z1739 98),(R (R Z2641 u119 119) u123 123),Z3827⟩,⟨Z969,(R u98 Z1938 98),(R (R Z2906 u119 119) u128 128),(R Z3932 u76 76)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4055 u29 29),(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1234 u96 96),(R u98 Z2154 98),(R u63 (R u32 Z3268 32) 63)⟩,⟨⟨Z471,(R Z4159 u117 117),Z471,Z471⟩,(R (R Z1445 u76 76) u96 96),(R u112 Z2356 112),Z3651⟩,⟨Z788,Z1780,Z2673,Z3860⟩,⟨(R u82 Z1012 82),(R (R Z2006 u71 71) u111 111),(R u125 Z2957 125),Z3951⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4095,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1286,(R Z2194 u59 59),Z3395⟩,⟨Z554,(R Z1525 u29 29),(R u112 Z2474 112),Z3722⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1828 98),(R (R Z2721 u55 55) u61 61),Z3884⟩,⟨(R u18 Z1089 18),Z2043,Z3004,Z3994⟩⟩,⟨⟨⟨Z303,Z4118,Z303,Z303⟩,Z1341,Z2239,Z3521⟩,⟨Z627,(R u32 Z1627 32),(R u34 (R u18 Z2551 18) 34),Z3791⟩,⟨Z934,Z1887,Z2795,Z3912⟩,⟨Z1141,Z2076,Z3113,Z4015⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4040,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u32 Z1199 32),Z2117,(R u125 Z3208 125)⟩,⟨⟨(R u1 Z420 1),Z4147,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u32 Z1401 32),(R u125 Z2312 125),Z3615⟩,⟨Z701,Z1746,(R (R Z2646 u119 119) u123 123),Z3832⟩,⟨(R u18 Z981 18),(R u98 Z1948 98),(R Z2911 u128 128),(R Z3936 u76 76)⟩⟩,⟨⟨⟨(R Z139 u71 71),(R (R Z4060 u29 29) u117 117),(R Z139 u71 71),(R Z139 u71 71)⟩,Z1251,(R u98 Z2163 98),Z3317⟩,⟨⟨(R (R Z507 u66 66) u76 76),Z4163,(R (R Z507 u66 66) u76 76),(R (R Z507 u66 66) u76 76)⟩,(R u125 Z1483 125),(R u112 Z2367 112),Z3683⟩,⟨(R u79 Z805 79),Z1792,Z2681,Z3866⟩,⟨(R Z1044 u29 29),Z2011,Z2968,(R Z3956 u117 117)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4103,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z1299 18),Z2205,Z3452⟩,⟨Z558,(R Z1547 u96 96),(R u112 (R Z2483 u111 111) 112),Z3737⟩,⟨(R u82 Z903 82),(R u98 Z1838 98),Z2753,Z3896⟩,⟨(R u82 Z1103 82),(R u112 Z2051 112),Z3016,Z3998⟩⟩,⟨⟨⟨Z310,Z4122,Z310,Z310⟩,(R Z1364 u59 59),(R u112 Z2254 112),Z3540⟩,⟨(R u79 Z647 79),(R u32 Z1631 32),(R u98 (R u82 Z2577 82) 98),Z3799⟩,⟨Z938,(R (R Z1903 u97 97) u117 117),Z2859,Z3916⟩,⟨(R Z1155 u55 55),Z2086,(R (R Z3120 u123 123) u128 128),Z4020⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z4045 u117 117),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1215,(R u34 Z2128 34),Z3222⟩,⟨⟨(R u65 Z443 65),Z4151,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u32 Z1411 32),(R Z2324 u111 111),Z3620⟩,⟨Z722,Z1764,Z2654,Z3839⟩,⟨(R u82 Z997 82),Z1958,(R (R Z2933 u59 59) u61 61),Z3941⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u76 76),(R Z4064 u29 29),(R (R Z191 u66 66) u76 76),(R (R Z191 u66 66) u76 76)⟩,Z1264,Z2175,Z3324⟩,⟨⟨Z516,Z4167,Z516,Z516⟩,(R u125 Z1493 125),(R u112 Z2371 112),Z3690⟩,⟨Z830,(R u34 Z1800 34),Z2693,Z3875⟩,⟨Z1063,Z2018,Z2977,Z3960⟩⟩,⟨⟨⟨Z261,(R Z4109 u117 117),Z261,Z261⟩,(R u82 Z1316 82),(R (R Z2221 u111 111) u123 123),Z3493⟩,⟨Z575,(R u63 (R u32 Z1560 32) 63),(R (R u112 Z2487 112) u128 128),Z3756⟩,⟨(R u82 Z910 82),Z1852,Z2761,Z3901⟩,⟨(R u82 Z1114 82),(R u112 Z2055 112),Z3086,(R Z4007 u117 117)⟩⟩,⟨⟨⟨Z366,Z4127,Z366,Z366⟩,Z1370,(R u112 Z2266 112),Z3555⟩,⟨(R u79 Z657 79),(R u34 (R u1 Z1668 1) 34),Z2594,Z3805⟩,⟨Z952,(R u34 Z1911 34),(R Z2880 u55 55),(R Z3921 u76 76)⟩,⟨(R (R (R Z1179 u71 71) u95 95) u119 119),Z2093,(R u127 (R u125 Z3154 125) 127),Z4026⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4049,(R u1 Z101 1),(R u1 Z101 1)⟩,(R Z1229 u96 96),(R u98 Z2145 98),(R u63 Z3246 63)⟩,⟨⟨(R u65 Z450 65),Z4155,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1424,Z2338,Z3637⟩,⟨(R (R (R u79 (R Z774 u71 71) 79) u95 95) u111 111),Z1770,Z2665,Z3849⟩,⟨(R u82 Z1007 82),(R Z1983 u55 55),(R u125 Z2943 125),(R Z3945 u29 29)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4087,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1274,Z2185,Z3333⟩,⟨Z528,(R u32 Z1513 32),(R u63 Z2394 63),Z3716⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1811 34),Z2697,Z3880⟩,⟨Z1076,(R Z2032 u48 48),Z2992,Z3984⟩⟩,⟨⟨⟨Z282,Z4113,Z282,Z282⟩,(R u82 Z1329 82),Z2227,Z3500⟩,⟨Z590,(R u32 Z1617 32),Z2512,Z3784⟩,⟨Z917,Z1867,Z2769,Z3907⟩,⟨Z1129,Z2064,(R Z3094 u59 59),Z4011⟩⟩,⟨⟨⟨Z393,Z4131,Z393,Z393⟩,(R (R Z1389 u95 95) u123 123),(R Z2297 u61 61),Z3572⟩,⟨Z669,(R u34 (R Z1729 u2 2) 34),(R (R Z2619 u55 55) u59 59),Z3813⟩,⟨Z963,(R u34 Z1924 34),Z2897,(R Z3926 u76 76)⟩,⟨(R u32 Z1184 32),Z2102,(R u125 (R Z3175 u117 117) 125),Z4030⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
