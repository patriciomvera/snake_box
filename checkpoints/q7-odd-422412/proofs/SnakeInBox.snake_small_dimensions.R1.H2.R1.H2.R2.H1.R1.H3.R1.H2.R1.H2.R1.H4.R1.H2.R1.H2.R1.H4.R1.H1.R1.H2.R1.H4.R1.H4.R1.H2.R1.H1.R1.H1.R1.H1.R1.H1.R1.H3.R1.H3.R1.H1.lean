import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2387277 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 62126769446929) (lf 16443449557) (lf 3522871)) (node (lf 5570224147) (lf 66524816023607) (lf 6510321741) (lf 3506547)) (node (lf 10470252690) (lf 106115489988768) (lf 136904835915977) (lf 117659958689846)) (node (lf 127005338427527) (lf 15906513101) (lf 13872528070710125068344) (lf 127005338427527))) (node (node (lf 13356032135) (lf 132504104607889) (lf 118211661586583) (lf 3227973)) (node (lf 117110136316053) (lf 136901614297241) (lf 778327) (lf 3506559)) (node (lf 8117414157133615890572) (lf 118211393167559) (lf 1941613) (lf 131955757547606)) (node (lf 12416589993) (lf 62127843434513) (lf 1941693) (lf 12416589993))) (node (node (lf 11476770955) (lf 4094107701) (lf 66526963769417) (lf 3359067)) (node (lf 118207768879239) (lf 172627352436762) (lf 123709622460577) (lf 105563317338136)) (node (lf 123705863938193) (lf 7047094345) (lf 13577312604388730732592) (lf 123705863938193)) (node (lf 7315267629) (lf 123709085556881) (lf 3293443) (lf 7315267629))) (node (node (lf 5301985291) (lf 1396146674501828646) (lf 136903762026649) (lf 3539303)) (node (lf 101715094462601) (lf 35738222010417) (lf 127558852591782) (lf 1425454)) (node (lf 1368103) (lf 5302214667) (lf 203417436438578) (lf 1368103)) (node (lf 96768768688294) (lf 118211795902611) (lf 3260709) (lf 96768768688294)))) (node (node (node (lf 9799024774) (lf 106114751783081) (lf 16443416725) (lf 3473723)) (node (lf 12013707411) (lf 66524279119897) (lf 53332555702301) (lf 3252619)) (node (lf 85837127663781805736280084) (lf 1745097) (lf 132506789159081) (lf 136351656640566)) (node (lf 1035923583082487942) (lf 8707854109071898132620) (lf 136905641107641) (lf 1035923583082487942))) (node (node (lf 92919001325703) (lf 8855301943827497320592) (lf 972895731106496662) (lf 3211591)) (node (lf 954862087519248530) (lf 106115288604825) (lf 53332555800657) (lf 1179664)) (node (lf 53328528777241) (lf 118210990497927) (lf 16175177933) (lf 136354475212896)) (node (lf 15637881001) (lf 62127843385361) (lf 1056863) (lf 15637881001))) (node (node (lf 13624500363) (lf 12685058227) (lf 103972048106303450790821912) (lf 3490139)) (node (lf 819738705199775878) (lf 4362575917) (lf 123709555343520) (lf 126454038577176)) (node (lf 123708011454617) (lf 15638012103) (lf 132507057856689) (lf 123708011454617)) (node (lf 15906218155) (lf 132505178546321) (lf 3482023) (lf 15906218155))) (node (node (lf 114909770817673) (lf 101717107859607) (lf 136903761928345) (lf 3391851)) (node (lf 119309428072601) (lf 11806208974138999439392) (lf 66528037642343) (lf 1753174)) (node (lf 30239724199943) (lf 1679437) (lf 8121131061) (lf 30239724199943)) (node (lf 1450033) (lf 14363025554) (lf 3211559) (lf 1450033)))) (node (node (node (lf 581639) (lf 132504104607919) (lf 48934106488855) (lf 3375425)) (node (lf 12013756563) (lf 106115288719541) (lf 123709890863261) (lf 3187075)) (node (lf 103914386137229) (lf 47834058006599) (lf 1117020816129196200) (lf 126456722931776)) (node (lf 3825606697) (lf 13960339658) (lf 136905573990584) (lf 3825606697))) (node (node (lf 110512261243017) (lf 434227) (lf 53332287348821) (lf 3490127)) (node (lf 47832447000599) (lf 7084382990303170461848) (lf 106390194929471084095537232) (lf 117657408552976)) (node (lf 35736342700049) (lf 963883583378350214) (lf 131957301805228) (lf 35736342700049)) (node (lf 3154485291) (lf 114912858316945) (lf 8658034753) (lf 3154485291))) (node (node (lf 95118293049483) (lf 12416622741) (lf 123709622509769) (lf 3490145)) (node (lf 48932092846101) (lf 106115557138589) (lf 57731273252903) (lf 100066027552796)) (node (lf 1008911880453062800) (lf 14027399305) (lf 132506990739632) (lf 1008911880453062800)) (node (lf 12684992653) (lf 8855378520966094717072) (lf 3211535) (lf 12684992653))) (node (node (lf 936836693155217544) (lf 101167352135830) (lf 6241804315) (lf 3244397)) (node (lf 7969822190145161576596) (lf 11806492703664302850080) (lf 66527500754985) (lf 2031736)) (node (lf 10847144907794660253702) (lf 6241787981) (lf 16443416757) (lf 10847144907794660253702)) (node (lf 26941189333009) (lf 6241853525) (lf 3440943) (lf 26941189333009)))) (node (node (node (lf 10134560903) (lf 132503030833297) (lf 12617996333166656798742) (lf 3522881)) (node (lf 10182981059645284720658) (lf 106115288719513) (lf 1008927826794610844) (lf 3383707)) (node (lf 8117288054694580748428) (lf 47834057990151) (lf 199018853187658) (lf 126457662455886)) (node (lf 11879653543) (lf 53331750412365) (lf 2007277) (lf 11879653543))) (node (node (lf 221195) (lf 100617462112403) (lf 66526426882073) (lf 3473751)) (node (lf 10256777027746147745798) (lf 4094058539) (lf 106390194929471083827036192) (lf 136349106503696)) (node (lf 88521223381137) (lf 5436416071) (lf 62129722695729) (lf 88521223381137)) (node (lf 11678351531) (lf 132506252353743) (lf 3162371) (lf 11678351531))) (node (node (lf 112711552966797) (lf 16443154581) (lf 119311441666201) (lf 3408231)) (node (lf 101715094462613) (lf 12953559197) (lf 1612345298024710182) (lf 123155772080156)) (node (lf 1417385) (lf 8560262142083443769480) (lf 7852417075) (lf 1417385)) (node (lf 3288719399) (lf 5704933395) (lf 3375385) (lf 3288719399))) (node (node (lf 7674638256168252833928) (lf 1515577) (lf 1558297154291318810) (lf 3457393)) (node (lf 1269787) (lf 106115288670369) (lf 13282196226605859799080) (lf 131953073193006)) (node (lf 100616656707719) (lf 14832738507) (lf 70926621024313) (lf 100616656707719)) (node (lf 35737416605713) (lf 14832804051) (lf 3408183) (lf 35737416605713))))) (node (node (node (node (lf 1138823) (lf 106114751783085) (lf 14564368533) (lf 3359035)) (node (lf 5570256915) (lf 66524279136281) (lf 6510321693) (lf 3539315)) (node (lf 10470252682) (lf 106115221553312) (lf 136904835915945) (lf 123157516910646)) (node (lf 127005875298439) (lf 14027432077) (lf 13872528070709319761976) (lf 127005875298439))) (node (node (lf 891803995751907463) (lf 7084346957107568115856) (lf 118761685926086) (lf 3293509)) (node (lf 117110136348821) (lf 106115288703129) (lf 778319) (lf 3539327)) (node (lf 1318945) (lf 127007486189767) (lf 7584194637) (lf 136353804124246)) (node (lf 11879653513) (lf 62128917192781) (lf 16443613405) (lf 11879653513))) (node (node (lf 13624254603) (lf 3825639445) (lf 53332287234073) (lf 3391835)) (node (lf 118209782161559) (lf 172626681348122) (lf 123709823844560) (lf 113259898847256)) (node (lf 123708011454621) (lf 7047159881) (lf 13577380161132188794928) (lf 123708011454621)) (node (lf 7315365933) (lf 132505178579089) (lf 3326211) (lf 7315365933))) (node (node (lf 1216014781417340934) (lf 1396146674501828630) (lf 136904298930377) (lf 3309929)) (node (lf 119307280507017) (lf 35738222010401) (lf 127558852591782) (lf 1490998)) (node (lf 30239724216359) (lf 614411) (lf 203416228479026) (lf 30239724216359)) (node (lf 11812593834) (lf 14363033811) (lf 3309861) (lf 11812593834)))) (node (node (node (lf 1105927) (lf 97318524493969) (lf 9003002018649834406036) (lf 3506491)) (node (lf 10403111059) (lf 66524816023593) (lf 15101305045) (lf 3375481)) (node (lf 85837127663781805736280076) (lf 1745101) (lf 136904835670185) (lf 113262583201856)) (node (lf 1035927981128999046) (lf 1695823) (lf 136904835801273) (lf 1035927981128999046))) (node (node (lf 110511187370119) (lf 8855301943827497287824) (lf 118761685827734) (lf 3408207)) (node (lf 1237015) (lf 136902151184553) (lf 53332555800609) (lf 95667175669776)) (node (lf 35736342732817) (lf 127008023109831) (lf 16175177901) (lf 131956831289446)) (node (lf 15637749897) (lf 62128917192721) (lf 25636634718) (lf 15637749897))) (node (node (lf 909820593553113227) (lf 12148170901) (lf 123709622509781) (lf 3539291)) (node (lf 963853893275631750) (lf 4362575901) (lf 1013430876934635680) (lf 131951596797976)) (node (lf 123708011454609) (lf 13490512009) (lf 132507057660081) (lf 123708011454609)) (node (lf 12685025453) (lf 132506252353681) (lf 3514795) (lf 12685025453))) (node (node (lf 114910844559497) (lf 100617327796375) (lf 9150593986187843240136) (lf 3441003)) (node (lf 119309428007049) (lf 11806492703664571351088) (lf 62129454243913) (lf 1835104)) (node (lf 56628540203047) (lf 5436448843) (lf 1675405039931916340) (lf 56628540203047)) (node (lf 35737416622125) (lf 1744981) (lf 3522857) (lf 35737416622125)))) (node (node (node (lf 2617434119) (lf 132503030849681) (lf 47834326425623) (lf 3440961)) (node (lf 14161240211) (lf 101717107974297) (lf 15101304989) (lf 3219847)) (node (lf 121506572181645) (lf 56630151028807) (lf 1117024664621220008) (lf 131954281152576)) (node (lf 7046832169) (lf 13960339654) (lf 1121530463204868280) (lf 7046832169))) (node (node (lf 756688309946753158) (lf 3557187603) (lf 53332287348809) (lf 3359063)) (node (lf 47832446984211) (lf 9150449853405433594024) (lf 106389051217826615441096736) (lf 123154966773776)) (node (lf 53328528744465) (lf 1035941177416278150) (lf 1974385) (lf 53328528744465)) (node (lf 385067) (lf 123709085573321) (lf 8657969249) (lf 385067))) (node (node (lf 112710479093899) (lf 16443187381) (lf 136904298930391) (lf 3514795)) (node (lf 48932092911641) (lf 12953559221) (lf 1612345848116297798) (lf 105563585773596)) (node (lf 1008911880453030032) (lf 15638143177) (lf 132506990543024) (lf 1008911880453030032)) (node (lf 15906349229) (lf 8855446076609772716176) (lf 3277077) (lf 15906349229))) (node (node (lf 936845489248239752) (lf 828762948696850582) (lf 6241738779) (lf 3342701)) (node (lf 7969822186296669536392) (lf 106115557171377) (lf 66528037642313) (lf 105564793733166)) (node (lf 10847144912192706764806) (lf 7315529805) (lf 136355885252788) (lf 10847144912192706764806)) (node (lf 35737416622097) (lf 5973385237) (lf 3457327) (lf 35737416622097)))) (node (node (node (lf 13355786375) (lf 106114751733905) (lf 12617996332616565440534) (lf 3547567)) (node (lf 86321931657363) (lf 136902151184567) (lf 794719) (lf 3408255)) (node (lf 8117414157133615939732) (lf 12027664488512367419398) (lf 199018853187626) (lf 136353267253326)) (node (lf 12416524455) (lf 53331750412361) (lf 2007261) (lf 12416524455))) (node (node (lf 614411) (lf 12081062034) (lf 66526963769429) (lf 3490135)) (node (lf 100615582834835) (lf 3422904347) (lf 123709890961617) (lf 85772107743256)) (node (lf 106113677893785) (lf 5973286983) (lf 62129454063665) (lf 106113677893785)) (node (lf 11544125578) (lf 123709085573265) (lf 3187075) (lf 11544125578))) (node (node (lf 918828891648401546) (lf 9002857885867424759956) (lf 136903762043033) (lf 3424615)) (node (lf 119307280507029) (lf 12685058205) (lf 128108608413863) (lf 126454307012636)) (node (lf 1482921) (lf 1663051) (lf 6644457523) (lf 1482921)) (node (lf 1360113478899417126) (lf 712787) (lf 3522845) (lf 1360113478899417126))) (node (node (lf 1204243) (lf 35737953558581) (lf 1558297153620230170) (lf 3482023)) (node (lf 237595) (lf 869298094524989600) (lf 136905372803303) (lf 136351119769646)) (node (lf 127005875314855) (lf 15906480331) (lf 66527500640313) (lf 127005875314855)) (node (lf 62126769446957) (lf 16443416787) (lf 3424567) (lf 62126769446957))))) (node (node (node (node (lf 1204359) (lf 97318524526737) (lf 16443482325) (lf 3391803)) (node (lf 10134659219) (lf 35737953542169) (lf 6241820701) (lf 3277173)) (node (lf 10403070090) (lf 178126521466952) (lf 136905372803273) (lf 126456051843126)) (node (lf 819750800968704134) (lf 15906611405) (lf 136905641238745) (lf 819750800968704134))) (node (node (lf 84122371432583) (lf 8855301943827497320616) (lf 972895731106496662) (lf 3342661)) (node (lf 954848893111279762) (lf 136902151184565) (lf 6376054863) (lf 83572547584016)) (node (lf 18143888220177) (lf 113812943986823) (lf 7584194605) (lf 126458870415456)) (node (lf 15637815465) (lf 62127843418129) (lf 16443613373) (lf 15637815465))) (node (node (lf 11476885643) (lf 7852204085) (lf 66526963769369) (lf 3440987)) (node (lf 118209782145171) (lf 1548349) (lf 123709823844512) (lf 117657945423896)) (node (lf 106113677861009) (lf 14027399367) (lf 13577380161131920359472) (lf 106113677861009)) (node (lf 11879686315) (lf 132506252353737) (lf 3350935) (lf 11879686315))) (node (node (lf 1187857) (lf 1396146674501730326) (lf 123709622395033) (lf 3342697)) (node (lf 119309428007063) (lf 35738221944865) (lf 15503769766) (lf 1572928)) (node (lf 56628003282983) (lf 113813212455051) (lf 2007157) (lf 56628003282983)) (node (lf 11812593830) (lf 117661972979858) (lf 3326245) (lf 11812593830)))) (node (node (node (lf 188423) (lf 132503030849705) (lf 1761367) (lf 3522875)) (node (lf 12013723795) (lf 66524816023577) (lf 123709890928797) (lf 3424633)) (node (lf 103914386186389) (lf 14228750536) (lf 1117024664621465768) (lf 117660629778496)) (node (lf 3288670247) (lf 12322848423588720623686) (lf 136905574121688) (lf 3288670247))) (node (node (lf 92919001391241) (lf 8855301943827363070096) (lf 118211594469526) (lf 3440975)) (node (lf 47830433718291) (lf 136902151184537) (lf 53332555735073) (lf 105562780467216)) (node (lf 53328528777233) (lf 118211393151111) (lf 132507057627309) (lf 136354877866086)) (node (lf 8560118009301034123400) (lf 123709085573325) (lf 8658034801) (lf 8560118009301034123400))) (node (node (lf 86321394720907) (lf 16443154611) (lf 136903762043093) (lf 3318163)) (node (lf 963870385950048390) (lf 4094074909) (lf 843875) (lf 136349643374616)) (node (lf 864779649611399312) (lf 14564335817) (lf 132506789224625) (lf 864779649611399312)) (node (lf 11879686285) (lf 8855446076609906966728) (lf 3547567) (lf 11879686285))) (node (node (lf 114910844690577) (lf 828762948696850582) (lf 9150562459341049888920) (lf 3457387)) (node (lf 6789122479188201341064) (lf 11806492703664571351072) (lf 62129454243881) (lf 1884262)) (node (lf 56628003266567) (lf 6241755211) (lf 16712114389) (lf 56628003266567)) (node (lf 62125695688749) (lf 5973385299) (lf 3359023) (lf 62125695688749)))) (node (node (node (lf 4764917767) (lf 106114751766673) (lf 12617996333166656897094) (lf 3473729)) (node (lf 14161436819) (lf 136901614297269) (lf 14832803997) (lf 3416479)) (node (lf 121508719730837) (lf 56630687899719) (lf 7315677227) (lf 136352327729216)) (node (lf 7046897705) (lf 13893189830) (lf 136904768684216) (lf 7046897705))) (node (node (lf 900812294115631238) (lf 450611) (lf 66526963769431) (lf 3408215)) (node (lf 47832446984199) (lf 9150418326558640242840) (lf 106390194929471084095537184) (lf 126453501706256)) (node (lf 53330676293657) (lf 1035945575462789254) (lf 70926084186217) (lf 53330676293657)) (node (lf 352267) (lf 132505178595529) (lf 8657969217) (lf 352267))) (node (node (lf 95118293082253) (lf 12685058197) (lf 123709622509721) (lf 3539297)) (node (lf 84628054252200188107210772) (lf 106115557073053) (lf 1612345848116297766) (lf 113260167282716)) (node (lf 8265006124671490523280) (lf 14564270217) (lf 132506722107568) (lf 8265006124671490523280)) (node (lf 1433647) (lf 1728595) (lf 3162391) (lf 1433647))) (node (node (lf 936845490254913676) (lf 101167352037526) (lf 1558297154291384394) (lf 3285391)) (node (lf 7969822190145161576584) (lf 106115557171361) (lf 66528037642281) (lf 113261375242286)) (node (lf 100617059377319) (lf 7315628109) (lf 2039929) (lf 100617059377319)) (node (lf 62126769446959) (lf 7852499029) (lf 3522863) (lf 62126769446959)))) (node (node (node (lf 11208417415) (lf 132504104607913) (lf 119311441748119) (lf 3178821)) (node (lf 99516339658901) (lf 101717107875993) (lf 6510338135) (lf 3441023)) (node (lf 8117414157133615939724) (lf 12027736546106405347334) (lf 199018852991018) (lf 123159664394326)) (node (lf 11342766217) (lf 62128917192783) (lf 2007229) (lf 11342766217))) (node (node (lf 2885902347) (lf 1482805) (lf 53332287332377) (lf 3539287)) (node (lf 118207768879251) (lf 172627352502314) (lf 123709890961569) (lf 1245208)) (node (lf 123705863938201) (lf 7047028807) (lf 13577380161132188991568) (lf 123705863938201)) (node (lf 1417261) (lf 132505178595473) (lf 3195139) (lf 1417261))) (node (node (lf 3154255883) (lf 1499191) (lf 136904298930389) (lf 3457383)) (node (lf 101715631349911) (lf 12684992669) (lf 15571148998) (lf 131951865233436)) (node (lf 1482925) (lf 630859) (lf 203417436569682) (lf 1482925)) (node (lf 96768768688294) (lf 5839151123) (lf 3178789) (lf 96768768688294))) (node (node (lf 5570207763) (lf 35737953558569) (lf 1810525) (lf 3391859)) (node (lf 221203) (lf 106115490054320) (lf 132506789404873) (lf 105565330604086)) (node (lf 100617059360903) (lf 13758980237) (lf 13872528070710125199448) (lf 100617059360903)) (node (lf 35737416572945) (lf 14295916693) (lf 3473719) (lf 35737416572945))))) (node (node (node (node (lf 1204363) (lf 132503030849709) (lf 14832803989) (lf 3440955)) (node (lf 10403094675) (lf 66524816023605) (lf 53332555767837) (lf 3342709)) (node (lf 33537319477275) (lf 1679561) (lf 136905372803241) (lf 131953610063926)) (node (lf 1035927981531660455) (lf 15906480269) (lf 136905641238713) (lf 1035927981531660455))) (node (node (lf 110510650499207) (lf 8855234388183685070992) (lf 118761685926038) (lf 3162439)) (node (lf 954862087250813074) (lf 136901614280857) (lf 1843297) (lf 85771570872336)) (node (lf 35736342732825) (lf 127008023060679) (lf 1639371844329504812) (lf 131956428636256)) (node (lf 12416524425) (lf 62128917192777) (lf 134156258083004) (lf 12416524425))) (node (node (lf 13624369291) (lf 12416622771) (lf 66526426767385) (lf 3473755)) (node (lf 118209782145159) (lf 4362575925) (lf 123709823778976) (lf 123155503644696)) (node (lf 123705863905425) (lf 14564270279) (lf 132507057856721) (lf 123705863905425)) (node (lf 12684992683) (lf 123709085524113) (lf 3449251) (lf 12684992683))) (node (node (lf 97317584773261) (lf 1396146124410372118) (lf 136904298930329) (lf 3359083)) (node (lf 119307280490633) (lf 35737953509409) (lf 1908841) (lf 1687630)) (node (lf 56628540153895) (lf 13691871370) (lf 8121131093) (lf 56628540153895)) (node (lf 11745444006) (lf 14228807826) (lf 3162407) (lf 11745444006)))) (node (node (node (lf 319495) (lf 106114751783057) (lf 48934106587159) (lf 3350935)) (node (lf 14161207443) (lf 66524279021593) (lf 15101305037) (lf 3449251)) (node (lf 121508719730843) (lf 1630279) (lf 1080992019110232232) (lf 123158187999296)) (node (lf 3825541159) (lf 114363102478534) (lf 136905574121656) (lf 3825541159))) (node (node (lf 110511187435657) (lf 1466419) (lf 1777753) (lf 3457359)) (node (lf 47830433718279) (lf 136901614182553) (lf 53332287299617) (lf 113259361976336)) (node (lf 53330676293661) (lf 127008023044231) (lf 15906480301) (lf 136355548954736)) (node (lf 1400875) (lf 132505178595533) (lf 8658034785) (lf 1400875))) (node (node (lf 112709673787531) (lf 12685090997) (lf 119311441764505) (lf 3375457)) (node (lf 1253401) (lf 4094009373) (lf 1892455) (lf 1277980)) (node (lf 1008894837687255184) (lf 15638077641) (lf 132506990739664) (lf 1008894837687255184)) (node (lf 15906250925) (lf 8265082710607389065360) (lf 3383707) (lf 15906250925))) (node (node (lf 792721505079361672) (lf 101167352135846) (lf 6241804363) (lf 3178861)) (node (lf 7969714099905612644488) (lf 11806492703664571285536) (lf 66527500755017) (lf 1966192)) (node (lf 10846928735012546469894) (lf 7315497035) (lf 16712114357) (lf 10846928735012546469894)) (node (lf 35737416622121) (lf 7852433491) (lf 3408175) (lf 35737416622121)))) (node (node (node (lf 4765048839) (lf 132504104607917) (lf 12617996333166656897046) (lf 3506497)) (node (lf 1220629) (lf 106115288719529) (lf 14832738461) (lf 3359103)) (node (lf 6936696433977169445004) (lf 56630687948871) (lf 6644391979) (lf 123159127523406)) (node (lf 89464347826477860678582280) (lf 1712209) (lf 1121530463204868280) (lf 89464347826477860678582280))) (node (node (lf 900812294652502150) (lf 417811) (lf 53332287348761) (lf 3424599)) (node (lf 10256632912558071889926) (lf 9150449853405299277976) (lf 106390194929471084095471648) (lf 131951059927056)) (node (lf 53330676293649) (lf 1646665) (lf 62129722695761) (lf 53330676293649)) (node (lf 96218878664843) (lf 114912858284177) (lf 8657838145) (lf 96218878664843))) (node (node (lf 112710479126669) (lf 16443220149) (lf 136903762043081) (lf 3359079)) (node (lf 84122774184073) (lf 12953559213) (lf 1612345848116068390) (lf 117658213859356)) (node (lf 160532187676712) (lf 15638012041) (lf 1085497268139327664) (lf 160532187676712)) (node (lf 26941189349415) (lf 5839167571) (lf 3277079) (lf 26941189349415))) (node (node (lf 936845490254913672) (lf 100617260679318) (lf 1558297154291384346) (lf 3375473)) (node (lf 7969822190145161560200) (lf 106115557105825) (lf 13282196222757367775272) (lf 123156980039726)) (node (lf 127005338443943) (lf 14027432139) (lf 66528306077753) (lf 127005338443943)) (node (lf 62125695688721) (lf 14564368595) (lf 3359031) (lf 62125695688721)))) (node (node (node (lf 13355901063) (lf 132503030800529) (lf 119311441649815) (lf 3195205)) (node (lf 117108525703317) (lf 136901614297257) (lf 6510338127) (lf 3473791)) (node (lf 8117414155484147122316) (lf 12027736550504451858438) (lf 199018181902378) (lf 126458199326806)) (node (lf 15637749927) (lf 53331750412305) (lf 1941725) (lf 15637749927))) (node (node (lf 10403029131) (lf 3825639475) (lf 66526426865689) (lf 3211609)) (node (lf 100615582834823) (lf 172627352502298) (lf 123709890896033) (lf 100065759117336)) (node (lf 106113677893777) (lf 4899528713) (lf 13577380161132188991536) (lf 106113677893777)) (node (lf 3288702989) (lf 132506252353741) (lf 3260675) (lf 3288702989))) (node (node (lf 5301985297) (lf 31339772796967) (lf 123709622493337) (lf 3506535)) (node (lf 119307817394327) (lf 1581121) (lf 15571148966) (lf 136349911810076)) (node (lf 12081004712) (lf 647243) (lf 203417436569650) (lf 12081004712)) (node (lf 96768768688294) (lf 679955) (lf 3195173) (lf 96768768688294))) (node (node (lf 1812127763) (lf 35737953558553) (lf 6510321749) (lf 3424627)) (node (lf 221195) (lf 106115490054304) (lf 132506789404841) (lf 113261912113206)) (node (lf 127005875364007) (lf 14832771277) (lf 13872528070710125199416) (lf 127005875364007)) (node (lf 62126769446953) (lf 14832836821) (lf 3506487) (lf 62126769446953))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1cc60fb82010de5 0x1cc435581f50d59 0xe7424f838c8d57 0x1cce1a6830c8e63) (w 0x1cd61ca83450721 0x17c239bc6990cad 0x1cee32d87398d1e 0x1cf639284e90e51)) (q (w 0x184239fc4450d91 0x111436547418d32 0x18623a1c72f0e4e 0x1cfc39246198b9a) (w 0x1a3c346473f8e5a 0xc32309c6130d1b 0x1a642f6474588b2 0x1d1e274857c8bdb))) (q (q (w 0x173e2e786970b55 0x1a5a3a4c6990d15 0x16ac327874b8d32 0x1a2a3a7c4b90e9b) (w 0x1d1c26987518e6e 0x1a64301475389d2 0x1cac1d586b48c07 0x1bbc1d586a88d6b)) (q (w 0x188c32685e28eab 0x19723abc30502ae 0x1d6e26c87598b92 0x16ac3a5c74b0d15) (w 0x17da3afc7470ebb 0x9e413847498e92 0x1d8e0cf85128ec3 0xe4c3b2c3770e65)))) (q (q (q (w 0x1da61bb83928ecf 0x1a5c3b5c6990ced 0xc323b6c5ab0a8a 0x76a3b7c3b1076e) (w 0xe5c1c9477182d6 0x1dd60fa82f08ee7 0x1a8a3bbc6a10b55 0xe4a3bcc5ab0b9a)) (q (w 0x2ac138477b861e 0xeac09984b88efb 0x1e06060842a8eff 0x1baa3b3c7670729) (w 0x15ec2a247838936 0x193c33b82f10972 0xa0413047858c22 0xd2426d85108f0f))) (q (q (w 0x1e2e1b2838e8f13 0x195e29e876b0cad 0xd1419983af0619 0x1e3e10381e28f1b) (w 0x137a3c8c6030c21 0x1c4427d879382fe 0x1c5438986f30dfa 0x1e5622d85948de7)) (q (w 0x1b923cbc3b90991 0x194c328479985b2 0x18ba30bc6170ca3 0x874181462f8cf6) (w 0x1e761e284c88f37 0x1e7e37585b70dc9 0x17ea318c6530c61 0x1a6432045c78b8e))))) (q (q (q (q (w 0x182a3d0c64f0c83 0x1a54302460b8b96 0x182e30586488c0b 0x55c2e986750bc1) (w 0xecc18640998132 0x13242e9c48f0916 0xcac1c747a3898a 0x1a7634e85aa8f4b)) (q (w 0xc3424783ad098d 0x1e9e3d1846508be 0xc323bcc7790c01 0x1d123d4c48f0916) (w 0x17242f94745889e 0x40c00381008be7 0x40e13286fc8203 0x1ba23d5c3ad0619))) (q (q (w 0x17da3d6c6e7094a 0x172c2ff45f78d32 0x18de34786368b97 0x17d2319c6990c65) (w 0x18dc31645f58b9a 0x1ebe0db81e28d33 0xb5c3d8c2030601 0x1ed60bf82768f67)) (q (w 0x1642319c6330c9d 0xa0439447b788b6 0x57a3dcc7030e1e 0x187418247bb8406) (w 0x55c2e285e48f7b 0x179610487ba8b8b 0xbf230bc61705dd 0x18142fc47bb8422)))) (q (q (q (w 0x1f060bf81e48f7f 0xf143d447c38422 0x1f1e34a86428f8b 0x1f1437747c98c6a) (w 0x1b942d886f08f97 0xc341df84c28f9b 0x16542b685050f52 0xcac1c947cf8b22)) (q (w 0x1f4e19083928fa3 0xf6c23b47d58f52 0x1f662d887228faf 0x1f6e2d685b50e29) (w 0x1f7637585af0de1 0x1f7e2d685b30e51 0x1f8638785af0e29 0x1f842db85b10e51))) (q (q (w 0x1c0c2d787088fc3 0x1f963ac86388fc7 0xc022fdc7390bf5 0x1f9e16b8739842e) (w 0x95420381150151 0x12843744115810a 0x1fa60bf81e684ab 0xe4c1c883350092)) (q (w 0xbbc3a086968fd7 0x13a426b46978b56 0x1fb612580a88e83 0x1fbe39285af0e59) (w 0x109a3f8c78d0aa9 0x14423f9c44f07c2 0x1fd62a98551069e 0x7923fbc24d0475)))))) (q (q (q (q (q (w 0x1a823fcc1750412 0x16bc39746a18ca6 0x15523efc7df0e4e 0xf4a3fdc34d06a6) (w 0xe4c1ca834d06ee 0x1ffe2e486788ffb 0xf4e184830b07a5 0x792400c1f305e1)) (q (w 0x1a3c33f480383d2 0x199a303c607100b 0x14842a846678ed6 0x201e19683928ed7) (w 0x20260ac815d0565 0x88a341c5cd0d05 0x66c0c3480b8342 0x20361968022830f))) (q (q (w 0xd62407c6950bf1 0x1a442dc48118352 0x55c00085dd1027 0x205e2b38580902b) (w 0x240cc6950cf9 0xcd22dcc5bb0b72 0x16ee1ca8391068a 0x17ba40dc1c50375)) (q (w 0xa04366481d8d2a 0x6cc37d481f84fe 0x20861da830c8df7 0x13622e6c5cd0c19) (w 0x17242fe460d82d6 0x209614082f09047 0x209e1d581f70a89 0x1852414c4e90b05)))) (q (q (q (w 0x15122e4c6790b92 0x98230ac4e90756 0xa0437246798f7e 0x20ae20085728f7f) (w 0x20b63a280bd0849 0x19b233ec81d0cf9 0x19ee304866d8cf6 0x20760e381cb03c5)) (q (w 0x1972417c19903c5 0x197626c82611046 0x1472411c235057d 0x19ec16048318366) (w 0x19a634a86688cf7 0xef40aa46958bf2 0x20ce10d806e82ab 0x14c241ac3b50725))) (q (q (w 0x1a3c33548378a96 0x20e628f867f8cfe 0x153a41dc5cd0579 0x7a42aa483d89fa) (w 0x210627384d2907f 0x1ada421c3b90985 0x1aae35586f903e6 0x1c5237cc5a91051)) (q (w 0xc8c1c948298506 0x1144190842a908b 0x196e347865a908f 0xc32347c32b0729) (w 0x1a0c2b1484987fe 0x1140f146838c02 0x74010842a9097 0x213e02f870a909b))))) (q (q (q (q (w 0x153c2a981a50a21 0x214e200830c90a3 0x215622584510619 0xc3242bc32d0859) (w 0x203c321485988c6 0x203e11782768c87 0x135215bc159056d 0x15123a8c6f90ea2)) (q (w 0x564114485b9006 0x133438842298456 0x217602383908457 0x16342c881a90a1d) (w 0x2186336851c90bf 0x1eaa431c3470725 0x66c0c448658766 0xc02433c27704e2))) (q (q (w 0x1872434c303049e 0x187618280011026 0x14602882d5022d 0x204e21383f90989) (w 0x1312435c3c50619 0x163a436c4c906fe 0x72c17f486f89ce 0xd3426248718606)) (q (w 0x180c33b4873898e 0x1b5e07d86d690eb 0xcc2285c50b0b19 0x185c25a4877868e) (w 0x21e61d584b88c2f 0x16423c0c7450f01 0x9c243dc58d0352 0xf04263487d8472)))) (q (q (q (w 0x1d2c2c0487f8296 0x1d3425a45818b56 0x22063e3869a8e97 0x98a441c5ab08ea) (w 0xf6c11a84770c86 0x221622984268c87 0x130c262814107a1 0x158a443c30b0612)) (q (w 0x154215dc51f0576 0x13ec2aa4889843a 0x223609d82fe9117 0x223e232845f0619) (w 0x7a4448c4e70aa9 0x224e14682f10b06 0x21aa42cc45d10b1 0x6dc0af486b877e))) (q (q (w 0x5de0c081770012 0x1fec2a8852d0619 0x225e195842c912b 0xe42417c82f03cd) (w 0x1e8425a489986b6 0x1de4131489b88ee 0x172e2e5863a913b 0xe7429e489f84c6)) (q (w 0x228e241874a9143 0x622452c39b0971 0xb6417f48a78332 0x16ac350863a9153) (w 0x1a6e34d85aa8d43 0x2232312c6250609 0x5243d348ab85b2 0x22be1dc8390915b))))))) (q (q (q (q (q (q (w 0x163232bc65709a5 0x194c31d48b18a8e 0x22ce0a384c88c77 0xb0c45ac5cd0d45) (w 0x186c30048b78b56 0x2c4141889c8c03 0x108c00f84269173 0x22f609a874a9177)) (q (w 0xbf245fc14905fd 0xccc21148c1843a 0xe742a148c39176 0x231e229885e918b) (w 0x622464c4530985 0x232e1378271003a 0x134a466c8b10985 0x23c13848cf89d2))) (q (q (w 0x137c0cd859491a3 0x5ec26f48d38a06 0x188418248d58a06 0x137c01083308c43) (w 0x1d8c27248d789ba 0x13ec2c6476389ba 0x236e1cb889891b3 0xc1246ec19f0a1d)) (q (w 0x1a7c2d546238c46 0x192632986488d3f 0x102a329c8b50b55 0x194c15f48b5813e) (w 0x1d363a684b68ca7 0x22062d5888108ed 0x237e26383ff0991 0x108a470c3170719)))) (q (q (q (w 0x13ec2a748e38656 0x239e13f82f091cb 0x1fb2474c29b0b21 0xb7c35547ed8112) (w 0x1d1e2d687468d57 0x1dfa3f9c0bd0fe5 0x16b43a9477f8b66 0x21e62d988788ea7)) (q (w 0x185a443c48d110d 0x126c44d46178b6e 0x1e162d887849137 0x22e0c5c10001) (w 0x16f400045c38b86 0x62df80008b7b 0x55a2dfc5dd02ad 0x17840ab45dd8bbe))) (q (q (w 0x55e2f181568bbf 0xc120cbc5eb032d 0x1a8c2d543058c3e 0x176e30d85da8b57) (w 0x189a0cbc61b032d 0x1a442ea45e18d22 0x178e34885e68bab 0x17722dec6930b79)) (q (w 0x1a4c18245dd8d26 0x179e3448620860b 0x177a000c6750001 0x19342e045df8cea) (w 0x17ae32686228b83 0x1e222e1c60f0b85 0xe0441b460f833e 0x187e00187ea8c37))))) (q (q (q (q (w 0x57a310c4a10c85 0xd7c470462384b6 0x190e3e3862a8c4f 0x1a6a326c2cb05d9) (w 0xd7c44146758f8e 0x1a461c285528d13 0x13be27784f10ead 0x1a4e002808f10cd)) (q (w 0x2142351c5cf0c21 0x1f2423d47898a52 0x20de336869e8fd7 0xc4618c83110c39) (w 0xe4218cc2d50601 0x23c1f2488386f2 0x23ae0c1827491c3 0xf04476c141098d))) (q (q (w 0x1a8c17848ef8922 0x23ce30882ee91e3 0x184e17886130b05 0x154c2a781e909ce) (w 0x23de10b815e91eb 0x11e247cc1e900e9 0x66413746758cea 0x190e321847491f7)) (q (w 0x134c23a86490cbd 0x57a32fc35f062e 0xe4a47ec2a50556 0x240600188ff866a) (w 0x24161c8890386ce 0x1572483c0b1082d 0x17ac33149098aca 0x146433686388cc7)))) (q (q (q (w 0xd7c18b84cd082a 0x14842d3490b87b6 0xc0c0f48544921b 0x89a487c2790aee) (w 0x244618182ff0396 0x19dc345890f0b05 0x1512487c68b0afa 0x16522e4c2f10b92)) (q (w 0x25434949138536 0x191640286448d27 0x29a48ac2991119 0x29e090811d010e) (w 0x185a48bc4e70a9d 0x4418f4617825e 0x24660b084de863f 0x246e24a84970619))) (q (q (w 0xbb248ec5c50ce5 0xf54211491f826a 0x23c1f34921861e 0x1372491c42b0846) (w 0x884180492589fa 0x24a619384dc924f 0x24ae1a483450a9d 0x24b62a9834f0aa1)) (q (w 0x10aa18fc31f0719 0xdb41c6492f8186 0x342e1493186e2 0x55a499c38d0076) (w 0xb440af49358516 0x24e6060842c926f 0x146249dc30f0855 0x19921b6c37506da)))))) (q (q (q (q (q (w 0xb40d6493d8b8a 0x13941a484de835b 0x245e48b84d2927f 0x10aa30bc2cb0c2d) (w 0x18441784941865e 0x251643584c69287 0x3da4a3c3170829 0x45617f80f5022a)) (q (w 0x25264a2844b0989 0x252e18483451245 0xc9e18483271245 0x3d407b80850151) (w 0x1dae0f4876a929b 0x6124a7c29b05f9 0x254626f84dd0042 0x9dc13a82470475))) (q (q (w 0x2556217859092a7 0xfdc3b2495784f2 0x2566282830c8ecb 0x256e22b844d0619) (w 0x24a24aec50109b9 0xd1c46b49298a02 0x1184186495f89ba 0xdfc399496188d2)) (q (w 0xab42ca473387fe 0x10ac26d827492c7 0x163a4b2c0c30b2a 0x15724b3c56f052a) (w 0x13722aec69d100a 0xf54214496989ce 0xddc1bc88c88853 0xb6c16e815e92d7)))) (q (q (q (w 0x25be091807092db 0x1a844a3c3db128d 0x25ce402869c92e3 0x23aa4bac2190aad) (w 0x15403748eb817e 0x25e60d2850e92ef 0x134a4bdc32b09b9 0x25fe187897d899a)) (q (w 0x2606184856d10bd 0x241a4c1c56d0619 0x5418e4907886e 0x248a18ec417082a) (w 0xc6a4c2c3090642 0x135418280170c52 0x18a61828628802f 0xb5c4c3c2d302bd))) (q (q (w 0x7ec0ff85c49313 0x13c40b384d483f7 0x262e09f82fe89e3 0x21224c6c29b05fd) (w 0xd241c7498f86f2 0x264e1bd854e9323 0x26561d784fb0f4a 0x1552410c3af1041)) (q (w 0xc2c23549978342 0xef41c94999860e 0x6d60da851e9337 0x238a4cec3f707cd) (w 0x267e195842b011e 0x2686049808b112d 0x1d8a4d1c2690b21 0x1a024d2c4dd06a6))))) (q (q (q (q (w 0xabc2ca46818c76 0xc8c4ae42af8a06 0x269e1c0830c92bb 0x12e42c1853b05e1) (w 0x173c328868d0c22 0x105a29dc7770d3a 0xf6c20a49a987b6 0x26b627485449357)) (q (w 0x218a3aec75d0b05 0x21941c949af90ca 0x26ce117826e9363 0x16324dac5730b4d) (w 0x262417f49b78b46 0x163c2a482fc9373 0x166429585a111fa 0x26f62b785909377))) (q (q (w 0xbf24dfc4010b1d 0x1e8425949c18b4a 0x271623187a89387 0x189a4e3c4c9098e) (w 0xb02321c35f0c86 0xe142a749c98b9a 0x2c431049cb861a 0x273e27d84dc939b)) (q (w 0x153a4e8c3ad10b1 0x95c2c749d38b0a 0xdf61be805a93ab 0x224ebc0fb08ed) (w 0x10aa4ecc01d011e 0x1f404c49db865a 0x6fc06883f30486 0x42c08484770322)))) (q (q (q (w 0x176c32082ed05de 0xb2c32a864f0c32 0x26622a842a80fb 0x1d9a068c28d0e11) (w 0x215c196842b07ee 0x1244246830c8213 0xb1c14282ec8217 0x173c16588f28323)) (q (w 0x90e241889a837f 0x79a142c21303c5 0x79a196c82f0316 0xe421f9c1e51036) (w 0x84c0f245db86ce 0x23861fb88e090af 0x251a1bbc37706cd 0x10523f5c3db0fd6))) (q (q (w 0x131a479c47b0f92 0xaa418149dd8776 0xa8c17f49df8436 0xc624f1c2d113c3) (w 0xb4417f4319842a 0x7d4274861293cb 0x47404381208c27 0x27a60e5855293cf)) (q (w 0x27ae15182a902bd 0x9fc3dc845b0d8d 0x27be0b081e693db 0x245a4f8c12d0d9d) (w 0x196c26a49178eb2 0x276421549f38cd6 0x19ec28f49d98846 0x56410387f48cf7)))))))) (q (q (q (q (q (q (q (w 0x27de2a681e293eb 0xe4a4f9c16113e5 0x1d94215437786ee 0xd1c19947658726) (w 0xfca4fcc42d084e 0x5fc13a49fb82fa 0xcac024832c93fb 0x16324ffc3930722)) (q (w 0x67c0c24a018a9a 0x76a0c2c4dd09ca 0x27b43814a038366 0x1c9c1de86b293db) (w 0xafa502c1f503e6 0xcac27246798cf2 0x28261a580ee940f 0x158a0c2c32b0309))) (q (q (w 0x8ec1384a0b87aa 0x254c0c4815b0336 0x5b40b28814941b 0x283e11a856082db) (w 0x158218dc6290635 0x17d40ed45619032 0x284611a82608c53 0x225a473c1f511cd)) (q (w 0x1d96195868f0eca 0x10aa44bc32b09c5 0xac2509c3530692 0x164443d824f05ea) (w 0x24ee217893a942b 0x76c15e81611365 0x20d24d9c5f50b9a 0x5840ed4835864a)))) (q (q (q (w 0x22461cb8890942f 0x2866264848d10c9 0x6cc50dc4cd0a35 0x287e4e889c6943b) (w 0xd9a407c161101d 0x21042c64a2186f2 0x288e1a483349083 0x157a512c3470669)) (q (w 0x14142a74a27899a 0x28ae02f86a89453 0x114c3d64a2d8dce 0xe842a247ad8f06) (w 0x28c644f8906945f 0x1b82519c1a10b1d 0x16cc4504a35945a 0x20ee41d85aa9143))) (q (q (w 0x79251bc3f907cd 0x24fc1984a39840e 0xae01580ee8663 0x79251dc52b13e9) (w 0x144251ec1a10336 0x21ac2aa45119426 0x28fe1af838c9427 0x124426383830241)) (q (w 0x290e26687049483 0x322522c2ab0605 0x792523c4271176 0x119c26241818302) (w 0xf041e3830c9493 0x16441a988dc9497 0xc2c1e748dd8b1e 0x29361ce84b6879f))))) (q (q (q (q (w 0x7d4527c4e90a7d 0x86410f815e94a3 0x295601780ee94a7 0x1a6620a86990719) (w 0x78a52bc4fb0aa1 0x20142b14a59838e 0x22f252dc5b70d3a 0x22f625387830b6e)) (q (w 0x16542d181a10aad 0x1ea43e584630a16 0x265a231c5070a66 0x265e399850b8a0e) (w 0x130a52ec5b70e9d 0x25cc2af4a5f90d6 0x1b8c3768235099a 0x16540cd829f09be))) (q (q (w 0x27024b9c5650a0e 0x1b94444821d0556 0x1e0c28389730b6e 0x21ea4b9c87b094e) (w 0x1bac2318a5f0ada 0x15bc2c6446392e6 0x1ea446685a692e7 0x8d4505840a919b)) (q (w 0x1a74266830d100a 0x208a4e0c5a70a52 0x3ec17686110c06 0x270448d86cf0596) (w 0x1e0c37585b7026a 0x1b9435e86e3119a 0x94415282a7052a 0x23643768279049e)))) (q (q (q (w 0x25cc2c885050ade 0x118e231815f0ade 0xe240d9835b0cf5 0x3ec10980670dc2) (w 0x25142a986cf029a 0x133416282db05a6 0x1ea41df85290b4e 0x19e42c846708ba)) (q (w 0x180e2db812f0e95 0xb4c36786e50906 0x296a33dc5a705b6 0x96c372822f07b6) (w 0x100c2d084cd05fa 0x15244ad830d0dd2 0x162c217867b0a52 0x141403386eb0f06))) (q (q (w 0x19ee27d86ed0b0a 0xe441ed865f0dcd 0xbfc0a7845b0dd2 0x7a430b86e50442) (w 0x1bb42178553099a 0x185e36786eb0f06 0x185c16986030dc9 0x1b3c186852906f2)) (q (w 0x11f448d873307fe 0x19c3c186eb0cf6 0x16142c5815f0dda 0x139c283850509f6) (w 0x163a033c463085e 0x22f43754603849e 0x11f4217852910b2 0xa9c35e82a50dca)))))) (q (q (q (q (q (w 0x1ccc2a7856f0b1e 0x265c2cd858e8c2f 0x19c231861702be 0x15542cc8a328c2f) (w 0x4dc52e467b8a9e 0x208443587ad0dd6 0x1aa4372858f0ada 0x10bc529821d0342)) (q (w 0x1d3a3d6c67b072e 0xaac37285b7026a 0x1e0c375856d0b1e 0x258442c830d0d7a) (w 0x10bc3d685510a52 0x57c33d834d072e 0x169a33dc06708c6 0x28c2301c56f0c06))) (q (q (w 0x9e41ed80b1046a 0x15bc4b3858f0dc6 0x1ba435e86eb0f06 0x14a44ad896110b2) (w 0x19c30b867b0c06 0xd7c23c406788c6 0x185e1e4830c88c7 0xf9c49180050665)) (q (w 0x6a41a985128cf7 0x6cc28d41a98b16 0x208e02381048f5b 0x1bc24b9c3bb0721) (w 0xb742d349978b2a 0xa6c13749c19236 0x16dc13f88f09417 0x1d6c34f4a31826a)))) (q (q (q (w 0x3ec33a475b899a 0x28ce1ed89d68ceb 0xbfa52dc34f0a25 0x1b1a52ec29105a6) (w 0x1ca2530c4350872 0x298e53086cd086e 0x299638e84450d89 0xc0a533c4450d79)) (q (w 0x29ae1048a69852e 0x29b612680950475 0x27de1a789f70a1d 0x29be184830b07a1) (w 0x1c8e5318a650e45 0x79a531c24d04dd 0xd244614a718092 0xb5c17e4a738846))) (q (q (w 0x8ea53bc20314eb 0x29e613a826f011a 0x169a53dc1af03b9 0xc2c2458a7d8a62) (w 0x2486490847a94ff 0x24da540c0c30dd1 0x223c3ce493785aa 0x87447b4a83860e)) (q (w 0x2a1e1e58a2c950b 0xa940af4a898772 0x26a434085629517 0x67c0f2468187b6) (w 0xe4a547c1a5151b 0x1cd2511ca2313ee 0x22fa548c30706ce 0xd2c01a4a93855a))))) (q (q (q (q (w 0x1aa409b86ea952b 0x85410d815e952f 0x131c22588649533 0x2a7642a84c89537) (w 0x238230dc1cf0c35 0x24c51b48e1883a 0xdf6021837c946f 0x278a54fca970dc9)) (q (w 0x5144ef49e38276 0x29865308a6493bf 0x26a2532c3b51451 0x128c3134aa18942) (w 0x252e1a6894a8c4f 0x218a4a3c4a3128d 0xb7c4f64aa3869a 0x29362d98a4c93db))) (q (q (w 0x247a528c5ad14a1 0x128c4b8491f8b6e 0x27fe00189fe92e3 0x1faa3afc5ad0ebd) (w 0x128447947eb8946 0x1a66252869891e7 0x243a32fc4a50cbd 0x16c447a490f8b5a)) (q (w 0x224e2d8889291eb 0x26aa24ec49d120d 0x115c4c249078942 0x293624f8a4c9357) (w 0x1a22473c5b511cd 0x129432146898946 0x1296252890a8c87 0x288a309c5b50c25)))) (q (q (q (w 0x3ec03e482f905e 0x242e0e4853080fb 0x1d5a511c17d12a5 0x133426a4aa58386) (w 0x2aa62918756954f 0x7940f380491035 0xb4c17e481b8722 0x1fe40af8aab8522)) (q (w 0x1240e481ba955b 0x2ac614882fc955f 0xa5c559c29102bd 0x7940ba815e956b) (w 0x2ae60dd81e2956f 0x72440e894f0fe9 0x7940bf87f903c6 0x8ec00281889577))) (q (q (w 0x2afe1248abd94f2 0x2ad2560c3330855 0x5d43fa4abb9576 0x2b160f28ac382fe) (w 0xcd2563c17f11b9 0x1242dd4ac99522 0x2b3656382749597 0x144a567c1290da5)) (q (w 0x1aa2289c4df127e 0xe84568c6eb0296 0xf442614ad3873a 0xf46184830b07f2) (w 0x13da56ac5670c49 0x66453c44f7927a 0x2b5e27d858e927b 0x57a56cc93705fd))))))) (q (q (q (q (q (q (w 0xcc42724adb8412 0x2b761af847a8663 0x109a56fc35f0a3d 0x30c1384ae187f6) (w 0x2a0654086bc95c7 0x144a572c19f14f1 0x82417e4ae782fe 0xd3c4c84ae98556)) (q (w 0x13a42bf49918a1e 0x2bb60fd862495d7 0x2122577c41f0195 0x2126213842d068e) (w 0x2bc62b683ff0b21 0x2bce1a7834d0b29 0x157a57ac0c30d79 0x7dc3544af79032))) (q (q (w 0x2be60d2851283ef 0x9c232fc3db0cbd 0x1241c84afb818a 0x133427484d495fb) (w 0x1a863508aa095ff 0x98a580c3170dcd 0x5ac37f4b03846a 0x15242c74b058e32)) (q (w 0x2c26167816c960f 0x197a585c23904dd 0xe44516465f899a 0x14144c7854d0442) (w 0x169c2c886e10b1e 0xbf458387bb05fa 0x1eb433f855e8f77 0x254233fc235099a)))) (q (q (q (w 0x19f40ed4b0789f6 0x15bc47b467d8abe 0x1eee17e88c10f76 0x169444448c19312) (w 0x23043dd85070b1e 0x1eee1af87168b4b 0x162c460c7a90989 0xbcc17a85510a0a)) (q (w 0x162c46648f78b4a 0x153a586c5870a0a 0x2c3e2c685a70976 0x166c2a882f90989) (w 0x23dc5868b0f0b12 0x168c52f48f78b4a 0x14a442c858d0ada 0xbd426545a391ee))) (q (q (w 0x14142a388cd0f52 0x14a442c85a30b0e 0x57a2d1c5a511ee 0x1a5413048cd8a56) (w 0x8d4266816b0f5a 0xdbc1f786628d2b 0x157c19e819309f2 0x135426c851f0ac6)) (q (w 0x13340d9869503b6 0x17f433687590be6 0x8d413085f91032 0x23f42d2466382d6) (w 0x2c360c581e491ef 0x2c3445d89cd0e3d 0x1b6c24c80fb07f2 0x1b244e0870508fa))))) (q (q (q (q (w 0x18ec24e86d8961f 0x2c0c31085ff01f6 0x29ea24ec0b107b6 0x181426a82c302c2) (w 0x17e62fe85f90eb2 0x17e413081611471 0x127411a86d7099a 0x10dc4e184768bf3)) (q (w 0x1c0438183db01f6 0x17e63c185f90da2 0x3ec23b86450ac5 0x1b141ed8235099a) (w 0x1e0c2fc86bf0d76 0x270418683f91176 0x139c4968b0f161a 0xdfc23e83970aa2))) (q (q (w 0x1b8418081230aa6 0x161c27d858b0b4e 0xab414d82790aa2 0x85c2d185a50556) (w 0x17e64dd88f705ae 0x1c7a310c5870aa1 0x198c36446d78cc6 0x190a24ec6d7093a)) (q (w 0x1c1438086ff07b6 0x12641fc88c3093a 0x11f4299813f077a 0x27040a7837f072e) (w 0x154c18084fb0b16 0x15d42cd8551125a 0x1694156829b04f2 0x23dc16b82170b46)))) (q (q (q (w 0x169a24cc5f91376 0x85c16b84990c42 0x12662d289bb11ee 0x85c24ec25302bd) (w 0x168e44485510b4e 0x1cb22fcc5af0e99 0x2544310c7090cc6 0x9e4299815f0522)) (q (w 0x1eb43f188368c87 0x1b5e26687830d2a 0x1c9439f87ef0e95 0x57a380c6d70f06) (w 0x254438087e38546 0x1c0655986e104f2 0x120c3f7c6d70db5 0x1c0c34a8724906f))) (q (q (w 0x57c1488951106e 0x1b1a41bc6e104f2 0x1acc36c81250fc6 0x4b409486a491ef) (w 0xa8c14889510fde 0x20dc38088f702be 0x16a352c6e104f2 0x16e090811b007e)) (q (w 0x1a9402d825102bd 0x884108861b098e 0x1a9629081a105f2 0x1c923f7c5af0e9d) (w 0x1a5435f46d78dae 0x1fbc39f844511ef 0x57c14889510dae 0x1c0432188370276)))))) (q (q (q (q (q (w 0x1e0c370812304f2 0x111433187088e03 0x188241bc73f11ee 0x137c36b88370fde) (w 0x1c0415482970336 0x48c13c85330dc2 0x48c3a746218f06 0x1c0637885af0f06)) (q (w 0x111435f87791421 0x28fc38d47798b5e 0x20de26e897b061e 0x18bc41b884d0315) (w 0x1de43848a110bfa 0x9e4380842f0e46 0xe32380c1610f06 0x25ec18787170f76))) (q (q (w 0x21340c5877989ba 0x1eee3c1842f0e46 0x2ae23bcc7830ef1 0x241c38e48378006) (w 0x62c26e8779061e 0x18bc31d87bb106e 0x1c0c50885fd0bfe 0x57c0b082a30e02)) (q (w 0x188455a8a3d03ca 0x1b3a2fec52104f2 0x128c373462181f6 0x1c0451f86e68e03) (w 0x1eee1af86e68ef3 0x1f1c310870108f6 0x102c1ea87790c56 0xc3c15a830d04a2)))) (q (q (q (w 0x18ae26f84dd0336 0x66c0c388370315 0x79454486e0830f 0xee41cb862b030e) (w 0x50c2608ab5078a 0xc041cb85fd0292 0x14a42cc86a50aaa 0x61e24c85a30a56)) (q (w 0xbcc2d1c5a10aa1 0x11142d784b08bfb 0x154410b8ab48963 0x18ae2fe81870b3e) (w 0x2842316c5c70c59 0x1afc36486a582d6 0x1ddc30086510962 0x1b8432185af0b56))) (q (q (w 0x12c613c84a70f06 0x5ac0ed85fb1421 0x1c0c39281b30bf7 0x12c43e286f70c87) (w 0x18ac4a8815f0546 0x7a41088217072e 0x167c44485510a9e 0x9e42fe818708fa)) (q (w 0x1dac32141878932 0x168c17e44b18dae 0x15e426a45fd830e 0x17c42f9865b0d3e) (w 0x5ac25881db0af3 0x1c0c3c18725099a 0x7544a881b30e52 0x148434a44b18dc2))))) (q (q (q (q (w 0xee435e854f0506 0x1c0437886e3115a 0x1b844a884990dda 0x18ae2fe821d0422) (w 0x15e60b585791405 0x18140a186210585 0x76c16985ef05fe 0x15e437d815f046a)) (q (w 0xbfa2bcc16b099a 0xa0c3648149130e 0x1bb22bcc5790e5a 0x153a2fdc1b30bf6) (w 0xbfc321c5a11512 0x1b842bc85fa8d2b 0x7a410e82170422 0x1b8c24c81870bfa))) (q (q (w 0x12644a884b10c56 0x17f4108821d03d2 0x14841ad851c8963 0x2a24516854f0722) (w 0x188416186090cda 0x84437082210366 0x2afc17f81430bfa 0x87410888cb045e)) (q (w 0xb0a2bcc1870bfa 0x17bc30285fb8366 0x5840a186211406 0x7a410886e109be) (w 0x84437086950bfa 0x1b82304c1870bfa 0x18ae2fe82110c86 0x107c23684030c45)))) (q (q (q (w 0x167c2cc84c3068e 0xbfc0a48a890a9e 0x182411782710c56 0x85c24c857909ba) (w 0x17f410e82110dc2 0x12c625886eb030e 0x158a2bcc6290b55 0x8bc0b688b70106)) (q (w 0x1eb44d9826f0386 0x1bb40b584cd0dc6 0x58454284df047a 0x7a40d981db00ba) (w 0x1a6c334869d100a 0x129c3c185ab0bea 0x1bc42d782210d52 0x17f410884b10dc2))) (q (q (w 0x1552041c499030e 0x15bc3f044b1877a 0x18261ed8a0e8bfb 0x1cba311c56512a9) (w 0x892315c5b50b62 0x89603a80710346 0xc02321c28111e1 0x8541804695841e)) (q (w 0xade0ae82b68daf 0x57a37bc28d123d 0x229237dc2050416 0x13cc312476b8882) (w 0x1e4c0bf8af889e7 0x76c00781728ef3 0x20de009817082e7 0x5ca426c04d022d))))))))) (q (q (q (q (q (q (q (q (w 0x147a0b9c5bf0bc6 0x119c2c848899132 0x23c61e58552914b 0xe4a47bc9c90b55) (w 0x1804508491f9256 0x261e1dd84c892ab 0x1ac24ddc201145d 0x5840ef46158c2a)) (q (w 0x270e152859083bf 0x223a4e4ca4b0991 0xe8c5764a0f875a 0x29ee39185809473) (w 0x130a559c02f00ed 0x120c4eb4ab590ca 0x15ae1f7856a9573 0x292255fc5e30b7d))) (q (q (w 0x11742624a49827a 0x1e0c53d4af9928a 0x2c3e201812094f7 0x1314263845f1495) (w 0x2c4e11a86529623 0x169a45fc2a3117d 0x2baa58ac4c70c36 0x120c3a64b178b5a)) (q (w 0x270e2b789c29633 0x135426c833d09f1 0x1fec1c2830c89f3 0x88425843858aa6) (w 0x1fee0d9883a8963 0x132241dc98f0721 0x1234248886510b2 0x132424888589637)))) (q (q (q (w 0x14a41864b1d898e 0x2c862b68820963f 0x15ae2af856b0ac5 0x2772476c3cb11d9) (w 0xffc1c24b238296 0x2c960d98172870b 0x2c9e14a829f02bd 0xc16182863f0891)) (q (w 0x154c2aa852d12b1 0x14b61e186168893 0x6cc15e46178892 0x256626685628c7f) (w 0x16423bcc7790f81 0x259c2b7850f06a6 0x20f61e4883c9653 0x149a48ec91d0a4d))) (q (q (w 0xf242aa4b2b86de 0x1a1c2b54b2d89fa 0x5b42e28237165f 0x13a43b64b318076) (w 0x140423485948edb 0x19a428f44698542 0x9ba599c4cd0d36 0xc3259ac249049e)) (q (w 0x1c4a945098a12 0x25fa59bc0ab07e6 0xd7c418497f89ce 0x2ce60ba8a789063) (w 0x285e0d98a1709bd 0x1ea259dc8590989 0x51c5884b3d878e 0x2cfe02a81209623))))) (q (q (q (q (w 0x2d060af89890dad 0xbfc181821b1311 0x2d1614086d09687 0x1b82412c1f31049) (w 0x5840ec8b4783ca 0x72c52b41d983d2 0xd5c01a4b4983a6 0x173c308880086af)) (q (w 0x2d3621b86c09697 0xef4283821f0aa9 0x207c06886be969f 0x207c41486c081a3) (w 0x207e05886bc8d7f 0x1a5a414c84f0d59 0xa9c2c8484f83ea 0x228c3674b518ade))) (q (q (w 0x2d560cc895096a7 0x19525abc39d0e9d 0x2312314c1610c52 0x189c388465583ea) (w 0x7d437248c58e16 0x1224243862496b3 0x1c742db870c890f 0x2d6e0bd8a788e3b)) (q (w 0x1c25aec4fb0b29 0xdac23c4b5f80ae 0x120434d874d0f8e 0x2d8e02a811c96c3) (w 0x2d9600180050209 0x16425b3c0570231 0xb745b14b698ada 0xe244f3882296c7)))) (q (q (q (w 0x2db604f811896d7 0x46a5b7c09d01d9 0x190a5b8c09d05b6 0x246a5b9c5b103ea) (w 0xd5607880ed06aa 0x213a5bac04d00e1 0x2dac08e484f8b6a 0x138e27186ec96d7)) (q (w 0x2dde09781370d4d 0x16dc14084350b05 0x2d165a286de96f3 0x158a5bdc12f037d) (w 0x2dea5bec23507b6 0x25a44504b7b8b6e 0xf5c30e4969861e 0x158c30382c287af))) (q (q (w 0x187624186d28c0f 0x57a5bfc52911c9 0x5ac5534b81838a 0x7de0fb86ee9707) (w 0x89a4f0c2d313c1 0x1aa25c2c15b02ba 0xebc2a949f193e2 0x2e2624186ce970f)) (q (w 0x1af25c5c21705f9 0xb6c0af4b8d826a 0x1af409486ce971f 0x2e4614a89bc8253) (w 0x291610d813f1489 0x1aa4099c1330d79 0x2e5614b879a9727 0x21c25cbcb3514f1)))))) (q (q (q (q (q (w 0xb644c54b99827e 0x9a421084e49317 0xc6609f831884d3 0x89c0a782d11561) (w 0x1d8a5cdc15d1222 0x1d8e19589a5064e 0x1a4c4a980211419 0x2d6e0ad8b5a973b)) (q (w 0x136c4914b9f852e 0x238c1fd89229743 0xcac2154ba38656 0x2e2e16b8b8a974b) (w 0x9342d385490105 0x1d725d3c2d31562 0x66417e4ba989d2 0x1d9a5d5c26f1196))) (q (q (w 0xb4c53e4bad8656 0x1411d4a7d82ba 0x29e40cf81891196 0x2ebe48985910ade) (w 0x2b864158ae10ae5 0x4fc4c68a45126d 0x2ec609481330d52 0x2e6c3bf862914f1)) (q (w 0x129c0ea81f70d52 0x2d4a314c6ef019e 0x16945d886291316 0xa6c0678b5b0366) (w 0x15b45d08a788eff 0x244c2c886e90ade 0xa6c3bf842f086e 0x2d4e4c58b888eff)))) (q (q (q (w 0x1d3c3a583ab0d52 0x1bbc3bf8baf085e 0x75414d85a51762 0x22a409445a5819e) (w 0xc64354477f8246 0x169a099c1290266 0x2ac42be85490aca 0x20c0af84e705a6)) (q (w 0x2d4c31448a99716 0x11143a5847d1152 0x1bc42e7868b0366 0x33c3bf8b5b0b4a) (w 0x14ac27a86ee8c53 0xdc42f585a702ae 0x12e43a5834108fa 0x4cc0de87770ca2))) (q (q (w 0x57c2b2856905ae 0xa5c40b875d0b02 0x1a2c31482790522 0x1bc422280cf0b9e) (w 0x2e9c46541338b4a 0x155a1a0cb8b02be 0xd040ad821d15ca 0x75426687ad0a42)) (q (w 0xb3c4d9421d8dda 0x55c36781b103da 0x1aa414785eb1316 0xe9c3ae85670ad2) (w 0x1bbc274875f10f2 0xe5c23e8371043a 0x16ac22287ef0e96 0x1a6c33485cf0c9e))))) (q (q (q (q (w 0x169437881330dda 0x1bba0d8c0cf0efe 0x1d7427384e9030e 0x4cc37681b104f2) (w 0x4ce2d286f1088a 0x61e00f841f10ed 0x2a820d8c1cf044d 0x26cc2d541ed8c76)) (q (w 0x2ec43e421d8366 0x2e1412b894e8683 0x3c41fe87ec84af 0x155e0618ae3084e) (w 0xc0a2d2c4e9104d 0x2af44654629927a 0x1fb622d89648eff 0x4cc16c89150d79))) (q (q (w 0x4ce09986bc902f 0x192424186210fad 0xa643f686e90eee 0x1f5e40b86cf0266) (w 0xf6c37387a50dd1 0x11dc2a6846306b6 0xbf424186210cea 0x2e2c0af808305a6)) (q (w 0x205c36781330532 0x1ba23d2c7770c92 0x1fbc21784350aae 0x1b9c516839d028a) (w 0x19d22abc6ef0532 0x155c2418b1911b6 0x1f5c3788b5b0f4a 0x205c36781330532)))) (q (q (q (w 0x2ebc21788a28aaf 0xb3458446758532 0x139c16083df09aa 0x120c310847706c6) (w 0x147c0d986cf0106 0x1ddc32484cd0366 0x1a6c33485ab0b9a 0x155c376869d0cb6)) (q (w 0x5145a143df902e 0x19dc2d286f08f4b 0x1bb437785cf0cea 0x1aa44f8855707be) (w 0x4cc14c86cf0f4a 0x137a099c1d5102e 0x3ca1efc17b034a 0xeac36e40f387fa))) (q (q (w 0x11c2dd45578d4e 0x19d616a87388b4b 0x1a9e35c805f0e35 0x26ea39cc4a3147d) (w 0x126c55c47a58b6a 0x1dd62da87748937 0x293a24fc49f0ed5 0xfdc1e8476b8b5a)) (q (w 0x127e2d7849e87a3 0x1952231c4a308c5 0x16c441244a38b6a 0x128625086808cab) (w 0x185a321c5b10c85 0xc241e746178432 0x1a060e4815e879f 0x1d2c3a784830aad))))))) (q (q (q (q (q (q (w 0x90e07d82428aaf 0x2ac23ebc52b0aa5 0x29a23f6c2d3170a 0x14940ab48178436) (w 0xa2414785670bd6 0x1d742be83a50752 0x1a74346853f0a8a 0x1bb2144c69f0ffe)) (q (w 0xc5456a457d9602 0x170c1ed89070aba 0x2ccc3d6836f00ba 0x1af421c86a9099a) (w 0x19b43bb863b0dd2 0x65a02ec1b30d3e 0x58419f81f1051e 0x170c312815709ce))) (q (q (w 0xb3426e84e50b82 0xd8c1ae8485059e 0x275c47b830f0dda 0x241c0d9805d08f6) (w 0x2b405783db0c42 0x16ac31d86490d42 0x1aa40a186cf0eee 0x52435e84390296)) (q (w 0x1ba437881330dd6 0x2b609986ea80bb 0x29e40b081b30af1 0x7540a587ed03ee) (w 0x2b402e84990536 0x2be0fb821c80bb 0x65e26488df08d9 0x7c62468b0f0989)))) (q (q (q (w 0x251210ec88f0991 0xb3e26282cd88be 0x18a20cbc863032d 0x23da18ac05d14ba) (w 0xc540af433f8366 0x17452e82ff05ae 0x13d42748b24862b 0x1a7c3ae85690be6)) (q (w 0x57c39181bd14f6 0x2c5222fc7290e4e 0x1e8a242c4c51056 0x28b424587a9135e) (w 0x1236242815f042a 0x9e414c81e908be 0xa5c180825d0266 0x262402e8a5d062a))) (q (q (w 0x57a18ac315052e 0x17065ca845f8fce 0x170418a462994ba 0x57a18ac05d14ba) (w 0xc0c16b8a790332 0x297418a829b131a 0x65c264405d80ba 0x298439e875c832f)) (q (w 0x170621c86bc862b 0x17aa412c9f10dd5 0xb543d848278752 0x218e0a58a2c8f63) (w 0x21de3778aff0dd9 0x21f653c81990efd 0x228e29181650ead 0x55e0ab83a5104d))))) (q (q (q (q (w 0x2ce21d2cb8510f9 0x52c515482782b6 0x292c42a88129153 0xa444f248138782) (w 0x2a243e88a2c91bf 0x52c37549158296 0x4cc17c83a5128b 0x123437543a58dc2)) (q (w 0x297443e829705e6 0xe963708133074a 0x1eb426a85691145 0x13342bf843f088e) (w 0x1b1c0de873d1752 0x57c39387250e52 0x196c346869b0cd2 0x148c18d448d8d3a))) (q (q (w 0x233c007843f088e 0x133443b8ba90f5a 0x1b8437786f10d7a 0x1a7432d869b0cd2) (w 0x28b4206838b0dda 0xa6414b848d0296 0x4cc17e8ab104f2 0xc6e1d286e100ba)) (q (w 0x1c9c392873d154d 0x10fc0a580ae887f 0x2e5c34e81610cb6 0x4cc18d82c505ea) (w 0xa5c0af40af8dc2 0xc0452e830305ae 0x232a057c3a5015e 0x494354431b91f6)))) (q (q (q (w 0x1aa2092c6bd0d9e 0xe963bb865110f2 0x159c0abc52502ad 0x1d7c3b5828f0a8a) (w 0x1b1c18a86b30e7a 0x1ffc1d287250e52 0x7a437787230d3e 0x8f40a782d905fa)) (q (w 0x48c53b882702be 0x83c17e414f815e 0x209c0af814f05a6 0x1d5a0a7c0af14ee) (w 0x63c0ab43158752 0x2ea43b585450ace 0x1a7c3ff873d0ebe 0x1acc39387290e4a))) (q (q (w 0xbf40f48557087e 0x196c0af823d05a6 0x2bc53b88270d3a 0x10d430a871e82af) (w 0x1bac37884350e42 0x57c16982fd03d2 0x53c0a2813b02ae 0x209c34f87ff0246)) (q (w 0x26a20a7c0af14ee 0x58443b41578c76 0x55e0ab80ab04ea 0x1ac42b385250629) (w 0x914377828f02ae 0x28cc35d415786e6 0x169c23e81570d8a 0xbdc3b585450a42)))))) (q (q (q (q (q (w 0x13a40a5864903d2 0x5240a186ef0dda 0x1a343a38ba90aca 0x262417e869d0cb6) (w 0x1a7c3ff86ef104e 0x1ba20abc7770dda 0x1bc40ab823d8b82 0x53e057814f0292)) (q (w 0x1bbc3788ba90dd9 0x9e414c86f1047a 0x1fe40af414f829e 0x8f63d98a5d02af) (w 0xc0a0a7c0af029e 0x29ac0af42458412 0x9e453b428f8f66 0xc56392815f1752))) (q (q (w 0x13d42b485670ead 0x29dc13c875d0b02 0xdc41d3815f037a 0xc5618a874b0e9e) (w 0x1ae409f84830dbd 0x48c394874b10f2 0x10fa1d4c7770ca2 0x1cf4144443f82c2)) (q (w 0x7a41d286c70d66 0xea418a8aab041e 0xa2605781230ff2 0x30c13a83a5087d) (w 0xa44555820f0512 0x1a7432d87f9062a 0x2bc0a781230752 0xa26057823d0dde)))) (q (q (q (w 0xc5618781610e81 0x30c14c842b04ea 0x196c222842f0d7a 0x2c6436d43a58d3a) (w 0x1cfc0a2813b0d6a 0x53c0918289074a 0x203c26c43a58dd6 0x10ac1ea830f0ac6)) (q (w 0xe9437843a9884e 0x29343d08462874b 0x1d6a21fc0fb0906 0x10ac13a830f02c2) (w 0x1cac3a180c30532 0xe9411e4299885e 0x2bc0a782890532 0xa6629785a68513))) (q (q (w 0xe9653c8161154d 0x248a223c4e912f9 0x111c2d3830f097a 0x29fc0f4876b0a42) (w 0x29dc1d282d31556 0x196c3ff82790aca 0x1a7434f8ba90ebe 0x53c14486ed09d2)) (q (w 0x5841f943a5815e 0xe961d286f0888f 0xc3c0048a710729 0x58446780c7018a) (w 0x206443b84cd0752 0xea634e865b0d36 0x18841af8921119d 0x196c1d484cd0dce))))) (q (q (q (q (w 0x50c3bb869d0c92 0x53c1d2842f0512 0x8f437686f1015e 0x1b82057c6ef015e) (w 0x297422f40ad815a 0x20c4bf8392829f 0x52c3708a2d0772 0x2bc34e865b0dda)) (q (w 0x8f60578629015a 0x8f41088a3b1559 0x1d8c51a40af815e 0x174056814b015e) (w 0x1214180423d8dc2 0x1b5a144c49305b2 0x57c51a83a585ae 0x17452e8b9f0ec6))) (q (q (w 0x8f6057823d0dc2 0x2bc11e87f915cd 0x17448a80ac847b 0x53c057823d0dc2) (w 0x1f0c057823d173e 0x1b9202ec0af047a 0x6740c440ad971a 0x53e5ac81da815f)) (q (w 0x254a11ecac90725 0x1bb21d4c277012a 0x7d4257845f8eda 0x123635086e8890b) (w 0x299c309828d0d79 0x1b8402e86e50dda 0x123621a848c89b3 0x2ac26c80c30dd2)))) (q (q (q (w 0xa2c1438aa489b3 0x1e143ba8a510746 0x173c42786110cee 0x246c5b1455783ea) (w 0x1c4112802f0aff 0x1c26c8a0c8c27 0x246c5b6830c89b3 0x13430983b70762)) (q (w 0x1b9c1ce845e8c27 0x2b454f86cf0c26 0x129c37281f5025e 0x17426c81230dc2) (w 0x184e02e86e488bf 0x246c5b18b8f0235 0x1d7a30ac02d005e 0xe9c2ab843b0ace))) (q (q (w 0x3b22abc1f50eda 0x1b82350c09b0272 0x155e30986ed0aae 0x2ec350809b0c29) (w 0x240568a9f0d9e 0x48c253875d04f2 0x1bb43b684af09d2 0x184c0fa8557025e)) (q (w 0x117e370805d08be 0x10bc21a84270dd1 0x17ac49a87748aaf 0xb24163847f074e) (w 0x1d2c3f78b610c22 0x1ca2f5c5cf109e 0x1b82057c8a7015e 0x22c04985570bd6)))))))) (q (q (q (q (q (q (q (w 0x117c37280f90012 0x1b8226cc4d900ba 0xb8c19f4485890a 0x3e424286ed1752) (w 0x117c37284d90dc2 0x1daa19fc6ef00ba 0x7ec2e286970386 0xa2c14383f50c4a)) (q (w 0x173c33b8ba90ebe 0xe8c1d386ed0387 0x254a22fc7ef0e96 0xc3c376874102c2) (w 0x11143748af50856 0x1c22f842f086a 0x174372869d0cb6 0xe8c1d381c288bf))) (q (q (w 0x1d020e1c7ef0e96 0x1c2c1c9830f088e 0x196c3f78b57072e 0xc541d443a38d3a) (w 0xc5606285570856 0xe8c21784350dd2 0xe8e34e865b0012 0x10d437483150011)) (q (w 0x196c1d181c3085e 0xcfc02e86ed0d3a 0x4bc36741c388be 0x48c42683158dca) (w 0xe8e11d82490496 0x9e41d1877d0919 0x2a7c37484351752 0x24ec5d4445f894e)))) (q (q (q (w 0x9c40b0827909ae 0x196c27483a312a6 0x15fc0af44858d3a 0xc3c21584d988b2) (w 0x48c0b0817509ae 0x30c18a84a7153e 0x30c242457f815a 0x129c54f80ad08be)) (q (w 0x1a8222fc0090dda 0x10d45d482790c2a 0x9d2242c09b0dd2 0x2b405d83410afe) (w 0x15fc1d485568bd7 0x17ac13c82931752 0x13a434e865b090a 0x2ec18a84a7153e))) (q (q (w 0x1bb402e8123015a 0x70c19f805d08be 0x1ba4055848c88bf 0x92c1aa8120890b) (w 0x48c138823b0492 0x121418a80ad000e 0x1ba421a8ba904f2 0x121656e870a86ab)) (q (w 0xf5424282e30ca5 0x135c187842d072a 0x2b8c13a822f02c2 0x15fe05680c304f2) (w 0xc3c0f481df09ad 0x10bc257842b0a8a 0xd54061857f1752 0x1a7433b86490cb6))))) (q (q (q (q (w 0x2b427485cf0eee 0x11c01f80450dda 0x1d845d441df81f2 0x22c04985570dda) (w 0x117c0ef80090122 0x70e0e1833f00ba 0x6443ae82c909dd 0x173c308828d0dee)) (q (w 0x1bc40e186ee83bf 0xfb411f8aec8387 0x1d2c5b08653074e 0x3ec58c849b05da) (w 0x1844165848316f6 0x8fe3bb86490b9e 0x241a19fc09110cd 0xfb61cb83558ef6))) (q (q (w 0xf9c18483f71581 0x117e1ed895887ef 0x1fc226bc75b0e21 0x135c35182f103d2) (w 0x17ae4a386e68aff 0xc3c1c986138dda 0x1fbc1cb863b120e 0x194e37484350eee)) (q (w 0x1a3437288931501 0x10342e786110d3a 0x17450687ef072e 0x2832346c0070386) (w 0x194c346844515ea 0xfdc4fc4653800e 0x1d6c3bd85ea87ef 0x58457e81e68d1b)))) (q (q (q (w 0x1ddc31d868d0bd6 0x10d43f786ed072e 0x77c35e468d8dd2 0x11fc06186ed0dca) (w 0x1b6a0efc74b0902 0x8ec125811f0eb6 0xbc4162827904e2 0xc3c0f484d70d2e)) (q (w 0xe441c981e30086 0xfdc4a98afd02c2 0x11f4241839703be 0x1a34003874b0fde) (w 0x1bb2125c5cf0c22 0x254c18781610eb6 0x10bc2228af50856 0x17434680070496))) (q (q (w 0x1e24186424b8ca6 0x12e41f685ea8ca7 0x18ec37485cf0c9e 0xd8423d43ed8eee) (w 0x17842dc831d01fe 0x241c00a83390f7a 0x241ed807b1542 0x192431d86e907da)) (q (w 0x11fc25c824b0eee 0x173c32784b50902 0x1af43f9865287db 0x1a3444986e48d1b) (w 0x1a4c21389f91546 0x18441f68009018a 0xe5c0e1824b0d16 0x1742e7864f0972)))))) (q (q (q (q (q (w 0x1ba42dd861287db 0x10ac5ce85568d1b 0x10d422286e915ea 0x2da1f6c3ed085e) (w 0xe4c2f587111126 0x5419c87bd0baa 0x9745508907061e 0x1204004807b072e)) (q (w 0x1844345863b08fe 0x173c3bb874b0e9e 0x92c37484350386 0x111c3ad401580ba) (w 0x121203dc393061e 0x1c2c1ea835f0576 0x174266807b13f2 0x20143bb8649018a))) (q (q (w 0x1ee34d86690d3a 0xe44307899306cd 0xbc2223c39307e6 0x9e42888485907e) (w 0x2541d48afb02ea 0x111e062844713f2 0xe5c223807b0e21 0x242e7874f0c22)) (q (w 0xfb400a81c300ba 0xebc329407b8496 0x9e42bf43ed8616 0xc3c57d81610c1e) (w 0x10ac1f080950752 0x31403d842f0aae 0x92c02e80150012 0xd6c2dd40158386)))) (q (q (q (w 0x93412485a680f7 0x254468424b8476 0x11ec1af8718888f 0x1ba42dd83db0bd6) (w 0x18ec00a882301f2 0xfda288c7770c92 0x54411839103be 0x144402e874f072e)) (q (w 0x144616d85a683bf 0x28ec0f1815f0c36 0x1144a98a0d02ea 0x28dc1f3885d07f6) (w 0x1114540855707ee 0x41408084350dd2 0x77e0e1801503be 0xcd418383670d19))) (q (q (w 0x1ba22bfc7770c76 0xe4c3bb863b0c26 0x1d3c1cb80070afe 0x77c04580930aae) (w 0x121426b457f802a 0x9dc13c81610c1e 0x18441cb830f15f6 0x2440e185cf0e9e)) (q (w 0x22c216805d0aae 0x540ef80930afe 0x77e23186e6802b 0xcd2231c4350dd1) (w 0xef41c980710696 0x1bb44b886e6890b 0xc5402684850aff 0x70c09184a7153e))))) (q (q (q (q (w 0x1743748435002a 0xd1c50444858012 0x15fc1de8393066a 0x1ba405d809b086a) (w 0x12140568a9f062a 0x48c0e184a700ba 0x294c54f40bb802a 0xe8c1394485894e)) (q (w 0x1d405784850526 0x241fb804d077a 0xc542538a9f0246 0x1362057c0ad0186) (w 0x1a840778293053a 0xe8e04d80c30c2a 0x2a7c18a80bb015e 0x70c253805d015a))) (q (q (w 0x3ba057c0150246 0xcd41a3834b010e 0xef42d283930012 0x123421a857f0156) (w 0x2a7c05681230dd2 0xef442e4087894e 0x129c54f800907ee 0x30c19f80ad0186)) (q (w 0x17405780ad010e 0x2b7a043c0150386 0x2b7c37340af899a 0xef434d8669099a) (w 0xa1402681af00ea 0x84c37683150246 0x2ee253805d153e 0x118c2bf83bd0479)))) (q (q (q (w 0x2a7c09183a30dd2 0xc540568009094e 0x70c00a80870176 0x4b435640bb80ba) (w 0x2211ecb770da6 0x3ac03b433f9096 0x10b421387f30f1a 0xcd2075c21315f6)) (q (w 0xef41c98077005e 0x2b409186e90afe 0x3ac2538a9f0426 0x24404580930aae) (w 0x2b454f8213067e 0x48c253805d0176 0x560e18087002a 0x422043c3dd07ad))) (q (q (w 0x1c0412a808b818e 0x3ae21083928177 0x4262f287af02bd 0x1e0c19fc7a90985) (w 0x143401983588747 0xf5e22889848067 0x1e0c4c088650745 0x58413c875087bb)) (q (w 0xf9c04a83a904e2 0x112c21784e911c2 0x31400444638f06 0x95405d878b085a) (w 0x6cc37044858e02 0x169c0d782f703c6 0xe441ad837b0a3e 0x1a2c37c828d0dca))))))) (q (q (q (q (q (q (w 0x159432c87370cd2 0x12141878753119e 0x1c0442a8865098e 0x115435e844b085e) (w 0x1bb426684630f06 0x6cc160446384aa 0x135433085cd0c42 0x29e45d58161058a)) (q (w 0x121637086ed099a 0x16a428c86670a79 0xbdc0f18484891b 0x29f40a1823b05ea) (w 0x78c35544858f06 0x1b9414685c903d2 0x123429085a7090a 0x13a42d4835b0092))) (q (q (w 0x48c1d683bb072e 0xfec37684cd098a 0x1c0426188650846 0x2ec06280090f06) (w 0x118c21580c30d7a 0x1c041ca82550dde 0x1236127815e890b 0x169c0ba881d04e2)) (q (w 0xfec5ce83a90496 0x92e12a83e10842 0x2aac2b885110299 0x78c0ba81b702be) (w 0x240fb86e103ca 0x92c21380c50186 0x148433b854503d2 0xc3c46786570e6e)))) (q (q (q (w 0x9542d484cd090a 0xeec1cb86ed09d2 0x2ec38084c310ca 0x1e0c3778463098a) (w 0x95438083d70f52 0x114c1ee40bb8f06 0x1c041eb80bb0de2 0x194a05dc78304aa)) (q (w 0xee4229844b08a2 0x92c4c283a28497 0x95405d87830772 0xd2419940bb8e02) (w 0x9543e880ba8667 0xee438043a38e02 0x16421ebc3a30f06 0x9a6471876304d2))) (q (q (w 0xcac42a8ba30856 0x1c041d680bb07ae 0x2ee12a87830746 0x1b8a1d1c1490dc9) (w 0xe8c35e43d78176 0xf5c3c182830502 0x7406e80c88747 0x267c503842b0b22)) (q (w 0x1c0405d832b1746 0x2ee12a878308a6 0x233a1f0c24b0f05 0x1be434587370ef6) (w 0x1bb426683e10dde 0x10bc22583a3175a 0x1c0412a84c3098e 0x1e0c46486f10f06))))) (q (q (q (q (w 0x216c37043e184aa 0x1cdc0b0816b0cee 0x16a418788cf0cba 0x1bbc274839707ae) (w 0x118e38087830772 0x2ac1ea868304c5 0x8d4231842b0846 0x21543d183a307ae)) (q (w 0x1c043c18255075a 0x9543b186ed099a 0x1e0c1f083b90de2 0x2ec1ee43a38e02) (w 0xeb442a87a30746 0x9541f083b90766 0x1ba205dc7830e02 0xc843d443a3903e))) (q (q (w 0x1e0c3d480ba87af 0x174c38082550fa6 0x2ee38080bb0f06 0x9561c8800306cd) (w 0x257a1eec3290849 0x22c42d343e189f6 0x118e1a28422884b 0x173a242c94b0f51)) (q (w 0x1afc37e44d98176 0x155e05d87768a23 0x1aba2b8cb930dd5 0x4de38b870b026e) (w 0x1a422bfc2130f81 0x182c16045a586fe 0x172616289268b53 0x2b8a2e7c3c70991)))) (q (q (q (w 0x2ec3a645d38542 0x91615482448bd7 0x1c6a305c3c71165 0x1c4a307c70b0b62) (w 0x1e02309c7db0c56 0xc5437546158652 0x26c05e80ee862b 0x1b9c1ce86ee8c57)) (q (w 0x196614385be8caf 0x1c4a32ec1f505d5 0x17ea330c5b30b6e 0x1c6a2fdc64b0b9a) (w 0x1bba333c7170b5e 0x173a341c6f10b5a 0x1a3651685cf8296 0x1a4609186950ae1))) (q (q (w 0x1ea2349c621057d 0x34417846a188a2 0x1a5e05d86968d47 0x1b9435e81270d9d) (w 0x1ac622a84c88d57 0x230a35ac13b0569 0x1a7235fc3f907fe 0x16c4353469d8176)) (q (w 0x190e05d86428d4f 0x1b16367812b0d51 0x19ea36bc0bb1101 0x105237bc8c30d7e) (w 0x2ec25c44158176 0x12d605d84b48973 0x11da23cc0bb08f1 0x2ec23a44778176)))))) (q (q (q (q (q (w 0x12de05d84b688eb 0x1062259c0bb0965 0x2ec20d44198176 0x105e05d84168837) (w 0x1e1223dc0bb08f5 0x2ec1c646f98176 0x1c0605d874a871b 0x227238cc0bb10f1)) (q (w 0x2ec45c471b8176 0x160605d85808e3f 0x1a6a2d5c0bb0b55 0x2ec34f469b8176) (w 0xc7e05d831e8d3f 0x22da39bc0bb1265 0x2ec498473d8176 0x1f605d807c8e87))) (q (q (w 0x1d3a18ec0bb0639 0x2ec4eb47478176 0x1d3605d875a8e97 0x28c22aec0bb0ab9) (w 0x2ec0df474f8176 0x1d4605d87ee837f 0x1fea2fcc0bb0bf1 0x2ec58c47538176)) (q (w 0x1d7e05d8b328eb7 0x23da2bcc0bb0af1 0x2ec5b947618176 0x1dde05d884e8ed7) (w 0x4ca3bdc0bb1625 0x2ec5d441338176 0x1d7605d875c8efb 0x5202ec0bb00b9)))) (q (q (q (w 0x2ec5a540158176 0x135e05d84d68f03 0x2d5a0e1c0bb0385 0x2ec29d47838176) (w 0x1db605d876c8a77 0x240a05dc0bb047d 0xee42a9839106f6 0x1e1631d8418847f)) (q (w 0x105a1d1c3a30dc5 0x218c2634789913e 0xe440018a208f17 0x2c43c4478d91fe) (w 0x7860f086e08f87 0x18923e9c04d0231 0xac221ec43d0886 0xefc5bf47db84a6))) (q (q (w 0x1f063e086e08fdf 0x298c2c847f183d2 0xe1426447f9852a 0x8e611c8afa870b) (w 0x12da3fdc0c713b5 0x209a407c3990902 0x1c065481d8342 0x63c0ed48238006)) (q (w 0x212e29589e8907f 0x5ec27f829d0359 0x21362b688d8835b 0x213e47281cf1115) (w 0x5ca27bc19509ed 0x1ccc07b483f907e 0x244c02e485b8232 0x21de26c861090c7))))) (q (q (q (q (w 0x39e09080e700e1 0x1ea239ec1b30e79 0x26fc1864845908a 0x140c26f895d0336) (w 0xdde1bb83948337 0x1b8243cc3db0dad 0xf6c23d487d80be 0x227603386f09103)) (q (w 0x210a44fc7cf0f3d 0x1f843eac3b90faa 0x16342fe815e9147 0x299428288b38a56) (w 0xba416586d8916f 0x27fc1f942e98b6e 0x202c0af82950316 0x22dc1868995100e))) (q (q (w 0x227c41087d50342 0x220c2d3480b9146 0x153c2c3880b1096 0x68445b830d0a52) (w 0x228c44f88210faa 0x154c2828b1e9017 0x228c410880b0aaa 0x1c9c2da870e9017)) (q (w 0xf5c4d886618cc2 0x202c33088650986 0x28540ae8a7e87af 0x37443d82690562) (w 0x19843d1856d0b22 0x9a63098981174a 0x202e38886630df9 0xf5c13487d50f3d)))) (q (q (q (w 0x1c94331870287af 0x220c2db880a9107 0x62c0f286e11017 0x151c0af8807052a) (w 0xfe42d3852b0a92 0x16343ea85750a66 0x15b42c8827910f6 0x9a613488a3109a)) (q (w 0x1f5622985b70dd5 0x201e269830f0ecd 0x1f561eb87d50dc9 0x194a111c84b0445) (w 0xee42258451175a 0xf5c3ea87e10c26 0x1f5648f87a887af 0x1f8430988430772))) (q (q (w 0x184c3f088430b3e 0x228e57e85da913f 0x208445cc56d0b19 0x2bf40dd48d18a9a) (w 0x165a47bc1c511c3 0xeb454781a11306 0x1984114822d0766 0x227c0e288f711a2)) (q (w 0x21ec0e3815e838b 0x242c2d38591049e 0xeb4186856d0916 0x1d2a2cbc6610766) (w 0xf6c16580fb0b52 0x2d322d4c5b70db2 0x193c37e84b30542 0x1d2c3038641046a)))))))))) (q (q (q (q (w 0x133407d812d07b6 0x1c3c35687110da6 0x11f40d78af10b52 0x6ec0018aca8c0f) (w 0xe5c48d860690f7 0x21341eb871d076a 0x227c2cb83b91042 0x1c942db87108c0f)) (q (w 0x14ac0e385a691a3 0x2134303887b038f 0xf5c2cb88210ada 0x14a42ed4597913e) (w 0x228a2edc55315fa 0x176c33084c3091e 0x57a0e2c1c50b2e 0x5840f042a7854e))) (q (q (w 0x1d6416084d50366 0x126c32586470b9a 0x1b4c1ed84cd01f6 0x1e4417445978e1e) (w 0x1b840d98a050582 0x1b6409580fb03c6 0x27042cb85b70d66 0x164413c824f02be)) (q (w 0x7142a884e70a0e 0x213446883d70e3a 0xebc186856d1402 0xb141dc889f076a) (w 0xebc186856d1162 0x16a2160c89f076a 0x169c23e891b0366 0xebc186856d1162)))) (w 0x174c3b9076a 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(10,74961887142613322904313953),(11,59485062437019035034756677438475403335),(21,65289410570967669760229511),(25,337599989490933565040269309454190415839366),(40,58337054090517623562469515),(45,544755279439118145865691332752),(46,136352395354240),(51,16712081580),(61,1035945575932018763),(62,106692426361853992660893725),(65,16175136961),(67,3210107309380807507974),(69,118211393020039),(76,1013428126947156118),(83,544757697290793403921059741836),(86,105563317608481),(87,199018517487658),(93,4722875442958214365213),(104,1116992773347090489),(115,4462667441651496664702395689869452),(117,968389932321726615),(121,65289853522526062416937096),(128,1278107),(129,93698835389548385819475990),(132,869293695874433163),(133,123709890822301),(138,66801121396443998319747208),(146,85772108693537),(148,85772108308513),(153,869295341987176495),(155,8265069192107898028065),(167,11142698173774585741350),(170,596754806493123085232541761688),(171,869295345477476524),(182,31131758528153741401669642),(185,6125540256393235927987932551790632),(187,8523206506205483950226),(192,127005405601927),(194,8523364149785366216838),(195,119310837670039),(200,11806492703664101392409),(203,74961702814824861489430680),(205,9187518999532184109225),(212,131957033476281),(214,72846303851798961763590289),(216,8855504605810728960144),(218,199018181902347),(223,576496489652813853),(225,74962256289190918019350625),(226,7969925790529985052801),(227,1099010814994915499),(236,401447),(239,190229336784922),(240,96768433111086),(246,235851150450710),(248,8301994203254759858316),(251,131951059410991),(253,1842034374364004401),(270,1013424279059169433),(273,596749970162574255170960818320),(274,594274090083935937877033230476),(276,1080969475564880016),(277,126456722907200),(284,968375087236817043),(286,864776900026572833),(287,72846267147482891965497520),(289,4722803380417514962973),(290,869290946692645017),(293,8892366595151921602767),(298,114363102494855),(299,616568195125877223662843969680),(308,534855084593351913808546201729),(322,132502896590993),(324,9150598476591048949917),(327,869295345477476512),(332,1098999269116313773),(339,1121498023584923801),(343,1121523315305160857),(347,1116998273120706712),(349,13652220971491749609499),(352,596752388641483855976071299201),(358,8892344074405005230233),(359,1085491220019675289),(372,41377109964373257579861103339624734767),(386,36271058496239748084465688),(392,26297235985448724523532298),(394,123158188490785),(396,106114483200145),(397,8486331036855090684078),(398,846849518089030855946956030024),(399,827042477460455760500823244872),(403,127008090284233),(406,1035927981598785670),(408,1040449175492542598),(409,1049465170840576134),(415,123709555343560),(416,828762948898070675),(426,1540345435662254167),(427,1049431081818857606),(438,199018182058061),(443,13893157002),(446,111611974123661),(450,8892344074954157195424),(454,1504246261309063238),(465,117659959230487),(466,106114483224721),(468,116010759012502),(487,1008923428546789520),(488,8855450582408893153424),(489,1080987070167130256),(491,968387732224213121),(494,7969961829224621981831),(495,127005875380393),(496,9187564043225710379214),(502,9150670554527864299720),(505,11745411210),(507,8486470661086043586694),(522,1540279456911474758),(523,1540279456911474710),(524,1540279456911376406),(525,1540278906820018198),(530,75264635367607107359219900),(532,972895730300797011),(542,1837521980254421017),(543,508960089508675613),(547,116010826260627),(548,9187564032779745624237),(559,203416564064306),(561,972895731106586825),(564,1121523314298642585),(570,190221686292554),(571,190221686292506),(572,190221686226970),(573,190221015138330),(578,123709890945233),(579,1837521980522823709),(582,103916265373864),(588,16712081601),(589,190222021836829),(590,134702590951592),(591,12987052816778052313120),(592,441401147832811542),(593,111225344855148633803726895),(594,486445390511136847),(600,1085495067438227601),(601,12986944727638820388896),(602,12987084341976316444704),(603,12987084341976316379168),(604,12987084341976047943712),(619,8486367035408291201062),(620,3383424),(625,127556637737062),(631,36573880323514957748928556),(632,13208413748962376736809),(633,15053088161831360036940),(635,36271648864101102483046444),(636,891425031574052344718489354278),(644,1085495617529675945),(645,1121528812326559913),(648,9150449851754151936057),(649,1117024664486740134),(662,132505379938449),(669,316949224232501751111798423584),(683,3506304),(686,70376529608786),(688,229255959691314),(693,13726043988679308247090),(696,123155504037921),(700,576487143736950822),(702,126457662332999),(703,1085494516071653521),(704,576527280542253112),(715,37222278540427824493668056053827764284),(721,132506721951920),(722,132505983885488),(725,3539072),(732,213856219643910),(733,1035945575932575878),(734,216055242899462),(735,213308745809960),(736,83571004612695),(737,224851335921670),(738,224853617901608),(739,3449143),(740,1085473623806976061),(741,2810167),(742,3547451),(743,1013428676904624273),(745,1121514516997619865),(746,3186967),(750,216057524879400),(751,220455571390504),(752,3187015),(753,3186983),(754,106114953126063),(755,218258695880776),(757,576514084792041504),(758,3383599),(761,3481903),(762,3547439),(763,3383607),(764,544988887400448032),(765,190768623247386),(766,1103505066894467201),(768,3547447),(769,1121526065158389941),(770,3416379),(772,203417436479543),(773,1013428676904296593),(774,13208332681418425950255),(775,1117005970171502670),(777,136355549544577),(778,968386083560824967),(779,1121528812594897041),(780,3547457),(781,15906513073),(782,864776896872423488),(783,64685206127272410331078795),(784,1277979),(785,136901546647641),(786,224306009833544),(787,1504258906229702735),(788,132504104657056),(789,65289927079803932852248712),(790,2744631),(791,3481935),(792,3514703),(793,2892119),(795,3449175),(797,3514711),(799,172627352502319),(800,3383643),(801,544971292731113504),(802,3039579),(804,3514715),(806,11806492703664302719005),(808,3514721),(809,9150670554528199868616),(810,96718529974000387191210001),(811,131955220553809),(812,14315218372491477352488),(813,3449191),(814,96718788444595699669467183),(815,468430992270090319),(816,131956429291649),(817,4427723037477165260847),(819,1117015866715676750),(820,3416427),(822,3481963),(826,1085473624679514269),(828,2213861520664204460058),(829,69521204589671502350762184),(830,35062464555869065940647974),(831,522476937315541039),(832,130304208887976),(833,16644964481),(836,70374918864975),(838,8302007723951998378031),(839,127008023109834),(840,8265010643115799937057),(841,172633795035186),(842,869298093920878737),(843,576496490458251296),(844,26599578134329822517215302),(845,3408000),(846,3440768),(847,3473536),(848,123709890961623),(849,792356585258758943291015036960),(850,1396172513092231215),(851,9150512881256670699567),(853,105563586494497),(856,1013428127618302105),(858,614076596982460083579682824349),(863,8486497687635838484680),(866,85771571175457),(875,70374918864922),(889,58032867064539128332206126),(891,8486497688185728516296),(892,1020099166546597742856454406176),(893,98967926202513),(896,576514084792107040),(908,12987016787981636993041),(909,576491542320398358),(910,1008923977161121878),(911,4722911466257004249113),(913,1117015867252736089),(920,12322934001327489499206),(921,14832836817),(922,13893189833),(923,123624987840968476690931730),(924,183623811194950),(925,2941231),(926,70372100005914),(927,9150621011629736509529),(928,13208413754460270542886),(929,1504253408134668358),(930,119311441690777),(931,576514084523606048),(932,3088695),(933,190221686292509),(934,70375656964134),(935,436884901674221593),(936,544988887132012576),(937,70372771119151),(938,131951059804241),(939,3099395317540793450536),(940,3481959),(941,576514083986341917),(942,576527279736946744),(943,70375656996906),(944,70372771053594),(945,1117024664487125199),(946,127008023109782),(947,119311240388806),(948,113813212455110),(949,4464621008333423632416),(950,4722911480553876881456),(951,116562259992721),(952,11142297321521979711530),(953,13893156945),(954,11806425149669892284448),(955,508942496047685664),(956,1117024664486863023),(957,70372771160090),(958,4722911480553876947000),(959,8486331036855224877224),(960,4722659247634904252433),(961,4722875442959758254112),(962,1932092624492609558),(963,11437526296992653131814),(964,26599578134316626766872598),(965,8302025739450355032111),(966,8486497687085747134664),(967,132502896615594),(969,127558852468911),(970,1121523864993988761),(971,1085491219751624864),(972,12684861504),(973,1085473625417785504),(974,1085491219751575712),(975,15033958529),(976,2892123),(977,123709555335328),(978,13577312602188029632529),(979,123708950970521),(980,15101305032),(981,1013426478418354376),(982,199018853187631),(983,96768768712843),(984,869290946961080477),(985,106114617548960),(986,1040432131183337622),(987,1121530462063755417),(988,9150593972441799458873),(989,1687627),(990,213310893555784),(991,105561236906039),(992,127005875372078),(993,26599578134316626766872601),(994,132506252452049),(995,3416411),(996,2842967),(997,123709890895984),(998,16644571265),(999,1121528813467664568),(1000,127008023118031),(1001,66496823744058005491163275),(1002,8892393616749954203855),(1003,132505111232685),(1004,1117010363989803073),(1005,9039769388963176186008),(1006,16644833409),(1007,136355549806721),(1008,136354475802753),(1009,869296444452176025),(1010,2941271),(1011,132504104575136),(1012,127005875364010),(1013,3800425643785434251290),(1014,8855306450726129352848),(1015,1121528813870391501),(1016,127005874331694),(1017,118211795427475),(1018,9150670557827942449320),(1019,16443138194),(1020,1121515066753458342),(1021,972895730905047175),(1022,8855446081008020537488),(1023,3481969),(1024,96718788228417968880746513),(1025,11745411121),(1026,3449203),(1027,108206867697314228517789794),(1028,1116998273120780461),(1029,4665508864012638585246383411232815),(1030,7933032288087505436807),(1031,12987084341975443939360),(1032,65289669010057027776749704),(1033,8302003221998886633617),(1034,1918659564040838266886),(1035,869295344739156113),(1036,3416435),(1037,114363102257318),(1038,100617193644201),(1039,83568722632727),(1040,132505379938511),(1041,117657945956491),(1042,123155772473377),(1043,101167352111273),(1044,927847086018789423),(1045,136355885293748),(1046,7933045819780329840787),(1047,70428415458710187276583046),(1048,199018853031983),(1049,7121204408759574691976),(1050,132505044328583),(1051,10847144907794660253719),(1052,203965984227370),(1053,995414828620832968),(1054,1085497268072161425),(1055,6125540257300004097690147737665578),(1056,108208048433055081740124230),(1057,1085491220020134095),(1058,1040455223813472463),(1059,1013428127551529110),(1060,995413729243398294),(1061,132505111339181),(1062,1121528813870317781),(1063,1121528813870252205),(1064,9150670557827942711496),(1065,134704738697416),(1066,123709622509772),(1067,132502896558225),(1068,136904298930380),(1069,4239479217460481894408915371786376),(1070,114363102093451),(1071,9187577558973267247304),(1072,233653469265962),(1073,1044953873759264896),(1074,123709286916303),(1075,8486326530506415587462),(1076,106115020226720),(1077,132506252378321),(1078,123709555318944),(1079,136905573728361),(1080,106115221528736),(1081,123709823721632),(1082,3023163),(1083,2629760),(1084,70374918905882),(1085,1035945575932330155),(1086,11677589521),(1087,1013430876196315281),(1088,190221350682650),(1089,569520124632328682052036001839),(1090,1121520016703504534),(1091,8855450584058294812829),(1092,1630417428209745962),(1093,1121528813870252208),(1094,869298094524833945),(1095,123709622419609),(1096,132502963167313),(1097,7626978365443625745080110658355225),(1098,8892375597952793968813),(1099,1044962121573064870),(1100,13960339531),(1101,38689205310397982976507930),(1102,16174645368),(1103,1117011468736790657),(1104,13577312604388730871887),(1106,1121530462734844057),(1107,1035925232752582790),(1108,1013416029835616303),(1109,106115221397657),(1110,123708951240857),(1111,132506252337354),(1112,9187577559523492823249),(1113,5050916750045616599197423454453889),(1114,73752592536779443454320793),(1115,5050916746116017313070079928500353),(1116,136904768684245),(1117,118761685926023),(1118,436899747295928345),(1119,1013416031648391321),(1120,123709555277984),(1121,8486475169637500305608),(1122,100953792367942524675424320),(1123,75264635363109005894017224),(1124,1121520017039089872),(1125,8486331036855090659496),(1126,132507057422504),(1127,13208413754460270772294),(1128,1035951072483483750),(1129,136904701575337),(1130,136904701305001),(1131,1044962121505947848),(1132,1121530463808970968),(1133,13892198475),(1134,9187577558973266985127),(1135,869295345544462493),(1136,114363102232747),(1137,1040450275608510671),(1138,1121528814205984976),(1139,96718234826095207838384153),(1140,1121530462130938039),(1141,1040432681274515591),(1142,1085491220019650705),(1143,123708816728209),(1144,1085497267669303441),(1145,3247018815225405685786),(1146,596758433233301074223644999712),(1148,936836693155217457),(1150,136902151184556),(1152,8486466158589753491595),(1153,69521130771167260872106184),(1154,8486466158589753524424),(1155,188022394642502),(1156,203426093613138),(1157,131957301805227),(1158,134155184078957),(1159,1020120928945452853645913292880),(1160,72542670448848202592682128),(1161,1121523865061171383),(1163,128457260727661745998151750),(1164,15571148839),(1165,14832697501),(1166,4132561606655254822952),(1169,118761685942470),(1170,132506654941382),(1171,1085473625686147217),(1172,136904701567177),(1173,132506990485703),(1174,132506990485680),(1175,972895730301067417),(1179,106115557032093),(1180,968389381894381703),(1181,118207567044679),(1182,828762948831158441),(1183,15503794342),(1184,1040450275608019079),(1185,15200693613226860347424),(1186,106113677795424),(1187,1540287703315832911),(1188,1085491220020125856),(1189,14430118089),(1190,534854176828936409132123234440),(1191,1121502422705299632),(1192,1044962119358202024),(1193,100616455241874),(1194,238048025960486),(1195,136905572950073),(1197,136903762043084),(1198,136904701501641),(1199,1044962121707339982),(1200,136903761952921),(1201,1121523865061171353),(1203,136904768413877),(1204,111229698309274075916787783),(1205,1121520016703463627),(1206,12684951709),(1207,936828446482432033),(1208,576517383058546767),(1209,123708951314577),(1210,8892393620597372199057),(1211,6494033124652764766344),(1212,1080992019110232241),(1213,127558852731087),(1214,196819561537606),(1216,1121528264047395029),(1217,136905641001160),(1219,1013428677307007121),(1220,12953559208),(1221,106115221397649),(1222,1121502422705299616),(1223,121510599155912),(1224,8855486620551492485288),(1227,127557845844088),(1228,1117015867454570701),(1229,132505044304017),(1230,14564352146),(1232,1040449725315375251),(1233,9187577545775973195927),(1234,1117024664487141574),(1235,130306356682952),(1237,136903627759817),(1238,111225898316026437949849648),(1242,9150648031032504713396),(1243,1121526614914212056),(1244,106115221487776),(1246,136903694680245),(1248,1099008064873668765),(1249,136903694753973),(1250,136904298963161),(1251,136904298856608),(1252,1013428677642551441),(1253,8892375600151817486536),(1254,3394592753520155508761),(1255,136905372786886),(1256,1121520016837714127),(1257,9187582063123053093072),(1258,1121523863249158325),(1260,972895730300936330),(1262,1013430876330262673),(1263,106114214731921),(1264,106115020095641),(1265,106115020071065),(1267,8117414157133615882380),(1269,106115288629401),(1270,67707852753721205614714937),(1271,11745443879),(1272,85771571437601),(1273,1634898480936575074),(1274,9150670557827942441133),(1275,8597218681173656813736),(1276,8486470663288824971398),(1277,100617059123335),(1278,1040432681274695830),(1279,7933036814229268979851),(1280,9187577559522083479729),(1281,166029477404710),(1283,127008023109798),(1285,1121502422369714342),(1287,1013429227197423769),(1288,170428060852262),(1289,1085495068646342832),(1291,1360214646317252655),(1292,8302030247448095752349),(1293,199018853228586),(1294,199018853228591),(1295,1121520016837697696),(1297,824254949143756935),(1298,1035947225669755014),(1299,203417436610610),(1300,1121528814205796553),(1301,9664323631),(1302,13825605679),(1303,111225898279992691517685777),(1306,13825851536),(1308,279803768429039432424491483185),(1309,1117025214175502509),(1310,12416573609),(1312,8301958174457740894356),(1313,126456051818550),(1314,1121502421430018193),(1315,7969961829223346929810),(1316,1121520017038614681),(1317,123709286916241),(1318,12987016787981905813536),(1321,132503232192657),(1322,65289410570967669760229521),(1323,1121528814205984944),(1324,103915661418669),(1325,1117024664621293736),(1326,106115154485408),(1327,1085491220020134100),(1330,1121528814205788361),(1331,83571004678233),(1334,16443400371),(1335,1080981022584717456),(1337,8597218685024632193230),(1338,106115221553325),(1339,106115221545133),(1340,101167352152230),(1343,9003092095590183960748),(1345,1085491218744606873),(1346,132504104632497),(1347,1085491219281854511),(1348,132506252353583),(1349,1121502422503882920),(1350,128104917229737),(1351,15637799081),(1352,13893181578),(1353,1121520015226929305),(1354,896308694488260742),(1355,123154966519841),(1356,106114953126033),(1357,8302025744398761451680),(1358,1013428127618662560),(1359,123158188392481),(1360,188022394642454),(1361,14564319433),(1363,196819561537574),(1364,34156176172663297475444776),(1365,106115154485424),(1366,869295345209041068),(1367,15906463915),(1369,7674750854956036858001),(1370,1013430876934668495),(1371,824257699667894444),(1373,8892199939973194317999),(1375,162181455118376),(1377,74962293209700666021634215),(1378,9150670557824788332719),(1379,75264635363083714307678375),(1380,8486466158039460298886),(1382,75264635363083714307678358),(1383,7084252339176946802713),(1384,106113677393936),(1385,869283246352506959),(1387,1121530463808970936),(1388,869295894427861149),(1389,869293696008708268),(1391,199018181943338),(1392,1117027412192166038),(1396,1121502422705234089),(1397,113643749955257346237980728),(1399,8006783227888810475654),(1401,136903225057464),(1402,118209782145048),(1403,229255959822386),(1404,1121528813467697312),(1406,114363102224523),(1407,1612355194636263462),(1409,170428060852246),(1410,8486430115490425069607),(1411,9187564043223361241256),(1413,828762948898177171),(1414,8486322025807343845510),(1416,123709823328401),(1418,9003024538845316522144),(1419,13872496542763753201720),(1421,9187491980133442781341),(1422,1121520016233332893),(1424,1121531013564604623),(1425,1013430876330533009),(1427,136901614297260),(1428,75264487744095128357609640),(1429,1639371844329496620),(1430,1085494517279621265),(1431,15054209561986395963442),(1432,61479228949250066864866669330652528679),(1434,103916131229862),(1435,100617059352599),(1437,1121520017038999712),(1438,123709890896017),(1439,66497856833787026402869393),(1440,869293695404605585),(1442,9150404801458388541468),(1443,11812519982),(1444,1121528813870096557),(1447,1121528812259319953),(1448,136903694655641),(1450,8560329681782592356519),(1454,1121528813870317752),(1455,7674768860558251925640),(1458,1269895),(1459,66498483964537087903039633),(1460,136903694917816),(1461,584374197137547170308611612812),(1463,55617266144289887205113992),(1464,8117382631936224346265),(1466,7674566196924947456136),(1468,113643491624268673533354039),(1470,203416228519991),(1472,98967926169768),(1473,1612345848115945519),(1475,1085497266461581488),(1476,10469777501),(1477,132504104665261),(1478,83569393803297),(1479,103915392925853),(1480,136903694672053),(1482,1085473625350676640),(1483,103916198355110),(1484,869295894763380881),(1487,127006546518185),(1489,1103508916796055759),(1490,1040450275608486038),(1494,1040450825364340943)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2387277,get4 s2387277 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2387277 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x190421b864f0965 0xf6c096874b0d82 0x1ab438786d30542 0x78c37082e91016) (w 0x22c42d3847d1236 0x2804160859104f2 0xe5c29981c50aea 0x21342b683d70e3a)) (q (w 0xee41da83af061a 0x1414482412d913e 0x154c44585550a52 0xb06425848c838b) (w 0x15242c3878d0b4d 0xba60e2850509f6 0xb0417488b30a9d 0x227c096850b07ae))) (q (q (w 0x299428289b6891b 0x227c24688430f52 0x6cc50d88d0891b 0x16a62a485948967) (w 0x9f413d891d0cfd 0x2df22edc5b70e06 0x176c37e84cd1072 0x1b843bf880b0366)) (q (w 0x15bc0af81bd040e 0x1c7446885910aca 0xd9c1b483790986 0xe44283835b1202) (w 0x16a453288e50a9e 0x14cc09681c5091a 0x4b644f857507ae 0x1b9409685b50ddd)))) (q (q (q (w 0x12e57e804a825b 0xb063f0850b0581 0x1f821bccaa30259 0x16dc379448d915e) (w 0x2c1c50881d50e06 0x133c2ba8533052a 0x2d242d3450b84f2 0x1804285815f0a56)) (q (w 0x137c48381610c7a 0x2b5c4e7830f0336 0xf5c38e842f09f6 0x208420083af0e66) (w 0x9fc381419b825a 0x1b843bf880b0a17 0x165c2db86c703c6 0x72c2a884e70b16))) (q (q (w 0x71c2d389c1058a 0xde40ae81590a56 0xf5c38e85750a66 0x16a6468812d0802) (w 0x1b84465850b1105 0x165c2db86c703c6 0xb1412482db10f6 0x151c2a6815f0b4e)) (q (w 0x14cc2c784e70a0e 0x142e468871d0aea 0x93c0af81a10b45 0x1b84593880a8b2f) (w 0x169c2a5887b03c6 0x142c13c858b0b2e 0x1ccc2ba85330b52 0x208420083af12c2))))) (q (q (q (q (w 0x4b445783910336 0x1982246c48d07ae 0xde422e83910f56 0x1234309812d0cc2) (w 0x141c11185a6891b 0x14a40e2854f0b0a 0x88e09683d7075e 0x184c1f683b91205)) (q (w 0x259c0af45078fc2 0xde41eb85068a17 0x2e3c0a64507891a 0x141c0e28207041a) (w 0x153c2c285a707ae 0xde44c784670446 0x4b442c837b138e 0x16d4377848d0a0e))) (q (q (w 0x4b422e87ab0dca 0x5363cf850706f2 0x47c1ed862111e5 0x100c1878ad70582) (w 0xc341c980470802 0x263c294837d06ce 0x1c740cd88e5109e 0x10bc1eb87e10cc2)) (q (w 0x12341ad8379025a 0x3ec479419b829a 0x16d4372422387b6 0x21643f783798dde) (w 0x1f340a6812d06f7 0xdec261412d8336 0xef41dd8660829b 0x1f64386419b825a)))) (q (q (q (w 0xa5413c880a86f7 0x57c2ba88e50b22 0x84c37087d50fc2 0x154c2a781a50432) (w 0x66c096859f0b36 0x169a1bec3790a66 0x57c2fe85910582 0x1f845a785530432)) (q (w 0x4b40cd837d0986 0x9a420542c186f2 0x16342c882e904a2 0x16842cc815f061a) (w 0x22dc160852b0a52 0xdf426187e1169e 0x9a61bc819b025a 0x259c4a8866d0965))) (q (q (w 0x84c2a486390dc2 0xc3c38e81c5120e 0x14a40af839312b6 0x10bc0cd85210a56) (w 0x4b43f08b4f04d2 0x95451241c586f2 0x201a12ac39312b6 0xc2c444866b0cb6)) (q (w 0x1b8426681b304aa 0x239410984e711a2 0x1f840e285530a9e 0x9a41bc819b025a) (w 0xd9c03383ec838b 0x8fc1c882191202 0xde41348aa30496 0x4b609681c50336)))))) (q (q (q (q (q (w 0x714096814d0f99 0x9a4551883b0336 0x245c31c412d8336 0xc5c25289470a42) (w 0x8d433e414d899a 0x180c0af419b82d6 0x2b7c4f981e4838b 0x8fe26681e3035e)) (q (w 0x1e7c09688590c1d 0x16c442c872c84d3 0x9a2160c79f0e22 0x8fe3cf83bf047e) (w 0x1b34174c2350f85 0xdf62d880d10e12 0x1bf4360851105d1 0xc3c2728ac306fa))) (q (q (w 0x223c37483db0d32 0xb0427d835f10aa 0x15442738269047e 0x1e7c1df8397085e) (w 0x1a6418b82c0847f 0x1ba41ed835f12be 0x10bc096860f10aa 0x7143cf83bf072e)) (q (w 0x8fc2a68207041a 0x21620e2c79f0976 0x257a106c79f077e 0x71442a8547025a) (w 0xdea11fc79f077e 0x215411f82c1094a 0x7142908269041a 0x7163cf83bf085e)))) (q (q (q (w 0x4b422e86a71051 0x1e7c0e286e10796 0x714435879e838b 0x1b0405886fc838b) (w 0x8fe0688510841b 0x9a63cf88590f99 0x2ac26a87e51541 0x92459a827102c2)) (q (w 0x9fc11a87888583 0x133416086ff0162 0x53438586c307b6 0x212c376815f025a) (w 0x6942c2858b0b4e 0x14a42a9854f09ce 0x1ba413483e1091e 0x4b43e6845308ce))) (q (q (w 0xde40e2879f085e 0x53611a8678825b 0x71624981410989 0x1632134c58714f1) (w 0x29cc2c642c18b36 0xdee3ce88c085d3 0x23921bec67b07c5 0x14ac51443d790d6)) (q (w 0xde425f889d0f52 0x27da1f0c7cd0aea 0x15b442688b9038e 0x15d444e830d02b2) (w 0x2a2437083c5077e 0x1f3409683e10986 0x1f2c26241c786f2 0x14cc09681c70992))))) (q (q (q (q (w 0x185a096c79f06f2 0x71e29589c10ada 0x285a1bcc84d07ad 0x1bd440086110bda) (w 0x1abc09b81e9040e 0x14ac30b837914ae 0x2134096870b02be 0x23642b788d309f6)) (q (w 0xc3209bcb5d04f2 0x2084472852912ba 0x250a09bc84d026e 0x16642c6437989b2) (w 0x8d438243bf8a9e 0x25f437643c5899a 0x1a7432d8393061e 0xefe1df84e7025a))) (q (q (w 0xefa1ebc3db0835 0x17ac3874137826e 0xbb21dfca9f025a 0x4b41df83e190ee) (w 0xee41cb82c5153e 0x20821dfc137077a 0x4dc1df827916d2 0x1c3c32686d8877f)) (q (w 0x9e42f583e3825a 0x20842b6859110ee 0xee454f8397025a 0x15b421243ed877a) (w 0xfb41da88211236 0x2e221dac137077e 0x15d444e86eb05ba 0x11f459084250772)))) (q (q (q (w 0x1a7209bc137076a 0x1b9a1dac55f100a 0x136433b43bf826e 0xd1426e43ed8a8a) (w 0x694286440b91ae 0x106e0fa8378834b 0x1a7a212c5610d35 0x944b7448d90c2)) (q (w 0x2a0c08582ce894b 0x12ce27f8554859f 0x2a227fc09b0231 0x10fc37740a9880e) (w 0x101e36786e70dd6 0x165221fc24f13a9 0x1a7a283c58d0fb6 0xeac25b450d8cda))) (q (q (w 0x1ea4232860a8757 0x106a2a5cb110a23 0xe7425c441b8b6a 0x165e27387a48ac3) (w 0x284a2d1c48308f1 0x13f63d4848b09fa 0x13e2167c13d059d 0x18c42ab425f84be)) (q (w 0x16a6141858089f3 0x11ea246c35f0919 0x16c637383db06be 0x10c621884330c49) (w 0x224a2dac4f90c4d 0x2e022edc6110d16 0x18cc55045ed8342 0x168a2fec4370972))))))) (q (q (q (q (q (q (w 0xb2c3b045a381f6 0x4b434b460781f6 0x182e16f812b0596 0xc5c307c7850aad) (w 0x7e40fe86588c27 0x263a0fcc2ef05da 0x7f61c88393068e 0x1a6a1a3c8710259)) (q (w 0x7242d34617825a 0x18e60fe89868c4f 0x131a286c50d0a3d 0xde4372464183fa) (w 0x263c4ee4647825a 0x192e4b9898708ca 0x19660ac852b0fe9 0x198613c82fd0f71))) (q (q (w 0x2c0a335c1f503b5 0x10e405884190b96 0x190632087968cf3 0xf3233dc13914a9) (w 0x4f426343cd910e 0x9c038467d8926 0x19fe0a28078804f 0x1a6622988a50195)) (q (w 0x1baa1dac4cd0769 0x16cc37546a78266 0x28bc35446ad8dde 0x52c51a46af8dde) (w 0x2b605686ea8de7 0x2cea37ac4cd0e49 0x1c2608588ef0282 0x260238eca1f0f45)))) (q (q (q (w 0xd9a3b0c86513a2 0x13043fe4785891e 0x4b42ab47898726 0x1e461fd83e68f1b) (w 0x2da23cbc99d0b22 0x1a642c8479d88ba 0x48c0378a9e8d33 0x133457b86168f3f)) (q (w 0x85418147ab8dda 0x199e24c86668f73 0x52c3e1c20f0605 0x106605884188f97) (w 0x16523e6ca8f0a1d 0x2bbc3c447d590b2 0x29dc0af40df81be 0x9c45668175049a))) (q (q (w 0x1f6602e829b04ea 0x1f6e02e829b14ed 0x5d4563856f02bd 0x1f6e3ed805d0536) (w 0xd4c3f0c4e50a1d 0x1fe412681870b1e 0x282c14d82090bca 0x2e5c17e47e580ba)) (q (w 0x17414d87db0fca 0x167456347db8fb2 0x17414d82fd172e 0x1e2400f80de8fcb) (w 0x2344c687f901bf 0xa6c5058b9714f2 0x15bc2f247ef80ba 0x17414d87ef158e))))) (q (q (q (q (w 0x1f643ed87e5041e 0x1da63b483948bcb 0x23a42c784db0f11 0x1ba23ecc05d0536) (w 0x1e245d6830f0c1e 0x183e055842f0802 0x136433b85450ddd 0x136c1c983970f13)) (q (w 0x1f64307886309ce 0x57c0e58215131a 0xa6c0f4831b0332 0x29d2135c26b00ba) (w 0x5ec0af805d0536 0x167446e431b84d6 0x9ac17e831b0c1f 0x2442135c05d0536))) (q (q (w 0x17414d82570fb2 0xe5c1f6425782b6 0x7a427384db0726 0x1744c68869087e) (w 0x2c8a18dc133128a 0x1c9c0a583bb0c72 0x56c0c482570636 0x74370813304d6)) (q (w 0x95e0e5815e8313 0x29e2135c8170606 0x7c3b3431b8536 0x1fdc474869908ba) (w 0x282c046829b0d4e 0x626370818900ba 0x280c2f786050c7d 0xb644c647d983ee)))) (q (q (q (w 0x17cc34f47db8286 0xb144a781e91406 0x8bc0b086e10fb2 0xa6c0c4827504e2) (w 0x29740af418980ba 0x52c40b83a50fb3 0x95a0c4c1890fcb 0x263418188170492)) (q (w 0x62437542498536 0x4620c4c6e10266 0x624373425781f2 0x9ac4c641898bca) (w 0x292135c29b14ba 0x26f412d8403010a 0x183a042c56f05a6 0xbf416b815f02f6))) (q (q (w 0x9ac0a280851532 0xa6c50582711316 0x2963f287de810b 0x96e16b8215129d) (w 0x92437785b315a1 0x62403280a5010a 0x5ec30782fc810b 0x56c53c82970332)) (q (w 0x5ee0c48683052e 0x6660a188df0511 0x65a124c62703c5 0x20ac58a84bb0d42) (w 0xc043d187a714ba 0x17963418188832f 0x2b345638b0b01bd 0x1fb452e856f137a)))))) (q (q (q (q (q (w 0x1ccc1c740df8536 0xe3e2c285a7131e 0x15b4307c7690619 0x29e426d838f11d2) (w 0xe3e4ae829b0fda 0xb0c374855b0829 0x18dc0d9851f0c42 0x17c41ad86050cd2)) (q (w 0x274450183890bde 0xc34375842f0fb6 0x13742cd856d061e 0xe3c2c7891312f6) (w 0x253c0f481b1039a 0x5844ae815f05ae 0x1fb43708a790efe 0x2143708a2d0536))) (q (q (w 0x1bbc2d985e502f6 0x61c3f041898312 0x26f45668ac706a6 0x57c1c7c56f12ce) (w 0x29e226dc29b14ee 0x37e14d817f01be 0x136c06f8b2902bd 0x5ec042818914ee)) (q (w 0xe4a042c5e50536 0x190206fc0cb083e 0x1f7402e417b8772 0x136e04284990313) (w 0xa441dc88cd0aa5 0xbcc0cb4291852e 0x65e24c829105f2 0x9c411c80c701bd)))) (q (q (q (w 0x1004415824d08da 0xbdc04185490b4e 0x16842a940df8932 0x1ea442180df05fa) (w 0x5ec0cb83b9115a 0x18842fd847881bf 0x9b4117839106b6 0x32e1dc86e10196)) (q (w 0x229c06580071521 0xc8c19283210aaa 0x210c23e83930692 0x22b40cb80df1546) (w 0x126426d83b90332 0x18a437980cb810a 0x199c09940df810a 0x1b8406580df0e2e))) (q (q (w 0x29dc55640cb810a 0x2aec04280cb0422 0x21604280cb0422 0x32e388845f0e19) (w 0x37e09683b50e21 0x12d2099c5091425 0xa741364197886a 0x4da0bcc0bf02f2)) (q (w 0xbea0ccc38b12b6 0x1b92126c21b0552 0x12641df426d8d8a 0x296052812c84e3) (w 0xd02126c1450499 0x87c0d642918526 0xa5e2d983aa835b 0x5214ec5b30ac1))))) (q (q (q (q (w 0xc1c30a40158b5e 0xbde22e88b885e7 0x1afa191c1470c95 0x25421343418612) (w 0xeae1418678812b 0xf321dac5ad0ed9 0x16dc29d43bf8612 0xa260a18288879b)) (q (w 0xbba05dc12f0175 0x52177c2df025a 0x16b43be40158aea 0x117609684d68803) (w 0x2ca2046c08d0129 0x16cc3c14095852a 0xefe18583be88db 0x1b8a05dc5b70175))) (q (q (w 0x269c1c844b58f7e 0x50c26244d78e6a 0x1ae42d686b689b7 0x147e108887c8a13) (w 0x2b4418685290aa6 0xd4c2608085094e 0x21f2260c1890106 0x1bb418784e502fe)) (q (w 0x112c37487eb0446 0x129c568842f0982 0x1b3c07d808506be 0x1b82111c1890286) (w 0x151c2a6805f158a 0x21404182230986 0x88e0c484a715a2 0x129c568851f0109)))) (q (q (q (w 0x4cc3fa44c18312 0x13f4247848b0b3e 0x4ce0c482230982 0x4ce099868300b9) (w 0x1d443481d102bd 0x205c1e58221124e 0x2960998189014a 0x1f9c0998b950fb1)) (q (w 0xa3c37041898266 0x624284805f14ba 0x1740998085014a 0x17414d893c80bb) (w 0x5d437040a582b6 0x2974052815e8267 0x2aac18d41758606 0x28ac370418980ba))) (q (q (w 0xa6c0428a7704b6 0x28b409941d180ba 0xe2c0a581890267 0x1392111c0a5010a) (w 0xe3c3704187830e 0x52c1118a2d02be 0x17414d80850716 0x5d20e8c1d10dd6)) (q (w 0x7441a3805d0536 0x5d62d9805d0536 0x17414d8a7702ad 0x5d60ba86ee82af) (w 0x56c4de81870129 0xa6c13a80850716 0x4cc0af418780ba 0x2aac16b814b0312)))))))) (q (q (q (q (q (q (q (w 0x17414d894f0606 0x1dfa099c0850716 0x29404a815f14ee 0x4cc0c4c05d0536) (w 0x21445486e08267 0x2141358910810b 0x216052805d0536 0x29dc0bf818702bd)) (q (w 0xa6c0528085030f 0x57a042c13300ba 0x253c55582d7173e 0x21602e8133010a) (w 0x5d4099c6a70dc1 0x55e5558157010a 0x29402e829b030d 0x5d409981570312))) (q (q (w 0x17602e8499010a 0x1aaa042c3db0849 0x482052c1230236 0x4060828101007e) (w 0x1bc2099c13b0f61 0x82451a4157896a 0x1bbc10086a882eb 0x18aa0c4c6e5030f)) (q (w 0x40408d41d18e8a 0x80618b84148203 0x15c4111c9e31049 0x9ae1dc8afc84b7) (w 0x272a018c0311299 0x1aca147c3ff0e66 0x8f436c870f0256 0x1af414686f0847b)))) (q (q (q (w 0x1b3c16586928537 0xe8c21c86128637 0xf1c38443478dd2 0x944bb438f963a) (w 0xd1e1a386bc882b 0xefe52583cb077d 0x124c0e2887310a5 0x21541dd83be8983)) (q (w 0x169a1dfc8ef153a 0x167c2a744fd93a6 0x1aac23389868a13 0x214228fc1230d8a) (w 0xa84452453b8a42 0x156e3d381248a93 0x124c2ad83bb0c71 0x1ea45258ab28ac3))) (q (q (w 0x1bc22d6c2050916 0x1f2c47e8683068e 0x124c2a586ab00ba 0x123c2458a4b153a) (w 0x1aaa2b0c5610dce 0x1bb42b087b30b5a 0xb4c45f45618926 0x9b43d9824502be)) (q (w 0x15862498561024a 0xaa444780310f51 0x123c245849302b6 0x124c2ad8a348063) (w 0x1534287455b8ac2 0x80c51a4561869e 0x16b626184c500da 0x4b437281bf0d9d))))) (q (q (q (q (w 0x16de09181e90b67 0x15842ca82790c8d 0x9a43c945e583d2 0x15cc0ac85e502fe) (w 0x9a6114815d0616 0x9a428384e70f11 0x5640f485b7027a 0xc2c2b98123072e)) (q (w 0x9a6036812d02ba 0x1a7c1bc862f1189 0x9a426245078dd2 0x72c0e784c30b4e) (w 0x9a626183ad0b5a 0x5641a7898314b5 0x1a8c1d18102875b 0x16ca081c12d047e))) (q (q (w 0x48c08185ad827a 0x4b42d586190c02 0x254447181610406 0xfec0ac81e909be) (w 0x169c13483ad05ee 0x130c262806d14de 0x1bb2081c1cb039e 0x1bbc37885b3876a)) (q (w 0xbdc1cb81e90206 0x130c2d38269075a 0xac2081c1cb039e 0x15cc3ea82f90b5a) (w 0x5640ae81e90206 0x9a41d684c50246 0x72c0e785a70986 0x252c13c85068207)))) (q (q (q (w 0x15cc18688650faa 0xac6096839702ba 0x1c4c3888aeb0e29 0x4b426c868b06f2) (w 0x1c444d687148a0f 0x2aa22d6c12d0e26 0x15142a184ed09d6 0x1b7409e86ca89d7)) (q (w 0x1adc397860b051a 0x171429184f289db 0x150c27581950e5a 0x1a5c12084ed0a8a) (w 0x1a7c3ff85070b5a 0x1e4c15883eb05ee 0x40c02e812d0452 0x6f40f48269075a))) (q (q (w 0x48c1cb85a70aca 0x73c26184c500da 0xee451a41038396 0x13140368103040e) (w 0x140418641038986 0x8a6081848f0916 0x1bb2134c3930dcd 0x158427382690cbe)) (q (w 0x11f411487a90692 0x1ba2114c10302b2 0x1ea41a482291246 0x40c16081030916) (w 0x132409186468453 0x30c21587a9068a 0x9a613c82b71012 0x9a417c84850991)))))) (q (q (q (q (q (w 0x9a6114810303d2 0x6941ac80190065 0x28d43e88321108e 0x80c10a81590f52) (w 0x85c17f8149097e 0x72c081822904d2 0x132424985b68033 0x40c00c87a91296)) (q (w 0x3d412880ee8033 0x40e21c85da8067 0x6962d8864508bd 0x1462134c57d07ad) (w 0x4b41af869f0cda 0x1c8422f872a8563 0xb062e086f0856f 0x23aa00bc01709a5))) (q (q (w 0x1f243a542f78542 0x1ca217cc3db1542 0x4bc36686b90a96 0x1462095c1270256) (w 0x13521a4c36b06e6 0x2b3a0c7c195031e 0x4bc3604195917a 0x18721acc6bb0d8e)) (q (w 0x1b620cac195026a 0xd640ca870f024e 0xd6621a8746832b 0xd5a1b5c1b30ee1) (w 0xd9c1ca41ab8356 0x8400f895286af 0x1bb2010c00906ee 0x7d42d9437388be)))) (q (q (q (w 0x27ea1d6c6ef0de2 0x1401043d78006 0x18ec20b40218006 0x13560028a22890b) (w 0x2dba275c3b90ec1 0xc9423542938526 0x48c40984c8864b 0xc54355845504da)) (q (w 0xd94027804a88d7 0x2fc26a404b90ba 0x131c50784c4809f 0x25ec2a6839289db) (w 0x114c26444f38656 0x118e23188c28a0f 0x11d2195c32b0c1d 0x5041df45618f42))) (q (q (w 0x7c402a8a7e877f 0x131c4778a4b0982 0x21fc42c41f18926 0xe6c31244c1898a) (w 0x10f4380874708fe 0xe6e2ab8651101e 0xf321c2c385098d 0xa0c132443d888a)) (q (w 0x106621c84188b5b 0x155221cc14909d9 0x91c3da45558816 0x4be097875a848f) (w 0x16ce1ca804906ed 0x16de0be817f0029 0x52410e45c183ca 0x8cc1ec8562843b))))) (q (q (q (q (w 0x19bc33885b90bce 0x64c29c8527123a 0xcf401d80110382 0x1a7c3ac8aa70af2) (w 0x14341b7869b1032 0x13e439c403b899a 0x8ce24984c48383 0x1ea219ec3e7148d)) (q (w 0x103c23b436f8b9e 0x12b423c43d98956 0x12043de4477871a 0x7d41b5447988fe) (w 0x12b65c686c68903 0x13e637887510dd5 0x252225cc5af0971 0xb32293c37b0d42))) (q (q (w 0xb36541837b0f52 0x176229cc3530a11 0x1cec5c145af8bee 0x173e43785b98ee2) (w 0x176624785290b4d 0x24aa2edca6d084d 0x17963d483930b3e 0x179e096868d0f51)) (q (w 0x17942f383530105 0x17963e2812d0f52 0x4b22f3c0830259 0x17c62f28a870f16) (w 0xd4c125844b0655 0xeac35e424b9086 0xe4c18786e30de2 0x1ba4096849900ba)))) (q (q (q (w 0x17c445683b90496 0x92e09685e50bce 0x5645c586b50fcd 0xeae24c805d02ba) (w 0x92c09684990fb9 0xbf40a482b48497 0x1796096805d0602 0x28b20efc62103bd)) (q (w 0x15942e745e78e3a 0x14d4331819b04f2 0x16e42f786690a36 0x66e2ba8771099a) (w 0x1ab229acb5509bd 0x12f42d345b98496 0x8a42c5858505fe 0x14d428181b1044e))) (q (q (w 0x1bb2113c12d00ba 0x89c0f481b30336 0x89e0ea824b0b72 0x85410d8a8b05fd) (w 0x4b42dc82270296 0xb0c43a8540842b 0x130c07d8521072e 0x6cc37787a90b4e)) (q (w 0x254427382350496 0x7dc096805d03aa 0x14042c585870d9e 0x92c0ea805d12a2) (w 0x66a113c12d0556 0x92c0d986ed03ee 0x52c17e82270337 0x4b410a83010286))))))) (q (q (q (q (q (q (w 0x2cf426041f78b72 0x1b8a0a5c14b138e 0x7de096805d03ee 0x856096805d0dc5) (w 0x140c113c59d0b1d 0xb5c17a815f0336 0x85409681f705a6 0x4b20cdc5b90bce)) (q (w 0x1a0c2dc819b0296 0xf2c1c2419b8496 0x28f42f241f78442 0x4b40cd86e105fa) (w 0xe8c0f642158fba 0x284442a85ff0dd2 0x151c261842f0dc6 0x58434185d90106))) (q (q (w 0x85412985a703ca 0x52417e827900ba 0x4b40cd86e10602 0x167c2a942158fba) (w 0x8540968301097e 0x1a0a10ac6830fba 0x66c37082150422 0x15b455a4215825a)) (q (w 0x26442c6424b8b36 0x12f425f88450f0a 0x2ba40db86810b4e 0x1b8409682150932) (w 0x126435642538336 0x1ba217ac12d042a 0x2c340d28005067a 0x66c370805d0dda)))) (q (q (q (w 0x18b439c41a5825a 0x13740b0830f1422 0x1b9c1cb81a509be 0x161c2cd824b0986) (w 0x8545498ae90ada 0x1b8c11a82790406 0x50c53b862100ba 0x4b40cd86e10f66)) (q (w 0x1ea4124424b85ea 0x66c37082030a02 0x92c2c682f5025a 0x94c0d24249842a) (w 0x92c12481e31302 0x854549849915d2 0x1b8c11a820302ba 0x1ecc0a1862100ba))) (q (q (w 0xbd4096819b0dc2 0x162425e8298834b 0x1ecc53b81a510b2 0x8540cd86e1025a) (w 0x145c44041a585ea 0x18d42e687c70586 0x8d455084a10c7a 0x114c31086e90746)) (q (w 0xbfc4e18143085e 0x17447e86e302be 0x85417a8a9315d2 0x694096819b0dc2) (w 0x66c56d86e0834b 0x4b40d282d305ae 0x4b44c481a4842b 0x69454682268493))))) (q (q (q (q (w 0x1b8410a82490556 0x20a0d2c12d0336 0x9240cd86e1151a 0x694341812d042a) (w 0x18040cdc5ab025b 0x1b940c38646834b 0x1aaa10ac157030f 0x92618a826d0a96)) (q (w 0x92e54187a91621 0x83605884ad0419 0xfb2129c12d0cb9 0x4c435e4299825a) (w 0x299c37841318d52 0xbc609682f08587 0x160a175c12d05d5 0x4b42a142f5825a))) (q (q (w 0xcf6096853c85fb 0x12da1f6c12d0a7d 0x4b417644a1825a 0x12b6096854485db) (w 0x1c6a25bc12d0e01 0x4b438f44bd825a 0x1306096889a897f 0x160226cc12d09b1)) (q (w 0x4b434e4517825a 0x14f6096869a8a6b 0x1a7a29fc12d0aad 0x4b43444541825a) (w 0x151609689708a87 0x64203ec12d00f9 0x4b43a34191825a 0x1606096874c8aaf)))) (q (q (q (w 0x6fa2aec12d0ab9 0x4b42f541bf825a 0x161e09687528b07 0x1d6a2c6c12d0d2d) (w 0x4b43af459b825a 0x15e609685788b3b 0x90a2d5c12d0ef5 0x4b43ae4243825a)) (q (w 0x173e09687808b73 0x1b5a0e1c12d0385 0x4b443c45d9825a 0xde609683788bcb) (w 0x17f22f3c12d0c99 0x4b40fc45eb825a 0x17be096861283f3 0x1232286c12d0a19))) (q (q (w 0x4b42da448d825a 0x65e09681968b6b 0x10922f8c12d0d5d 0x4b43034425825a) (w 0xf8609683e08bef 0x1cf21a3c12d068d 0x4b42d445fb825a 0x21609680848b53)) (q (w 0x4ba1cdc12d0735 0x4b41ac412f825a 0xee096803a86b3 0x1bba096c12d0381) (w 0x1b9436786eb0176 0x30c22d85da8383 0x174e15087b70ba6 0xf9a2edc2cb07c1)))))) (q (q (q (q (q (w 0x10bc2c943d187a2 0x6960d28a108b27 0x12f2068c0d106f1 0x123437f45fd846a) (w 0x186c4ff46078d1e 0x62c24681e50dfe 0xc290815b0c0e 0x22bc24187028317)) (q (w 0x1ba424686ff0bca 0x148436880fb0316 0x12361be88c28317 0x1472051c0a3023d) (w 0x14842a0866d0f76 0x136430845e5835e 0x90c03e84a08c0f 0x1ca438a86df0906))) (q (q (w 0x65c319890680fb 0x532121c483086a 0x1c3c38180fb0596 0x241a0a6c2430cc2) (w 0x8d421a87870b96 0x53436886d90da6 0x18f203ec3db00fa 0x9e4483818b12aa)) (q (w 0x1f41388ad7085e 0x5dc37480a3047a 0xe2c0d7868f02fe 0x1c2cc859f0b42) (w 0x135c1358041008a 0xe5418783bd072e 0x5842a38083155e 0x179457e861b03ca)))) (q (q (q (w 0x1f60e481b90376 0x1b6a0a6c5f70db1 0x11740a6812f0b02 0x9942d780d4829b) (w 0x160438286c90e7e 0x48c213823f0156 0x25c20183fd013e 0x28c08f811d156e)) (q (w 0x1f42dd8199029a 0xc3c04181e502c2 0x135c1cb85470c36 0x10457e826b072a) (w 0x6e45578003008a 0x16842cf85290376 0x1f62f281c9035e 0x1f4485838111c1))) (q (q (w 0xbf203ec1c90bca 0x25e37786eb0eaa 0x472051ca1d0dd9 0x1b7a06ac9e7020a) (w 0x200a082c7290936 0x1ba208fc6e102c2 0xf541878413085a 0x7ec597414d8156)) (q (w 0x2520bbc2f10322 0x7a45a3418b82b6 0x72631d853e8373 0x10bc272830f120e) (w 0xd4c3e642438dd2 0x15741e2808484d7 0xf6c2b2856f14f2 0xe063b9829885fb))))) (q (q (q (q (w 0x290c1e2c23506e5 0x100e3748535100a 0x1674292836302d9 0x8dc1188aa70f5a) (w 0x158c38387050366 0x196c1ed840316fa 0x14d440285410cda 0x1b840ad8a790dd2)) (q (w 0x139c1a9826b0a1e 0x1ba412182fd0b1e 0x14d440283c482b7 0x8c6371816d8dd2) (w 0x8de1ed8b37082d 0xb1405689c50149 0x8dc370841b04a6 0x24404482b70196))) (q (q (w 0xa8413b8953045e 0x105c055823100ba 0x66c31d88050c32 0xf6c217853f0a6a) (w 0x6a426f82790dd2 0xe9c51c408982b6 0x155c0c880a588fe 0x186409a88bd0e9e)) (q (w 0x6541f1415b8336 0x27020cac19b0c32 0x120438142318a5e 0x8de51e829f0dc2) (w 0x8d4090812302ed 0x9443018703070e 0x8dc0af8095049e 0xc340ca891b0462)))) (q (q (q (w 0x15d439386f50d8e 0x186429a880504f2 0x25616f819b0bea 0x14840f28a1d0dc1) (w 0x7a4162847d0b4e 0xde41f084b70cda 0x115c21780950a82 0x16240d48279089a)) (q (w 0x116c22982df015a 0xb1c05240958112 0xde41f08557096e 0x2543958725014b) (w 0x116c21782df015a 0x256044827908a6 0x57c3aa83190d9d 0x1bac2ab84b70906))) (q (q (w 0x10bc37282ab054a 0x2560448453012a 0x2b42b883a511f9 0x114c22d80950246) (w 0x25e411340958112 0x37a0bbc2ff0606 0x1bf206fc6fd046a 0x5dc05641959706)) (q (w 0x114c22d84570246 0x11bc25b86ea82ef 0x1c12113c5650aba 0x56e364872b02b6) (w 0x1eaa118c18b14f1 0x14dc00b4237846a 0x89c28c846d074e 0x56c11b8a430e0e))))))))) (q (q (q (q (q (q (q (q (w 0x12dc1b8847f01be 0x10bc2b286eb0aae 0x5dc229845b081a 0x19b429a865b0112) (w 0x89e04a82310a82 0x2e0a0cac1950e21 0x90e29a82378cb6 0x2c120adc15b0e49)) (q (w 0x11b40fa830f0702 0x1c1c381897d154e 0x1b840ca815b0486 0x89c2c784e704d6) (w 0x116c21785350cb6 0x8c4044817708a6 0x262c3aa415b812a 0x155c25b84830d9e))) (q (q (w 0x56c21781958dd6 0x224229809502ee 0x65409189b8812b 0x1bac32b855682b7) (w 0x140c0d4815b015a 0x114c04a84df140e 0x226217808908b6 0x266204ac2350bf5)) (q (w 0x6440fd415b891e 0x6560e48aa082ef 0xbaa0d4c3870a61 0x93c15941c98c0e) (w 0x50c54d84da844f 0x12441d98a9c8487 0x90e0a182430216 0x25d2129ca190989)))) (q (q (q (w 0x2ac2fe426b8792 0x57415980f104ef 0x17fa152c15904ba 0x1c8c1068b0303da) (w 0x9743748123054a 0x7b6091837b0fce 0x24b4106c219153d 0x48c3f3852b054b)) (q (w 0xf0c10c85528557 0x15cc18689c1047a 0x48c3f3852b02ba 0x1c5409586de847b) (w 0x103c11a84248257 0x270409585170bfa 0x7b4155823d0812 0xdec3f386e90a56))) (q (q (w 0x270418a41ed8246 0x48c1bd87e70a56 0xdec15281ed0aca 0x7b609187e70a56) (w 0xd4c1a685090b4d 0x20ac29589c105ba 0x14e418642a582ba 0x56e39983ff02b6)) (q (w 0x72c2a884e70b71 0xa94095815b0b4e 0x5740f6842f1056 0x4ae09187e70a56) (w 0x149c16b82dd0629 0x48c293415b8246 0x24ac49141ed8256 0xf3c59f83148557))))) (q (q (q (q (w 0x169c41584091746 0xc5215bc12302ba 0x196411e82b7092a 0x14ac10687d7125a) (w 0x4ac0ad81ed0fce 0x48c3f381570246 0x1f144e3412b84ba 0xc520adc12315f2)) (q (w 0x9aa0f6c12b0932 0x2a7c29581c70a0a 0x56c095849903da 0x13f452f412b8256) (w 0x124c2d3856d10d6 0x1c920adc2dd0a56 0x66c2ab85f506d6 0x7a410386e112a2))) (q (q (w 0x161427e8895072e 0x4ac0ac825d085e 0x71e29585a70ada 0x2120f6c94b0919) (w 0x7b4374820d846a 0x81c58341ed8716 0x1ba211ec15914ae 0x28a4402848d0c12)) (q (w 0xe2c11e81ed0a6a 0x15942b681c704e2 0xb74295825d0b4e 0x28a448d41c782b6) (w 0x1baa0f6c1c70a56 0x7b41cb847d0b06 0x56e0e3815b0256 0x24ac49241c7854a)))) (q (q (q (w 0x12f20f6c52b1236 0x2ac11a825d096a 0xa961cb812c84d7 0x832135c26b084d) (w 0xb740f685a70aca 0x9ac374420d8a56 0xfec0e383ab041a 0x169c0ad815d0ae6)) (q (w 0x1bc429582dd03da 0xdac39641c782b6 0x190c1b5871083db 0x7a40cd85f503da) (w 0x71c51d86590dc2 0x56e0ad812b0756 0x15cc18685a50b4d 0x71e295892d02ba))) (q (q (w 0x1bac21a83db0981 0x2e2437541ed8c42 0x7b637486f103da 0x109c2d383f9038d) (w 0x3a406e81ed15c2 0x1f9c5c582b50292 0x97424c82d7042e 0x4ac295815902ba)) (q (w 0x3cc21340e982b6 0x2ac296874501e7 0x154c03483c30bfa 0x56c29581510432) (w 0x6ac079406981d2 0x154443582771282 0x6447886590aa6 0xacc295806908aa)))))) (q (q (q (q (q (w 0x3a40ac825d02ba 0x179c47a86de8033 0x12dc2ab861d072e 0x412034c19b0c32) (w 0x2c0c0348435081e 0x186430087c707c6 0x1a6374819b0a7a 0x56c079c6210129)) (q (w 0x5840d241058dc2 0x154c03483b90662 0x14ac10389f50302 0x64074815b0256) (w 0x9740748157020a 0x1c2c2ed86d48033 0x1b4c07d809480d3 0x7a410380d10dc2))) (q (q (w 0xc3c09640d184ba 0x8fc508816109ca 0xe5c0cd860104ba 0x1a41dc8154820b) (w 0x34432c8553020a 0x8fc0ad812b0a56 0x66074825d0032 0x56c1f082cb0d9d)) (q (w 0x3a412e823f0256 0x2842034c0e90dca 0x66c1bc860103b2 0xb342cd870e81a3) (w 0x4bc39441058da6 0x3441408b45059a 0x56c095825d020a 0x66034801901d2)))) (q (q (q (w 0x1a610380f30dc1 0x1a42a983970031 0x1bb200cc15b0a56 0x1a62a0866d015e) (w 0x9c42c287330b4d 0x78c52c81af00d2 0x154c12e8019047a 0x1bb2034c52b0aa2)) (q (w 0x1a43708535046e 0x6411e855109ce 0x15e2034c25d0a56 0x1b840d986ed02d6) (w 0x8f403481e9040e 0x6612e852b0032 0x1a14332825f0ad5 0x9ec13e85df0b8a))) (q (q (w 0x98c41b826080d3 0x3a62948b8681a3 0x2122079c25b153d 0x1334374856307aa) (w 0x2ac49f86ed06e6 0x201413084bd02c2 0x14d418682350c02 0x48c17f82790336)) (q (w 0x125c24a805d0dc6 0x9140af410585b2 0x4be07c81168257 0x54624981050159) (w 0x34c17c41558d56 0x1ba407d80b1139a 0x49436783c7153a 0x48c24787a90d7a))))) (q (q (q (q (w 0x174371815108fa 0x4a437540d382aa 0x34e0a880d301f7 0x1804508816109c1) (w 0xd444a6819b04f2 0x8742ad834f068a 0x5743f387a9111e 0x123c24580d30246)) (q (w 0x9b402e86e3104a 0xd443f1811482a3 0x9b406981230062 0x87441284bb02a2) (w 0x2094247826d0f52 0x1444069403181a6 0xf6c18e40318062 0xa601480ec822b))) (q (q (w 0x57c04e82db022d 0xbb2020c041036e 0xf5c00a41518502 0x31e06384d482ab) (w 0x18820acc08f07d1 0x130c23e85d90926 0x56420e886507aa 0x9e434c829a82b7)) (q (w 0x57402e864682bb 0x130c1dd81310312 0x56c1fd83f91086 0x1fec061805d0dca) (w 0x56e0478159083a 0x57642f89a3140d 0x574378829b0879 0x1bac57a86e50dde)))) (q (q (q (w 0xfec061805d015a 0x56420e815b0612 0x120c2b084a082bb 0x11c1cb81190d9e) (w 0xe541c9835b0086 0x2421083d502a6 0x1bac047841d0ff6 0x30c02e815b015a)) (q (w 0x266c0ac83f907fa 0xf9c0ae81590842 0x139c2564043811e 0x56e26480ac82b3) (w 0xd5a0aec1390fa5 0x10c066801f0006 0x7e04783e50616 0x60600f842106ed))) (q (q (w 0x158a0d2c5b303cd 0x20141ea84cd046a 0x10c37186ed0a6a 0x57408481c0838f) (w 0x7063b183d316a2 0x11c0e084f303c5 0x3240c283950b66 0x13744ec801d033e)) (q (w 0x248c1fe83f9140e 0x10c04781c70726 0x7600f8421083a 0x10e426483f910c9) (w 0xeec10a41858292 0x55c20d419f8772 0x67a0e0c6ef0dca 0x21941fc84c50246))))))) (q (q (q (q (q (q (w 0x3240c284210726 0x23c02181810006 0x61600f841d003a 0x1312075c0eb003d) (w 0x21941fc879701ba 0x7c20e818501d6 0x60400180c9003a 0x57a00ec08f0086)) (q (w 0x10200fc31913c6 0x238c1968045048a 0x7409d800300ba 0x107c22787668083) (w 0x108a020c0410087 0x8d413340dd803a 0x171c37686e302d6 0x2ac471805d0a6a))) (q (q (w 0x7406480410dc2 0x10c02e8003019a 0x17400180c9019a 0x43c16c81008083) (w 0x28d2021c13b111a 0xb540af80eb848a 0x14c09d811705a2 0x86c33f410f8e8a)) (q (w 0xb4416a815f021e 0x14c021811710b6 0x36c07280e30e8a 0xc064813b019a) (w 0xc0a021c04100ba 0x38409d80538346 0x33602e80030192 0x38406689371119)))) (q (q (q (w 0x33602e80030192 0x33407b805113d5 0x17400180c90276 0x2e6451a40518086) (w 0x33609d82fb0406 0x3340af824d02e9 0x364020813b05f6 0xc0648051013a)) (q (w 0x4ec07540cd80ba 0x17400180c90082 0x44441980cd126e 0x14406b80cd126e) (w 0x17400180c90276 0x68c0ee8a3480a3 0x27ac07b802d033a 0x4ec16a8937021a))) (q (q (w 0x5d417d40cd808a 0x36609d82a9049a 0x78c10189eb1119 0x11402080cd146a) (w 0xc064804300a2 0x33406c801f00ba 0x324020804300a2 0x1e6a00fc05d0006)) (q (w 0xc2c1f340418552 0x14604e81168087 0x57a064c0b10b59 0x3364348303147a) (w 0x3660f187b30375 0xc3c26884e709c5 0x32420c85b902c2 0x66c30086bd0506))))) (q (q (q (q (w 0x17aa064c53f0c76 0x38635e86e90746 0x15d437482c10191 0x4cc4f1812a8193) (w 0x1ec406640e58276 0x238c00e8ba481d7 0x43e4958850821b 0x130a088c4530219)) (q (w 0x15944ab4117908a 0x4ae21284bd032a 0x134c2b1830f0851 0xb0c06984b68267) (w 0x4c4372417588fa 0x6060c485f08263 0x12e2093c1270bcd 0xd643784185886a))) (q (q (w 0x11e419d812c832b 0x2c2c53c419d8952 0x43422d8762833f 0x18ac0d380f0838f) (w 0x69e04d8455027a 0x42a0ecc2c50579 0x4f412984ed08ca 0x2a7424784c6827b)) (q (w 0x1e003801e83bb 0x8b200fc4990331 0x1aaa0ccc05d103a 0xc540f6c26d0c96) (w 0x24ec3a0420d8246 0xfcc37042178802 0x2a9c3ac85408433 0x1cdc3a184308437)))) (q (q (q (w 0x121210ec0b30822 0x16a425e853f0ab2 0x1ba2058c2830162 0xd840da422d84d2) (w 0xaf401e82be836b 0x278c020815e807b 0x8de2b881230cea 0x8f602a82dd0241)) (q (w 0x173458182e30579 0x8d429a819b0b8e 0x9360d0849c847f 0x9e421784e7132d) (w 0xde423682990df2 0xd0c27b425389b2 0xbbc178829d0482 0x27f212dc6110c9e))) (q (q (w 0x87c2594247848e 0x8141018a9e843f 0x83c07289f084bf 0xca130c1230602) (w 0x20c2131c0c1004a 0x19b42b285a70a42 0x1a4437085410b52 0x129c16f879901a6)) (q (w 0xb0c02e86e30252 0x1bba069c6e70de2 0x16e420084e70962 0x15c43b286ed04d3) (w 0x1bc414182c3094e 0x9ae02e86e301a6 0x1bb41328161112d 0x16e4134860109ce)))))) (q (q (q (q (q (w 0x15c413580ab0336 0x1bc414182c3094e 0x34e02e86e301a6 0x9a62b8831911f9) (w 0x2b62135c7c30dc1 0x4a41348271948a 0x23f413841298ae2 0x4a406942698632)) (q (w 0x34e35e84a70246 0xf041e388551181 0x16a094c12303ba 0x57c1288a410926) (w 0x1ec418082ff0412 0x48c09481250f32 0x16e06986eb05be 0x34e06983bf0dd5))) (q (q (w 0x114442a87a910fd 0x9441b784c484a3 0x34c07d812304a3 0x4941218a2c81a7) (w 0x16c37080d30ae2 0x13244a5810a80b7 0x1312069c455098a 0x16c06984550062)) (q (w 0x1c00440318246 0x57a069c0c1000f 0x246a07dc09b047a 0xaa45a0412588b2) (w 0x1ee211ec05b0246 0x57a11ec23d0246 0x8f602d823d13be 0x8f415182ff05a6)))) (q (q (q (w 0x88c11ec12300b6 0x57a111c05b0062 0xa606089eb0052 0x209402d80bd000d) (w 0x24da003c031047a 0xbea121c8250552 0x9c615480ed0346 0x1640e88a951059)) (q (w 0x24049827102be 0x48401f8b65000e 0x209402d81230236 0xfe1118031047a) (w 0x24dc029c2a900a5 0xc411e8825007e 0x3b208dc12300b6 0xa4003811b0486))) (q (q (w 0x16c091803f05aa 0x88c018823d104a 0x1164060802a8053 0x11641a5842a8057) (w 0xfc0298034807f 0x1c11e805b0246 0xd409280ee806b 0x209402d8123000e)) (q (w 0x1e0148031047a 0xa4091802b1235 0x1c018823d104a 0x8dc412400780b6) (w 0x6aa014c031047a 0x34c07a842b0036 0x48c22d82ad12c6 0x209402d80070136))))) (q (q (q (q (w 0x1baa00dc031047a 0x4144da40358062 0xbfc18082a90362 0x1c04f82230246) (w 0xd4130801b0052 0xc411e882505b2 0xe0c037400780b6 0xca4408401b80ee)) (q (w 0x15c02a830d02be 0x12942648a9e8053 0x42a018c0070246 0x2b409884cb004e) (w 0x9e00381230062 0xc6003812302b5 0x132c08581130055 0x3bc04f80288057))) (q (q (w 0x2a7c012826301ea 0x9c01880c10056 0xc52013c0070246 0x1c09180270992) (w 0x2a7c0128b5e804f 0x48c22a8745062a 0x4c2013c027000e 0x2b4014c6ab077e)) (q (w 0x9e00380270057 0x9b422a810b0989 0x1c0918131153e 0x1aaa018c02706a2) (w 0x9401ac0ad077e 0xa2018c0070062 0x17b40f34029800e 0xf9c1ee403f83ca)))) (q (q (q (w 0x1404f84c50216 0xa422a80c101de 0x1312029c0310246 0xcc07780530152) (w 0x48c01480c108aa 0xc32014c031000a 0x1417988bb0086 0x48c06080ef013e)) (q (w 0xa418a80ad0062 0xeb43724033800e 0x2740af820b0dc2 0xc54056812301da) (w 0x6840af4043953e 0x6c0e58043049e 0xc41cb8123065e 0x14b43a2845b0182))) (q (q (w 0x2a7c0568033089e 0x6e00380270052 0x1c01489390159 0xcc002801b133a) (w 0x1ccc3a2838301aa 0xa405683150066 0x1c0918003004e 0x9e217810c8037)) (q (w 0x1c403a81a3006d 0xc609184c88053 0x3c4077802d044d 0x16ac17185fc8067) (w 0x115409182328087 0x1c094813104da 0xe0c27f83e680a7 0x1b9a02ac30b06fe)))))))) (q (q (q (q (q (q (w 0x57202dc30f054a 0x24c1f3406f813e 0xc54091842d00aa 0x1c0568745089e) (w 0x7240f4879e80ab 0x1b8c0808281058a 0x38c06180bd01b6 0x16c18a812300aa)) (q (w 0xe0c399845b0de2 0x1c02980ad0e8a 0xfe412b804280ab 0x48c21584230156) (w 0x2a642b86e08087 0x248a021c09f0085 0x134021805b00aa 0x2a7c18a801b0012))) (q (q (w 0x16c02a892f0dc6 0x10e0038053015a 0x15402180bd0855 0x1c02980ad00b6) (w 0xca021c0070dca 0x246c2d388b5003a 0xcf458b85210aca 0x13a426c86770d16)) (q (w 0x48c37881c302ae 0xc54056809f153e 0x6c4c086ed0dde 0x1d143758007021a) (w 0xec41de83b70ede 0xe5c00380ad153e 0x4f4136401d8086 0x10c00e83bb0262)))) (q (q (q (w 0xc8406e401d800e 0x1ac454f4033908e 0x10e00381230262 0xa12018c01d0061) (w 0x206a029c851155e 0x1bbc3a08161003a 0xe441c9830f00a6 0x7402185350cb6)) (q (w 0x219a029c6ed0de2 0x9e43524055811a 0x26c02a80f10dc6 0x1b8400d8123017a) (w 0x16e00a86ea80ab 0x1d40f4836b0dc6 0x1b8402a8009009a 0x66c2fa860100a6))) (q (q (w 0x74021801b0246 0xc437686f1062a 0x7440044053800e 0x14c183802f16ea) (w 0x1c0918031062a 0x14e00e80430036 0x1154378801b00b5 0x23e41b5405580a6)) (q (w 0x66c2fa80550dc6 0x15c37681230dc2 0x10c22c844f061a 0x11540038315003a) (w 0x2e3c06a405580a6 0x1d40fe802d04be 0x48c025805500e2 0x1164227830d00ae))))) (q (q (q (q (w 0x115418a801d0086 0x10c01a800700a6 0xa201ac01d000e 0xa6228885500ae) (w 0xaaa015c0070055 0x2bfa021c8510612 0x194c025c6ef13de 0x12a029c44f08b2)) (q (w 0x148437080530086 0x2bc28c81af0366 0x19a437884cd06be 0x1bb429a865b0c2e) (w 0xd400e80070dce 0x35c038402b8056 0x1c4016896c806b 0xc544d5891a8087))) (q (q (w 0x12e00381230a0e 0x30c13c85fd0dc5 0xccc1fb85950156 0xc1c017892303a2) (w 0x6c02586f70682 0x2b422d8a9f062a 0x12e00381230a0e 0x9e43cb8a730f29)) (q (w 0x2ac06186e30bfa 0x14e22d801b07ee 0x1fcc4fc867b06f9 0x6c02980bd0136) (w 0x2b422d8a9f062a 0x24c5b34053800e 0x26c3f98427061a 0xc3c4204055817a)))) (q (q (q (w 0x236213842b0f22 0x23406b896d0201 0xb426685350cb6 0x26ac02a800916ea) (w 0x2a7c18a801b00a6 0x12c056845b0dda 0xac00381230a0e 0x116433d402b803a)) (q (w 0x1ed429482248097 0x48c0e985ab0dc6 0x1baa029c007058a 0x14fc318864908ee) (w 0xc3c029838906b6 0x2444d0842d0dce 0x48422a80f90126 0x246c02b80550232))) (q (q (w 0x74091804b061a 0x26c01587f3017a 0x26454a862a8097 0x12c54f8455034e) (w 0x2f400d80070246 0x12e00380bd08d6 0xc418a83271235 0x1b82015c02b000e)) (q (w 0x10c08040538426 0x24026801d0246 0x2a7c18a801b0096 0x15601580070062) (w 0x13400e81230069 0x2a7c00d804b0012 0x1c018831500aa 0x1e40d080f4806b)))))) (q (q (q (q (q (w 0x48c01a896d005a 0x12c004804d003a 0xc418a8a9f0036 0x73c5b54035800e) (w 0xb4017815f061a 0x27c01a807100ea 0x1340158055013a 0xc418a8a9f0012)) (q (w 0x7400d80070246 0x48c073402b8096 0xc52017ca9f062a 0xbc0038455024a) (w 0x12c004804d003a 0x115454f83150036 0x13402180070056 0x115418a8a9f0012))) (q (q (w 0x1c091804b0056 0xc2015c01d0036 0x2b435581310052 0x1c091801d0056) (w 0x11b436540078036 0x1e5421789ed0d86 0x6e13c80070b2a 0x762ab88910b71)) (q (w 0x442c040298506 0x81c370400f801e 0xae164883e8023 0xfa017c2c905dd) (w 0x178423c403182fe 0x18ec4838339022a 0xd629f84b70aae 0x1ba437685450dcd)))) (q (q (q (w 0x12e3c786e08087 0x5fc4fe8247007d 0x10c41ae8474807f 0x1d2450840558956) (w 0x72038c4e705ea 0xf34377407583d2 0x1e637286f102ae 0x342046c3a70aad)) (q (w 0xa340934091957e 0x26e21d86248127 0x1ba2057c3bf0dd1 0x5840384027804e) (w 0x434503897b085e 0x2f60a081f080e3 0x10bc21a810d0dd1 0x124c0a089dc8183))) (q (q (w 0x34e01f86e081a3 0x3561ce825b0959 0x1344118b3500a1 0x1fa401f86fb008a) (w 0xfe0bf81e507e6 0x1b82022c67701a9 0x7fc04840518ef2 0x11206ac2c9058e)) (q (w 0xfca017c611005e 0x1d0a022c7e90092 0x54206bc37512d2 0x15fc37040d581aa) (w 0x4f44ee813081b7 0x31c00a40dd8246 0xd6437440e38dc2 0x22e045801481cf))))) (q (q (q (q (w 0x111c0b08279042d 0x31c4fc83f70752 0x3b60d286e0818f 0x190c140876b01a9) (w 0x18443958705046a 0x35629a85c709b2 0x3be37082130b81 0x1432078c1550dc1)) (q (w 0x15ac15c851b1656 0xb242e286730d0e 0x42e29a8805058e 0x42c0c9818d0435) (w 0x42e26683e106f2 0x5bc2bd80130bdd 0x133418b858109a6 0x1f603e81e28227))) (q (q (w 0x4561a485230679 0x1b8208cc1e70dc1 0xb9c256411b87ae 0x131c21783970802) (w 0x13a409184930466 0x84c4b38b06824b 0x213c445821f02be 0x1134426412789f6)) (q (w 0x13ec093852d0816 0x29e45c88030824f 0x222018cb9102fe 0x226370803102fe) (w 0x209a094c2950471 0xf54484413d853e 0xcaa0aac8c310be 0x3aa0adc10d089a)))) (q (q (q (w 0x3cc0af40eb8286 0xc0c104820f0406 0x76417d40f38246 0x28b20aec1e903ae) (w 0x1104046416f8b92 0x64e24988ec811b 0x17420d0c2d90d29 0x34031c0630b7a)) (q (w 0x36610780d8801b 0xe2c01c807f0019 0x12f413c815c801b 0xbea0aec19b0b9a) (w 0x9940f482790f32 0x34031816903b6 0x3fc0d086e10366 0x17d416f862101fa))) (q (q (w 0xe2c032819b0c02 0x28f41278108801b 0x1b8413580d90d2a 0x9a006c00d012a) (w 0x14fc32884b7032e 0x155c4f082c2804f 0x8243aa88fd02be 0xc0417f82110406)) (q (w 0x2542d586e1058a 0x25c0ba890c80c7 0x7a410888fd049a 0x1bac16c830105fe) (w 0x19637087b101ca 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,220453289410566),(3,1761313),(6,932351236476379191),(7,843783),(8,132503030833198),(10,1035928528602734689),(11,7261360160768925175141195976376392),(12,16174653495),(13,41377089721582268952375402156777742360),(14,72844274430684240670031904),(15,1121528812796502220),(16,13893034119),(19,8523328073703642333216),(20,596740296136165299568834248729),(21,50180425807610790001522565350305423402),(23,8356649896469834682729153180336160),(24,1121523315305275567),(25,1013428677844263113),(26,3763572688584954200096),(29,4021854117866118660134),(30,172627352502283),(31,69823362113463332342309009),(32,1085473624411078809),(33,126458200178776),(34,1040443126635159718),(37,132502762373166),(39,100617059246215),(40,1117024664486862894),(41,132503030603822),(42,123323199184489280791265313),(45,1035951071879544953),(46,1581239),(49,58336574403081121082638362),(50,111229440415173605502091310),(51,16712081580),(52,61484056204829929571723992932211417132),(55,66498779098929819039178891),(56,8523364149781271609399),(58,72842245180744791612596256),(60,74962256118053579940102176),(61,1035945575932018763),(62,15906242735),(65,16175136961),(66,7785340978),(67,3210107309380807507974),(68,1121528264114233390),(69,8486470661638013788257),(70,544997683828957216),(72,6287799533827022899667315317899304),(73,1441218405574352921),(74,3691372570),(76,1013428126947156118),(77,15053088153034193207368),(81,199027040550959),(82,4169401058205087760416),(83,544757697290793403921059741836),(84,132502292406318),(86,123158188458017),(87,123705595404374),(88,544983939262373913),(93,62128917061661),(94,1080987618244796561),(96,1040445321497026649),(99,59487618297960308521363088808440897639),(100,117657945710647),(101,13651626560119993008178),(102,869291496851210400),(104,123708950945937),(105,127005875159086),(106,72544035498873316356661280),(107,911224822742882426006104825933),(109,1085494516071407662),(110,8302025738899659399201),(111,1035933479626244160),(112,7896026202249263448096),(113,8486470648439713308718),(115,963836847220981792),(116,132505044361392),(117,1013416030843035805),(118,113812742389806),(119,8892154881982526660654),(120,1035928527730122798),(121,1008912431752536097),(125,544748025146276650297196699793),(128,8117414157133615890578),(129,1020135437826175645975857856537),(130,121508988166177),(133,109412214398161418080157728),(134,127008090284239),(135,9150670557827942711495),(136,1121523315909517519),(137,59488916139411081460556394201990152232),(138,13578434003444725203021),(139,1040455223477928143),(140,11409866798),(141,12282028078),(143,3288711207),(146,911191876784215842045863403553),(147,1121528813870235793),(148,1121514516997644435),(149,9186870406958606073878),(150,5369356358),(151,6936696433976766726171),(152,105563317993505),(153,7505377983709173423876106913333298),(155,9187564034978701901902),(158,136901480013993),(165,136904298733713),(166,5570617367),(167,11142698173774585741350),(168,11806461178467179749408),(170,7505108120034717828284770453880930),(171,136352328237113),(172,1657452763560935472),(173,1121523315238363336),(174,477893214226308426308658716694),(182,15436791863),(183,8892258491164852199471),(185,6125540256393235927987932551790632),(187,123624471480745502536106009),(188,824256599686324359),(189,132506252337312),(192,13577884607723579703375),(194,12987052816778589241376),(195,1080969473349320736),(196,131954281414705),(197,1121528264047124661),(199,1612345298024603689),(200,1441187618443493401),(201,132506251927697),(202,1116946039740956704),(204,8855261411430918094992),(205,432),(206,1747449987975553103),(207,101167352037523),(212,131957301543053),(214,8892371075658583056529),(218,199018181943307),(220,11140472878),(223,35737349390365),(224,9150666030035836985376),(225,9150666050926625734753),(226,123709554925713),(227,1080990918592028825),(228,35738154893360),(238,123709488234656),(239,190229337309276),(240,96768433111086),(246,8301967183856018882593),(251,1085491218207735953),(252,117277610963797497126060049),(253,1842034374364004401),(256,12618036865563303231567),(262,113812339654689),(266,9150666030035837780000),(268,11141201966),(270,6774564996098088503714114320130071),(276,1121520016770343085),(277,126456722907200),(278,1540357530760888342),(280,9187559539074112348326),(281,123709554950301),(287,292764215167688726),(290,869290946692645017),(292,12886179873),(293,1085491215993086097),(296,1013428126611669137),(297,34155733432794979099869216),(298,9187514495932623872204),(308,1121502420826038417),(310,105563586428961),(324,1117016415599493277),(327,1085495068377948360),(328,100617461899411),(329,55315034689386229911437448),(331,12987016787981905428497),(332,62129386946608),(333,136349642924089),(334,12987016787981637378080),(339,1121498023584923801),(343,1121523315305160857),(344,105560364826703),(349,13652220971491749609499),(352,136349643120727),(353,136349643186265),(359,132506251927705),(372,75264635318065312367788238),(373,1441187618913452080),(375,1441187618913386528),(376,1441187618644951072),(379,1121523313090437255),(386,36271058496239748084465688),(392,26297235985448724523532298),(394,123158188490785),(397,172633795076146),(399,827042477460455760500823244872),(401,123708950913169),(402,614085967338297850456077557895),(408,1040449175492542598),(414,1657386792527921232),(415,123709555343560),(419,7896026202250874249295),(426,1540345435662254167),(428,544988887064903712),(438,199018182058061),(441,203425086890034),(443,13893157002),(444,35737886392352),(450,1085491219214500000),(454,1504246261309063238),(455,1121520013012082833),(461,1837521979582971929),(465,117659959230487),(468,116010759012502),(470,9150666050919712956463),(474,544997684231667760),(479,123709487816849),(482,203425086890039),(488,8855450581309045489808),(492,104575662465883921071685655),(495,127005875380393),(496,35738154893344),(502,1657386792527921200),(512,544997684231733304),(515,1080987069696933920),(522,53199119357155449502834823),(525,508942495779250208),(530,7785300018),(536,1837521980254511180),(543,136904768463029),(548,9187564032779745624237),(559,203416564064306),(561,8486475169637500330190),(564,1121523314298642585),(566,508960090113040416),(573,190221015138330),(579,1837521980522823709),(588,16712081601),(591,12987052816778052313120),(592,1585320401323032608),(593,111225344855148633803726895),(602,105565331071033),(603,53332488683552),(606,30790016974870),(607,544983387359035417),(620,413),(629,1121522766153654479),(631,36573880323514957748928556),(632,13208413748962376736809),(636,1117015858796429344),(645,1121523862846406824),(646,6577274922),(649,1117024664486740134),(651,66528238829624),(655,75263934238194521875161121),(666,420),(669,9150670554527931367533),(670,416),(671,428),(672,424),(673,6174687311),(676,1121530462734835865),(677,15100747921),(682,8892375605649509826736),(683,53332220182560),(700,26391433527334),(702,126457662332999),(704,6912786470),(705,53332488618016),(707,4026941487),(710,35738154827808),(713,1121530463204606041),(715,13577853039091116417041),(717,53331682918429),(718,6912819242),(721,190222021771293),(728,190229336743962),(730,56630687957071),(731,824254950284402785),(732,66527433523256),(733,1035945575932575878),(734,216055242899462),(735,213308745809960),(737,224851335921670),(738,224853617901608),(742,3547451),(743,292764765259038737),(745,136903627563161),(746,3186967),(750,216057524879400),(752,3187015),(753,3186983),(755,1441187618644819997),(759,463919145969901590),(760,13577884581332616077360),(761,3481903),(762,3547439),(763,4362420253),(764,544988887400448032),(765,3355828250),(768,3547447),(770,3416379),(771,321),(772,203417436479543),(774,13208332681418425950255),(779,3408064),(783,64685206127272410331078795),(784,1277979),(785,136901546647641),(786,224306009833544),(792,3514703),(797,3514711),(799,172627352502319),(801,544971292731113504),(804,3514715),(808,3514721),(810,96718529974000387191210001),(811,131955220553809),(813,3449191),(820,3416427),(821,11142342363015744405542),(830,123709018054809),(853,105563586494497),(866,85771571175457),(893,98967926202513),(908,12987016787981636993041),(910,136904298848416),(920,12322934001327489499206),(924,183623811194950),(935,436884901674221593),(936,544988887132012576),(938,131951059804241),(939,3099395317540793450536),(940,3481959),(945,1117024664487125199),(948,13893214406),(951,116562259992721),(954,11806425149669892284448),(955,508942496047685664),(963,11437526296992653131814),(966,3506368),(969,127558852468911),(974,136904298897592),(977,123709555335328),(978,13577312602188029632529),(979,123708950970521),(980,15101305032),(981,126456723046450),(983,96768768712843),(985,106114617548960),(987,1121530462063755417),(992,127005875372078),(999,1121528813467664568),(1000,127008023118031),(1012,127005875364010),(1016,127005874331694),(1019,16443138194),(1023,3481969),(1026,3449203),(1030,7933032288087505436807),(1034,1918659564040838266886),(1036,3416435),(1039,83568722632727),(1041,117657945956491),(1047,70428415458710187276583046),(1048,199018853031983),(1050,132505044328583),(1054,1085497268072161425),(1063,1121528813870252205),(1068,136904298930380),(1071,9187577558973267247304),(1074,123709286916303),(1078,123709555318944),(1088,190221350682650),(1090,1121520016703504534),(1100,13960339531),(1102,16174645368),(1104,13577312604388730871887),(1107,1035925232752582790),(1109,106115221397657),(1110,123708951240857),(1111,132506252337354),(1123,75264635363109005894017224),(1124,1121520017039089872),(1127,13208413754460270772294),(1130,136904701305001),(1133,13892198475),(1139,96718234826095207838384153),(1142,1085491220019650705),(1143,123708816728209),(1155,188022394642502),(1158,134155184078957),(1159,1020120928945452853645913292880),(1164,15571148839),(1165,14832697501),(1169,118761685942470),(1172,136904701567177),(1183,15503794342),(1197,136903762043084),(1198,136904701501641),(1200,136903761952921),(1201,1121523865061171353),(1203,136904768413877),(1205,1121520016703463627),(1206,12684951709),(1209,123708951314577),(1211,6494033124652764766344),(1216,1121528264047395029),(1217,136905641001160),(1234,1117024664487141574),(1237,136903627759817),(1252,1013428677642551441),(1264,106115020095641),(1265,106115020071065),(1283,127008023109798),(1288,170428060852262),(1298,1035947225669755014),(1299,203417436610610),(1301,9664323631),(1302,13825605679),(1316,1121520017038614681),(1318,12987016787981905813536),(1321,132503232192657),(1335,1080981022584717456),(1340,101167352152230),(1346,132504104632497),(1355,123154966519841),(1359,123158188392481),(1361,14564319433),(1363,196819561537574),(1370,1013430876934668495),(1371,824257699667894444),(1377,74962293209700666021634215),(1380,8486466158039460298886),(1385,869283246352506959),(1387,1121530463808970936),(1401,136903225057464),(1402,118209782145048),(1406,114363102224523),(1407,1612355194636263462),(1409,170428060852246),(1416,123709823328401),(1421,9187491980133442781341),(1422,1121520016233332893),(1424,1121531013564604623),(1430,1085494517279621265),(1432,61479228949250066864866669330652528679),(1443,11812519982),(1444,1121528813870096557),(1447,1121528812259319953),(1454,1121528813870317752),(1464,8117382631936224346265),(1468,113643491624268673533354039),(1470,203416228519991),(1472,98967926169768),(1480,136903694672053),(1483,103916198355110)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2387277 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x13340b5803b0c19 0x14d432d86ed0146 0xee0d9853d0cd2 0x109428e85651219) (w 0x19a423e847108e6 0x126437840978a7a 0x25c2c180270eaa 0x18fc16281b30076)) (q (w 0x1940cd85cd046a 0x136433b80630c42 0x332006c00d0dd6 0x3437140638422) (w 0x195c0ca400d80ba 0x258c0ae8158812f 0x10dc10e86bd04ce 0x66c300853f0c62))) (q (q (w 0x28e21784d90cee 0x18942b485250b89 0xdb42af83f11142 0x2934274808d09e2) (w 0x1bc411a84cd08da 0x194437386ed0dde 0x196c26c86770a7e 0x14f43348535100a)) (q (w 0x21a06cc00d019b 0xba43748433001e 0x157c2b1856507aa 0x133421781b506da) (w 0x1bbc11a846d149a 0x14fc32886e70dda 0x14f43348535100a 0x21e00680d9001f)))) (q (q (q (w 0x1baa066c00f0199 0x178418f4087810e 0x14fc318835f033a 0x11b4526808d01b3) (w 0x1b9c37786570de2 0x1034267853f0ca2 0x1ba2072c00d010e 0x39600680e5012e)) (q (w 0x293406c833b0e71 0x1b9c377865708da 0x133c29f86510c62 0x28c134806481fb) (w 0x3f42368a4d080e 0x8d437386ef0cae 0x19dc29f865101ca 0x1bac043800d09b2))) (q (q (w 0x21e03186e080cb 0x18c370816f0c7d 0x8d40cd80190b9a 0x57a006c065001a) (w 0xd1c020806393c2 0x17437386f10dda 0x3437140418932 0x13a400b400d80ba)) (q (w 0x1ba408686ed099a 0x6141f88489085e 0x1d5436782970e32 0xe2c0a2813b0d52) (w 0x14d432d853f0ca2 0x1bb200bc6ef011a 0x12fc20086e90ec6 0x5c35e82c30506))))) (q (q (q (q (w 0x5e11a86ef0de2 0x1b3c2cd88db0b45 0x19629f8649027e 0x217c3768565144d) (w 0x14d440289ab021a 0x1b3c09d80e10147 0x1d5438c859b085e 0x1bbc02e80650d52)) (q (w 0x5c29f8651046a 0x101a00bc00d0dd6 0x19600b800d0276 0x1af421b844301b1) (w 0x11b406684cf00ca 0x195c2c186e70dde 0x284200bc0170dd6 0x7940b08aa70aee))) (q (q (w 0x8d4370855f0422 0x1804376803b099a 0x14d4402865b0336 0x5c032c019113a) (w 0x16e42738082819b 0x1af414184990586 0x3400c889d0276 0x120c0134083802e)) (q (w 0x3642504027913a 0x1aa41cf84f9032a 0x1b9c29f8651099e 0x1af4161802881b3) (w 0x127c06c8221028a 0x14fc32880270dce 0x227424c80cd001a 0x20c36780170032)))) (q (q (q (w 0xcec3ab400d8dd6 0xe5c19e890f0a4a 0x159c2b486e903ba 0x233c08a855f06e6) (w 0x2bfc266823502ce 0x196c26c867709d2 0x14f43348535100a 0x2ac09940178dda)) (q (w 0x180426682351606 0x14d4402865b0336 0x10bc16086e9004f 0x52435e82830802) (w 0x1bb437884e9002e 0xa600680178dde 0xcc4c087a91569 0x13345be403388a6))) (q (q (w 0x201437680330dd2 0x23c1e840338a6a 0xc3c229842b0846 0xe842da87390dd2) (w 0x52c35480330dce 0x14fc31886ef0dda 0x19400680290067 0x112c43281dc8053)) (q (w 0x19645687a30192 0x4b418789a51245 0x774128839714de 0x278c14440838dce) (w 0x16c425f86210d7a 0x14fc32486f1046a 0x1bc403280830dd2 0x1bc43b180c880cb)))))) (q (q (q (q (q (w 0xf544d284228107 0xe3423d80c9061e 0x20c373835f15a6 0x1940a481430c42) (w 0x1bc429f86310c92 0x5f437040838dde 0x33610886e0811f 0x1b8206cc17f0dc1)) (q (w 0x6dc37040e1840a 0x3f630f86e081cb 0x1b82084cac30dc1 0x20bc370410d8fd2) (w 0x4ce3c986e0822b 0x229a09dc7b30dc1 0x914370413f83aa 0x56655b86e0828b))) (q (q (w 0x1b820aec6fb0dc1 0x16dc370404f809e 0x5be3d786e082d7 0x1b820bac1990dc1) (w 0x4f4370407d80fa 0xc601886e0827b 0x1b82063c0c70dc1 0x11437040eb81d6)) (q (w 0x3ce07986e0808b 0x1ba201fc03f0dc1 0xf6c095417d800e 0x4ec0a280628257) (w 0x48c11a84bd103e 0x34079827902fa 0x14044c1859080c7 0x2a140e681a881e7)))) (q (q (q (w 0x2dc408e85a70602 0x1b3c04281050aca 0x3e435e82c5020e 0x8d404a80b10b0e) (w 0x1bac37884350246 0x216006806302fa 0x188440f82ad1155 0x5f411a80950256)) (q (w 0x1b8c042800d00c6 0xe8c095400d80ba 0x322031c1110dd2 0x18c378828300e2) (w 0x17445686bd046a 0x5a031c00d0052 0x3438e817b00ca 0x32031c0630246))) (q (q (w 0x640204017802e 0x1c0918063002e 0x20c00640178052 0x28ac0434017802e) (w 0x5c00c800d03ee 0x2d1a014c0630dce 0x284404a8161019a 0x52435e82830c42)) (q (w 0x180437880290286 0x5e00b800d0336 0x11ea014c0631459 0x7a40a680eb0c42) (w 0x139c0b085f104ce 0x180418784dd09ca 0x66c33b812d0c92 0x136411a835f0a7e))))) (q (q (q (q (w 0x1bbc35483a10052 0xcc00680630dce 0x126400b800d0296 0x3602e86e3002e) (w 0xb2c21781c50d9d 0x1bbc1f08401030e 0x8cc12440178dca 0x260418640298246)) (q (w 0x1b92019c9ab12b6 0x124c5244041801a 0x1aaa02ec6cf0d7a 0x119c42c813111de) (w 0x5041c740638052 0x48c58d80dc80cb 0x1bac21a807880e3 0x1e437540838de2))) (q (q (w 0xb1c0c6809080f3 0xf841bc8a110592 0x21611a819b0c02 0x16f42ee82c90079) (w 0x15a450881710bd2 0x180405a80b309ea 0x12f42dc85170c0a 0x8d400686170336)) (q (w 0xa2043c435007b 0x12d40be803d085e 0xa600686e504ba 0xf605a816904cd) (w 0x2464b080f30b29 0x10c2058c1f507d9 0xabc15340cd83f6 0x83206ec96116ba)))) (q (q (q (w 0x13a401340eb80e2 0x1e437786e9085e 0x1bc437681570106 0x1baa013c25d001a) (w 0x1af2007c027001e 0x10bc22d80a504fe 0x1bbc1b986e90146 0x9c00686eb0dca)) (q (w 0x3c29a8805046a 0x9e1e2817c801f 0x3e29a8805001e 0x1bb203cc0d50e59) (w 0x26ac4634083899a 0x157c22f85650dd2 0x854068831a8147 0x1334051825d001a))) (q (q (w 0x66c2e680410dda 0x8d40078535100a 0x29622982e88147 0x13c42b483130ead) (w 0xfbc0528715119e 0x1594292852307aa 0x37c15880cb0ac6 0x1c44389870b0456)) (q (w 0x201411a865b04ba 0x55c00b40cb8a6a 0x1e412e800d0de2 0x2940b6401784ba) (w 0x157c1ea8565002e 0x201411a80830ac6 0x3c05180cb0a6a 0xb1405e400f801a))))))) (q (q (q (q (q (q (w 0x18440a886f0802f 0x2014013407989b2 0xdcc0be40278a6a 0x3e013800e8107) (w 0x21412e800d02ad 0x24a40ad4027899e 0xb8428a82bc8147 0x1bbc33b88a1005e)) (q (w 0x1af43db85650abe 0x6c27386e70dd6 0x173426c825d0146 0x8d429a88050336) (w 0x21413f828104f2 0x3c0208027099e 0x182431180348037 0x1ba429a88050716))) (q (q (w 0xa74066802e8147 0x2441b480a30dce 0x1ba437586ef0d7a 0x9e426c864f0036) (w 0x21413f827b0502 0x3c0208027099e 0x45c23386bc8037 0x165c354409190ca)) (q (w 0x1b9c233854b0b2a 0x19dc04886ef0d7a 0x6c3ce827f09b2 0x1040428279004e) (w 0x1bba00dc00f099e 0x1bc40ab86eb010e 0x3c267825d001a 0x21600d817d0082)))) (q (q (q (w 0x1541ec80ff0b85 0x1bc3b7405582fa 0xe541c98377008e 0x1bac02a8907061e) (w 0xf6c09580b50166 0x2b4042895d1236 0x3c0068a97062a 0x192431d817d0082)) (q (w 0x11e00d82350a7e 0xa637780290de1 0x133c006804701d6 0xc42023c01b001e) (w 0x1bac07f873101ae 0x150c059888107ea 0xf6c304812b06be 0x3c04286e70dde))) (q (q (w 0x18c426c867702fa 0x6c11a853f0c92 0x11e0238535100a 0x3402380630051) (w 0x6e00d800f099e 0x28a014c00d0381 0x133c37586bd038e 0x239c12e800f0052)) (q (w 0x1364308877504f2 0x1b9a023c0410036 0x7d402386eb005e 0x15d402084d9099e) (w 0x974007801b0052 0xb2c02e400f8dde 0x1364308877711ce 0x3c12e80290dde))))) (q (q (q (q (w 0x2052007c01b0082 0xb1c16480b302c6 0x161c01c823f0cd6 0xf42fa81b3012a) (w 0x5f40cd8601046a 0x3c00d80410dde 0x6e1fa84ee801f 0x742ea84350171)) (q (w 0x190c16481e90b7e 0x18043c3801300f2 0x3c11a84bd0336 0x158c04080830027) (w 0x1bb42b484cd02ce 0x55c25e86eb0f56 0x1e1c29a880504ba 0x34378819b0c02))) (q (q (w 0x2a7a014c2350082 0x1e1c0b080270152 0x1bc4007819b0c02 0x1d2017c235001a) (w 0xa409a874f088a 0x1bac0078041005e 0x34378825d02ae 0x1e1c08f86428053)) (q (w 0x1334034810a805f 0x1e4164802f0e5a 0x66c30080410a66 0x201429e86690cb6) (w 0x9c00782350a6a 0xb3c18d40278082 0x1c0cd80c90b9a 0x3c02086f1004e)))) (q (q (q (w 0x4a013c029046a 0x2c0c03f801d088a 0x66c30086f1012a 0x7bc0f483e1058e) (w 0x3c12e815706f2 0x4e0208027001a 0x180401d89191421 0x5f45bc84e70336)) (q (w 0x55c02086eb0026 0x136434586f104ba 0x1b3a009c00d004e 0x179c014c6a90326) (w 0x17c014402f8caa 0x48c0bd86e70bee 0x13643088013005e 0x9740ab86f10366))) (q (q (w 0x9c020800f001a 0x4c00c80668027 0x114c3e7400f801e 0x4600884488027) (w 0x661e580530709 0x1baa013c2cf04d9 0x3c37186f101e2 0x3c02886e28053)) (q (w 0x1b8a01cc029005f 0x384039403b801e 0x16405381530ede 0x174c01b830b1236) (w 0x8400689ab0066 0xce16e818b027a 0x14fc32482bb1101 0x14f43348535100a)))))) (q (q (q (q (q (w 0x1ba403d803787b6 0x133405d86cf0066 0x1bbc37686eb02be 0x62c09e80210082) (w 0x562019c03b0072 0x118407b403d82de 0xa84050806b00da 0x208c5c081750ede)) (q (w 0x8645a380e515fa 0x281c09e80d3021a 0xe4019803b01b2 0x58418780ec8067) (w 0x133432d8aa709a6 0x1bb4377853509d2 0x8a401e40398de2 0xcd201ec85906ce))) (q (q (w 0xe4401e830712d6 0x62c275815f0726 0xf609e811b0066 0x114c4d584eb067d) (w 0xec01e8038808f 0xf656483768073 0x114072897302e9 0x36408c8219168e)) (q (w 0xce01c80330076 0xd6c28c8521021d 0x19a41dc88af0726 0xa437684cd0a7a) (w 0x45428540298066 0x16ec01e80490096 0x2201cc0330236 0xe440af83650252)))) (q (q (q (w 0x7c22683af0022 0x4f408d80330072 0xcc00681370076 0x3f2008c38b0052) (w 0x24fc10c8b470a9a 0x3640198133140e 0x16a008c03b0022 0xfac192401f8042)) (q (w 0x4e4312802301ea 0x23401280bf101a 0x19f437581c30eaa 0x1b3c2e281610a46) (w 0x15e433b80b1072e 0xb2413c829b0516 0x13a41da81bf058e 0x1ddc20d81b309b2))) (q (q (w 0x1bc437286ed03ea 0xec008800d0dde 0x7c09281ec8047 0x1bbc37886e50dda) (w 0x8c26c86770246 0x1aa2011c00d0076 0x1af42e78103015e 0x1b9437882cf0536)) (q (w 0x1aa2014c4d9001a 0xbbc35e81f30646 0xa436782cb0126 0x1b9437880110772) (w 0xa600684d90c22 0xe441ad853b0a39 0x20d43748359072e 0x5430b86690116))))) (q (q (q (q (w 0x1bc401180290dd6 0x440d9800f0dc6 0x5ec00f4033801a 0x1b8c09180230de2) (w 0xaa00fc00f0066 0x1ddc20d85f5058e 0x1bbc011c1f50336 0xd2015c1b3099e)) (q (w 0x1f4437484cf0716 0x7c0608751072e 0xa437540338de2 0x7c008802b0066) (w 0xa600686e5001e 0x1e9c09880d10d55 0xe5c14c402b8246 0xf7c01684e700ee))) (q (q (w 0x2b454f851309be 0x19ac0b081f50246 0x17d437281b30dde 0x4400f802b0336) (w 0x3400786e30052 0x18ec1aa817c8057 0x30454f83bd0a7e 0xa4378801f0dd6)) (q (w 0xac0bd802b001a 0x8a00fc0290246 0x206459840238366 0x143412082c902ca) (w 0xde42c685790c2e 0x1bb426681f50366 0x15d400680410dde 0x1bba014c011003e)))) (q (q (q (w 0xa426786e50046 0xa6008800f001a 0x8c2015c16114f1 0x58401d80ad0542) (w 0x7c01481b30af2 0x3437286ef03ea 0x12bc1aa402d8022 0x137c2738299072e)) (q (w 0x15e431d8161005a 0x7d4014817d0a7e 0x6cc00686e50dde 0x147a016c6eb0022) (w 0xa4372802d00e2 0x169a014c01f001a 0x153c2c58585172e 0x9540748529027e))) (q (q (w 0x12dc2ab847d072e 0x10bc008803b0042 0x7c014800d026e 0x2c842d3402d8716) (w 0x57c295884f1692 0x259c551828f11aa 0xce27d838b026e 0x34019802d0dd5)) (q (w 0xb6014803b003e 0x11c42c8a250ed1 0xa4016838b026e 0x3400f803b0042) (w 0x7c01d800d0066 0x22642ce40218052 0x2a7c1de86ed0366 0x15c21f8120805b)))))))) (q (q (q (q (q (q (w 0xa3c06e815f04b2 0x213c2348b5d15ae 0xef45a7802d09f6 0x2b418a8a9f0542) (w 0xa4008803b001a 0x3ac0108123003e 0x4600f800d0042 0x94a00fc1610af1)) (q (w 0x38c374402183ea 0x44378809700a2 0xc140bb86248053 0x13341b68155066e) (w 0x10342ba86ef0dda 0xfc421784d90c22 0x19a440c81e90f82 0x185c236858304a6))) (q (q (w 0x44373839d001a 0x10437580290dde 0xac2c0402d8076 0x1af4376857d0542) (w 0x10bc21b8b910062 0x1b9c01686e908da 0x4437580290dde 0x1bac1ce80210076)) (q (w 0x4402086e70dde 0x10c2a582c08043 0x1d6401080c70dd2 0x1e94354803b0a82) (w 0x19dc37386f109d2 0x1bbc00886ed09b2 0x1b3a014c00d0dca 0x8b457a8093077e)))) (q (q (q (w 0x1e9435480290156 0x13a430886770c76 0x1b9c37784d90a7e 0x8437686f10dca) (w 0xa601d800d0022 0xea418781610b01 0xec22988850856 0x77a016c0210052)) (q (w 0x118c464847d0926 0xb4062898107ce 0x4401d853f0c92 0x1bb4010802908a6) (w 0x62c13c802a805b 0x340c3857d0b02 0x18842d8402b8022 0x1924374802100ca))) (q (q (w 0xa4008802d0a7e 0xb4374803b0056 0x1002014c6ed0052 0x152c378829b0582) (w 0xb60328a2c8057 0x17c14d854b0d51 0x1b9437386ef0836 0xa40108011001a)) (q (w 0xce0088a2c8063 0x1ddc165802d0d9d 0x8401880410dde 0xbc010c0290022) (w 0xec04480208053 0x133c01140298052 0xa4006800f0dca 0x782010c6ef0042))))) (q (q (q (q (w 0x5740b584150376 0x2fc01282930006 0xeb4091800f0dc6 0xc5454f86570386) (w 0x3c37186eb015a 0x1bc400886e50042 0xac0be4003801a 0x8400686ed0dca)) (q (w 0x19dc0c040038006 0x4437384d90006 0x3437886ed09d2 0x1b8c091803e8007) (w 0x8e0108007001e 0x5cc14382c70391 0x6cc14c852509ea 0x17cc01181f50946))) (q (q (w 0xc5432b85410ffe 0x84378800f0dd6 0x4400686e70dca 0x922011c003099e) (w 0x3c3718123007e 0xa60068021000e 0x1aac14d801705d5 0x8426c86110dca)) (q (w 0xa40fa854b001a 0xc00686e50046 0x139c5168132802f 0x62435483a10532) (w 0x443738003002e 0x1bbc006800f0dc6 0x1fdc2c985ee8007 0x9bc0cf84e70156)))) (q (q (q (w 0x13340b084d304ea 0xc5c05682a10b02 0x1bb42a087590dce 0xc008817d001a) (w 0x5e00780210dc6 0x8e05f808f04e9 0x152458884051391 0xa61c786ab08ce)) (q (w 0xc091800d002e 0x5e00780210dc6 0x29bc579886d0619 0x4c458e84670542) (w 0x440068a9f04da 0x8437180030246 0x8c198402b801e 0x5c003801101b2))) (q (q (w 0x3405682a10056 0xc00780210dc6 0x13409785fa8047 0x67c04e8009045e) (w 0x5845cb8a7904de 0x48c17b81b3029e 0xa8418a802b002e 0x8c00786e3015a)) (q (w 0x8437785410be6 0x8ea004c003001a 0x2fc01282730526 0x1b8c09180050306) (w 0xa40044017801e 0xc091800d0056 0xe00780210dc6 0x294c0bc897702bd)))))) (q (q (q (q (q (w 0xa4c002823b0006 0x3c3718025017e 0x1bac00786e3002a 0x163788003059e) (w 0xc00780db0dc5 0x27404f85728013 0x864b681010b4e 0x246c010829101f5)) (q (w 0x1b9c4188521107a 0x3c37181ad0022 0x185c33480030012 0xa002c00d000a) (w 0xe6400d40098326 0x145c2dc81eb058e 0xde41f084f9096e 0x6e07786eb0de2))) (q (q (w 0x1bb400486eb0586 0x3c37186f10006 0x1414d80110dce 0x72004c00d0dca) (w 0x246c47686eb0586 0x1bc41bc81e9165a 0x14004801d8536 0x1600686e50006)) (q (w 0x1bc4001801b0dd9 0x44373800f0dc6 0x1bac16186e50536 0x1409c800d0282) (w 0xc0028139003a 0x52002c00d0dca 0x3c37186eb009e 0xc16780098de2)))) (q (q (q (w 0x2d1c03e81088037 0x6c14d837903d2 0x1b9400786e30006 0x6e0028033001a) (w 0x3c37180c301a5 0xb3c375839f01ce 0x1aa400886e70de2 0x7600d8003000a)) (q (w 0x3437281b905e1 0x181c00786e301b2 0x6c372801d0536 0x440028a2d001a) (w 0x6e0a3824a800b 0x26200ec0ef0dd6 0x1ba42c080c3061e 0x1b9c5a3811302c2))) (q (q (w 0xa2c2a087590dda 0x7e42f1858d03d2 0x3c371801d0d52 0x136430886f10006) (w 0x441f0829b0012 0x1b94165800d0dca 0x1fc42c64009801a 0x1b3c00486e50596)) (q (w 0x3c00686e3000a 0x12dc1cc809a8013 0x1bac24f84870bf2 0x7ac35485c50036) (w 0x1944143828b03e6 0xc3c683e10b1a 0x1b9c37282cb0de2 0xf8414d8011001a))))) (q (q (q (q (w 0x1b9400286cf0596 0x2a7a002c00d0012 0x1bc4001801d004e 0x14007800d0dc6) (w 0x2b400c81308013 0x240918003001a 0x1840004009800a 0x80404080b70bae)) (q (w 0x343c685ef0c76 0x10d4005817d001e 0x1b8c37886eb002a 0x5f400886e7001e) (w 0x33c3768009000a 0xb3c00d86c48003 0x1b9400180010017 0x1aaa000c005001a))) (q (q (w 0x5605681310326 0x3400280030002 0x139c0f485548003 0x1b9400885b905d6) (w 0x10d426c86110006 0xcc200cc00d0de2 0x1c00881b3003e 0x9e417380170037)) (q (w 0x1c0be86e50032 0x3454f86eb062a 0x6c0c184de800f 0xb9417185b909ce) (w 0x3c37186e5000e 0x1bc40be86eb086a 0x1b94001800b001a 0x40048005001a)))) (q (q (q (w 0xc0068005002a 0x42c0c785c48003 0xe6c03384cd037a 0x15043ac85750a66) (w 0x19a426c86110322 0x1b9c00686e50c2e 0x174c35e86ed0022 0x400786e30006)) (q (w 0x4c13c810a800b 0x1b9400185750a66 0x19a400286eb0dda 0x16000800d0c2e) (w 0x1b9c266835f006d 0x1ba43768011000f 0x1c3764005800a 0x3c09986e2800f))) (q (q (w 0x28b2004c00309f6 0x240088003024e 0x5f2002c001000a 0x1e0088005000e) (w 0x1c0008011024d 0x18c54f40038006 0x40028003001a 0x0)) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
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
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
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
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h7 h15 h31 h55 h59 h61 h62 h79 h95 h123 h125 h126 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have u121 := (R u127 (R u126 (R u125 Z3151 125) 126) 127)
  have u117 := (R u127 (R u126 (R u125 Z3152 125) 126) 127)
  have u109 := (R u127 (R u126 (R u125 Z3153 125) 126) 127)
  have u93 := (R u127 (R u126 (R u125 Z3154 125) 126) 127)
  have u29 := (R (R (R Z3965 u15 15) u79 79) u93 93)
  have u45 := (R (R (R Z3971 u15 15) u79 79) u109 109)
  have u53 := (R (R (R Z3976 u15 15) u79 79) u117 117)
  have u57 := (R (R (R Z3978 u15 15) u79 79) u121 121)
  have u113 := (R (R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117) u121 121)
  have good : Claims4 f s2387277 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1202,(R u98 Z2157 98),Z3579⟩,⟨(R u1 Z421 1),Z1401,(R u45 Z2331 45),Z3840⟩,⟨(R (R (R Z667 u79 79) u93 93) u109 109),(R (R Z1656 u95 95) u128 128),Z2681,Z4039⟩,⟨Z962,(R u98 Z1943 98),(R Z3094 u59 59),Z962⟩⟩,⟨⟨(R u65 Z130 65),Z1228,Z2211,Z3635⟩,⟨Z501,Z1430,(R u63 (R u45 Z2394 45) 63),Z3885⟩,⟨Z723,Z1777,Z2753,Z4120⟩,⟨(R u82 Z1007 82),Z2021,(R u126 (R u125 Z3212 125) 126),(R u82 Z1007 82)⟩⟩,⟨⟨(R u65 Z226 65),(R u18 Z1299 18),Z2240,Z3733⟩,⟨Z547,(R (R (R u29 Z1471 29) u31 31) u61 61),Z2479,Z3925⟩,⟨Z818,(R u34 Z1811 34),(R Z2882 u55 55),Z818⟩,⟨(R u18 Z1089 18),Z2052,Z3325,(R u18 Z1089 18)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z1363 u31 31) u59 59),Z2265,Z3792⟩,⟨Z599,Z1617,(R (R Z2644 u113 113) u123 123),(R (R Z3963 u15 15) u79 79)⟩,⟨Z917,(R u53 Z1868 53),(R (R (R u57 Z2935 57) u59 59) u61 61),Z917⟩,⟨(R (R Z1178 u71 71) u119 119),Z2094,Z3493,(R (R Z1178 u71 71) u119 119)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1213,(R u98 Z2163 98),Z3594⟩,⟨(R u65 Z440 65),Z1410,Z2344,Z3854⟩,⟨Z694,(R u98 Z1736 98),Z2692,Z4048⟩,⟨(R Z966 u81 81),Z1955,Z3113,(R Z966 u81 81)⟩⟩,⟨⟨Z175,Z1232,(R Z2220 u123 123),Z3644⟩,⟨(R Z510 u66 66),Z1437,Z2446,(R (R Z3897 u15 15) u79 79)⟩,⟨Z790,Z1781,(R u126 Z2793 126),Z4139⟩,⟨(R u82 Z1011 82),Z2030,(R u63 Z3235 63),(R u82 Z1011 82)⟩⟩,⟨⟨(R u65 Z239 65),(R u82 Z1319 82),Z2247,Z3739⟩,⟨(R Z559 u79 79),(R u29 Z1502 29),(R (R Z2486 u111 111) u128 128),Z3934⟩,⟨Z822,(R u98 Z1828 98),Z2898,Z822⟩,⟨(R u82 Z1109 82),Z2056,Z3335,(R u82 Z1109 82)⟩⟩,⟨⟨Z397,Z1375,Z2269,Z3803⟩,⟨Z610,(R Z1627 u31 31),Z2652,(R (R Z3970 u15 15) u79 79)⟩,⟨Z934,Z1905,(R u57 Z2969 57),Z934⟩,⟨Z1182,(R (R (R Z2116 u97 97) u109 109) u121 121),Z3500,Z1182⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z1217,Z2179,Z3614⟩,⟨(R u65 Z449 65),Z1421,Z2370,Z3866⟩,⟨Z714,Z1751,(R Z2697 u114 114),Z4073⟩,⟨(R u18 Z981 18),(R (R (R Z2008 u71 71) u111 111) u119 119),(R (R Z3120 u123 123) u128 128),(R u18 Z981 18)⟩⟩,⟨⟨Z187,(R u57 (R u29 Z1242 29) 57),Z2224,Z3686⟩,⟨Z522,Z1441,Z2456,Z3907⟩,⟨Z794,(R Z1794 u97 97),(R (R Z2802 u114 114) u117 117),Z794⟩,⟨(R u29 Z1025 29),Z2041,(R u63 Z3271 63),(R u29 Z1025 29)⟩⟩,⟨⟨Z281,(R u82 Z1328 82),Z2254,Z3762⟩,⟨Z581,Z1538,Z2604,Z3944⟩,⟨(R Z827 u79 79),(R u98 Z1838 98),(R (R Z2907 u119 119) u128 128),(R Z827 u79 79)⟩,⟨(R u82 Z1119 82),Z2060,Z3384,(R u82 Z1119 82)⟩⟩,⟨⟨(R Z401 u71 71),(R (R Z1390 u95 95) u123 123),(R u45 Z2283 45),Z3813⟩,⟨Z614,(R Z1631 u31 31),Z2656,(R (R Z3979 u15 15) u79 79)⟩,⟨(R Z940 u17 17),(R u34 Z1916 34),(R u126 Z3010 126),(R Z940 u17 17)⟩,⟨Z1188,(R u34 Z2128 34),Z3539,Z1188⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1224,(R Z2195 u59 59),Z3619⟩,⟨(R Z483 u2 2),Z1426,(R Z2377 u109 109),Z3881⟩,⟨Z719,Z1764,(R (R (R u53 Z2721 53) u55 55) u61 61),Z4108⟩,⟨(R u82 Z997 82),Z2013,(R u126 (R u125 Z3208 125) 126),(R u82 Z997 82)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z1264,Z2233,Z3721⟩,⟨(R Z534 u15 15),(R u29 Z1452 29),Z2460,Z3916⟩,⟨Z814,(R u34 Z1800 34),Z2872,Z814⟩,⟨(R (R (R Z1071 u81 81) u93 93) u117 117),Z2045,Z3317,(R (R (R Z1071 u81 81) u93 93) u117 117)⟩⟩,⟨⟨Z293,(R u82 Z1334 82),Z2258,Z3786⟩,⟨Z594,(R u126 Z1542 126),(R (R Z2620 u55 55) u59 59),Z3952⟩,⟨(R u82 Z906 82),Z1850,(R u57 Z2922 57),(R u82 Z906 82)⟩,⟨(R u7 Z1135 7),(R u57 Z2074 57),Z3432,(R u7 Z1135 7)⟩⟩,⟨⟨Z405,Z1394,(R (R u45 Z2300 45) u61 61),Z3829⟩,⟨Z618,Z1649,(R Z2673 u50 50),Z4030⟩,⟨Z951,(R u98 Z1936 98),Z3089,Z951⟩,⟨Z1196,(R u98 Z2148 98),Z3574,Z1196⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1210,(R u98 Z2158 98),Z3589⟩,⟨(R u1 Z424 1),Z1404,(R u45 Z2333 45),Z3841⟩,⟨(R (R (R Z668 u79 79) u93 93) u109 109),(R (R Z1657 u95 95) u128 128),Z2682,Z4041⟩,⟨Z963,(R u98 Z1944 98),(R Z3096 u59 59),Z963⟩⟩,⟨⟨(R Z139 u71 71),Z1229,(R (R Z2217 u111 111) u123 123),Z3639⟩,⟨Z504,Z1432,(R u63 (R u45 Z2396 45) 63),Z3886⟩,⟨Z777,Z1778,(R u53 Z2756 53),Z4122⟩,⟨(R u82 Z1008 82),Z2025,(R u126 Z3220 126),(R u82 Z1008 82)⟩⟩,⟨⟨(R u65 Z227 65),(R u18 Z1302 18),Z2241,Z3735⟩,⟨Z548,(R (R (R u29 Z1473 29) u31 31) u61 61),(R (R Z2482 u111 111) u128 128),Z3928⟩,⟨Z819,(R u34 Z1813 34),(R Z2883 u55 55),Z819⟩,⟨(R u18 Z1094 18),Z2053,Z3327,(R u18 Z1094 18)⟩⟩,⟨⟨(R (R u7 Z322 7) u15 15),(R (R Z1364 u31 31) u59 59),Z2266,Z3799⟩,⟨Z600,Z1618,(R (R Z2645 u119 119) u123 123),(R (R Z3964 u15 15) u79 79)⟩,⟨Z922,(R u53 (R u45 Z1872 45) 53),(R (R (R u57 Z2938 57) u59 59) u61 61),Z922⟩,⟨(R (R (R Z1179 u71 71) u95 95) u119 119),(R (R (R Z2111 u97 97) u109 109) u121 121),Z3495,(R (R (R Z1179 u71 71) u95 95) u119 119)⟩⟩⟩,⟨⟨⟨Z88,Z1214,Z2166,Z3595⟩,⟨(R u65 Z443 65),Z1412,(R u126 Z2367 126),Z3858⟩,⟨Z695,(R u98 Z1739 98),Z2693,Z4067⟩,⟨(R Z967 u81 81),Z1958,Z3117,(R Z967 u81 81)⟩⟩,⟨⟨Z176,Z1233,(R (R Z2221 u111 111) u123 123),Z3682⟩,⟨Z512,Z1438,Z2448,Z3900⟩,⟨Z791,Z1789,(R u126 Z2794 126),Z4154⟩,⟨(R u82 Z1012 82),Z2031,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R u82 Z1012 82)⟩⟩,⟨⟨(R Z244 u71 71),(R u82 Z1322 82),Z2250,Z3741⟩,⟨(R Z560 u79 79),(R u29 Z1503 29),(R Z2487 u128 128),Z3936⟩,⟨Z823,(R u98 Z1829 98),Z2901,Z823⟩,⟨(R u82 Z1113 82),Z2057,Z3337,(R u82 Z1113 82)⟩⟩,⟨⟨Z398,Z1381,Z2270,Z3805⟩,⟨Z611,(R Z1628 u31 31),Z2653,(R (R Z3972 u15 15) u79 79)⟩,⟨Z935,(R u34 Z1906 34),(R (R Z2991 u50 50) u62 62),Z935⟩,⟨Z1184,Z2117,Z3515,Z1184⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1218,Z2185,Z3616⟩,⟨(R u65 Z450 65),Z1423,(R u126 Z2371 126),Z3868⟩,⟨Z715,Z1752,(R Z2699 u114 114),Z4075⟩,⟨(R u18 Z983 18),(R (R (R Z2009 u71 71) u111 111) u119 119),(R Z3121 u123 123),(R u18 Z983 18)⟩⟩,⟨⟨(R Z188 u66 66),(R u57 Z1245 57),Z2228,Z3716⟩,⟨Z528,Z1442,Z2457,Z3909⟩,⟨Z795,(R Z1795 u97 97),Z2859,Z795⟩,⟨(R u53 (R u29 Z1038 29) 53),Z2042,(R u63 Z3272 63),(R u53 (R u29 Z1038 29) 53)⟩⟩,⟨⟨Z282,(R u82 Z1329 82),Z2255,Z3763⟩,⟨Z584,(R u126 Z1539 126),(R (R Z2615 u55 55) u59 59),Z3946⟩,⟨(R Z828 u79 79),(R u98 Z1839 98),(R (R Z2909 u119 119) u128 128),(R Z828 u79 79)⟩,⟨(R u82 Z1120 82),Z2063,Z3417,(R u82 Z1120 82)⟩⟩,⟨⟨(R Z402 u71 71),(R Z1391 u123 123),(R u45 Z2285 45),Z3817⟩,⟨Z615,Z1643,Z2664,Z4019⟩,⟨(R Z941 u17 17),(R u34 Z1917 34),(R (R Z3015 u114 114) u121 121),(R Z941 u17 17)⟩,⟨Z1190,(R u34 Z2132 34),Z3540,Z1190⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1225,(R Z2196 u59 59),Z3620⟩,⟨Z486,Z1427,(R u63 (R u45 Z2385 45) 63),Z3882⟩,⟨Z720,(R Z1768 u33 33),(R (R (R u53 Z2722 53) u55 55) u61 61),Z4112⟩,⟨(R u82 Z998 82),Z2016,(R u126 (R u125 Z3209 125) 126),(R u82 Z998 82)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z1286 u81 81) u93 93) u121 121),Z2235,Z3722⟩,⟨Z541,(R u29 Z1464 29),Z2472,Z3918⟩,⟨Z815,(R u34 Z1801 34),Z2878,Z815⟩,⟨(R (R (R Z1074 u81 81) u93 93) u117 117),Z2046,Z3318,(R (R (R Z1074 u81 81) u93 93) u117 117)⟩⟩,⟨⟨(R Z296 u66 66),Z1337,Z2259,Z3787⟩,⟨Z595,(R u126 Z1545 126),Z2630,Z3955⟩,⟨(R u82 Z907 82),Z1852,(R u57 Z2932 57),(R u82 Z907 82)⟩,⟨(R (R Z1151 u31 31) u55 55),(R u57 (R u45 Z2076 45) 57),Z3458,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨Z406,Z1395,(R (R u45 Z2302 45) u61 61),Z3830⟩,⟨(R u45 (R u29 Z628 29) 45),(R Z1653 u95 95),Z2678,Z4032⟩,⟨Z952,(R u98 Z1937 98),Z3091,Z952⟩,⟨Z1197,(R u98 Z2151 98),Z3575,Z1197⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1211,(R u98 Z2160 98),Z3591⟩,⟨(R u65 Z434 65),Z1406,(R u45 Z2336 45),Z3847⟩,⟨(R (R (R Z670 u79 79) u93 93) u109 109),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2690,Z4044⟩,⟨(R Z964 u81 81),(R u98 Z1948 98),Z3111,(R Z964 u81 81)⟩⟩,⟨⟨Z172,Z1230,(R Z2218 u111 111),Z3641⟩,⟨(R Z507 u66 66),Z1433,(R u63 Z2399 63),Z3895⟩,⟨Z788,Z1779,(R u53 Z2757 53),Z4135⟩,⟨(R u82 Z1009 82),Z2027,(R u126 Z3221 126),(R u82 Z1009 82)⟩⟩,⟨⟨(R u65 Z237 65),(R u18 Z1303 18),Z2242,Z3737⟩,⟨Z554,Z1500,(R (R Z2484 u111 111) u128 128),Z3929⟩,⟨Z820,(R u98 Z1826 98),(R Z2884 u55 55),Z820⟩,⟨(R u82 Z1103 82),Z2054,Z3328,(R u82 Z1103 82)⟩⟩,⟨⟨Z353,(R (R Z1366 u31 31) u59 59),Z2267,Z3800⟩,⟨Z601,Z1620,(R (R (R Z2646 u113 113) u119 119) u123 123),(R (R Z3966 u15 15) u79 79)⟩,⟨Z924,Z1882,Z2965,Z924⟩,⟨(R (R (R Z1180 u71 71) u95 95) u119 119),(R (R Z2112 u97 97) u109 109),Z3496,(R (R (R Z1180 u71 71) u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z1215,Z2170,Z3596⟩,⟨(R u65 Z446 65),Z1413,Z2368,Z3860⟩,⟨Z703,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2695 u114 114),Z4068⟩,⟨(R u18 Z971 18),(R Z1979 u55 55),(R (R Z3118 u123 123) u128 128),(R u18 Z971 18)⟩⟩,⟨⟨Z184,Z1234,(R (R Z2222 u111 111) u123 123),Z3683⟩,⟨Z516,Z1439,Z2450,Z3903⟩,⟨Z792,Z1790,Z2795,Z4156⟩,⟨Z1021,Z2039,(R u63 Z3269 63),Z1021⟩⟩,⟨⟨Z275,(R u82 Z1323 82),Z2252,Z3756⟩,⟨(R Z564 u79 79),(R u29 Z1506 29),(R u57 (R u53 Z2499 53) 57),Z3938⟩,⟨(R Z824 u79 79),(R u98 Z1836 98),Z2904,(R Z824 u79 79)⟩,⟨(R u82 Z1114 82),Z2058,Z3339,(R u82 Z1114 82)⟩⟩,⟨⟨Z399,(R Z1388 u95 95),Z2273,Z3806⟩,⟨Z612,(R Z1629 u31 31),Z2654,(R (R Z3975 u15 15) u79 79)⟩,⟨Z936,(R u34 Z1910 34),(R u126 Z3003 126),Z936⟩,⟨Z1186,(R u34 Z2119 34),Z3536,Z1186⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1222,(R Z2191 u59 59),Z3617⟩,⟨(R u65 Z452 65),Z1424,(R u126 Z2374 126),Z3875⟩,⟨Z716,Z1754,(R u53 Z2707 53),Z4077⟩,⟨(R u18 Z985 18),(R (R (R Z2010 u71 71) u111 111) u119 119),(R (R Z3122 u123 123) u128 128),(R u18 Z985 18)⟩⟩,⟨⟨(R Z190 u66 66),(R u57 (R u29 Z1248 29) 57),Z2229,Z3718⟩,⟨Z532,Z1444,Z2458,Z3912⟩,⟨Z796,(R Z1796 u97 97),Z2870,Z796⟩,⟨(R u53 (R u29 Z1043 29) 53),Z2043,(R u63 Z3273 63),(R u53 (R u29 Z1043 29) 53)⟩⟩,⟨⟨Z287,(R u82 Z1331 82),Z2256,Z3764⟩,⟨Z588,Z1540,(R (R Z2616 u55 55) u59 59),Z3949⟩,⟨Z829,(R u98 Z1840 98),(R (R Z2910 u119 119) u128 128),Z829⟩,⟨Z1129,Z2064,Z3422,Z1129⟩⟩,⟨⟨(R Z403 u71 71),(R (R Z1392 u95 95) u123 123),(R (R u45 Z2297 45) u61 61),Z3823⟩,⟨Z616,Z1644,Z2665,Z4022⟩,⟨Z948,(R u34 Z1922 34),Z3071,Z948⟩,⟨Z1191,(R u34 Z2134 34),Z3543,Z1191⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1226,Z2200,Z3632⟩,⟨Z497,Z1428,(R u63 Z2388 63),Z3883⟩,⟨Z721,(R Z1769 u33 33),(R (R (R u53 Z2724 53) u55 55) u61 61),Z4115⟩,⟨(R u82 Z999 82),Z2019,(R u126 (R u125 Z3210 125) 126),(R u82 Z999 82)⟩⟩,⟨⟨(R u1 Z211 1),Z1288,Z2236,Z3724⟩,⟨Z542,(R (R (R u29 Z1469 29) u31 31) u61 61),Z2474,(R (R Z3919 u15 15) u79 79)⟩,⟨Z816,(R u34 Z1802 34),(R Z2880 u55 55),Z816⟩,⟨Z1076,Z2047,Z3319,Z1076⟩⟩,⟨⟨(R u7 Z303 7),Z1341,Z2261,Z3789⟩,⟨Z597,(R u126 Z1546 126),(R (R (R Z2641 u113 113) u119 119) u123 123),Z3957⟩,⟨(R u82 Z910 82),(R u53 (R u45 Z1860 45) 53),(R (R (R u57 Z2933 57) u59 59) u61 61),(R u82 Z910 82)⟩,⟨(R (R Z1176 u71 71) u95 95),(R u57 Z2080 57),Z3488,(R (R Z1176 u71 71) u95 95)⟩⟩,⟨⟨(R u1 Z415 1),Z1399,Z2329,Z3835⟩,⟨(R u45 (R u29 Z637 29) 45),(R (R Z1654 u95 95) u128 128),Z2679,Z4035⟩,⟨Z960,(R u98 Z1938 98),(R Z3092 u59 59),Z960⟩,⟨Z1199,(R u98 Z2152 98),Z3577,Z1199⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1212,(R u98 Z2161 98),Z3593⟩,⟨(R u65 Z437 65),Z1407,Z2342,Z3849⟩,⟨Z674,(R u98 Z1735 98),Z2691,Z4046⟩,⟨(R Z965 u81 81),(R u98 Z1950 98),Z3112,(R Z965 u81 81)⟩⟩,⟨⟨Z174,Z1231,(R (R Z2219 u111 111) u123 123),Z3642⟩,⟨(R Z509 u66 66),Z1436,Z2435,Z3896⟩,⟨Z789,Z1780,(R (R Z2779 u50 50) u62 62),Z4137⟩,⟨(R u82 Z1010 82),Z2028,(R (R u126 Z3229 126) u128 128),(R u82 Z1010 82)⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1316 82),Z2243,Z3738⟩,⟨Z558,(R u29 Z1501 29),(R (R Z2485 u111 111) u128 128),Z3931⟩,⟨Z821,(R u98 Z1827 98),Z2897,Z821⟩,⟨(R u82 Z1107 82),Z2055,Z3333,(R u82 Z1107 82)⟩⟩,⟨⟨Z393,(R (R Z1367 u31 31) u59 59),Z2268,Z3801⟩,⟨Z606,Z1623,Z2647,(R (R Z3969 u15 15) u79 79)⟩,⟨Z926,(R (R (R Z1903 u97 97) u109 109) u117 117),(R u57 Z2968 57),Z926⟩,⟨(R (R (R Z1181 u71 71) u95 95) u119 119),(R (R (R Z2115 u97 97) u109 109) u121 121),Z3498,(R (R (R Z1181 u71 71) u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z1216,Z2174,Z3613⟩,⟨(R u65 Z447 65),Z1414,(R u126 Z2369 126),Z3861⟩,⟨Z707,Z1746,(R Z2696 u114 114),Z4070⟩,⟨(R u18 Z972 18),(R (R Z2005 u111 111) u119 119),(R (R Z3119 u123 123) u128 128),(R u18 Z972 18)⟩⟩,⟨⟨Z185,Z1235,Z2223,Z3684⟩,⟨Z521,Z1440,Z2453,Z3906⟩,⟨Z793,Z1792,(R u126 Z2799 126),Z4163⟩,⟨Z1023,Z2040,(R u63 Z3270 63),Z1023⟩⟩,⟨⟨Z277,(R u82 Z1325 82),Z2253,Z3758⟩,⟨Z565,(R u29 Z1508 29),Z2594,(R (R Z3940 u15 15) u79 79)⟩,⟨(R Z825 u79 79),(R u98 Z1837 98),(R (R Z2906 u119 119) u128 128),(R Z825 u79 79)⟩,⟨(R u82 Z1115 82),Z2059,Z3341,(R u82 Z1115 82)⟩⟩,⟨⟨(R Z400 u71 71),(R (R Z1389 u95 95) u123 123),(R u45 Z2281 45),Z3810⟩,⟨Z613,(R Z1630 u31 31),Z2655,(R (R Z3977 u15 15) u79 79)⟩,⟨(R Z938 u17 17),(R u34 Z1911 34),(R u126 Z3004 126),(R Z938 u17 17)⟩,⟨Z1187,(R u34 Z2125 34),Z3538,Z1187⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1223,(R Z2193 u59 59),Z3618⟩,⟨Z459,Z1425,(R u126 Z2375 126),Z3880⟩,⟨Z718,Z1763,(R u53 Z2719 53),Z4105⟩,⟨Z995,Z2011,(R Z3123 u128 128),Z995⟩⟩,⟨⟨(R Z191 u66 66),(R u57 (R u29 Z1254 29) 57),Z2230,Z3719⟩,⟨(R Z533 u15 15),Z1446,Z2459,Z3914⟩,⟨Z797,Z1799,Z2871,Z797⟩,⟨Z1052,Z2044,(R u63 Z3274 63),Z1052⟩⟩,⟨⟨Z288,(R u82 Z1332 82),Z2257,Z3784⟩,⟨Z593,(R u126 Z1541 126),(R (R Z2619 u55 55) u59 59),Z3950⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z1841 98),(R Z2911 u128 128),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1130,(R u57 Z2067 57),Z3427,Z1130⟩⟩,⟨⟨(R Z404 u71 71),(R (R Z1393 u95 95) u123 123),(R (R u45 Z2299 45) u61 61),Z3826⟩,⟨Z617,Z1646,(R Z2671 u50 50),Z4025⟩,⟨Z950,(R u98 Z1932 98),Z3086,Z950⟩,⟨Z1192,(R u98 Z2145 98),Z3572,Z1192⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1227,Z2205,Z3633⟩,⟨Z498,Z1429,(R u63 Z2390 63),Z3884⟩,⟨Z722,(R Z1770 u33 33),(R (R (R u53 Z2726 53) u55 55) u61 61),Z4118⟩,⟨(R u82 Z1000 82),Z2020,(R u126 (R u125 Z3211 125) 126),(R u82 Z1000 82)⟩⟩,⟨⟨(R u65 Z225 65),(R u18 Z1290 18),Z2239,Z3726⟩,⟨Z546,(R (R (R u29 Z1470 29) u31 31) u61 61),Z2476,Z3923⟩,⟨Z817,(R u34 Z1803 34),(R Z2881 u55 55),Z817⟩,⟨(R u18 Z1088 18),Z2051,Z3323,(R u18 Z1088 18)⟩⟩,⟨⟨(R u7 Z310 7),Z1343,Z2262,Z3791⟩,⟨Z598,Z1606,(R (R (R Z2642 u113 113) u119 119) u123 123),Z3959⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u53 (R u45 Z1866 45) 53),(R (R (R u57 Z2934 57) u59 59) u61 61),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R (R Z1177 u95 95) u119 119),(R u57 (R u45 Z2083 45) 57),Z3489,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u1 Z417 1),Z1400,(R u45 Z2330 45),Z3837⟩,⟨(R u45 (R u29 Z638 29) 45),(R (R Z1655 u95 95) u128 128),Z2680,Z4038⟩,⟨Z961,(R u98 Z1942 98),(R Z3093 u59 59),Z961⟩,⟨Z1200,(R u98 Z2154 98),Z3578,Z1200⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
