import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s2362182 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 97318524526737) (lf 14564368595) (lf 3309867)) (node (lf 81605370723237347941498886) (lf 4362543159) (lf 105181121517887267174711324) (lf 3309933)) (node (lf 1261056277933637640) (lf 14228750536) (lf 13577380161132188991536) (lf 138550679928886)) (node (lf 3825606697) (lf 44535523139599) (lf 16913416410) (lf 3825606697))) (node (node (lf 11208351879) (lf 8855301943827363070096) (lf 1540278906820018198) (lf 3408193)) (node (lf 7674638247921714299016) (lf 136902151184553) (lf 1982691) (lf 3187075)) (node (lf 1286173) (lf 127008023044231) (lf 1666395641519685682) (lf 138552290541646)) (node (lf 96218878664843) (lf 5436465225) (lf 8658067569) (lf 96218878664843))) (node (node (lf 9597722763) (lf 7852171315) (lf 8120901717) (lf 3359055)) (node (lf 12013723795) (lf 8389140541) (lf 66527500755017) (lf 113259361976336)) (node (lf 157231907782670) (lf 15638143177) (lf 68727597867093) (lf 133056342933606)) (node (lf 11879686285) (lf 132505178546321) (lf 3449251) (lf 11879686285))) (node (node (lf 112710479093899) (lf 1396146674501828646) (lf 14832853203) (lf 3342685)) (node (lf 450583) (lf 1441222253865304120) (lf 68727060930637) (lf 131951865233436)) (node (lf 56628003266567) (lf 6241755211) (lf 13872528070710125199448) (lf 56628003266567)) (node (lf 96768768688294) (lf 133604958691475) (lf 3522845) (lf 96768768688294)))) (node (node (node (lf 9799024774) (lf 106114751783057) (lf 14832836821) (lf 3211569)) (node (lf 113809185431687) (lf 4362543157) (lf 121510733389981) (lf 3482023)) (node (lf 6107144219) (lf 56630687948871) (lf 132507057856689) (lf 1572928)) (node (lf 12416524455) (lf 1504246261309063182) (lf 14020102025498824900668) (lf 12416524455))) (node (node (lf 13356032135) (lf 7717953587) (lf 118211661586583) (lf 3522881)) (node (lf 1543675923) (lf 4094058539) (lf 128108608643239) (lf 3416479)) (node (lf 103914654638235) (lf 1646665) (lf 134706483716307) (lf 131955757547606)) (node (lf 3288703019) (lf 7583965261) (lf 1056889) (lf 3288703019))) (node (node (lf 10403045515) (lf 7852236853) (lf 991321) (lf 3244369)) (node (lf 14161436819) (lf 68723839311917) (lf 13282160193960348811304) (lf 1179664)) (node (lf 12886220944) (lf 50033081294923) (lf 136905641320661) (lf 1982578)) (node (lf 15906218125) (lf 1728595) (lf 3383707) (lf 15906218125))) (node (node (lf 1171471) (lf 101717107957927) (lf 14698504347) (lf 3440993)) (node (lf 5838659603) (lf 106115557171361) (lf 139104396091597) (lf 100067235512366)) (node (lf 127005338443943) (lf 7315496973) (lf 136905641238745) (lf 127005338443943)) (node (lf 96218677297294) (lf 981902380739747986) (lf 3473695) (lf 96218677297294)))) (node (node (node (lf 1543626759) (lf 132504104607917) (lf 16443416725) (lf 3506487)) (node (lf 783705509597364358) (lf 8120705081) (lf 995415378645057692) (lf 3539315)) (node (lf 6107127819) (lf 118211393167559) (lf 132506990739632) (lf 138551351017536)) (node (lf 15637815465) (lf 114912858267791) (lf 16980549853) (lf 15637815465))) (node (node (lf 1138699) (lf 11289920813158069854226) (lf 118211594469526) (lf 3293509)) (node (lf 5570224147) (lf 172627352502314) (lf 127558852821158) (lf 3408255)) (node (lf 8117414157133615939732) (lf 7047094345) (lf 16309313715) (lf 126458467762266)) (node (lf 3288702989) (lf 7583965201) (lf 1056833) (lf 3288702989))) (node (node (lf 13624369291) (lf 16443154611) (lf 136354006204616) (lf 3408215)) (node (lf 99516339626131) (lf 139101174472877) (lf 136904835915977) (lf 138548129792016)) (node (lf 1482921) (lf 120410416455883) (lf 136905641074869) (lf 136355548954736)) (node (lf 26941189316623) (lf 50033618214931) (lf 3244303) (lf 26941189316623))) (node (node (lf 5301739535) (lf 101167352135846) (lf 6241869901) (lf 3539297)) (node (lf 118209782145171) (lf 106115490054320) (lf 138554573168812) (lf 105565330604086)) (node (lf 127005875364007) (lf 13758980237) (lf 136905574121688) (lf 127005875364007)) (node (lf 35737416622097) (lf 5973385299) (lf 3195173) (lf 35737416622097)))) (node (node (node (lf 4764917767) (lf 132503030800529) (lf 48934106488855) (lf 3506491)) (node (lf 44533509398543) (lf 106115288719529) (lf 193522637176912) (lf 3375481)) (node (lf 120407060603019) (lf 118210990497927) (lf 1990771) (lf 1687630)) (node (lf 1400875) (lf 114363102445710) (lf 139104664527037) (lf 1400875))) (node (node (lf 2885804043) (lf 133052988022930) (lf 5973401673) (lf 3342663)) (node (lf 10403094675) (lf 1548349) (lf 1908841) (lf 3539327)) (node (lf 1812127759) (lf 15638012103) (lf 2007157) (lf 136354072559706)) (node (lf 11879686315) (lf 132505178595529) (lf 3227907) (lf 11879686315))) (node (node (lf 86321394720907) (lf 12685058197) (lf 1558296054712647754) (lf 3359067)) (node (lf 116560313360530) (lf 1135012671898681516) (lf 1080992019110232232) (lf 117658213859356)) (node (lf 30239724216359) (lf 113263389532298) (lf 2039929) (lf 30239724216359)) (node (lf 1360112928808026126) (lf 12470512453668838203410) (lf 3424537) (lf 1360112928808026126))) (node (node (lf 3154239495) (lf 100617260679318) (lf 6241820701) (lf 3211625)) (node (lf 117659959222418) (lf 178126521466952) (lf 62129722695729) (lf 126456051843126)) (node (lf 1035923583082487942) (lf 15906611405) (lf 136904768684216) (lf 1035923583082487942)) (node (lf 62126769446953) (lf 5973385237) (lf 3162407) (lf 62126769446953))))) (node (node (node (node (lf 1138823) (lf 132503030849709) (lf 14832804051) (lf 3457327)) (node (lf 96216999387275) (lf 66524816023607) (lf 139103053766869) (lf 3342701)) (node (lf 1269787) (lf 1630279) (lf 13577380161132188794928) (lf 113262583201856)) (node (lf 7046832169) (lf 44535523106831) (lf 2072701) (lf 7046832169))) (node (node (lf 13355835527) (lf 1466419) (lf 119311441748167) (lf 3440961)) (node (lf 7674638256168252850312) (lf 864792845495992488) (lf 1892455) (lf 3219847)) (node (lf 51129237069845) (lf 963883583378350214) (lf 16443662563) (lf 119861129461846)) (node (lf 11678351531) (lf 7583965263) (lf 1056893) (lf 11678351531))) (node (node (lf 10403029131) (lf 4094107701) (lf 729173) (lf 3457359)) (node (lf 14161207443) (lf 8389107757) (lf 66527500754985) (lf 117657408552976)) (node (lf 106113677893777) (lf 14564270217) (lf 68727597867061) (lf 136354877866086)) (node (lf 15906250925) (lf 1080978823360118984) (lf 3482023) (lf 15906250925))) (node (node (lf 112711552835723) (lf 1396146674501828630) (lf 121510733439131) (lf 3318163)) (node (lf 712727) (lf 1441222253865304112) (lf 68727060930605) (lf 133051376877596)) (node (lf 10847144907794660253702) (lf 6241787981) (lf 13872528070710125199416) (lf 10847144907794660253702)) (node (lf 792729753094504590) (lf 133605361377491) (lf 3359007) (lf 792729753094504590)))) (node (node (node (lf 1105927) (lf 132504104607919) (lf 16443449557) (lf 3162419)) (node (lf 113811198713999) (lf 66524816023605) (lf 139103053717661) (lf 3506545)) (node (lf 221203) (lf 56630687883271) (lf 132507057660081) (lf 131954281152576)) (node (lf 11342766217) (lf 1504246261309030414) (lf 14020102025498824769596) (lf 11342766217))) (node (node (lf 2751602697) (lf 3691405331) (lf 118761685926086) (lf 3547567)) (node (lf 1812111379) (lf 4094058523) (lf 128108608413863) (lf 3539325)) (node (lf 103914654638221) (lf 5436416071) (lf 134706483716275) (lf 133055269191766)) (node (lf 4094009387) (lf 5436448785) (lf 8658034753) (lf 4094009387))) (node (node (lf 11476787339) (lf 12416622771) (lf 136903762043093) (lf 3162451)) (node (lf 7748434236364146507923) (lf 106115557138589) (lf 136905372803303) (lf 131951059927056)) (node (lf 434217) (lf 50033081278475) (lf 136905641320629) (lf 2031736)) (node (lf 1433647) (lf 50033618231379) (lf 3227913) (lf 1433647))) (node (node (lf 1140973579) (lf 101717107957911) (lf 990912328639266970) (lf 3473761)) (node (lf 3691175943) (lf 106115557105825) (lf 139104396091565) (lf 105564793733166)) (node (lf 100616656707719) (lf 14027432139) (lf 136905641238713) (lf 100616656707719)) (node (lf 1450033) (lf 1089988771796639890) (lf 3490079) (lf 1450033)))) (node (node (node (lf 2617368583) (lf 132503030833297) (lf 9003002018649834406036) (lf 3522871)) (node (lf 927820697673220230) (lf 8120639529) (lf 6241853521) (lf 3309941)) (node (lf 745499) (lf 127007486189767) (lf 132506990543024) (lf 117661569302606)) (node (lf 12416524425) (lf 114363102478534) (lf 16980549821) (lf 12416524425))) (node (node (lf 1006739467) (lf 100617462112403) (lf 1777753) (lf 3342661)) (node (lf 3422773267) (lf 172627352502298) (lf 1044962122311188646) (lf 3441023)) (node (lf 8117414157133615939724) (lf 5436416009) (lf 16309182643) (lf 1785946)) (node (lf 7315267629) (lf 101553901283135817486237712) (lf 3162371) (lf 7315267629))) (node (node (lf 13624500363) (lf 12685090997) (lf 1794139) (lf 3424599)) (node (lf 117108525670547) (lf 139101174472861) (lf 136904835915945) (lf 100066027552796)) (node (lf 1482925) (lf 113813212455051) (lf 1117027414004367540) (lf 138554572243056)) (node (lf 1360113478899417126) (lf 63227757748243) (lf 3178773) (lf 1360113478899417126))) (node (node (lf 3154239499) (lf 101167352135830) (lf 8389369947) (lf 3309923)) (node (lf 118209782145159) (lf 106115490054304) (lf 131957301805228) (lf 113261912113206)) (node (lf 127005338427527) (lf 14832771277) (lf 136905574121656) (lf 127005338427527)) (node (lf 62126769446959) (lf 6241820755) (lf 3227941) (lf 62126769446959)))) (node (node (node (lf 11208302727) (lf 132504104607889) (lf 1540279456911474758) (lf 3522875)) (node (lf 97317584773263) (lf 136902151184567) (lf 193522637144144) (lf 3424633)) (node (lf 119857237680274) (lf 127008023109831) (lf 64329148424243) (lf 131955220676686)) (node (lf 3154485291) (lf 113813011087502) (lf 1139544861982818492) (lf 3154485291))) (node (node (lf 5033287691) (lf 1482805) (lf 8120901719) (lf 3244363)) (node (lf 12013707411) (lf 4362575925) (lf 66528037642343) (lf 95667175669776)) (node (lf 19193348118) (lf 13490512009) (lf 68727597867123) (lf 138553095848026)) (node (lf 12684992683) (lf 114912858284177) (lf 3293443) (lf 12684992683))) (node (node (lf 95117487743115) (lf 16443220149) (lf 1558296054712647706) (lf 3391835)) (node (lf 1237015) (lf 1135011022027194524) (lf 1117020816129196200) (lf 119857237147676)) (node (lf 56628003282983) (lf 119860459298954) (lf 66528306077785) (lf 56628003282983)) (node (lf 97318524510375) (lf 120410953392339) (lf 3490073) (lf 97318524510375))) (node (node (lf 5301723143) (lf 1515577) (lf 8389369933) (lf 3309929)) (node (lf 117659959222406) (lf 1679561) (lf 62129722499121) (lf 1490998)) (node (lf 1035927981128999046) (lf 15906480269) (lf 2072819) (lf 1035927981128999046)) (node (lf 62126769446929) (lf 7852499029) (lf 3211559) (lf 62126769446929))))) (node (node (node (node (lf 1204359) (lf 106114751783081) (lf 16443416787) (lf 3506479)) (node (lf 113809185431691) (lf 66524279136297) (lf 121510733455517) (lf 3375473)) (node (lf 237595) (lf 56630151028807) (lf 13577380161131920359472) (lf 119859653066816)) (node (lf 7046897705) (lf 43435743043599) (lf 68727329235005) (lf 7046897705))) (node (node (lf 11208417415) (lf 3691421747) (lf 119311441748119) (lf 3473729)) (node (lf 7674638256168252833928) (lf 1116994424628740264) (lf 57731273482279) (lf 3375485)) (node (lf 10478164998020038606868) (lf 1035941177416278150) (lf 16443662547) (lf 126458199326806)) (node (lf 11544125578) (lf 5436465169) (lf 8658067521) (lf 11544125578))) (node (node (lf 11476770955) (lf 3825639445) (lf 8120901705) (lf 3490127)) (node (lf 12013756563) (lf 8389107741) (lf 66528037642313) (lf 119856431841296)) (node (lf 10805805200) (lf 15638012041) (lf 13724936101522781667380) (lf 138553901154406)) (node (lf 12684992653) (lf 941365585509941392) (lf 3514795) (lf 12684992653))) (node (node (lf 112711552966797) (lf 1396146674501730326) (lf 14832853195) (lf 3375457)) (node (lf 5838921751) (lf 1441222253865271344) (lf 1639371844329504812) (lf 136349911810076)) (node (lf 10847144912192706764806) (lf 5436448781) (lf 13872528070710125068344) (lf 10847144912192706764806)) (node (lf 96768768688270) (lf 120410953375891) (lf 3408159) (lf 96768768688270)))) (node (node (node (lf 1006706695) (lf 132503030849681) (lf 14564368533) (lf 3359031)) (node (lf 113811198697611) (lf 4362543145) (lf 139103053652125) (lf 3539313)) (node (lf 6107127827) (lf 12027664488512367419398) (lf 132506789224625) (lf 133053792796736)) (node (lf 15637749927) (lf 1504245711217672206) (lf 14020102025498287898684) (lf 15637749927))) (node (node (lf 9740205152083120300038) (lf 7717969971) (lf 118761685926038) (lf 3178821)) (node (lf 1812127763) (lf 4093992987) (lf 127008828350631) (lf 3359103)) (node (lf 6936696433977169445004) (lf 5973286983) (lf 134706483585203) (lf 136353804124246)) (node (lf 7315234859) (lf 7583965257) (lf 1056881) (lf 7315234859))) (node (node (lf 13624270987) (lf 12685058227) (lf 136903762043081) (lf 3293523)) (node (lf 1220629) (lf 139101174472885) (lf 132506789404873) (lf 133050571571216)) (node (lf 160532187676712) (lf 1486230763086635018) (lf 139104933028053) (lf 2064508)) (node (lf 26941189349415) (lf 63227757764691) (lf 3244301) (lf 26941189349415))) (node (node (lf 1140973575) (lf 101717107859607) (lf 1810525) (lf 3490145)) (node (lf 5838659591) (lf 106115288670369) (lf 132507057627309) (lf 1425454)) (node (lf 127005875314855) (lf 14832738507) (lf 136905641107641) (lf 127005875314855)) (node (lf 35737416622125) (lf 1089990970819895442) (lf 3522847) (lf 35737416622125)))) (node (node (node (lf 4764852231) (lf 106114751733905) (lf 1761367) (lf 3359035)) (node (lf 927837190347636870) (lf 106115288719541) (lf 193520221225040) (lf 3342709)) (node (lf 6107127819) (lf 113812943986823) (lf 132506722107568) (lf 119860592590926)) (node (lf 15637881001) (lf 936862535504150670) (lf 16980484317) (lf 15637881001))) (node (node (lf 2885787659) (lf 133602945179827) (lf 5973401685) (lf 3162439)) (node (lf 5570256915) (lf 172627352436762) (lf 127558852591782) (lf 3473791)) (node (lf 8117414155484147122316) (lf 14027399367) (lf 133605898215603) (lf 131956025983066)) (node (lf 7315365933) (lf 132505178595533) (lf 3187075) (lf 7315365933))) (node (node (lf 7453250302387237781643) (lf 12416622741) (lf 51133398278171) (lf 3490135)) (node (lf 117110136348821) (lf 139100905971869) (lf 136905372803273) (lf 105563585773596)) (node (lf 12081004712) (lf 120410282221707) (lf 1135041812513849524) (lf 136355683172466)) (node (lf 1360113478899417102) (lf 12470404365078758055954) (lf 3227925) (lf 1360113478899417102))) (node (node (lf 5301723147) (lf 828762948696850582) (lf 6241869853) (lf 3342691)) (node (lf 100065692762246) (lf 106115489988768) (lf 138554371571884) (lf 117659958689846)) (node (lf 127005875298439) (lf 15906513101) (lf 136905573990584) (lf 127005875298439)) (node (lf 62125695688721) (lf 6241853525) (lf 3309861) (lf 62125695688721)))) (node (node (node (lf 13355786375) (lf 7084346957107568115856) (lf 1540279456911474710) (lf 3350935)) (node (lf 114909770817679) (lf 136901614297257) (lf 23757373539) (lf 3449251)) (node (lf 119857237680266) (lf 118211393151111) (lf 1666395641519816786) (lf 133054732320846)) (node (lf 3154468875) (lf 1712209) (lf 3129472) (lf 3154468875))) (node (node (lf 2885902347) (lf 3825639475) (lf 729175) (lf 3293515)) (node (lf 14161191059) (lf 4362575917) (lf 62129454243913) (lf 100065222246416)) (node (lf 19193348110) (lf 14564335817) (lf 66528306159701) (lf 1884262)) (node (lf 15906218155) (lf 132505178595473) (lf 3326211) (lf 15906218155))) (node (node (lf 112709673787531) (lf 9002857885867424759956) (lf 1558296054712582170) (lf 3490139)) (node (lf 188435) (lf 1581121) (lf 1117024664621220008) (lf 126454307012636)) (node (lf 30239724199943) (lf 1679437) (lf 66528305946681) (lf 30239724199943)) (node (lf 97318524477583) (lf 133605092925651) (lf 3391773) (lf 97318524477583))) (node (node (lf 43433863536647) (lf 35737953558581) (lf 6241755165) (lf 3342697)) (node (lf 5973155861) (lf 1745097) (lf 62129454063665) (lf 131953610063926)) (node (lf 3288670247) (lf 8707854109071898132620) (lf 2072795) (lf 3288670247)) (node (lf 91882494582086001678942224) (lf 6241820693) (lf 3309863) (lf 91882494582086001678942224))))) (node (node (node (node (lf 1204363) (lf 132503030849705) (lf 14295916693) (lf 3522863)) (node (lf 96216999387271) (lf 8120639543) (lf 139103053766861) (lf 3457393)) (node (lf 6107144219) (lf 56630687899719) (lf 132507057856721) (lf 126456722931776)) (node (lf 11879653543) (lf 1504246261309063238) (lf 14020102025498824900700) (lf 11879653543))) (node (node (lf 13355901063) (lf 63225610018867) (lf 119311441649815) (lf 3506497)) (node (lf 1204243) (lf 1116998273120764072) (lf 1612345848116068390) (lf 3391869)) (node (lf 10478164998020038606860) (lf 1035945575462789254) (lf 16443662515) (lf 1753174)) (node (lf 1417261) (lf 62127843434513) (lf 8658034801) (lf 1417261))) (node (node (lf 13624254603) (lf 7852204085) (lf 729161) (lf 3539279)) (node (lf 14161240211) (lf 68723839311925) (lf 66528037642281) (lf 126453501706256)) (node (lf 12886220956) (lf 1663051) (lf 139104933028083) (lf 1966192)) (node (lf 15906349229) (lf 1080978823225868432) (lf 3547567) (lf 15906349229))) (node (node (lf 918828891648401546) (lf 1396146124410372118) (lf 14698569931) (lf 3408225)) (node (lf 3691175955) (lf 106115557171377) (lf 1639378441399271468) (lf 138548935098396)) (node (lf 100617059377319) (lf 7315628109) (lf 13872528070709319761976) (lf 100617059377319)) (node (lf 96768768655502) (lf 133605092909203) (lf 3440927) (lf 96768768655502)))) (node (node (node (lf 2617319431) (lf 106114751766673) (lf 16443482325) (lf 3424567)) (node (lf 113811198697607) (lf 66524816023593) (lf 1135028616763703500) (lf 3391859)) (node (lf 221195) (lf 12027736546106405347334) (lf 132506990739664) (lf 136352327729216)) (node (lf 12416589993) (lf 114912858300615) (lf 16980549869) (lf 12416589993))) (node (node (lf 109962438189190) (lf 7717937171) (lf 118761685827734) (lf 3227973)) (node (lf 3422740499) (lf 3422904347) (lf 127558852821190) (lf 3383707)) (node (lf 8117288054694580748428) (lf 5973352521) (lf 16309313747) (lf 138552827412566)) (node (lf 4094042157) (lf 5436416017) (lf 8657969217) (lf 4094042157))) (node (node (lf 11476885643) (lf 12148170901) (lf 119311374647496) (lf 3359063)) (node (lf 10182981059645553156114) (lf 106115557073053) (lf 132506789404841) (lf 136349106503696)) (node (lf 1417385) (lf 1486237360156401674) (lf 139104933028021) (lf 133057014022256)) (node (lf 26941189349391) (lf 63228026216531) (lf 3162383) (lf 26941189349391))) (node (node (lf 3154255887) (lf 100617327796375) (lf 6241869909) (lf 3514795)) (node (lf 5838921751) (lf 869298094524989600) (lf 139104127393965) (lf 131953073193006)) (node (lf 100617059360903) (lf 15906480331) (lf 136904835801273) (lf 100617059360903)) (node (lf 35737416622121) (lf 1744981) (lf 3178789) (lf 35737416622121)))) (node (node (node (lf 2617434119) (lf 132504104607913) (lf 48934106587159) (lf 3391803)) (node (lf 1187857) (lf 136901614297269) (lf 193522637176920) (lf 3252619)) (node (lf 120407060603027) (lf 127008023060679) (lf 1085497268139327664) (lf 126457662455886)) (node (lf 15637749897) (lf 114363102478478) (lf 16980484285) (lf 15637749897))) (node (node (lf 1812062219) (lf 133602945163411) (lf 66526426882133) (lf 3211591)) (node (lf 5570453523) (lf 172626681348122) (lf 127008761233574) (lf 3506559)) (node (lf 8117414157133615890572) (lf 14564270279) (lf 1099011914909499570) (lf 133055537627226)) (node (lf 7315234829) (lf 114912858316945) (lf 3195139) (lf 7315234829))) (node (node (lf 9887797121270329483274) (lf 16443187381) (lf 51133398212635) (lf 3539287)) (node (lf 116558702747794) (lf 139100905906333) (lf 136905372803241) (lf 113260167282716)) (node (lf 1368103) (lf 120410416439435) (lf 1135043461982617780) (lf 138555109113976)) (node (lf 1360113478899384334) (lf 12470512451469814947858) (lf 3375385) (lf 1360113478899384334))) (node (node (lf 43433863536651) (lf 101167352037526) (lf 8389369941) (lf 3424615)) (node (lf 117657878806662) (lf 106115221553312) (lf 1974385) (lf 119858981978166)) (node (lf 819750800968704134) (lf 14027432077) (lf 1121530463204868280) (lf 819750800968704134)) (node (lf 62126769446957) (lf 7852466261) (lf 3326245) (lf 62126769446957)))) (node (node (node (lf 10134610055) (lf 8855234388183685070992) (lf 1540279456911376406) (lf 3375425)) (node (lf 114910844690577) (lf 136902151184565) (lf 1884387) (lf 3539321)) (node (lf 119857170497674) (lf 127007486173319) (lf 1666395641519816754) (lf 136353267253326)) (node (lf 1342097980676988938) (lf 5436465229) (lf 8658067577) (lf 1342097980676988938))) (node (node (lf 5033385995) (lf 4094074931) (lf 66526426882121) (lf 3342667)) (node (lf 10403111059) (lf 4362575901) (lf 62129454243881) (lf 105562780467216)) (node (lf 19193315342) (lf 15638077641) (lf 66528306159669) (lf 131956831289446)) (node (lf 12685025453) (lf 132505178579089) (lf 3350935) (lf 12685025453))) (node (node (lf 95118293049483) (lf 1499191) (lf 1558295504352788506) (lf 3244381)) (node (lf 188423) (lf 11806492703664571351088) (lf 1941613) (lf 1277980)) (node (lf 56628540203047) (lf 5436448843) (lf 66527500640313) (lf 56628540203047)) (node (lf 792729753094504590) (lf 118211795902611) (lf 3490077) (lf 792729753094504590))) (node (node (lf 5301985295) (lf 35737953558569) (lf 8389369885) (lf 3244397)) (node (lf 1261056277933637652) (lf 1745101) (lf 13577380161132188991568) (lf 136351656640566)) (node (lf 3825541159) (lf 1695823) (lf 1990875) (lf 3825541159)) (node (lf 106114751783085) (lf 7852433429) (lf 3244331) (lf 106114751783085))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1bae0fa81fb0dd5 0x1bac35d81f30d7d 0x1bae1d183868d77 0xe5a3acc33d0601) (w 0x7523adc39b066a 0x1abc2f1475d80de 0x4ec3afc61f0bc7 0x1d8e357861e8ec3)) (q (w 0x4ea3b2c4490ea1 0x1da639c87678226 0x1dae04583b7072d 0x1d0a314c5c70c51) (w 0x1a7434d47438892 0x1142311c6230edb 0x1a74334476f867a 0x1a6e24d86698d36))) (q (q (w 0x12ec2b047718aca 0x1dd62f186648ee7 0x1ab42ce4777827e 0x1abc34c45c98b92) (w 0x1dee35786ac8ef3 0x126c3bec59d0cca 0x185635786148eff 0x1e0639f83b10d8d)) (q (w 0x16743bdc77b0d31 0x18323c2c7730f07 0x9ec13947798ef2 0x1e260c684dc8f0f) (w 0x1d623c5c01f0731 0x1e3e1cc878d86d6 0x141435686af0d09 0xeec18047918b3a)))) (q (q (q (w 0xd4c1804793876e 0x17b62e385ec8f2b 0x1a5c33f4797827a 0x1e6617c84e70c5e) (w 0x1b823cdc1f305c9 0x16723cec73508ea 0x17ac2e2879f8d6e 0x1e8e15f86e08f43)) (q (w 0x9ca3d2c3030731 0x44c09e47a781b6 0x1e3e3c7839a8f53 0x126c3d5c55f0a09) (w 0x187c332868505ca 0x17bc350860a8f5b 0x982118c14d0462 0x12ac26d460b8506))) (q (q (w 0xb0416f47af8672 0x155e12b855685bf 0x1ec628a83750a21 0x10ba00dc01b005d) (w 0x5e23d9c335067a 0xc023dac029062e 0x1ede19a8325076a 0x187a3dcc0e1027d)) (q (w 0x132c28847bb8c2a 0x175634b85d48f7b 0x12c23c6c4010f19 0x1d7c09f47bf82e2) (w 0x19bc33647c185c6 0x12643e2c6270f87 0x190e34486428f8f 0x19123e4c21705ed))))) (q (q (q (q (w 0x170430746458cde 0x183e3ba84988b83 0x1f2e35386a90c41 0x199432cc6af0cb1) (w 0x1f3e35486168f9b 0x16fc31947d18bca 0xe4a3e9c5f705f2 0x1acc2ce47d58636)) (q (w 0x1f5e0b881e08d67 0x46a3ecc5c30c05 0x183208dc11d000e 0x183630f811d8d5e) (w 0x9943edc5c50c21 0x1a7432947dd8bd6 0x107c3efc5e70ca7 0x193e357864e8fc3))) (q (q (w 0x1ad23f1c5c10bcd 0x75c2ce86030d12 0x181e2e386068d13 0xbd23f2c1a103c9) (w 0x1fa616887e783fe 0xc023f5c17104f1 0x10ec37f4487890e 0x193c33247ed8dea)) (q (w 0x1fbe35486a68c9f 0x5522e2c5c50bd5 0x7fc0aa45eb831a 0x1fce31682f88fe3) (w 0x16fe0a685bf0bed 0x91617c82450c66 0x1fc22fbc5470ae9 0x152c2f547f1840a)))) (q (q (q (w 0xb8a2f5c5750af2 0xf9421647f58f8a 0x1fe610582f08fef 0x1994320c6af0c81) (w 0x1ff6354865a8ff7 0x151c2b846518ca2 0xb4410882f48fff 0x170c2f4813e9003)) (q (w 0x13404846038c06 0x9c2048c3990726 0x200e0b887f1049a 0x7a2402c1710969) (w 0xafc373480782e2 0x1d8c35648098582 0x129a3b1c59d05c6 0x180c0eb480b8976))) (q (q (w 0x1ede3db85148c07 0x203624682d70269 0x136a407c3df0859 0x20462898511067e) (w 0x204e0b3820503cd 0x1ada40ac1050db9 0x1e8409f46b78cde 0xcf41a08514902f)) (q (w 0xcf41b583c69033 0x1a1a40dc3990736 0xbfc1e3481d8b86 0xc7c1cc481f85fa) (w 0x53c0a982a49043 0x208e1b5835a854b 0x13d2412c3990736 0x1454288882786ea)))))) (q (q (q (q (q (w 0x8760c7821c9053 0xaca415c6990acd 0x16ca416c2e10f76 0x42f7882f8d42) (w 0x14f42b24831829a 0x20d622485649067 0x2347c6a90d1d 0xc9a2d9c5b50b66)) (q (w 0x9c1cc45b5866a 0x20e629d8520906f 0x16d61cd85b5072d 0xbc241dc1b90349) (w 0x54441ec21705b6 0xee4180483f829e 0x171e2e3861a9083 0x20d230dc53b0b15))) (q (q (w 0xa0c1724835850e 0x20ae25d882a9087 0x170e34385c30c49 0x154a241c483090d) (w 0x183413144878816 0x6fc0f2460d85c2 0x61c0f246258376 0x211611682b28d0f)) (q (w 0xe62423c29905e1 0x142c27948498772 0x212e2e382b08a17 0x192a426c1eb0a29) (w 0x1c82325c62d0d42 0x7c4365484f8a76 0x72c0f986ef8dde 0x1bbe35d86ee90a3)))) (q (q (q (w 0x1c3a429c22304e5 0xcdc1924855850e 0x2166218842d10af 0x19da42dc0210731) (w 0x62413946778d3a 0xc6c1cd485d82f2 0x218616286d490bf 0x218e01280290861)) (q (w 0x10ba432c3110725 0x64426d478d8f1a 0x10c2433c50f0a26 0x100c1804869863a) (w 0x15e412b855490d7 0x65426c486d8ae2 0x9e2437c5710aea 0x94c17a485d90ba))) (q (q (w 0x20bc316487185ee 0x20c2316c2f90002 0x532112c2250456 0xcdc191422b8fa6) (w 0x1fd63fa84968fa7 0x1a2a417c3b10935 0xf8c21648738cde 0x15c40ca857490eb)) (q (w 0x1ba403786bc90ef 0x21e63ba84968dd3 0x38c09d487b8276 0x21fe35485e490fb) (w 0x1dee2ce877b0ac9 0x1df424b48818a76 0x22163fe86b09107 0xae01582930201))))) (q (q (q (q (w 0xa4e1a4834b0c59 0xd2619f83350969 0x4fa1a5c7d10569 0x13d23e8c2630fc6) (w 0x14e42b0488786f2 0x222e10b85109113 0x7600e833b005d 0x132c28a41938326)) (q (w 0x107c327849a8677 0x196e43f865a911b 0x21fe089845d0ece 0xf2e1e883cb0c59) (w 0x7ac447c4b90a29 0x224614882e50ace 0x145428781c3110d 0x240d081549127))) (q (q (w 0xc020b4c17302d2 0x225640c851109da 0x4f444bc7750935 0x226e03883a51133) (w 0x159a44ec1050275 0x1a6e25d84490d36 0x7a244fc31b0861 0x8404846878d0e)) (q (w 0x1241cb48a18732 0x1f3424b48a380a2 0x187431f47cd88b6 0x2296000834d0b7a) (w 0x1952336c8730cd9 0x1f8c13147db8fb6 0x4ea439c13b0fc7 0xe8c27f4897912e)))) (q (q (q (w 0x3bc3f0813a914f 0x22a61d0849a8fc3 0x125a455c7a10275 0x11b444148ad8892) (w 0x167435b8654915f 0x1d9a458c41f0d6f 0x1ac42ce48b38f42 0x22de23f8882916b)) (q (w 0x1ac245cc4731105 0x1a9e2ce86a70d52 0x107a319c63305f1 0x1f2c2c646b181c6) (w 0x22ee28385708f97 0x195245ec0e51119 0x3bc45846558cde 0xadc2e386b8917f))) (q (q (w 0x18ac30942b78b3a 0x167413186b90c27 0x10ac013842c9183 0xe5c01183929187) (w 0x1ad635a859c918b 0x10aa463c21705e1 0xc9a464c8c3064a 0x4f2465c393118a)) (q (w 0x9c13b48cd8eea 0xa742bc48cf8052 0x234e1d1850291a3 0x9c4139802502f1) (w 0x235e077813a91ab 0x151431886630d25 0xa6413848d985f2 0x12c40c4857891b7))))))) (q (q (q (q (q (q (w 0x5b425848dd89a6 0xbe2470c4d311bf 0xa4191462f8c5e 0x12da471c4af0962) (w 0x1e2425b48e5863e 0x1aa445a4789895e 0x239e15a86178c2e 0x1262474c4cb0ae1)) (q (w 0x167435686af0cca 0x1abe0c684d88d5b 0x10aa475c11308b9 0x114421648ed88a2) (w 0x18c631882f891df 0x1582478c1b30f31 0xefc28946698cd2 0xbe632582f891e7))) (q (q (w 0x98a325c66f0cb9 0x185c159465d81de 0x1674442845a8c2f 0x23d61ce849a910b) (w 0x143a47bc31b0855 0x1c409e48f98996 0x23f6181838a91f7 0x6a47fc29b0ae9)) (q (w 0xb74377401b8316 0x1bbe2d387728317 0x20323b9c5b10935 0x16a441a480d80ca) (w 0x20be2d6882e906b 0x1fd2401c2e71005 0x16a434d47f58b62 0x22f621e88bc8d37)))) (q (q (q (w 0x23d6c5ab0f59 0x16f400045bb8b76 0x16de2db80008b7b 0x532000c5b90001) (w 0x17c40a645b98bde 0x17c62f9814c8bdf 0x16720a6c5f50299 0x1aa42ee459d8d72)) (q (w 0x176634e85d88bbb 0x177a2edc66f0bb5 0x18ac2f045df8cde 0x17ce35086348bc3) (w 0x17e22e7c6a10b9d 0x1a8c2db45f58d42 0x17be35185ee8b6f 0x22e5c6970b95))) (q (q (w 0x1a5c2f840018d2e 0x17e634b862e8be3 0x1932315c6630c79 0x198c2dd462f8cc6) (w 0x18c633186308b77 0x1eba2dec61d0b79 0xdd4285461d831a 0xb7e2d282de8a17)) (q (w 0xe3231ac5a31171 0x190c22f84210272 0x1acc35a87fd0ca6 0x42443e463d916a) (w 0x53c26d85148c9b 0x219c331c4f50386 0x1a5e197822a8cdf 0x130e26084c30455))))) (q (q (q (q (w 0x1a7600280c310b9 0x9ca350c5c90c3d 0xd4446546a3884a 0x1ae627488668d53) (w 0xe4c3d7c04d06b5 0x70c27a48b98732 0x16f2480c50f0a2a 0x4fc481c0ed01d2)) (q (w 0xb2616485be920b 0xbd2483c54911d1 0x1a841724909859e 0x1f2e3e582e29217) (w 0x224a486c0c307d1 0x88c3c348938996 0x137c0f587ca8f0f 0x1f2e265850f0a2a))) (q (q (w 0x552487c3210861 0xb82488c29f0542 0xc9c1cc49138d42 0x232c1ad804d0006) (w 0x245e1168872922b 0x10ba48cc0db1155 0x39420e491b81b6 0x247e0108008923b)) (q (w 0x1a023d3c2230f4d 0x1322340c4e50c62 0x2233cc5ef0cf2 0x1a43d24921809a) (w 0x138411547a5883e 0x6fc10f44e189c6 0x205a271c2f705e6 0x18e4187492381c6)))) (q (q (q (w 0x132c47146398b7a 0x249e1e4842c924b 0x162c13d85390ae9 0x24ae16087629253) (w 0x170e17285c30a09 0x1a72496c29b0af1 0x2e406c469d8192 0x10c205cc1370266)) (q (w 0xbe41eb492f8606 0x15840c284c887af 0x123418041858ef6 0x5f40a6448b8916) (w 0x10ac06183ec891b 0x19fc2724931885e 0xc5c26684ae89cb 0x24ce18b84ae8cff))) (q (q (w 0x24d6289833f0a21 0x151249bc21b0a29 0x24e62b08567048e 0x24ee1b18361070d) (w 0x106c20f80b107b1 0x24f61b7835887b3 0xbd217cc2f907b1 0x197c24043d98286)) (q (w 0x2dc1ea45f98bf2 0x55205bc51f0a3a 0x86c17b43d58596 0x3cc487451d8286) (w 0x243e19b84508cbf 0x13fc282836711e1 0xc0c21748f18976 0x12dc19c84b0927f)))))) (q (q (q (q (q (w 0x250e190842e9283 0x145a4a2c60f0275 0x3b4149494789be 0x252e184841a9293) (w 0x24c24a6c55d0b15 0x251a4a7c2fd062e 0xb0417049478972 0xbec266890092a3)) (q (w 0x255606d892692a7 0xc024abc10708b5 0x15ca242c489090a 0xb842c5827b0a72) (w 0x19c433386290fde 0x12263e5839d0932 0x17fe2f885ff033d 0x1482244c4cb0911))) (q (q (w 0xa6c17847cb845e 0x12bc014817692b3 0x92c11c495b8962 0x15ca4aec27904ee) (w 0x3a4210495f84f6 0x1354180496187a6 0x1134225830092c7 0x259e26884ae92cb)) (q (w 0x238a499c4d11265 0x225a4b4c4af066e 0xdcc3ac496b81c6 0x135443647598812) (w 0xb04171496d85fa 0x624136817692df 0x12ce21784b3004a 0x25c62a782970ae5)))) (q (q (q (w 0x12ba259c4b30af1 0x12e425349738972 0x25de14b857492eb 0x116a4bcc4d311a1) (w 0x5442aa497b8226 0xb5c0aa497d89b2 0x10c4255827692ff 0x260e1e7894a9303)) (q (w 0xe7428946b78d6e 0x25de2a58976930b 0x254a28bc2130a2d 0x38409d4987867a) (w 0x262e00180f49313 0x12ba0c8c19109b1 0xcdc465498d8636 0x1a43d4498f8726))) (q (q (w 0x7f42f786089323 0xc743c5842e83fb 0xbf42a6886e8bdf 0x135c26581788c13) (w 0x247621e891c8f17 0x107420d8019061d 0xbf41888930861f 0x2656078889e9327)) (q (w 0x5524cbc4491105 0x266e1688999859a 0x26760fb81f90b7d 0x8c24cfc0ef027d) (w 0x50c1794231847a 0x268614d82f2847b 0x10b24d1c3390725 0x143a4d2c3e701e2))))) (q (q (q (q (w 0xed442049a786de 0xee426a89009083 0xee443249a98602 0x26ae0c7851490cb) (w 0xc6c3ea87af0731 0x26b607787668f5f 0x198a4d7c3111171 0x71c17a466386de)) (q (w 0x26ce4d389009363 0x2402331c66310cd 0xbec2bf88b90672 0xdb443549b58772) (w 0x1e0e3c1856690d7 0x26324dbc6310d25 0x8b430649b98996 0x5d4472460d8582))) (q (q (w 0x5d418f84b491cb 0x26f620083ec9377 0x26fe25783410f11 0x259a334c6690935) (w 0xe743bf49678626 0x270e0c381769383 0xb924e2c3750601 0x187c24d856709fa)) (q (w 0x1acc2e487c30eda 0x19b428249c78f3e 0x27261e7841c8cdb 0x14124e5c3cf0835) (w 0x172441549cd8976 0x273e06d88169057 0x274617d83371171 0x24442b9850905e1)))) (q (q (q (w 0x274e2c784eb0b2e 0x1f424eac54f0ae9 0xde428747d181c2 0x132c25749d78602) (w 0x276e2bf886c93b3 0xbc24eec2a10af1 0x102c2aa49df83d6 0x15ca4f1c57313c3)) (q (w 0x19b424d49e584b6 0x27a6162858c93cf 0x27ae01280c30011 0x1c024f6c31d085d) (w 0x4924f7c6d308fe 0x18a42f082e101fa 0x91207ec2bf0ce2 0x6040d8836507f2))) (q (q (w 0x1bfa0d8c127024a 0x23f421742458522 0x11cc3e3896e87f3 0xe6c1db835a8f8f) (w 0x10bc200878e876f 0x16f247ec869063a 0xb824f8c10b021e 0x162a4f9c28b058e)) (q (w 0x91e16382e1048e 0x27d60f681ef0b71 0x27de08681110b75 0x27e615d828905c1) (w 0x27ee0f681ef0299 0x270e01081dd1385 0x79a4fec4750f99 0x8340f24087810e)))))))) (q (q (q (q (q (q (q (w 0x280610181e493ff 0xe6a501c57f0941 0x5ec0f44a05811a 0xec4524a078d0e) (w 0x79c41d81e89413 0x282e0d281e09077 0x106a486c4011219 0x24e2328c45f0ca2)) (q (w 0x83c48449b7936e 0x28362d8879e9213 0xf52507c08b03cd 0x6340bd4a11859e) (w 0x4c40e280669427 0x41c09e4a15825e 0x28661898300942f 0xe6250dc4050aa5))) (q (q (w 0x11aa50ec31d0112 0xe4c1cd87590092 0x25f44374a1f86ae 0x27ac217486d90da) (w 0x128425b497d8856 0x288e11682629443 0x28960a782031021 0x10ba513c50d03c9)) (q (w 0x28a618e8869137a 0xe62515c0c10011 0x1e341cc48239046 0x28b61f288588f1b) (w 0x1c820d5c1ab1061 0x5c413b4a2f8afa 0x12dc0c681769463 0xafc1714177895e)))) (q (q (q (w 0x21a4200842e9467 0xc8425b4a35863a 0x28de1a084b48643 0x5da51cc31b096d) (w 0x8e413941778636 0x25740bc81510312 0x5840ad88309477 0x5861b983c682b7)) (q (w 0x74a51ec68f0a41 0x8b41304a3f8c0e 0x290e29788f69483 0xc6c42f878d113d) (w 0x1004211878e8f1b 0xd0419c842e948b 0x42e68056948f 0x6f40e4805480af))) (q (q (w 0x10b401188568b9b 0x844ae48578862 0x10cc49f4a499476 0x8401184b6927f) (w 0xbec3d989ae9497 0xc5618a8848935f 0xee448083390731 0x212626584b08773)) (q (w 0x28da447c39d111d 0xdb41ad4a378626 0x293e19c8326949b 0x29462db85fb02c9) (w 0x1b02529c337064d 0xe2a52ac07f00de 0xe9c2824a578612 0x296e03f881694b3))))) (q (q (q (q (w 0x1c1252ec15f0d11 0x22dc3704a5f8c6a 0x41436b4a618ea6 0x299608286e094c7) (w 0x229a533c47f092d 0x212c2ce48a78b5a 0x6ec0d2484b8582 0x247a535c1e114d3)) (q (w 0x247e0f281e10092 0x118e231840307d9 0x782536c9410645 0xfa2537c18f0312) (w 0x13ac51243e9885e 0xe941d8871a94e3 0x11cc23a86e694e7 0x29de22486e494eb))) (q (q (w 0x136a53cc4490e71 0x11ac2c04a7b948e 0xec434d4a7d86b2 0x2a061c8843094ff) (w 0x23ba541c16f04f1 0x23be17d82ff07da 0x29d436d847f0e75 0x213e427871c950b)) (q (w 0x2a1e368853b0d99 0x3d2544c2a105ed 0x79a461c42d1186 0x1aba545c01f004a) (w 0x15cc2ba8a8d8682 0xbf43578578951f 0x2a4654785550816 0x60412183630d2d)))) (q (q (q (w 0x16242c384ff035e 0xf1227fc5a10a02 0x76c138458785fe 0x2a4e1d184988d2f) (w 0x29bc0f3804b0349 0x29be0c78189029e 0x15ca280c4bb0a01 0x2a562a7859b04a6)) (q (w 0xc0254bc3bd0289 0x2a5c2894a998782 0x6541a084dc9537 0x14408f4a9d8ade) (w 0xc9c1b688b8953f 0x16a43ab436d9196 0x1dd424a4aa18b46 0x125621e84750c9a))) (q (q (w 0xb5e24582d70b35 0x25f2326c29b04e1 0x1372551c0030052 0xa6417b4aa5867e) (w 0x32411c4aa7840a 0x1362296c2510a5a 0x1cb2513c33f144e 0x1c4a554c43d0892)) (q (w 0x9441384aab887a 0x7fc16882f0955b 0x2ac602581e0955f 0x9dc13880c10471) (w 0x66403481de9567 0x2ade279859a956b 0x71c0f081711021 0x79a55cc14f0376)))))) (q (q (q (q (q (w 0x289c1cc4ab19562 0xbec1dc4a27949e 0xbec1ad875a8773 0x2aee26b8828949f) (w 0x15e255ec29f02a9 0x223219cc42b0672 0x15e4554488d8612 0x8440aa4abf8866)) (q (w 0x1bf41d186f29583 0x1bd607186f49587 0x2432285c1c30a15 0x31c231490d884a) (w 0x25be2d2896e88c7 0x2a0a30dc59f0c35 0xcf44e84a8381e6 0x27ce2cf89f293a3))) (q (q (w 0xb82549c5ad1525 0x113419c4ac58b62 0x2aee0a78aba8673 0x22023c2c5a70f09) (w 0xbec35448818b3e 0x91e2d282468d53 0x2242334c5a90cd1 0x1407d48918b56)) (q (w 0x11344c940f981f2 0x22f62d888bc81f7 0x1f1a4c9c57d13b5 0x169449547c78b62) (w 0x212e2d2884a9257 0x23c24edc687144d 0x16c424448f18b4e 0x3f608480fc8913)))) (q (q (q (w 0x13ca513c2bf0ec5 0x5bc4ae4ac7837a 0x29a653481de9593 0x284a152c2a505e1) (w 0xbc2565c0290956 0x554566c295059a 0x1c841d286d0959f 0x2b4e0de81a495a3)) (q (w 0x2ac45694ad580a6 0xa541784ad383c2 0x2b6614a815495af 0x1c1256dc2fb09e9) (w 0xf2442c4add8afa 0x8e4002817895bf 0x1442571cab315c3 0xe4425b4ae58b2e))) (q (q (w 0x2ba6192842e95cf 0x9da575c5311495 0x2b6c26d4aed803e 0x2bbe04e814495b7) (w 0xc9a578c171151d 0x2bc413b4af3949e 0xc0c1a3865095eb 0x13c48f4651872e)) (q (w 0x12c44a084dc95ef 0x1d1425d875689bb 0x2bee2bf873895f3 0x15ca57ec08b0731) (w 0xc1c1e54aff8996 0x2c0e11982709603 0x2c162b9825104e5 0x1d563a084bb0ea9))))) (q (q (q (q (w 0x2b660c781ff15b1 0x1cba536ca6d096d 0x2402583c72b0a76 0x19ba1bdc50f06f6) (w 0x10142164b09873a 0x2c3615c87f89617 0x23fa1a2c345005d 0x22c0504b0f8896)) (q (w 0x211e10b88469623 0x3da589c18d1565 0x5c426e4b15804e 0x2c662028554962f) (w 0x2c6e3a9853b0e9d 0x21b258ec53b0dfd 0xcfc4d14b1f881e 0xa41cc433f89b2))) (q (q (w 0x2c8606f85bc9347 0x3da591c99d0c65 0x845764b25884e 0x2b6e56d882895db) (w 0x9c2593c0f104e5 0x14c1cb4b2982e2 0x1a9c30d4b2b8096 0x278c496459f8b3e)) (q (w 0x27864f085788c37 0xa842b94b2d8ae6 0x55255ec573157a 0x2cc614b8b2f853a) (w 0x1bca599c5190b01 0x1b6a59ac71702be 0x4f43d48b37820a 0x2cee10d81449673)))) (q (q (q (w 0x166c2b984d50916 0x15ca59ec2f105e6 0x2cf61788b3d0a12 0x5524adc4cb12b5) (w 0x8444638b3d0a9e 0xb440aa48c785e2 0x2cfe4cd88c6967b 0x1f3c15981050dbd)) (q (w 0x222a5a0cb390bca 0x231c26b85730b32 0x151c2b94599967e 0x2cde0898b36918f) (w 0x166259fc4eb02a9 0x5ec5584b439222 0x24725a3c009168b 0xf3c51186110caa))) (q (q (w 0x1254395491d81ca 0x1cca24ac6e30e6e 0x125437d8727123a 0xef424884031192) (w 0x5141b9839d0286 0xbd4265856f05ae 0x164428889350a26 0x166414d827b0afa)) (q (w 0x2d0c168857b0422 0x15ac288449193a6 0x84416884910b36 0x12462cc89d31686) (w 0x84424ac25702a9 0x164644585110b36 0x265a2ccc5a90d59 0x1b7a39bc74b0b52))))))) (q (q (q (q (q (q (w 0x1cdc399888b88ea 0x4c402180668e6f 0x9540aa4043826e 0xbb410d87370086) (w 0x16a43bf4067831e 0x24763a584490e6f 0x262249ac4490e95 0x38437a49898226)) (q (w 0x14541ce891c8deb 0x164427584e900ce 0x2b92033c57d0922 0x16643a542e785ce) (w 0x11b42ca850f073a 0x19e24882e700ce 0x19e0338ae505e1 0x1672173c2cd05e5))) (q (q (w 0x1bc3d44591947e 0x1b243cf85c5123b 0x1ccc3a585a90436 0x15f4033820b0dda) (w 0xef428a49978922 0x2a4c03f877693a7 0x2b962058556947f 0xb825a1c1f305c5)) (q (w 0x1fc3014b498502 0xe2c184873c9697 0x214435d870a969b 0x1bec0af873c8d77) (w 0x1c225a7c1d710a3 0x242a5a8c74d05be 0x11b40994b538506 0x2d5e23b863096ab)))) (q (q (q (w 0xb225acc2911589 0x18a45ac42c7858e 0x267434a42c98b3a 0x11ec23b86328d2b) (w 0x22a622288a896b7 0x2aca5abc47b16ad 0x4c0b24b5d8a32 0x58a009c1d303aa)) (q (w 0x2aa43bd4b5f802e 0x16e42fa801296c3 0x2d8e04488208027 0x12623ccc3670f31) (w 0x2340f24b6588e6 0x2da65258a6c96cf 0x2825b5c5bd16b5 0x11142704b6d803a))) (q (q (w 0x23c41d4b6f8882 0x1a944a6888296e3 0x22a42df8b5b0b92 0x172433289f305c2) (w 0x27aa5b9c5c90c3e 0xd5c1cb49eb86ae 0x16ca5bbc08516eb 0x17c42724b79821e)) (q (w 0x1ef40de882889cb 0x81c10181548be3 0x2df63098a4096f7 0x15d25bfc06903cd) (w 0x2e0e2a58b81853e 0x2d962d083b116c9 0xec45c2c47f0d59 0x3ac2d945a18b42))))) (q (q (q (q (w 0x78e0cc81e2970f 0x2a4008832f0c59 0x162c1b2803307fe 0x4f409d84970932) (w 0x1f0c3528127024a 0x186430a85df0b8a 0xb14082847f0566 0x8241ec40338b46)) (q (w 0x44c23989448153 0x92c3fc41258b46 0x7040964365849a 0xffe1d48b22825b) (w 0x23022efc0211425 0x17d42dc49458556 0x2e2611686169647 0xe5a5c5c1eb1215))) (q (q (w 0x1ab20b0c75b02c2 0x153c5c04b8d88ea 0x2e3e075813e9703 0xc025c8c1f31255) (w 0xde6289881906f2 0x2de24e9c21b13a5 0x2e4e2dc8b798216 0x8925c3c0e7170d)) (q (w 0x66c0ce815d02b2 0x576239858a82b3 0x21020cdc5b11225 0x14fc28f419d8a9a) (w 0x147e339814d093a 0x162e03c80730b75 0xb221bcc40906f1 0x13b44b146738b62)))) (q (q (q (w 0x2a624b1c5130a2a 0x2e564b18a99877e 0xad415880b30461 0xc141d083868167) (w 0x8c631f8633069e 0x28aa182cb570cf5 0x28c41388ab11516 0x944548463f82e2)) (q (w 0x1e9c1594b97951e 0x282e5588a0a8f4f 0x17dc46383410321 0x13641a085748323) (w 0x237a2fbc9710a9e 0x1a843cd4195832a 0x159c1fb854491bf 0x94c13843f78ac6))) (q (q (w 0x9ec31f4545849a 0x16944b782e103d6 0x1fc3d44b998582 0x2e760b38ab29737) (w 0x168c23988791239 0xd40db8056973f 0x163406e80df06d2 0x1fbc44e8127056a)) (q (w 0x199c2f685e10b8e 0xd608282c50ce2 0x15e371853b0dcd 0x1b4a093ca5f0e21) (w 0x11cc39c41b78506 0x1ddc24d43698eae 0x3bc3f188d68bc3 0x1b8e1d887528ccf)))))) (q (q (q (q (q (w 0x1f023f1c0450269 0x9f42dc47c180de 0x71c0df87bc94bf 0x1f060f887c0837f) (w 0x29cc36083a30d95 0x41e083887a94e7 0x126c23983a50e29 0xd04227487b892e)) (q (w 0x2e862ba85730812 0xef426b82190a29 0x91614082449747 0x4fa42ac28110a9) (w 0x7cc3b14ba580fe 0x192c20b845a974f 0x22961b088a4882f 0x220c3cf84171155))) (q (q (w 0x41e23a8106882f 0x22ac32a84550839 0x1af222ac79f1106 0x24f25d4c6cf0506) (w 0x7cc469493d80a6 0x1b4423986c491a7 0x11f423c86329757 0x105e089841688f3)) (q (w 0x1ea223ec16d1565 0x24ac47385c5039e 0x2eb608982c10f3e 0xa2c14782bd0299) (w 0x132c2bc4baf8c62 0x1c8c07786f69763 0x1ff41af845c9767 0x2ed623888b50d5a)))) (q (q (q (w 0x2ede0018005023d 0x105a5dcc54d0ae9 0x3a44554bbb88e6 0x27de03c858b13ee) (w 0x2e9a5d6c5a51759 0xe42dd4ba78b5e 0x6de0db86e4977b 0x2efe37982830e3d)) (q (w 0x2f0621c83a10efd 0x18ca513c5b1144d 0x71c4144bc388de 0x11cc3994bc58a22) (w 0x229a5e4c74d178f 0x15ca4b9c30312e6 0xf343164bcb8a96 0x1074580841e979b))) (q (q (w 0x18cc26089389603 0x27dc2de846f0d26 0x2c0407486351106 0x1a6421d807900e6) (w 0x1a4e35986530b92 0x10ec34984711105 0x24e623a86d48d27 0x14424fbc4e911f1)) (q (w 0x6e40aa4b01838e 0x1c644c1873c8373 0x2f3e082813c9307 0x1d1c5e8c4910e95) (w 0x24743644bd38e9a 0x2f5e48e86c097ab 0x1c545ecc07f1671 0x11d43078a1697b7))))) (q (q (q (q (w 0x16b42d187528c1f 0x28fe23f8a3e942f 0x2f7638d81f50d81 0x1b5a307c3a30c1d) (w 0x1cca5efc7210066 0x8441784bd597aa 0x10f4071845497c3 0x2f8e037881688ab)) (q (w 0xec43bf4be58d86 0x1ce408386e497cf 0xbcc59d82f097d3 0x2fae53188aa9677) (w 0x1c7a5f6c0e314b5 0x1fc3074bef8892 0x2fc61d1877e8c1f 0x29425f9cb9b0d89))) (q (q (w 0x7d428281d7098e 0x2fd65cd873494a3 0x2fba34dc69b14a1 0x1b3a528ca791736) (w 0x12645f783a50892 0xa5c4ea4bf7892e 0x2fee539877e97f3 0x220a5fec4490ead)) (q (w 0x295440b4bff950a 0x300e23f86e49803 0x301636b847f0e41 0x126c24b847315a1) (w 0x1d4c23f86e095a3 0x1b5c01a8720980f 0x302633885ed1736 0x302e5fb847317f9)))) (q (q (q (w 0x1d5a606c43d0e5d 0x302c5684c039806 0x2aac60284969817 0x8540a18a88981f) (w 0x30460a182f69513 0xe8c3b24c13842a 0x305624b849917de 0x2aca3e4c2990f91)) (q (w 0x29fc38b4c178a8a 0x29fe38f86c10e36 0x21e623988790ecd 0x3066107821114e5) (w 0x306e178821b1801 0x1cc03c810b16d5 0x1c6c40b88ab075a 0x30745088c1a983b))) (q (q (w 0x2fb420a8c0f01c6 0x50c6004c1b8936 0x38c60c82cf05ea 0x300620a8c0f02aa) (w 0x30021ecc2cf07b1 0x126c60d829517da 0x83c1774bed8efa 0x194c3d24c018286)) (q (w 0x38c3d2c6b3102e 0x2fb460cc39d181f 0x30643bf4bed8efe 0x2fb65f688829837) (w 0x307e0718a5b0e41 0x1e963bf839d0f49 0x2fb65f68c1b183d 0x132243cc8790e29))))))))) (q (q (q (q (q (q (q (q (w 0xac24d8331060a 0x1db42ec86650ac2 0x1bc09f85e70bc6 0x295453985e08057) (w 0x8f6169823c860b 0x2fb22f0ca5b17d5 0x296c38a4beb887a 0x1db41fd89b697db)) (q (w 0x12ec3c283ad06c6 0x26de39b88830d66 0x2faa60dc57b17d5 0x1f7c3b34beb8afa) (w 0x1c5438e87df9392 0x38c21e8beb14b6 0x10f43d24beb9836 0x2fb25f5cbeb01c6))) (q (q (w 0x38c21e8c1f0c6a 0x38c21e857f0f4a 0x1dfc4148c1c97db 0x2acc0c681871106) (w 0x38c21e8c1f14b6 0x1e9414c814f02a2 0x2fac5f680e3087a 0x1b6c11e86c497db)) (q (w 0x22ac40b810500de 0x38c5f6857d08aa 0x1b625f5cbeb0532 0x84401982f1059e) (w 0x10b25f6c1550e5e 0xa442c4c1b8816 0x298a60ec2770862 0x298e09f813b00fe)))) (q (q (q (w 0x1c4c3948aa917e1 0xbc410a8144983f 0x53c0a882db05e6 0x15cc22684d89843) (w 0x4d2611c29b11fe 0x309616782f10382 0x83c05081c505e1 0x309e6128144838b)) (q (w 0x199424d8c0b14f1 0x2954539813d0bc6 0x4d409b81030286 0x2ff40928a789853) (w 0x21fe1a3887e9857 0x2eac39d8a7910f5 0x4d25fbcbf71816 0x22b43a54c0b891e))) (q (q (w 0x22b654285e30cca 0x29445ed81130f99 0x1cea3e6ca85115a 0xbb40964a518f52) (w 0xe2c5ee412d859e 0x29543bb8bf697bb 0x1c845f78878985b 0x7ac50882ee90f3)) (q (w 0x30b40a188791696 0x9cc13880db02ae 0x29cc5ee81d685df 0xb3c6004bdd94aa) (w 0xfc34d874a9803 0x4f45fa8bf30712 0x181c2f68641103a 0x199433580dd01be))))) (q (q (q (q (w 0x2fdc6168a7f0ce2 0x23fa34dca5514e6 0x149629285330d46 0x1a8e2b984a90a6d) (w 0x51430182cf13bd 0x277e0e584e314aa 0x15a62158569095d 0x15a421384ab1259)) (q (w 0x9cc32686a30a46 0x109c25b46a38a4a 0x23fc2b9898104de 0x149435185310a4e) (w 0x22b45ec88788d47 0xbbe13982ef01b6 0x147403f88ad027d 0x9bc616887909ba))) (q (q (w 0x2c04178498181b6 0x17c6144a7f8422 0x1bc6044b01859e 0x30545eccb3917b6) (w 0x29fc5808a85115a 0x1144206840902aa 0x10b400483170956 0x197c4c082770862)) (q (w 0x8d411b85310a66 0x15fc39386a305de 0x10a425b42ef97d6 0x12ac3d8498184da) (w 0x8442288301085e 0x50c05247b18cfe 0x19041818bdd041e 0x19943c4801b0c0e)))) (q (q (q (w 0xdcc60a82fb0ce2 0x1ec4580846d091e 0x55c0ba800900be 0x55406c898104f2) (w 0xf9c1ee852f0f9a 0x2fac2bf87270792 0x6e177829b052a 0x1fc09f83d91159)) (q (w 0x30b443c8155041e 0x11442058536814b 0x10c42168317095a 0x2fac393801b04f2) (w 0xa5414d80a501b6 0x2fda00dc57f05de 0x50c0818a55119a 0xb3c02f82f5026a))) (q (q (w 0x22b45ec849687b3 0x55410883d9150a 0x24219840d0812 0x250432f842d08a2) (w 0x14c4299826909ba 0x29406d801b046e 0x1c9c17782950536 0x51200dcbeb0afe)) (q (w 0xbdc17882cf172a 0x23fc61182110896 0x235411a852702aa 0x2fac39381cb0536) (w 0x36c60e42ef8036 0x235411a8533014a 0x2fac2bf87270396 0x1a6a1ecc2ef0036)))))) (q (q (q (q (q (w 0x4b440c82f50286 0x55406c8451059e 0x218c1e483dd0f9a 0x21740028aa3176e) (w 0x1c9c0e5825f04f2 0x36c13d801b17d6 0xbbc1ec8295014a 0x30245ed412d8afe)) (q (w 0x4d42f68a85095b 0x25c0e481c70ce2 0xe741e288110936 0x305232fc66f0422) (w 0x50c54288ad095a 0xf0c04b820f0146 0x10240aa865f0d36 0x2edc22882ff081a))) (q (q (w 0x215c00e83190866 0x14cc218842d10b2 0xa5405280db025a 0x6c17783d904f6) (w 0x2fac2bf872704be 0x30846098c2c8037 0x5b413b80db0d46 0x14b42b940a58532)) (q (w 0x9cc13b8c1d031a 0xbbe10b8aba825b 0xc942158433060a 0x36c07985250672) (w 0xa646108a89025a 0x3044610412d814a 0x14cc60e4215842a 0x85461680db04e6)))) (q (q (q (w 0x6c14c80a5025a 0x6e2bf8beb0e4e 0x125c5d58bc70dc5 0x1bc36440a58936) (w 0x19c42f6813f025b 0x44c39d4319814a 0xf660e38a9a8673 0x8444ac82f7059e)) (q (w 0x8d40aa85271846 0x12b60e586a311aa 0x29da292c9350631 0x2a144568883113a) (w 0x19be0aa8c010cbf 0x148c42080d504b9 0xb2c178850d131a 0x1a8e50882f08d37))) (q (q (w 0x1b1234dc69b1582 0x1a4037839b10fe 0x1b8e54288ad027e 0x207c4c6876f1485) (w 0x2284371869b154a 0x72c46a82710636 0x6c5f5857f0e4e 0x26d426d8a7e8d37)) (q (w 0x14c40aa8a390a4a 0x12b434d823504de 0x15fc00d8beb0e4e 0xdbc289469b81b6) (w 0x86c3b7c7af0faa 0xf5417947cd877a 0x2066600814307ab 0xe7439981250e99))))) (q (q (q (q (w 0x22b409f80690732 0x72c46a831b1032 0x8d4337485781b6 0x1c9c256869b10ae) (w 0x36c5f5857f0036 0x19be0378baa895b 0x29e43b28b650d9d 0x227a34dcbfd0892)) (q (w 0x14cc43448578a66 0x9cc13b885702f2 0x21fe4df842e90f3 0x72c39384ad10f1) (w 0x4d2256c01b17d6 0xb3c02f88970206 0x1b8c2068409073a 0x28dc3e684510122))) (q (q (w 0x55447b8433153a 0x28e425a852f0012 0xa6c14a81cb0636 0x3c407984ad04da) (w 0x15fc00d80db0e4e 0xf74420487997d6 0x10ac20588ec915b 0x233604888ad0a6e)) (q (w 0x17340818c2b112d 0x55400482111022 0x24041ce8391071e 0x10a429b855705fe) (w 0x26d426d89d3119a 0x3c407980db052a 0x136e14d826b093e 0x233654f836b1815)))) (q (q (q (w 0x12409a8373091d 0x2402f88cd0736 0x207c0aa80d9059e 0x123e0e580910dc6) (w 0x17e167805f0269 0x207c0aa80091146 0x14dc2ab8411081e 0x36c393848f0852)) (q (w 0x123e0a189088823 0x136c32f841102aa 0x3cc0788879093e 0x72c06d826b0e4e) (w 0xa6c14a857f17d6 0x1b62208c01b095a 0x125c3618035091e 0x5545548473173e))) (q (q (w 0x9e201ac7230e5e 0xc6c3e688ad1142 0x228226dc89f10ae 0x2174434831d115a) (w 0x4b409e46e384f2 0x173433881030bda 0xe441c788110936 0x5544808211073a)) (q (w 0x10cc004845105fe 0x14cc218842d10d2 0x29ec4e986e3046e 0x6c0e589b509b6) (w 0xa5414d80350822 0x4b65f5857f095a 0xc6c4d7852f0f11 0x1a6c05244db913e))))))) (q (q (q (q (q (q (w 0x1142297c57f0efa 0x28d40448aa3149e 0x173613c885d0006 0x1a6e0aa848f17fd) (w 0x1b8e299842d0866 0xbc0c98343085d 0x14bc37185cc8327 0x104401a812d09b6)) (q (w 0x6c2bf8beb0396 0xd6256829b052a 0x206c05280690eed 0x17ac21984271576) (w 0xa640a788db030e 0x149c47f40a581b6 0x29417783190866 0x49436840a581b6))) (q (q (w 0x17b409f806f0d8a 0x10ac219849b0ce2 0x4b6331839d071e 0x10ac048843311e9) (w 0x125c2c68bfc8633 0xe4428984df1792 0x178c3f786650632 0x154034813f0bca)) (q (w 0x133c46d8533025a 0xae40958129031a 0x26d417b82f11052 0xa6410a8c21042e) (w 0x4a60e5814f0346 0x4ec03781130d89 0x4a4292412b827e 0x3cc07880a50012)))) (q (q (q (w 0x15fc5f580db0e4e 0xd414c82150036 0xbbc2938a8e8037 0x294414852e814b) (w 0x9dc0b6818d030e 0x53c10a801b04e6 0x2200dc0350532 0x2b5a01ac0f101e6)) (q (w 0x138c10f81450596 0x109c49640a582a6 0x552094c4cb13b2 0x4b60e580a513be) (w 0x1c643a38a3f0dbd 0x4a409688190e9a 0xa6c0e588d50e4e 0x36c32684a102ae))) (q (q (w 0x23fc2128a1e82db 0x29440f85550012 0x87e012829b0122 0x241ab808510bd) (w 0x2c9c094831b043e 0x12842c0816d0e4e 0x72c32688d5004a 0x4a614d801b17d6)) (q (w 0xcc36c814317c9 0xe94364416d8e5e 0x199438c821f8936 0x24452a813f0bc6) (w 0x12dc611821b0a1a 0x12840b680f3084e 0x268447f85730866 0x8e4126825112b2))))) (q (q (q (q (w 0x4a411180c104de 0x6c5f581cb0536 0x296c5f7412981b6 0xbbe3d0812a82db) (w 0xbc417b8a110289 0xc6652a860303d6 0x36c18c851d0bc1 0x2c1c01588828633)) (q (w 0x1cbc3968aa90d86 0xbdc5088a9a8057 0x244286850705e2 0x72c015831b131a) (w 0x6c25080db17d6 0x104627b84a3004a 0x71c27a83510725 0x274c28982f10956))) (q (q (w 0xc6420883bd0436 0x55c094801b0b02 0x4b440c85e08633 0x1f52096c15701b6) (w 0x26fc2158aa508ce 0x1604393831b131a 0x9c446a8319025a 0x12840948beb0396)) (q (w 0x28e4015412d8036 0x1b42015c4a10946 0x1bc36686cf1102 0x2f8c3674319827e) (w 0x123c2f044118892 0x1e8418c44ad82aa 0xe5218cc0db126a 0x16c3bf839d16da)))) (q (q (q (w 0x83c0048357010a 0x12b449a81550d36 0xc6439380f101e6 0x2fac096827b052a) (w 0x16e09480db0036 0x301424d83a3180d 0x1c640b6821e825b 0x295409f85e30cca)) (q (w 0x464235416d81b6 0x10a40048663043f 0x11b41ce80910622 0x104406084970936) (w 0x16045f280f30efa 0x2cec10d816d0056 0x36c5f581cb09ee 0x9bc2a28ad704d6))) (q (q (w 0xae00d80c10472 0x242f08b750cbd 0x27c04d814301e6 0xbcc01580a50e4e) (w 0x9bc11c854515ae 0x4a402d80c104d6 0x6c5f581cb01b6 0x2e8420785548057)) (q (w 0x2ec0648c250862 0x55411c84ab018a 0x138c05281450c36 0xa6c13b8273172e) (w 0xa6c582861a80b7 0x228452a86888123 0x25640f5821b0a1a 0x140148239049a)))))) (q (q (q (q (q (w 0x26e0ab81cb0f16 0x25644d0809f06f9 0x1740a9824d09e2 0x11844b282390012) (w 0x10c421780c908ce 0x1c9c2c0829b04e6 0x2e5c02d81750956 0x9cc13b80910136)) (q (w 0x1c5202dc1cb0536 0x7ac351409197ae 0x181c2f68b3903ae 0x26e52a8bf70ce2) (w 0x93456b81eb0d11 0x295413b815704e6 0x12ac53f8154813f 0x141f281790862))) (q (q (w 0x26c04f823917da 0x88c5f5805b0396 0xac13b815704e6 0x14344c6409b8036) (w 0x5d400483570faa 0x5e452488fc813f 0x8cc56b8727013e 0x27e25081cb049a)) (q (w 0x141f2889f02f1 0x160404f823917da 0x9cc11182770396 0x10c42558510813f) (w 0x1406481c702f2 0x93411c8bed05b6 0x26c10d851d05e2 0x9cc13b8223013e)))) (q (q (q (w 0x2fac00d802b0396 0x10bc20088408137 0x27e44f831b1142 0x1cb455488810e55) (w 0x28e453e41298e5e 0xe3c235416d8942 0x216453d85150b02 0xbfc0aa821102da)) (q (w 0x10b419b84510812 0x1c06280c90862 0x5b64ae8279000a 0xf1421884ab0a29) (w 0x8443d882ff07b6 0x19fc0e5809f02aa 0x270449b409f8942 0x10c421684ab0866))) (q (q (w 0x12840aa87b107b6 0xa540b68581013e 0x10bc2008894813f 0x55401488630422) (w 0x5b404f817914f6 0x26c13d82950252 0x6c015805b0396 0xcc372409b97d6)) (q (w 0x1ea439a40338eae 0x5541e181c4813f 0x743da845105fe 0x32404a8431085a) (w 0x761398239000e 0x1ca43928b070f09 0x1d3a04ac72d1552 0x3012094c7531102))))) (q (q (q (q (w 0x5b624b849b0746 0x7160eb807f17bd 0x1f0c096c12d092d 0x50c0f581c50c0a) (w 0x88c12682f305e2 0x72c14a80a504e6 0x5b40948c02838b 0x24d45fd416d892e)) (q (w 0x6c015805b0136 0x2064019426b97d6 0x5d400e81c50892 0x9cc13b822302ae) (w 0x16c04d81cb183e 0x7165f5801b0056 0x30540b684491805 0xa540aa848f0efa))) (q (q (w 0xac02d81c504f6 0x9ac04d801b17d6 0x71618d887e82db 0x26c39384a102da) (w 0x2fac00d802b00b6 0x9dc0528ae082db 0xec4543426b84e6 0x1d2c094877f0ef6)) (q (w 0x16c49a826b04f6 0x26c00d8beb0056 0x2be2135c16d0396 0x1dec2b3805708fe) (w 0x1b7218cc6b30eda 0x1d3202bc0570dde 0x1db43a3805708fe 0x1df401984970d66)))) (q (q (q (w 0x93421982f30286 0x140148239085e 0x9cc13b822302f2 0xc6409440338396) (w 0x24d418cc4971806 0xa540aa848f0efa 0x5b4135803304f6 0xac02d809b0e4e)) (q (w 0x1f52015c01b17d6 0x2a9447b894f13d6 0xc6c4c689bf0f12 0x5d4004403389ba) (w 0xf409e405b92ba 0x16742e2860703b2 0x1ce204dc0730f3e 0x268c51d416d8c6a))) (q (q (w 0x28ea135c95d1492 0xe3e34e895d0052 0x1452208c15108f9 0x2acc0c684519382) (w 0xa6410b801b02a2 0x20bc3a3447d8056 0x8543cf87c30d92 0x11f6015829908fa)) (q (w 0x36c51d869d0859 0x24b4367806f102e 0x2acc0b5818d157e 0xa6420881510396) (w 0x112414c82150866 0x6e00d802b08fa 0xae52d884f0ef5 0x1d4210ac26d09b9)))))))) (q (q (q (q (q (q (q (w 0x2a1c377447d8252 0x12b636787810d96 0x24c226dc2990821 0x149618d88f7080a) (w 0x2f82297c31b085d 0x22242cd453385a2 0x1db4332849708da 0x142409585e70bc6)) (q (w 0x15f459d82f1047a 0x1d2c4cc89970972 0x155626d84910a66 0x13ac1088985112d) (w 0x12440aa87390226 0x155413d82950f06 0x15f42bd84db01b6 0x166a2aac9970972))) (q (q (w 0x94459d85090916 0x9cc0aa82cd15ae 0x14ce4cb84cd0a66 0x2e6c36783bd0e3d) (w 0x126c33885ed123a 0x13ac1088513073a 0x173624881550e72 0x14cc13d82950f06)) (q (w 0x15f44cb84b90aaa 0x4aa299c57b09b6 0xb3456b821b0afa 0x86e06d80c10472) (w 0x9c410b818d0a29 0x33a2aac1cb11aa 0x172c2ea802d0296 0x48c05583b30c92)))) (q (q (q (w 0x40407f833307fa 0x1e410d855504f6 0x296c455881700de 0x176c1b184f701b6) (w 0xb61ce879f0b8a 0x9442cd8509132d 0x19a091c2cd15ae 0x140bc8217031a)) (q (w 0x9cc13b81230472 0x173425c878280cf 0xa5414c857d132e 0x11b4016806704f6) (w 0x72c29988830efe 0x2462016c01b0af6 0x11245e840678226 0x1b5a016c01b005a))) (q (q (w 0x1e741d18715020e 0x52e08987148247 0x86e09f813b00fe 0xece33881030f2d) (w 0x51452a849b00be 0x41c398405f94e6 0x1e8410d41078dba 0x1ce430786e48a67)) (q (w 0x10c22aac71f0ea2 0x2a3a2e5c42d121e 0x15ec00d45478a8e 0x6c2be85328b9b) (w 0x24345dc45d581b6 0x8f406b45e187da 0x29616680a504ba 0x256206bc31b0f1d))))) (q (q (q (q (w 0x1a430181eb167a 0x15a422580a501ae 0x55c13785e111ee 0x1c9c18d80f11472) (w 0x12840e5857d01b6 0xcc39340a58822 0x2962508411014a 0x29414d82990429)) (q (w 0x6c5f585d50942 0x126a052c5cd005a 0x178c33284970246 0x48e182821b047a) (w 0x3242968b0f07d9 0x20341078144842b 0x31405d89591342 0x15cc11c81550b26))) (q (q (w 0x10c44b284ab12e2 0x10442be8215085a 0x83e393827704e6 0x2942e6801b17d6) (w 0x1ca45f88712860b 0x13cc201859a8ad3 0x23bc1f68153059a 0x13ce064852d0472)) (q (w 0xb360a982cd156d 0x740628c2709c5 0x1024166823902aa 0x172c17f840b081a) (w 0x5d41398411085a 0x15f4279401d84ee 0x72c1398305003a 0x6c39380a50b9a)))) (q (q (q (w 0x12ba00ecbeb005a 0x2ce2166c423153a 0x102e03483058f42 0x17c271c48f0142) (w 0x166c0e481c305ea 0x101c201815505a2 0x16c47783ed0786 0x13bc457859a80b7)) (q (w 0xb4402d83df0602 0xb344a78a1b02aa 0x5d40c9857d052a 0xa64250829b09ba) (w 0x126c1d9813480b7 0x138c539814514aa 0x166c0e481c305ea 0xbfc20684090786))) (q (q (w 0x10c42e58337090e 0x554168805b085a 0x15f426e81750326 0xa6414d82950942) (w 0xb45f58727003a 0x76052801b0b9a 0x83c02dc1c50e4d 0xa6c02d405f8942)) (q (w 0x2fac052801d00be 0xb400d85cd0942 0x7ac5a58aaa803b 0x55c25589591262) (w 0x83c559859301b6 0x15d42a7854d0afa 0x11243a58433125a 0x16c14d874a80b7)))))) (q (q (q (q (q (w 0x1494393405b8892 0x2aa2052c57d0aea 0x104402f80a50066 0x71202fc4330942) (w 0xa6c14c8aa90066 0x128400e805b00be 0x1734016801b17d6 0x16e1288238803b)) (q (w 0x36c13982151839 0x307202fc57d0246 0x14cc06d827309e6 0x1c5a02fc05f0afa) (w 0x1e743c1807f0976 0x29cc24785551672 0x1e7c3bf88830b8a 0xa6c14c81550afa))) (q (q (w 0x15a402f827b052a 0x2354002823880bf 0x153c559818d02f2 0xfe2052c92d0aea) (w 0xe8c3cf80db0c8a 0x2aa45f7807f14b6 0x292091c4330eca 0x17c21981230536)) (q (w 0xb400d8beb0396 0x8e202fc01d0b9a 0x48e46a8c230a9e 0x2a3c0c3859312b1) (w 0x3c409181511566 0x37c03c88168247 0x14841f986330b7a 0x1a3c3ce83ad0e92)))) (q (q (q (w 0x22d43bf88830136 0x15f40c3895905a6 0x8e443480a702f2 0x14e42a7852d06ba) (w 0x88c0ab8a8f12ca 0x1c9c091827304ee 0x18ca04dc1cb014a 0xeb43c283fb13e2)) (q (w 0x1e45f4879d020e 0xbbc4558817047a 0x48e3bf888306c6 0xae416980691681) (w 0x61c1ad82f1072e 0x28ec0bc82ff000e 0x88c27988690b96 0x48c06d827304ee))) (q (q (w 0x1c9c3bf839d0afa 0x1d2a04dc09b0396 0x26c2198449014a 0x2c2c2a9409b8396) (w 0x50c09840a5890e 0x1e7441581068247 0x48a083c88317d2 0x40c066810705a6)) (q (w 0x176c45580ff05de 0x41e441846d0f3e 0xe5c09a80691671 0x21741ad80c50176) (w 0x1400384ef0392 0x11b42cd826b02aa 0x41c06d80a51336 0x220c2e2839d0afa))))) (q (q (q (q (w 0x72c393879f0efe 0xa6c14c829504f6 0x26c14d89350136 0x2fac2e6801d00be) (w 0x20a200dc02d0036 0x760a78217099e 0xb601384270fa5 0x5e202fca911565)) (q (w 0x2b8c46a40298052 0x1724332812c8137 0x12b41d88c06814b 0x172434c88830efe) (w 0x1b642d0872e8177 0x2ec21d86c30e52 0x53c41e40bb8ab2 0x48e1ab8008820f))) (q (q (w 0x1c9a096c43d0e51 0x10f436c4131887a 0x83e29d87848327 0x1aea0cbc1970689) (w 0xa5c58242158396 0x8f62d7879a842f 0x1dc2135c5a70a01 0x53c5a342cd8b52)) (q (w 0xbbe2d488a885a3 0x234a0aec5a302b9 0x16ac5a943378b5e 0xece1098b94868b) (w 0x12b21e1c2fd0b0d 0xec436443f98762 0x6f40aa44038a0a 0x42608489fc890f)))) (q (q (q (w 0xbe2247c4eb0a25 0x1b1c3608bc10612 0x220c3bf83630d86 0xb9a17cc79f0caa) (w 0xa6458942e7852a 0x2272256ca7b02a2 0x7d436444e381c6 0x220457c44f38e8e)) (q (w 0xa640aa45018f06 0xe9e1d38a568a4b 0x6c0a88b9d0dd9 0x303c39445338532) (w 0x1a641ce8a7307f2 0x82455485c90efe 0x154e00d86ed05e2 0x1dfc094869907f1))) (q (q (w 0x4a6554827b0b92 0x50c2e486650631 0x4a6554827b0252 0x1a64601814307f1) (w 0x1d442e488830efe 0x2c5c2a98aa90252 0x6c37685330942 0x29cc224877e8253)) (q (w 0x1e0c28087548633 0x2984271805687f3 0x171434c8aa9012a 0x1d2c50885c90f3e) (w 0x2560b88c1680af 0x14cc00d86ed00ae 0x114202bc12905d2 0x1cb2094c7830972))))))) (q (q (q (q (q (q (w 0x79403481291246 0xa544088155037a 0x1bb43fc820b04f6 0x6c02b8aa9108e) (w 0x12dc1c88a6c88a3 0x6f42508a4b0a26 0xa540f081e702aa 0x1bb43fc81710416)) (q (w 0x15c00d884708a2 0x138e56d881088a3 0xbac280c811038e 0x15c22882e9107e) (w 0xb3c5ce815480af 0x1bb404a80570596 0x15e22882e90036 0x25610480bb0e95))) (q (q (w 0x554401829505e5 0x25405dc1ff040a 0x11f41fc874a812b 0x9ec0dd87d71552) (w 0x21c417a82f705b6 0x2b641ea4095812a 0xba60ff8205012a 0xbd417b82cf0a49)) (q (w 0x1bb404a82e910e2 0x11f204ac0570036 0x21c40aa42e987f2 0xf563e486ed0416) (w 0x84417a8ab90dd9 0x6c02b809507aa 0x2aa42bf8bfe80af 0x1e9418c409580ae)))) (q (q (q (w 0x12ec3b387348423 0xc6410887248633 0x14e434c85c50ac2 0x34412e85c90f3e) (w 0x5bc06d80f70afe 0x1fc411a827104e6 0x1bb410482ed012a 0x346554801b00ae)) (q (w 0x3443a88be70d9d 0x6c37682091552 0x5c4298827081a3 0xbb410280d1162e) (w 0xbac00d80570dda 0x1e040a186dc81a3 0x1b3a108c77f116e 0x220c4178c030286))) (q (q (w 0x1dfc60c80a484bb 0x29445b86d8814b 0xe7460786c2814b 0x1dfc31a882f05f2) (w 0x2940a185c90cca 0x2aa43c289b70a82 0x18d42bf8734814b 0x1d1217cc75305d7)) (q (w 0x29412e42118422 0x146455482f90422 0x29602b85c90cca 0x9e212ec43b0e5d) (w 0xa6458b8531139e 0x5c40f380690c7e 0x6c37680d1014a 0x12ec20140a580ae))))) (q (q (q (q (w 0xbcc16587f081a3 0x69c0a6431985ee 0x13144418b5702aa 0x2d842b38543098e) (w 0xc6413d82950532 0xc6655485c90d32 0x25418c863515f5 0x29402b801b0dda)) (q (w 0x26dc3a240959552 0x146404a87570633 0x15c17c8aa900ae 0xb3c3f340959552) (w 0xbd45588a6a85f3 0x25405dc0bb02e2 0x25600d86ed014a 0x82c3fc883f0a01))) (q (q (w 0x6f420581e4814b 0xa5414c81551022 0x282a1fcc20b014a 0x20a42718403831a) (w 0x5b455481288817 0x9ec3cf85c514a2 0xfe416787f91552 0x28940de81e500d2)) (q (w 0x1bb42bf820b0816 0x4a602b80950036 0x79c5458aeb04f1 0x4fa0b6c20b02e2) (w 0x1d5a1fcc69f0bda 0xfe42b38739024a 0x8dc13c8aa901b6 0xe7413d816d0012)))) (q (q (q (w 0x144c31f80690972 0x2b4c55881e70a22 0x15fc376820b02e2 0x15c04a801b0252) (w 0x294167840a80af 0x256376820b0ff2 0x246a094c01b0dd9 0x1d0c10843f98606)) (q (w 0x1d1c2e4868501a2 0x3460f581290412 0x1c641ce8b750011 0x1d1c25d8a590a0a) (w 0x2c9c0ee86c90b02 0x9342a2873d1506 0x172434280d105e6 0x4a410481eb0fe2))) (q (q (w 0x129a068c74b00ae 0x55c13780c9125e 0x8461268ab30472 0x55444e82cf0dbd) (w 0x227416586de85e7 0x9c406d816705e6 0x17b425d821104e6 0x1d1c35986770b3a)) (q (w 0x4a4178874b0e7a 0xba2068c0d100ae 0x34413d82118892 0x36c3b340d18e96) (w 0x227408287a685d3 0x9cc174873285e7 0xba63f882350afe 0x16742e385ed05e5)))))) (q (q (q (q (q (w 0x1b24224882e85e7 0xae417986df0286 0x1bb417482f705e2 0x17242f686650036) (w 0xbaa174c0d10b3a 0x34417487530eca 0x9ec224882a81a3 0x1d2c3a3873d01a2)) (q (w 0xba61ee88c881a3 0xbc2175c1511739 0x13fa167c2cf03fe 0x63401942f389c2) (w 0xce4c68a39038a 0x4a40e2c4a1162d 0xaca228c0d109b6 0x81426e447d820a))) (q (q (w 0x5c4138863f0a62 0xa64102863e898b 0xd20e2c1c509bb 0x9e405d82ed1562) (w 0x2c5c2288531098a 0x15c094817109ba 0x10cc49340bb81a2 0xbb65e786e681a3)) (q (w 0x41e0a88299020d 0x514256809d0a29 0x2b4c0de826d03ca 0x41c408840b014a) (w 0x2ec02b81290416 0xf141ed8a80814b 0x12b428a87b30602 0x13b456981e504da)))) (q (q (q (w 0x102c51282cf037a 0xbaa083c20b0b02 0x50c08343c58532 0x2ec0948057014a) (w 0x2944d883d4814b 0x82c0e583c51022 0x14da052c0bb0252 0x1ecc18083dd1836)) (q (w 0x9b41348a7b0a2a 0xa6451284ed15a6 0x29404a849f0816 0x4a410581cb00ae) (w 0x292c04940958176 0x2652052c4a11472 0x24049810787ce 0xbd404e80a502da))) (q (q (w 0x55424381bb0a26 0x2ac426e863f052a 0x2540b881e103ce 0x15c05d81290416) (w 0x18e031837c80af 0x1ca2035c06b0b79 0x55204ac7510876 0x14f411540a5878a)) (q (w 0x1dec26387550a7e 0x69c557827b0f06 0x1dfc1b183ad02aa 0x11d439c40bb9106) (w 0x1b3c0a186e50afa 0x1e7c3e18883105e 0x1f0c41786c882db 0x2ec56682090f3e))))) (q (q (q (q (w 0x15c09483c502da 0x20cc29f84c28177 0x2abc13d87830ef6 0x374035416d834e) (w 0x1d9c3d4863301be 0x15f41d7873508de 0x55456682090d96 0x1e7c1b185c502da)) (q (w 0x1724441877f0d32 0x2ec3a8873f0e9e 0x15ec02b8129078a 0x2a9c0aa406b80ae) (w 0x4a403582e70fd2 0x55c405406b80ae 0x112403540bb8606 0x55c41d406b8e96))) (q (q (w 0x2962bd80a482db 0x4a41058a71159a 0x712035c05700d6 0x15c03581290af6) (w 0x2741c88092838b 0x79c400848f0046 0x2b340aa84b71562 0x1284094820b02e2)) (q (w 0x1ac0e2857b09b6 0x59c558405780ae 0x71611b8b2680d7 0x51a134c0f10fed) (w 0x16605180a100b2 0x1c2c388820f0e19 0x2d62051c2910e0e 0x51e38587530582)))) (q (q (q (w 0x15c22480a30421 0x83e148882a8147 0xc62108c7310e0a 0x51c2bf821108e6) (w 0x14642e488830c3e 0x28e22480a300ae 0x2d5c16389fb0ec5 0x25420a3c88316b6)) (q (w 0x3244ae42118aba 0xa4446f42c784f2 0xbd6459873085cf 0x125c2de83ad1785) (w 0xc6622480dd0936 0xc621bec5191475 0x17143d4807900e6 0x17243cf8bb50cca))) (q (q (w 0x1bb456e81131166 0x1bb417380a300ae 0x116c24988f085cf 0x1c9a18cc4450882) (w 0xf56219843b085a 0x1fca173c2e70e8d 0x2041d6846f0b9e 0x2fc439b8883105e)) (q (w 0xc62228c5c90cca 0x2ed422883d50792 0x1ea408980db0022 0x17142e486851166) (w 0x1c1c56e879f0c96 0x9aa18cc0310b06 0x26742df8763036a 0xa3c14583fb0c66)))))))))) (q (w 0x1724342882b0f0a 0x114400882f484d7 0xeb413587310f52 0x171439b88830752) (w 0x26b8f3e 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,218254266155014),(9,6125540256393235927987932551790632),(13,106115154051119),(14,1135039612752240809),(20,1035937327380496551),(21,5111766445363637692507967824715798),(22,119310837670039),(25,74962330121229603585056975),(26,118209782145162),(33,544755279439118145865691332752),(43,136352395354240),(44,62871226962398280093360264),(45,134706416214162),(47,623997044361407791257462694068),(49,71334740861516989502693515),(51,10134487131),(53,824255500577480843),(67,792729752825897095),(72,10552519508139992268847),(74,1117024663345430617),(77,73148498417721920294600872),(79,1288161449453944846),(81,76171477301772564632174713),(82,9334921796642510594220),(84,869298093920854161),(89,777460801270943853281802534952),(91,916177787583101432530488442964),(92,66498742345067554189582476),(93,13208765064919227703399),(104,118207567044691),(107,8523373161384681005198),(124,14362787991),(125,9187568539678377894089),(126,106692426361855093783404573),(131,8966158069548157690003),(132,576510785988739101),(141,14631010459),(142,3383607),(145,986402131471908998),(146,68725584298006),(147,1135026965750415424),(148,106115154428032),(149,1288149349859450902),(150,131955757547609),(152,1753177),(163,316950432235871559419555078184),(165,119860592492571),(166,222104838832168),(172,247726020206354471),(173,31131758528153741401669642),(174,1711436585662898236),(176,8855432564711244300430),(180,8523206506205483950226),(182,96216798019623),(187,69823804979453883109982342),(194,7627077366491404415415201427030088),(197,1080959577744744497),(200,76473745663680668939780273),(201,117658213883932),(202,1040455771153162409),(203,15637487750),(205,4362567736),(206,9335174032310597722319),(213,18438037404183536125165574),(216,47189460052425859839010432891090083866),(219,9150404801458388541468),(220,98967926169768),(223,1121528813870096557),(226,1094492919300546707),(241,792729752825872427),(254,33851841631294956146851856),(263,4722911480553876947009),(264,96718788498669685348966465),(266,1080969473349263407),(267,1121523862846480534),(269,1288149354020200470),(270,7084382987553988771984),(271,8117553796212875042955),(274,2029371555880986820614),(277,3099395317540793450536),(280,1010260021163242775189194899466),(286,1441214007528063023),(290,136351656190009),(291,14020966716625669070901),(302,1135024762164027481),(308,986407080079843475),(309,4665493989387103471996835882975242),(329,27506161805062804009533446),(338,9150454358654328373421),(347,70372099964954),(355,1089987120582672534),(356,70376864882748),(358,544999332492476472),(359,869295894897729693),(360,69519950035413761118060678),(363,9335151509361906786461),(367,1441220604597829680),(371,74962256289190920703705209),(372,73450730016758360065032392),(373,1089972277175771305),(374,1288168042363060238),(375,193522167308361),(377,4237642504136466491769222900821201007961079848),(378,1035947769653411862),(380,869290946961080477),(386,119857237458958),(391,846849518089030855946956030024),(394,1085481323139809415),(396,5132019140175512005067080154480686),(400,1040455773166289031),(411,13577312604387052888111),(412,138553095847963),(413,1121528813870252208),(415,8855486620551492485288),(418,66524816007216),(420,127007620407462),(421,157783945461786),(434,1085473625216540847),(436,1135043460169924701),(438,569519219266552935536223912070),(444,1085489020795486384),(445,1135039612819472525),(446,69519986919880963575038067),(455,73148498539327906527953046),(467,100949475365900790123339790),(473,1121528812594897041),(475,65894168840374084862853258),(476,1135039611141693582),(481,117112015798416),(482,1089977224978096297),(485,27506272503542194532073478),(490,115458788237401),(491,34457559077345613054541842),(492,72845418435105021737836700),(500,65894427117316265315844242),(507,7627107077052457967525339045756980),(508,118761684787223),(511,34155253821948813988233265),(513,1049435481946030249),(517,76171477306276163790168236),(520,1089998115766198441),(523,70374918938711),(554,8590680151),(561,133055739748507),(572,224306613780509),(574,172627352502301),(577,139103053766856),(578,121510733349021),(579,130304208887976),(580,75264524642054433703206972),(581,139103053611165),(582,1819482840048697383),(583,1139543210835968173),(584,139104932995265),(586,134702590951592),(601,616564265785070719723181228206),(609,36573880323514957748928556),(621,1089998116370178217),(622,1040437629077020841),(624,37783101318056363772248104),(625,76171477306276163790143656),(626,4132561606655254822952),(633,131951059410991),(645,15906513073),(651,8892393620597372199057),(654,1085473625417687185),(655,1000367381845531651190460612648),(662,16443400371),(663,1040450275608486038),(674,103916131229862),(675,76473745663680668939780263),(683,1135043461982617785),(709,222654258888719),(712,576487143736950822),(716,8120926288),(718,3539072),(719,563016481593065532),(729,213856219643910),(730,8486466158039661658246),(731,216055242899462),(732,213308745809960),(733,222652312666118),(734,224851335921670),(735,224853617901608),(736,3449143),(737,38689795660247138023440432),(738,3514655),(739,3547451),(740,3383424),(748,3449113),(749,3514649),(750,3416349),(751,1049465169229701263),(753,3383583),(758,3547423),(759,972895730972352647),(760,76171514199765414411894955),(761,3187015),(762,3186983),(763,626472924366146514227314466984),(764,37480131907821365445066780),(767,1918668573440794230794),(771,3547439),(772,9335174029561080512725),(773,11437526296992653131814),(774,38690238431636256012558358),(777,3547447),(778,3383611),(779,70372771119130),(782,136355079839911),(785,3088705),(786,103915594293390),(788,3547457),(789,3318091),(790,3099395317538511470598),(791,3318099),(792,222656742391880),(793,224306009833544),(794,8389353560),(796,30830486416546749686562822),(798,38688983926947801589170246),(799,1040432681274704047),(800,3383631),(801,3481935),(802,3514703),(805,3514715),(806,1121502422369714342),(807,2892119),(808,4219253764885110406635521900691482),(809,3449175),(810,3514711),(812,3383643),(813,2842911),(814,1396163716999209010),(817,76171477306276165937881288),(819,391843957598208026),(820,544999333566283856),(822,13023977838920633810992),(823,9298140877039459491855),(825,8120705084),(827,3449191),(828,33853797224871843798024232),(831,1085494518957662409),(832,4132561611054912176172),(835,96218677321870),(839,3416435),(841,316949224269422262507725512719),(842,1679904787778666545),(843,6789226075725338370219),(846,1035943925054292115),(848,2629760),(851,3121280),(852,8486488679886492393677),(854,8590688336),(855,1080992019110232231),(856,188022394642502),(857,3440768),(858,3473536),(859,38689869442725882091987023),(860,76473708761179823231574216),(884,819750799357165583),(885,1504264403250921542),(890,14362787863),(923,8120893520),(929,136354877718617),(940,14832836817),(941,113813011112078),(942,1360113478899417105),(943,2629919),(944,21542158358),(945,70373106745392),(946,136355548889177),(947,19193880598),(948,1288165847500521494),(949,932357836364963985),(950,3449209),(951,72846304009446391815987376),(953,193519952724033),(954,2892063),(956,3088695),(957,576527280542253112),(958,2891904),(959,8590655568),(960,1080990364070625361),(961,576527279736946744),(963,100615380738099),(966,1040449725315334286),(967,977397681265098894),(968,576522881690370096),(969,116562259992721),(970,954876934080757899),(972,4575283473772280610860),(975,3506304),(976,2351232),(977,1080949679992610877),(980,19193880590),(981,911162559004888571988586995760),(982,15200662114419358572592),(983,8523377664984039940300),(987,72846340956976084891861126),(988,19193585678),(989,2629947),(990,1121528814205984944),(991,1044962122311065775),(992,4722659249833927426065),(993,3514721),(994,2892097),(995,562999986569617456),(997,1666395641519685651),(999,3416379),(1000,30790016974862),(1002,1040449725382910154),(1004,3481903),(1005,2810167),(1006,1292563883072208918),(1007,517963990832963606),(1008,396364600662482970),(1009,66497856824778177679360139),(1010,792729753295634571),(1013,1040432131183337622),(1014,1117010367546597430),(1015,3416445),(1016,106114953126063),(1017,213310893555784),(1018,414379548592275504),(1020,1085473625686343855),(1021,2892111),(1022,3416411),(1023,1139547611231748312),(1026,1044962120432017583),(1027,1040432130981970062),(1028,138548934615101),(1029,13208413754460270542886),(1031,972895731307430035),(1032,9150670557827942449320),(1033,869295345141883022),(1034,126454307012635),(1035,8590114830),(1037,8855414550312466382990),(1038,3481969),(1040,1040445877024571527),(1041,8043712772873949134986),(1042,981898531508961418),(1043,138554371612844),(1044,1135039612819210412),(1045,4722911480553876947000),(1046,4722659249834531635226),(1047,193521630511121),(1048,1918659564040838266886),(1050,206716307144759),(1051,936862532081139847),(1052,13651153631026661179442),(1053,96218408665226),(1056,132505379938511),(1057,11806492734451232464944),(1058,1414193508939915290),(1060,1121528813870399654),(1061,68723839221802),(1062,132506722107441),(1063,9298248997517256466510),(1064,126456051392551),(1065,101167351906355),(1066,136352327213111),(1068,8486470663288824971398),(1069,936862535235461255),(1071,1040449725315760270),(1072,864776898751234109),(1074,1085485721589465289),(1075,9150670557827942711496),(1076,968389382498336903),(1077,121510196502728),(1078,623997044361407791259610415304),(1079,9187577558973267247304),(1080,106115020226720),(1081,252231819058167830),(1082,1094495120471548054),(1083,136905573990569),(1085,106393515834315405110476817),(1086,19193847834),(1088,563016481593032760),(1089,8590688344),(1090,576511335945879578),(1091,138554371711148),(1093,10469744731),(1094,38689426653311919091998742),(1095,132502963167313),(1096,113650834045464184061886529),(1097,9298280541963484373200),(1099,576509136183967766),(1100,576509136183967758),(1101,576509136116858897),(1102,19193372694),(1103,1040449725517127830),(1105,114363102093451),(1106,3431445719713805582342),(1107,1657386792527921231),(1109,8590147606),(1112,576509136654090262),(1113,8590680086),(1114,3408000),(1115,70377133506589),(1116,981899081869263046),(1117,9187577559523492823249),(1118,391857152744497207),(1119,576509136654090295),(1120,576491542320398358),(1121,972895731106365586),(1122,114363102478471),(1123,1139547611231748280),(1124,8486475169637500305608),(1125,8486466158589753508040),(1127,109413756493959),(1128,1121523865061089449),(1130,8486331036855090659496),(1131,157236001693722),(1132,37481017459623294560436276),(1134,1121523315976634537),(1135,576522879072927791),(1136,1121523315976364201),(1137,8560329705974331457736),(1138,1040455772629557383),(1139,70372771053594),(1140,1121530463808970968),(1141,190221686366282),(1142,9150553451042149302470),(1144,7464233779847732961745848897241160),(1145,1085497266327126161),(1147,1040450275608510671),(1148,1121528814205984976),(1149,157235464585233),(1150,968387729405624455),(1151,1121530462130938039),(1152,1135039612819472588),(1153,224855966539786),(1154,1842129483595890698),(1155,9187573055923462799573),(1157,70373106712624),(1158,119861331779735),(1160,136902151184556),(1161,70373106745400),(1162,69521278372141998269890760),(1163,517944747164385302),(1164,10134487066),(1167,792729753094414482),(1168,111610229284998),(1170,75264524642109967228846280),(1172,940909693458729988909940834361),(1173,8389140528),(1174,1121523865061171383),(1176,8929206035155875692742),(1177,1121523315976626377),(1180,864776896603971648),(1181,1504253408134668358),(1182,130305953980587),(1183,118207567044679),(1185,1040450275608019079),(1186,4722641233236931600406),(1187,1085481871217631337),(1188,225331384385924658206475477010),(1189,12618036865563303231567),(1190,940873120095347681622732800057),(1191,8929264583050610270409),(1192,1441222257891876920),(1193,1135039612752363721),(1194,118761684885527),(1195,1558296054712647709),(1196,1121502422705299632),(1197,75264524642109965081100456),(1198,1089971726278901906),(1199,136905574121529),(1200,1540294300318351379),(1201,9187564032779745624237),(1202,136903762043084),(1203,1121523315976560841),(1204,8560329705974532849870),(1205,576509136654172186),(1206,9298280542513911234761),(1207,175930249584688),(1208,1139547610493149365),(1209,111229698818183583326920775),(1210,1612416766616059942),(1211,1121529912375042229),(1212,1121523315305275561),(1213,190221686366290),(1214,972895730300936330),(1215,1139514621654532253),(1217,103371644007129452095668311),(1219,1135039612752437449),(1220,19193880631),(1221,100065692762251),(1222,1044962122311327951),(1223,8486479672687237652682),(1224,19194306651),(1225,1121523865262686420),(1227,139104396050625),(1230,1842034374364004401),(1231,157236001693710),(1234,1094493471136735379),(1235,1085495067505434827),(1236,9298280541962209190092),(1237,1085495067505270953),(1238,157236270391351),(1241,1135039612819472587),(1244,9187564043226314367183),(1245,1044962121035997319),(1246,1089990971155439762),(1249,100067437764751),(1250,130306356682952),(1251,4722911480552870125624),(1252,12618090910408166268950),(1253,12618090910408166268998),(1254,111225898316026437949849648),(1256,119861331747017),(1258,1139547609419415733),(1259,8892375600151817486536),(1261,576949579437753854169768378502),(1262,1121523865061171369),(1264,76171514217785310546690228),(1265,76171514204269013099806900),(1266,1121523863249158325),(1267,4722875446808048959536),(1268,14020102025498287898653),(1270,972895730904776839),(1271,1135007172125237302),(1272,27447746566),(1273,1441220608355999797),(1274,1747432393037717551),(1275,9335174030110903369933),(1276,175930450911285),(1277,1819489987075645487),(1279,1085463728873414798),(1280,1085463729074946190),(1281,1859803),(1282,932356186829086859),(1283,8486322025257252274310),(1284,2878034390303264333830),(1285,96768768704678),(1286,3506241),(1287,932341891634348177),(1289,1049465169229701254),(1290,544755278406032920444406988938),(1291,16913399937),(1292,1040448076048335047),(1294,968388282986668167),(1296,133056410730662),(1297,1396179110161997846),(1299,4362469405),(1300,73148055835488931839885447),(1301,98416425255046),(1302,69521315270132641979064454),(1303,120410348683342),(1304,1040432681274695830),(1305,1441222253865205789),(1306,968391031765778567),(1308,1040455773166624934),(1309,73148498413213370851410054),(1310,1878064824006098994),(1312,1396179110161997862),(1314,977399330801049742),(1315,128107534688406),(1316,73148498413213370851410063),(1317,127008760782983),(1318,121510666264714),(1320,1288168046523809806),(1321,1035947225669755014),(1322,113259361722383),(1323,12322888959833724805134),(1325,70374046162966),(1326,4722830383871055749134),(1327,14314966166514163875880),(1329,1288142753594990614),(1330,131951865233435),(1331,1585337445967921181),(1332,6973661989615036383370),(1334,8523413693231168536710),(1335,12416573609),(1336,9335169526511208620205),(1337,131955220938833),(1338,138548934844507),(1340,136354072313945),(1341,9150634525731381903510),(1345,968374537145409671),(1346,138553096110173),(1347,9298248963432396005392),(1350,1080992019110371495),(1351,9187577558973266985127),(1352,623997044361407791257462669479),(1353,193521630543951),(1354,9335174027362191507637),(1355,1085482423054246044),(1356,132505379938449),(1358,131957033476281),(1359,119860391796882),(1360,16913465473),(1361,118761685573767),(1362,1117024664621293736),(1364,16644751449),(1366,1103483076057931942),(1367,1139516820946280621),(1368,96768768655499),(1369,1089972277175812262),(1370,792729752825061391),(1373,1135044011469701289),(1374,1121530463204679852),(1377,1080977172481056822),(1378,175926223011896),(1379,131957301805227),(1380,8929048386624566739079),(1381,128106460790951),(1382,1139516820879220912),(1383,9334921796642242134184),(1384,106394770212921213654360152),(1385,130303940485286),(1386,15906463915),(1391,8486470661086043488339),(1394,1135043461982658745),(1395,8523413690482456576143),(1396,69521204589668203077222534),(1398,101167351849095),(1399,114909770907791),(1400,75264635363083714307678375),(1401,569518312424582741825109966982),(1402,75264635363083714307678358),(1403,792729752087707787),(1404,9298276032309361516649),(1406,936862535235526801),(1407,1121530463808970936),(1409,828762948898177171),(1412,76171477306276165669421137),(1414,1085473625417834557),(1416,62871780364736984255660168),(1418,117661100073106),(1419,74962256293718160435437736),(1420,1135041812513841332),(1421,9298249016208954138736),(1422,9150404784419448447030),(1423,5111783788315420822729688700616904),(1424,224851671531530),(1425,162181455118376),(1426,977390530680995974),(1427,968375087236792467),(1428,1040432681274720431),(1429,114363102224523),(1430,9298280542513306992820),(1431,1121498024323219628),(1432,136901614297260),(1433,16913219699),(1434,8486430115490425069607),(1435,14631010331),(1436,157244793782286),(1439,1139543212782157992),(1441,11806492730053185994799),(1442,69519950035413760782459014),(1444,1441222253865304119),(1446,12323460916986400858126),(1447,11142869348493644128270),(1448,1441290432109019184),(1450,6936696433977169379421),(1451,222659493994568),(1452,175929981149244),(1453,224308761436232),(1454,828762948831068275),(1455,10847144907794660253719),(1457,1040445877024596103),(1458,1585335795895197713),(1459,932341891634380939),(1460,8523413693231168536719),(1461,4612104892776360001542),(1463,37783396483989686670753832),(1464,932341341274325127),(1465,316950433453388193482313924648),(1467,986402681496150155),(1468,26105569286),(1469,132503232192687),(1470,1950121864328568870),(1471,96768768655375),(1472,1139547609419489461),(1473,1121529912375124149),(1474,70377133441053),(1475,213858702778378),(1476,576523978249003034),(1477,97315369525304),(1478,70374851739677),(1479,157233853874183),(1480,68727060570159),(1481,234211372563652614),(1483,623997044361407791257462661287),(1484,11806956639305094635585),(1485,157236270325807),(1489,1121528812259319953),(1490,157235464757270),(1491,62126769537071),(1492,9150404794861318774800),(1493,1135026962529230864),(1494,68725584175151),(1495,36573105438660074200866873),(1496,1121528813870317752),(1497,981902378725490711),(1498,70374851715098),(1499,14631002247),(1501,70377133531223),(1502,1823981489793130502),(1503,9150512902143969075257),(1504,70374583296073),(1506,1135039612819316912),(1508,16913219677),(1509,1121529913448792245),(1510,284752506234715910802440798214),(1511,19193372686),(1512,139104395731064),(1513,106111194562672),(1514,157244793684015),(1528,70376328200271),(1532,1139547609419407541),(1534,138555109113945),(1537,1135043456009175133),(1542,138552827412569),(1546,12987624852554333028444),(1547,1089975026022015142)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2362182,get4 s2362182 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2362182 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x114606d876714f1 0xb94124869507ed 0x146413d856305c2 0x202c0ab895d04ee) (w 0xaec15943f78976 0x16cc3d680af133a 0x116c3f986330926 0x1ea40898011176a)) (q (w 0xc0c1fb873105ea 0x11441ea842f0792 0x10ec22084450e4e 0xc4003826b0866) (w 0x17142e486990c3e 0x16742e3879f0c96 0x160c2be86b30cee 0x28c0e580570632))) (q (q (w 0x5b440542f585ce 0x1afc04583990606 0x2fc4417839d0e06 0x19dc2e486650e6e) (w 0x2ec16343198d66 0x3c44d283d5085e 0xc64219843b0e4e 0x2ee35986770012)) (q (w 0x2ee05d8449041d 0x22c1cc83030d61 0x19541ce87810e2e 0x1c9c3cf873717e2) (w 0x146c148877a841f 0x117c01c83d7056e 0x1cc408a846f0f52 0x192c2e2888304d6)))) (q (q (q (w 0x1cdc1d683a90f3e 0x22c1cb83470afa 0x2fc41ce87810e2e 0x105405381cb0e6e) (w 0x1d0c02b8707041e 0x28c02b80bb0012 0x1c1205dc2f505ce 0xebc04041159272)) (q (w 0x431985d11782 0x20600880e90b7a 0x27e43c182bd0985 0x172430f829116b2) (w 0x1d8c5d782e4841f 0x172430f8099075e 0x9ae237820e8133 0x220c39b83630e6a))) (q (q (w 0x15c38587650afa 0x28e05180bb0e7e 0x2ee0a680111779 0x1d2a173c0b108bd) (w 0x2c41eb40a38146 0x220c068845a85eb 0xa9a068c79f0c96 0x9e4065816704aa)) (q (w 0x3c411b83e7038a 0xa9e03d82928197 0xc6645580db01a1 0xebe29b857b15c9) (w 0xfb417e840115d1 0xfde04189fe87af 0x1a8417281eb0f6d 0x13040a344018e12))))) (q (q (q (q (w 0x22044f98561051e 0x187c359876d0a76 0xe74448445b8b92 0x187c359876d0e6e) (w 0x28c53c84938b92 0x1c0338a3a895b 0xc2c19583ca8977 0x27243a0841f083a)) (q (w 0xf5e1eb88588617 0x171420fc0810f51 0x220c238846f0f3e 0x11c420f830a8983) (w 0x1cdc2e2865508de 0x72c018879f1106 0x1b7a20fc7270876 0x9cc11c824f026a))) (q (q (w 0x1d8c17282b904f6 0x79402381eb0e12 0xf5c0468b2b072e 0x11b423a839d00ce) (w 0x107c00388830e6e 0x15c22485c90c3e 0x1df4568424f8976 0x11bc2388098883f)) (q (w 0x171438886d114a2 0x1e7c31a88830e6e 0x12ee3498a508133 0x10ec262c20f0e21) (w 0x18d42bd847108de 0x131e393843b1106 0x131c27fc57b0e89 0x11bc26244c78c6a)))) (q (q (q (w 0x18d4441857b08e2 0x131631a84ff00ae 0x83a27fc6b90601 0x1c44441846f08e2) (w 0x15c22486350e8a 0x1aa107c24f0af6 0x2244386406b840e 0x260c5cd871c849f)) (q (w 0x14964c885b48a03 0x1a6430f88910e11 0x199424d839d0146 0x1402298c0570b92) (w 0xf52299c7270a4a 0x1c9c228842f071e 0x171429884330876 0x15c263838f8f3e))) (q (q (w 0x1a741d789a4898f 0x71600481c5046e 0xe3c24f820f098e 0x10ec0e28726898f) (w 0xe3c24f820f098e 0xbec1b78866838b 0x260c1c7c8b90726 0x93c1ce89cb0606)) (q (w 0x187c34c8655073a 0x28c2e4879f0efe 0x93e02b87270876 0xd6a263c0570e11) (w 0x20ec1cb861d134e 0x14c61c787a900d2 0x29ec2a9c84d05c9 0xb1c593816704f6)))))) (q (q (q (q (q (w 0x3c429888590192 0x187c2e2839d098e 0x242e4879f0efe 0x83c0e2824f0146) (w 0xbfc1da84fe898f 0x187413d840089ff 0xf7c06482c7164e 0x131c21983d5085e)) (q (w 0x15c127800901e2 0x1314127c0a3041e 0x32e06580088803 0x32c393843b0801) (w 0x15c10781c5049e 0x15c24987048197 0x71605187270876 0x83e02b84ad0e09))) (q (q (w 0x15ec39d40cb8196 0x8ac19584a6849f 0xb0416444018986 0xb26382857b0e76) (w 0x7bc05981cd0801 0x27cc23b82e103da 0x172430f82c11256 0x16742e386b30cee)) (q (w 0x93c441877f06c6 0x146402b870504be 0x2ce3768a790e62 0x1c94395845b0e5d) (w 0x2dcc427424f883a 0x15844a385888803 0x36c148802a88b7 0x36c12784290726)))) (q (q (q (w 0x11ac1e4869d1476 0x11b43cf86550dda 0xae3bf839d1106 0x198c1478329028d) (w 0x27cc4d984b90f06 0x1dfc1ce802b0e9a 0x172430f80a30e12 0x112402b86ed0196)) (q (w 0x18741c984008057 0x145422d81a715a6 0x7ac147840b0a26 0x187c160892b05c2) (w 0x1a643bf839d0d4a 0x14ec3a441478b92 0x51c4d984b90ac2 0x17243bf8699073a))) (q (q (w 0x15c051802b0e12 0x137c40841478e9a 0xb04495858903d6 0x1a9430f806b0422) (w 0x10cc13480090b92 0x1c240a3843b0e4e 0x15c05180cb0056 0x28ea015c14717fa)) (q (w 0x15f406541478d3a 0xae065857f0056 0x1c42065c8410725 0x11fc36a42118c6a) (w 0x22dc36f424f8e22 0x100608c82698e9a 0x1004004811704d1 0x9a601585810892))))) (q (q (q (q (w 0xc2c2da85010981 0xc454f8727038a 0x1714015811f0092 0x1dfc1b1879f0caa) (w 0x19c1eb41c59106 0x47c0248a9f072e 0x83c3bf839d0056 0xb542cd4067838a)) (q (w 0x29c448f81550a16 0x13c4ae8a3b02ce 0x118c1f688a3080a 0x40c48c83d507ae) (w 0x46c21d872704d2 0x28c0158067023e 0xd6c29985f880cf 0x106c17d832907e6))) (q (q (w 0x17143938303064e 0x47e1b1879f0caa 0x19542e285010e4d 0x1bb408f838f0f3e) (w 0x1c08d81211106 0x1dfc1ce82690b06 0x19c05f80c707aa 0x46e39980a30056)) (q (w 0xc9c17d835b0a49 0x1d4040411f871e 0x47c4c1871d0f52 0x19542e2846f1166) (w 0x1dfc1b1839d0f3e 0x224438240819106 0xe7408d81cb0102 0x17243bf861f0d32)))) (q (q (q (w 0x2fc06383d5000e 0x1c9c051802b00ce 0x154c384408180ae 0x2c9c13c827b0c3a) (w 0x17243bf861f073a 0x15c1ea80c50146 0x31c04080bf0862 0x10a033c02b00ce)) (q (w 0x1242da40438292 0x15f4033405180a2 0x12ec3a2406784d2 0x17b431a85190af6) (w 0x10ec37682c90b3a 0x14420f40818e4e 0x146004804f07ee 0xb3417e82ff1611))) (q (q (w 0x9cc29c827b0aae 0x31405f80c70a6e 0x10ec040857b00a2 0x28c02b82c90e4e) (w 0x14624f80670056 0x220c108826b0e89 0x15ec0818bb50c6a 0x19c02b802b0166)) (q (w 0x11cc2bd874c8103 0x16742f6845101a2 0x2cc028802b0206 0x1cea040c08100ce) (w 0x2eac04c88a310f6 0x1dfc4418665073a 0x11cc06840998b92 0x2cc49587048167))))))) (q (q (q (q (q (q (w 0x15c2ce85ed08a2 0x7940f5809917fa 0x24024804f07ee 0x15ec028802b0206) (w 0x15c05180670102 0x26941d78b268093 0x14402480c5018e 0x15fc24f80670056)) (q (w 0xf4c5e6402b80ce 0x146015874a8093 0xaca033c3bd16ed 0x189c30c82e10f0e) (w 0x2660b78b708103 0x28a2059c0051591 0x2a7413a40bf800a 0x31651c8535096a))) (q (q (w 0x552063c04d0731 0x28b2068c7f10fca 0x13c235411b81e2 0x18a44b7411f9076) (w 0x6560ca8410838b 0xd6a107cb1f10dd 0x132c4b442118006 0x12c40c38aba84d3)) (q (w 0x2902135c95b0996 0x166a164c4b102ae 0x2f406c42cd9176 0xb5642a86f0817b) (w 0x144a0e0c1c10441 0x7c217422195a6 0x44c38240238046 0xc6608983188617)))) (q (q (q (w 0x1d820e2c1eb0389 0x23a2194cb4901c2 0x1fbc4a6438f8a96 0xebe45a88830336) (w 0x2b121e9c4d711a1 0xe8c39a43d58502 0x1f7409d43ed8e2a 0x10463d1870a8803)) (q (w 0x107e363815f0d79 0x2e92043c173010d 0x57c37e417381c2 0x103c43744318e7e) (w 0x11460c78190881f 0x20b222dc90d04e5 0x28c413c827b0446 0x13ac4f0427982e2))) (q (q (w 0x118e3de8aff0996 0x2772249c1e50dd9 0x135c15089e309ae 0x552256c49102a2) (w 0x116c29b44b5846a 0x12ee467839888b7 0xdb446580031499 0x1306010817a86db)) (q (w 0x130e0f085df03c9 0x4fa262cb4d0e4d 0xd443ea44c780e2 0xfe61fc838a8a03) (w 0x23a45d882571631 0x110c22386328a4b 0x1ea43af89508a63 0x14d631f86ec8a67))))) (q (q (q (q (w 0x2d0c170827b03d6 0x2ab42ba455385c6 0x1d7c09e4555852e 0x2c9a2b4c1051466) (w 0x3c440742338466 0x12641b385028b03 0x161e1d486650d0a 0xe2a2d0c0f313d9)) (q (w 0x13b403145ab80fe 0xe7c238849880c7 0x71c577851289db 0x15e20e3c625059e) (w 0x291c26c45cb884e 0x173e06e85bc8b9b 0x174614b8aad15fd 0x1756001800701ed))) (q (q (w 0x2d61f980b50c59 0x18b20e9c17f03a5 0x6aa055c3fd0156 0x2b401e801702fe) (w 0x4fc09e81d703aa 0x2b612185ed0c0e 0x23a20d5c3e5113d 0x70c19d43f38a9a)) (q (w 0x25bc27341c391f2 0x4e0e9801287fb 0x18a417280ad05c5 0x74e3d08140815b) (w 0x2bda273c92d00ad 0xd0c01745df800e 0x126c3fd838a8687 0x7d43ae45e18746)))) (q (q (q (w 0x180e04680088bd7 0x2212307c171096d 0x19544e54619879e 0x18761e7845e8c37) (w 0x1c22324c65b08bd 0x2cac0d2465b8b62 0x13a426a89148cbf 0x198e289833b0a2a)) (q (w 0x14242b5836d0b35 0xdb633184d50996 0x263a344c6f50841 0x22e44b28a530422) (w 0x1a4e089845e8423 0xad60da81ad0569 0x15c216ac24505a9 0x128446e46958b1e))) (q (q (w 0xeca34dc4d70ffe 0x1a7627582d70a9a 0x1a7e08986490f51 0x1c6442081c302a9) (w 0x23a41f9869b0a9e 0x1a5634a850e8d37 0x1a8634a84d7167d 0x1a8e34a84d702a9)) (q (w 0x1e7c2e2857d17a9 0x1a8c10982030dda 0x84e32d86a10a26 0xc12350c069102d) (w 0x196c03480850086 0x10c02c8bd48087 0xf7c004879f0b8a 0x88433184130dda)))))) (q (q (q (q (q (w 0x54c32d857d0b2a 0xc04284825304aa 0x135c0bd84d509d2 0x65c2a78575052e) (w 0x1c12021c6950426 0x11b432d890b0632 0x10c289859b03d6 0x15f413d836d0bde)) (q (w 0x84c2a7857504a6 0xf3c21040438d2a 0x10e34d8042832f 0x10c1ce865b0d59) (w 0xae40cd81148427 0x94c13d887712fe 0x67416685750afa 0x10e021821308da))) (q (q (w 0x1c62109c43d0efd 0x7cc2e142cd8086 0x238c19a84ae860b 0xdb65df87028633) (w 0x1ad4485881d0f55 0x104e32a842087bf 0x24a2e1ca3d1169 0x17be40981671562)) (q (w 0x117c0a083850841 0xe1632186b48283 0x1452210c473092d 0x94c4f244cf899e) (w 0x1a5614f8bca8cc7 0x7860f284c103c1 0xe5c1cc83511431 0xec424c44c18f26)))) (q (q (q (w 0x1a8e1d1849a8d37 0x1dea33cc1830cf1 0x270c1cc46b1850e 0x1aee3d0813c8d73) (w 0x163235fc4730d59 0x13cc0eb46a78d4e 0xfc401d862c89e7 0x2ed44ab88eb0162)) (q (w 0x171409e80110c96 0xcbc08288ab0f3e 0x18ca1f8c6ad1106 0x1782316c4350872) (w 0x63c0dc45e18b5a 0x6e62d18b84831f 0x1a9a360c3091161 0x196c45a46c38582))) (q (q (w 0x1b8e47586da8d9b 0x2042373c1130e69 0xada377c14f09d6 0xcf41e3470d845a) (w 0x1c4e1a084d8867b 0x9fc15e8b930279 0x1d8c2f680eb04fa 0x196c2ce88171216)) (q (w 0xaec2dc471d85ba 0x1c8e09c8b870566 0x2304392cb7914bd 0x171c11287231156) (w 0x89616e865b0b3a 0x9fc391c07500f6 0xb8c172871d057a 0xb7432d85c90c3e))))) (q (q (q (q (w 0x1cae07088b28e3b 0xde2396c07f0719 0x1ff436643798eb2 0x65e18481968e63) (w 0x28e23a0c65b0f3d 0x109c193474f8942 0x1d763d087a88eab 0x11460c384511565)) (q (w 0x36c13982230c2d 0x14140f987088ec3 0xa8c57f47718cb6 0x53c0a983b30a92) (w 0xa5c2a58afe8547 0x152c22d89768767 0x206a22dc297046a 0x3ec4ed4777964a))) (q (q (w 0x8243bb84e710da 0x15c012817103ba 0x2abc2938b968ef7 0x28c40b3825102aa) (w 0xa6c13b827315ea 0x59c505477d80ae 0x1a84312478182aa 0x15fc24f845b0f02)) (q (w 0xa6c178863f01b6 0x96c02f46a180ae 0x1a8460b8af10b26 0x15c14d863f05e2) (w 0x139c529878e8b27 0x48c19f46a193b6 0x2c9c3bb84e70ef6 0x77402f85510d42)))) (q (q (q (w 0x9bc0b88af103b6 0x82402b829b004a 0x9c3bb4025840a 0x7c30141239036) (w 0x2acc06085550246 0x15c14d80250c9a 0x28e458a40258412 0x25c41a084d9096e)) (q (w 0x193455980c10aaa 0x48e25080570536 0x48c578854f0fe1 0x81402b829b004a) (w 0x2bc42a587f0804b 0x7fc01284b50c9a 0x1df438c8593040a 0xe62012c0570536))) (q (q (w 0x4a2091c39b06d6 0x16b43a34025804a 0x2a343264025804a 0x76e11a8b830d2a) (w 0x9be00d85a30e99 0x1bb219fcaa100ad 0xa442d426f84de 0xb1439d402982f2)) (q (w 0x1ff4159845d0dc6 0x2cdc59c85e50f9e 0x15c2d48bd08683 0x9be012826f0922) (w 0x5764bd851b02b9 0x79a1b5c7611155 0x123c0b884a115ce 0x554550857b0dde)))))))) (q (q (q (q (q (q (q (w 0xa5414d829900ae 0x2abc56742958416 0x2a5c57e81448533 0x9cc26a88ff0eaa) (w 0x198c12d82cb02de 0xbdc3fc854506ca 0xcfc10582950c7e 0x55416783d8867f)) (q (w 0xbdc3fc8299067e 0x1e0214ac20b052a 0x82c14a8151029e 0x96012826f0e32) (w 0x1452137c43b092d 0x2594021429589ae 0x5ac014429986fe 0xb3624882cc82d7))) (q (q (w 0x46a19fc5a314cd 0x16944a8411b800a 0x123e2d78b4287b3 0x108226cc5ad0d35) (w 0x16b435144218b46 0xae2d4802a89cf 0x279a2a7c5ad0b0d 0x169429945518b5a)) (q (w 0x326064842c8a67 0x22da2c3c5a50c19 0x16bc2a945938b46 0x18362d889c68aa7) (w 0xff2062c0c5113d 0x16bc18241ad835a 0xebe2d883ae860b 0xff616e865b05c5)))) (q (q (q (w 0x20aa015c5590055 0x54c23145a78b4e 0x32606080c888c7 0x17da2d2c5a50d85) (w 0x16b45f845af852e 0x31618d80c48b63 0x209a102c2050bdd 0xa8e3de833b0546)) (q (w 0x1c6439e81311119 0x17de1b7835a8bdf 0x25f234ac1eb16fd 0x292c18d800301ae) (w 0xe5a06bc1771472 0x10aa34dc75b138a 0x16a45e945298a52 0x15c2d686a18b46))) (q (q (w 0x1a8e06d813e80af 0x1bb2361c42d0bda 0x40c5aa46e39402 0x114222cc45f08b2) (w 0x11460a880570536 0xa6c26988c709b5 0x292228c45100ae 0x29602b829b155e)) (q (w 0x160c02b855917a5 0x2882269ca170b5a 0x16bc11a84db805a 0x941bf815113aa) (w 0x15c14d82770c9a 0x554557809a8ddf 0xa6c0c884510b5e 0x1bbc0aa409b80ae))))) (q (q (q (q (w 0x4a20c8caaf02e2 0x2b3405286ef89a6 0x15c14d8190814b 0x4a4052809b08a2) (w 0x2bb441d409b89a6 0x5c45948a311456 0x15ca052c0570536 0xf1412885550e26)) (q (w 0x29404d829b00be 0x64602b864d0dde 0x2bb43f88a6912b1 0x2940c881db0536) (w 0x30400480570dde 0x15c14d864d04ee 0x199432084c48183 0x1d1c0788a930746))) (q (q (w 0x15fc54282730012 0x1e0454882cf0a4e 0x1a40ee895904b6 0x2a3c0b780250136) (w 0x1bbc052829b0182 0x18944ac419180ae 0x15c0ed815503fe 0x1bbc05280c102ce)) (q (w 0x17bc39341918322 0x24593837f14e6 0x9cc17880db0412 0x6445488b9704b6) (w 0x2a3c012809b09a6 0x5bc02b80a50536 0x64a052c6ef0182 0x3063bf8c0d0372)))) (q (q (q (w 0x85a0c8c385074d 0x54440b80db0b9a 0x134c02b829b00be 0x644393857f0136) (w 0x9403884d30e7a 0x64e1c284c48323 0x9cc42c852d15e9 0x15c14d802506fe)) (q (w 0x13620dcc0a50006 0x4fc2f186651792 0x6440c981b901b6 0x6c376837f14e6) (w 0x94038809b09a6 0x3420c8c6c90e8e 0x20c547816704b6 0xa6c1048959014a))) (q (q (w 0xb6a068c19100ae 0x3442a281df0342 0x20c4ac82f70286 0x26c02b829b0412) (w 0x134c0948191014a 0x12d426d85548137 0x18fc26e81ff0fe2 0xdfc32682770dde)) (q (w 0x26c02b829b004a 0x2940b88128814b 0x1d3204dc4d30136 0x29602b809b0922) (w 0x6e05285a30035 0x29617b81c70ff1 0xa6c00d86ed0416 0x1b62068c09b00ae)))))) (q (q (q (q (q (w 0x24593872f067e 0x124409f85e30cca 0x36c57680690136 0x4a602b829b04e6) (w 0x105422782ff09e9 0x20c04e85130252 0x135447f8433028a 0xb6c1b2866304b6)) (q (w 0x82c17b87f90922 0x15c14d801b0dda 0x55204ec0d10136 0x27428e82cb040a) (w 0x1fe4012837f15da 0xa6c04d801b0dda 0x282012c0d100ae 0x17540228965077e))) (q (q (w 0x23fc1a18145034a 0xd94165825b04e6 0x794409816f02aa 0x1fe4068802503ce) (w 0x6c376820b05ee 0x6e02b829b0136 0x1bda012c43d0935 0x384380405781c2)) (q (w 0x17143b387048137 0x1d4204ec79f0ec6 0x28637e870b0506 0xf62068c47507e1) (w 0x1cac37941298506 0x37c09f41458e2a 0x646239872081bf 0x1c520c9c07f0e35)))) (q (q (q (w 0x7c436241918322 0x10243ac89d68373 0x76e204840e838f 0x22720efc2070529) (w 0x62c3b141ff81de 0x126c1d08b5a840b 0x6cc2dc4251892e 0xb840c0858d048e)) (q (w 0x6a42ff424785c6 0xa5615982b1007a 0x21920d8c32f0361 0x31e1888841018e) (w 0x1c2437d88430e95 0x1c1c4e6870e8537 0x1bda167c65b0e16 0x123c05042db8226))) (q (q (w 0x140a19fc65b05c2 0x6c424b434383e6 0x199417182e10932 0x17942f185dd0c3e) (w 0x10e423c41b1857e 0x25b2171c4990ee6 0xdd419d43a78a32 0x10ec3bf43bf8f7a)) (q (w 0xfc619980aa878b 0x84a207c3a50efd 0x84e1ce801b0cb6 0x1c22013c02712b9) (w 0xf3c34944518036 0x2b225ac34708f3 0x1b2a0f8c1f100de 0x62c48544c580de))))) (q (q (q (q (w 0xc04c44d384f6 0x1366495874c8133 0x13620f8c1f10b39 0x21f226cc51303d6) (w 0x136e4fc89f516f2 0x167448585c50c52 0x2c00d865b0e82 0xe7425d44dd8dda)) (q (w 0x2bb400d865b0efe 0x137225dc727087a 0x1c9c22884bb04f6 0x132c4dd44bb8132) (w 0x9ec26d890a89bb 0x171439384510016 0x18a404c86ed0e82 0x136e00d865b0b3a))) (q (q (w 0x2fa28eca0311c9 0xc01a8943018a 0x2241cd40c582ea 0xbfc1ad88b9078e) (w 0x134418f8003089e 0x137428e80c51376 0x1a2c3e18024878f 0x12e432d81f30a0a)) (q (w 0x1bb439384511376 0x1474062801b0132 0x1b9c4b5402589ba 0x6c32d8025025a) (w 0x137428e80c50e4e 0x9c42958574804b 0x9c61e388e502ea 0x96012839d1041)))) (q (q (q (w 0x178c012808917a9 0x9c413d823d0c3e 0x147404c86ed08a2 0x9422a8734804b) (w 0x314393801b0cb6 0x2392012c4dd0a3a 0x1d9a012c0250942 0x21f2062c3d90ebe)) (q (w 0x7c41b42718672 0x135c0148277078f 0x94462857d1366 0x1362227c4db0132) (w 0xa44ae857b0bee 0x142288025053a 0x231422780990006 0x5ac13b4029878e))) (q (q (w 0x26401283c70052 0x88c54283408053 0x2edc06c8275025e 0x143c2bd845b0ade) (w 0xdbc1b889bd093e 0x840a4834706a2 0x2594226886b00d2 0x28d447e8a1d118a)) (q (w 0xa42d080f310d2 0x86012801b000a 0x841da89650b41 0x1c9c10980208053) (w 0x19bc0eb40218052 0x9dc30381570a8e 0x196c1f1859d1106 0x3cc434818b0036))))))) (q (q (q (q (q (q (w 0x72c25d85a10866 0xc02012c0250042 0x231401280bf06a2 0x11340798a35073a) (w 0x196c3bf84bb0b42 0x12ec2d084330036 0x72c00d865b09a6 0x3cc47e40218042)) (q (w 0x8425d8089004b 0x8622880990dda 0x196a014c1f30aa1 0x284c55840d98d42) (w 0x6ec0d288290006 0x1fe41058abb03c2 0x174595805482d7 0x17604288a306a6))) (q (q (w 0x24ac35684fb0b49 0x7cc1ef87368317 0xa3c2af82f28427 0x7ec38442758516) (w 0x14a433f42f38d92 0x1ffc4808301066a 0xefc4b2890711d2 0x143435c43358996)) (q (w 0xd0618d898d1472 0x15e21b7c1230601 0xba21b8c4d71356 0xdba174c2fd0896) (w 0xdbe47b83dd0636 0x28845368005004d 0x6fc26140058942 0x137c35340278376)))) (q (q (q (w 0x63455843c78a26 0x130c0dd81a509c6 0x2a1455086ac831b 0xf1a0ddc4530b06) (w 0x2a8415c81bb073a 0x2940aa82cb150a 0x6c5e2818d003a 0x7622985830ff2)) (q (w 0x7840d280031689 0x7455d84cb004e 0x6c2c187f9178a 0xe742d186be803b) (w 0x132c26181bd0a26 0x7600e89110036 0x19a2013c66d0931 0x29627c84fb16de))) (q (q (w 0x5520c6c9f91725 0x32402d41bb92e2 0x16e5d888d50aea 0x1dfc23783a10c65) (w 0x1f0c27685311106 0xb9c45540c98f3e 0xb9e3cf864b021a 0x38445582ab04c5)) (q (w 0x100a155c59d0c26 0x3a40a043c7829e 0x132c18c414187a2 0x92c3f543d18386) (w 0xe6c02988248807 0x11562e78530889f 0x8aa25dc4cb0be1 0x6bc19784410492))))) (q (q (q (q (w 0x1db417087830ac6 0x8ae2e4861f0d66 0x5be0b781710055 0x154a124c0690f71) (w 0x251448942e18582 0xcbe16e865b1156 0x20140b88a0f0645 0x8d45bd4087810e)) (q (w 0xb62261cb290c7e 0x15fc3a442d9837e 0x2f14152882889a7 0x31a152c01b0416) (w 0x88c59440c785fa 0xb0449483d885fb 0x1c41fc84c689af 0x11bc23887f287f3))) (q (q (w 0x13662bd8748898f 0x36226dc5a90935 0x4742eb40d98b5a 0x18142e28b38823b) (w 0x13e606c859c89bb 0x10443b144fb8c26 0x55228ec0d90e16 0x1aea1c7c1c3071e)) (q (w 0x1c52293c0d900fe 0x14a62938721175a 0x1e42295c0d90f3d 0x6cc272452d81b2) (w 0x44c16082b28a8b 0x50608681408a8f 0x604116827d0529 0xd5c242821e852b)))) (q (q (q (w 0x15464ba8578843f 0x8e21f1c3e30e91 0x8d43a442398a32 0x152e2a58748846b) (w 0x128229bc5370e91 0x148c3a444a18a32 0xb9606c82e48a47 0x125a24dc0d90935)) (q (w 0x3642b2449781b2 0x159606c85668abf 0x158a2b0c0d90ac1 0xf743a4456381b2) (w 0xf861f0874887bb 0x1d221f5c51907d5 0x36428143e787ce 0x159e06c858c8a07))) (q (q (w 0x12622bdc0d90b11 0x15243a4449981b2 0x8de11b87488a93 0x205a282c0d90a09) (w 0x364441457f81b2 0x163606c889a8b13 0x225a2cec0d91181 0x36445f45a381b2)) (q (w 0x16b628c89308b53 0x18f22e6c9070e91 0x3642e445cf81b2 0x61606c81848b93) (w 0x22d22eec0d90d65 0x36435a45ef81b2 0xade06c82b68be3 0x253a2fbc0d91155)))))) (q (q (q (q (q (w 0x36435b45ff8a32 0x3f606c80fc8c0b 0x27e207dc51901f5 0x14644ae463d81b2) (w 0x196e06c877e8c9b 0x2922334c51910d9 0x1464548466d8a32 0x1a2e28c8a868cdf)) (q (w 0x2c6a349c0d90d59 0x36430b46a18a32 0x1a9e06c87628c2f 0x105a2c8c0d90b21) (w 0x36452e441781b2 0x1ace06c8a5a8d5b 0x239a35ac0d91769 0x3643e046b781b2))) (q (q (w 0x1aee06c8c148d73 0x17a35fc0d91711 0x1464019405f8a32 0x42606c81088067) (w 0x27a2365c0d90f05 0x146417546d981b2 0x28e06c80a285d7 0x51a040c0d90101)) (q (w 0x36445941478a32 0xb1e28c82c68ddf 0xf5a05fc519017d 0x36402843d78a32) (w 0x65628c819480a3 0x9e2194c0d90651 0x364442427981b2 0x83e28c820e8e0f)))) (q (q (q (w 0x1492256c5190959 0x146423145258a32 0x13b606c84ec88c7 0x1862056c0d90159) (w 0x364485461981b2 0x1cbe5c187488e27 0x15a23aac5191631 0x364386456981b2)) (q (w 0x1cae06c872a8e1b 0x1b021efc0d907bd 0x36406846c181b2 0x9be06c826e81a3) (w 0x22c20e9c0d903a5 0x3645dd476181b2 0xece1d987488ec7 0x2cb2151c2a30e91))) (q (q (w 0x3641b547778a32 0x30606c80c086d7 0x1d3a2e1c0d90b85 0x116c3a4474f8a32) (w 0x41e083874888b7 0x8123bdc0d91131 0x364358420581b2 0x1d7606c875c8d63)) (q (w 0x94204ec0d90139 0x3640a2425181b2 0xb8e06c82e2828b 0x91a0d8c0d90361) (w 0x36414d424781b2 0x1df606c8b8a8537 0x237a0f8c0d903e1 0x364013477f81b2))))) (q (q (q (q (w 0x62e06c818a804f 0x322109c0d90425 0x146405940c981b2 0xdbe1b787488167) (w 0x1d2202dc51900b5 0x3641a1478390ea 0x63606c818c8687 0x103a19ac3350e91)) (q (w 0xba43a4440f81b2 0x1628c800485d3 0xb9a155c0d90555 0x3645c642e781b2) (w 0x8ae06c822a8a33 0xf12261c4c30e91 0x36426b43c581b2 0x36606c838489af))) (q (q (w 0x1c321c2c38f0e91 0xa040cd438f8332 0x1e1627d8a408e93 0x1f8a2cec22d0b39) (w 0x5c40024787809e 0x2ac45098828800b 0x1e26001801b0416 0x21dc2438bf90de9)) (q (w 0x1ccc59981970b1e 0xbfc1f5478b8e4e 0x15f444384f508d6 0xfae0278007037a) (w 0x10dc07489490b9d 0x10cc3c5874b087e 0x1ccc30283cf032e 0x694393830907d6)))) (q (q (q (w 0x65e2958655037a 0x1ccc1eb80db0ddd 0x16f403d80de886f 0x169411784770462) (w 0xd743c487091096 0x15f427a84f10e9a 0x69401881a308a6 0x14ac32285c5037a)) (q (w 0x137c0cc87190e7a 0xc0038197086e 0x6f438c873d034a 0x155458b4031927a) (w 0x193421384870a12 0x1efc307819503ce 0x12c00384a102e2 0x1bea06fc1bd0346))) (q (q (w 0xc408980df071e 0x1bec089838e832f 0x68c0188197000a 0x6f40d28733037a) (w 0xac413d8b0c800b 0x1a4430985c71482 0x12ec0ab874b1072 0x1d340cc820b1562)) (q (w 0x187c1ea4197845a 0x1c2416082b10c2a 0xf2437d822d032e 0x13c1f5846b01be) (w 0x68c44384f10e9a 0x664002857d034a 0x16018893d037a 0xc656985090961))))))))) (q (q (q (q (q (q (q (q (w 0x4d206fc2831481 0x3bc13340d581aa 0x18a45624197845a 0x202453a85670d56) (w 0x221c12a87870e12 0x1364537848704a6 0x140de81a50346 0x255c36f422f89be)) (q (w 0x1a9436c86de871f 0x14dc1e4838f0cb2 0xa9453a8ab10952 0x137c11787890416) (w 0x13d417f855709e2 0x221c12a87870496 0x121c12981a509b2 0x140de81a314de))) (q (q (w 0x8be00284d90e9a 0x1b6c1628b370d6d 0x9543c3822f0e76 0x664537848704a6) (w 0x6f40d288870346 0x8be00284d309b2 0x121c27182350d2d 0x68c0d2806b0986)) (q (w 0x8d60de84d909e2 0x14da125c1eb0815 0x99411180db07d2 0x14e421986fb04c2) (w 0x13e42b185650c26 0x2b2c254800709a6 0x12e42848ab102ae 0xbfc0d284f10346)))) (q (q (q (w 0x8d40de84d909ea 0x8be34c8005045e 0x20a40f5820b16a1 0x13c40d1861f045e) (w 0x172400281bd09b2 0x18a41258b50845f 0x694117878909f2 0x13640de84f10346)) (q (w 0x29d41c7422f800a 0x96c16585370792 0x284c24384a906ca 0x68c5588829078e) (w 0x6f40d2800309e2 0x1426c852b0c96 0xa0c38487f90416 0x6f427881a30df6))) (q (q (w 0x8bc13d823509b2 0xa1c37b424b800a 0x8bc13d82350496 0x8be3a5800509a6) (w 0x8d61d9849f08b5 0x2d44125c5c90c3d 0x2bfc55e81eb04f6 0x121c2a584cb0976)) (q (w 0x13d41ba81a303be 0x13640de84f1045e 0x257c5a84253800a 0x2b4c31481eb0a12) (w 0x94c3c4817b09f2 0x8d42a581a50006 0xdd40d181df090e 0x1364278822f09ea))))) (q (q (q (q (w 0x1600284d3037a 0x197a117c7ef0acd 0x140de84f5076a 0x1c1445e86f684a7) (w 0x42407e849884b7 0x3f638786e508ea 0x10ec137864f1395 0x1f6c4e5410988ea)) (q (w 0x1b54116843b0c16 0xf3c07e81090da6 0x1bec5be865681fb 0x2bfc219827b1396) (w 0x35412d80fd059a 0x217c0b881690e4e 0x165c2be84d906fe 0x13c003858f0b2a))) (q (q (w 0xc0c1ce869b008a 0x265c56a804b0736 0x142c55881570a0e 0x68c0d280051656) (w 0x1b7a07ec1bd04a6 0x47407f41098a32 0x1d2c37d82650892 0x101c21682d501b6)) (q (w 0x4d43c080cd081a 0x42439940cd81aa 0x3f42da8299019a 0x142c4cb8ab102ae) (w 0x2cac34d839d0a0e 0xc02780450096 0x13a40d281a315aa 0x94c2be85970b2a)))) (q (q (q (w 0x197a022c005037a 0x140228ac706ea 0x15f43994005837a 0x12e0a885ae808b) (w 0x1072066c22d0df5 0x195426c83cf01c6 0x11439384330a56 0x3f61d683fe81ab)) (q (w 0x1d1a084c4ef05ad 0x166c56986ed0efe 0x16240f582b908da 0x9ec21987130336) (w 0x424369411d8ada 0x1bbc18080e102aa 0xa8414f858908ea 0x2cba0b4c0450036))) (q (q (w 0x1b5437881090096 0x5a4068872b0602 0x15b4225844d0866 0x42602280d5023a) (w 0x47626c804b16b9 0x1140b4c72b0df5 0x112084c109023a 0x16c4379411d8e56)) (q (w 0x9dc08e81a38dfa 0x12dc51c8a9d005a 0x10cc06a81090962 0x9aa016c4d90942) (w 0x35624883bf0416 0x4f4084c03b0c39 0xcac26385b30222 0x3a407687370b12)))))) (q (q (q (q (q (w 0x14ac32585c50fbe 0x6f616a83d8823b 0x1a7426a83c10a2d 0xe7432d425389d6) (w 0xa7e236869284b7 0x2d9a150c06f0d59 0x188c56242c58342 0x982165c2830ac6)) (q (w 0x144a166c26316be 0x61216bc4e9076a 0xf3c18741858cf6 0x2d5c58e8184861f) (w 0x128418c41858dfe 0x2ec424a88e886cb 0x2b12103c2070406 0x104c29543758506))) (q (q (w 0x249413483a6871f 0x202443087108767 0xfa6105833a878f 0xfae141843b0c19) (w 0x1a4a1ffc0f30165 0x3cc05f440781fa 0x3ce0fa82a0817f 0x21bc2ba826d0e9d)) (q (w 0x31c3ca80ca83eb 0x2143c98394818f 0x1a406d857e8543 0x1be037857e872b) (w 0x1922205c3950735 0x1b1409584138226 0x1bc1a3800906ae 0xd241b7412b8792)))) (q (q (q (w 0x4ac20543498e9e 0x36c06184250b42 0x1b1420987668257 0x104e00d873086df) (w 0x117c59b814908b1 0x104e00d84130792 0x4ec146806d0319 0x18a42f682e5027e)) (q (w 0x104c38282bd09f2 0x272036c01b0572 0xdbc023806d0036 0xd5c02981e503d6) (w 0x30c21285a10012 0x102c1a3812b0dda 0x30c49080db0792 0x11e20584250b42))) (q (q (w 0x30c21285a10011 0x1014437805080db 0x1e4c1de83bb0692 0x9b421285a10732) (w 0x1b60368047010a 0x15dc37384b90ee1 0x17242fb86850146 0x36c0f483490dda)) (q (w 0xe7421285a10036 0x15dc028409d880a 0x7d401940518d5e 0x10942d0809d00a2) (w 0xeec1ee84a1080a 0x1b41cc8793077a 0x14c1ab8047010a 0x10942d080090816))))) (q (q (q (q (w 0x2aa420e40478186 0x8439385dd0ca6 0x30c1e480db01ee 0x10a458a4047808e) (w 0x1d5a023c0c3008e 0x2eac24c405184ba 0x27602380f880db 0xe6c061801f0011)) (q (w 0x1b2200fc09d0852 0x131409f40f381e6 0x1be03786c681ef 0x1bc07986e90afd) (w 0x5dc29585c501ee 0xc1508a050dda 0x11c06d80cb003e 0xf8c25083db0852))) (q (q (w 0x262a00fc467013a 0x2092023c0470186 0x10a406d857f00d2 0x7e04e8047003e) (w 0x14da023c3c70d4d 0x7342f5406f893e 0x14ec028409d8862 0x552061c5630aca)) (q (w 0x3ce43882f714de 0xd8c07f83f10201 0x3e62118a5281ef 0x14ba079c2f901e5) (w 0x2594095c8f7003e 0xf6414a896e839b 0x10cc26b41e58582 0x36606c838c83eb)))) (q (q (q (w 0x1f5212ec2bf08f9 0x4fa14ac12b0eb2 0x18a42f682e50d2a 0x1d4088813c8543) (w 0xbde06e8b208223 0x1c4a17cca990a25 0x1d7c172434983f6 0x14fc33c436f827a)) (q (w 0x4ea1ddc5650abe 0x2d420e434b8696 0x11c423788d887c7 0x3c607881aa87e3) (w 0x1c2c37e81290ea1 0x187c19f41ab8ea6 0xdb43bf433f8b92 0x1fc05644058e36))) (q (q (w 0xb543bf440b89f2 0x1dc2d942d585ba 0xaa40ec407780fa 0x2bc11f89f500ee) (w 0x2841328261068a 0xb5437e84310ea2 0x1f642ee85c1080a 0x1de16e833f0be2)) (q (w 0x1f637e80e10afd 0x9845c3823f0b71 0x1f40e8807304ca 0xd142e081ed03de) (w 0x1d4437e85dd067e 0x1e3203ec2dd0142 0x5431c40af81b6 0xe3c21c8037021a))))))) (q (q (q (q (q (q (w 0xf3c3ef857f0bee 0x8fe101896283a3 0x126a130c43b09b5 0x17b427c42a9887a) (w 0xb765c384c685ab 0x16242e283a10222 0x2d7219fc52b0cb6 0x21419e43cf9606)) (q (w 0xcf61cd83930856 0x66a209c82310bd 0x2f3a211c70b0822 0x147435b85c5039e) (w 0x73e20886e10a56 0x6a40c080bb179d 0x108c28e85c50452 0x14ac2fb86170d6e))) (q (q (w 0x9ba05dc4110dc2 0xe0c32d42298eea 0x15fc09684118ec2 0x2ea096c72901c6) (w 0x38c2bf40bb94ca 0xa0407085868847 0x4b6096871a884b 0xe7c184893b0d25)) (q (w 0x16f42fe862d02c6 0x43c03d84110b76 0x191435985f70afe 0x13643a944278a56) (w 0x34e0698a148863 0xfc221bc6e7122d 0x157c24b84210482 0x178c195876d0cca)))) (q (q (q (w 0x1f842d186670bce 0x28421fc0ef11ae 0xfc222cc7510dfa 0x125c21082410662) (w 0x1db4332855f0aca 0x168c43985e70bc6 0x1c07a42418276 0x23403e86ec87e3)) (q (w 0x1e3444f83e70012 0x10860908b3687cf 0x5aa14cc4910531 0xb545e7416b8036) (w 0xab40ea42d58daa 0x181c09e81d587fa 0x1d0427c85c50c52 0x2ac4286839687fb))) (q (q (w 0x116e0b8808d0f7e 0xb0435c80e30e4d 0x31a071c01b0e12 0x38c18d889f07b6) (w 0x1c2416086b901b6 0x116c376801b0e9a 0x1b241ab84d30942 0xe541be406780ce)) (q (w 0xc20a85b5011a 0x31e2698357000e 0x171409f80db0cd9 0x1c034808d0a56) (w 0x126a071c06709a6 0x177c02d43958866 0x2b141e981eb04f6 0x93c601846b0d4e))))) (q (q (q (q (w 0xc015869308da 0xe5427c86290036 0xf1c1ed852b0f86 0x21041ed821f0036) (w 0x21942698397073a 0xd5c03380c70e4e 0x1a9c384405b81c6 0x19e00d85df03d6)) (q (w 0x40c02d8ba7039d 0x6c1e380670dda 0x2e9c16a406788a2 0x15a437040c78036) (w 0x1bb410a80c70e16 0x16c0348085011a 0x1c22063c01b078e 0x38e00d83c7174e))) (q (q (w 0x73e10b82970b95 0x66436f81050d6d 0x1a1c0e08b66842b 0x6c1ab821500aa) (w 0x38c102870a8383 0xf1c02d81c10dda 0x38e03380c70036 0xe745d3824f0d25)) (q (w 0xf1c1ab83970e8e 0x31c02d86ed0036 0xd5c00185b48383 0x11ac0ed80a2840b) (w 0xd5c001820507b6 0x7ac35341db8602 0x76c22881711562 0x38c0e0876b0eb6)))) (q (q (q (w 0xd5c1e38067018e 0x28a033c05b0036 0x81407c83db0cd2 0x87c00f82c702e2) (w 0xc0468a050eb6 0x19c02d84d306ae 0xbec188833c818f 0x51a071c357043e)) (q (w 0x134c00180e3003e 0x8142ea866c828f 0x51e2698007028e 0x259c1c98aa5095d) (w 0x21427941c18626 0x10f420d41db80d2 0x55c0ed839b0606 0x87c1e4801f058e))) (q (q (w 0x13e432a86070382 0x1c9c25081950a56 0x51c37684d306ae 0x70602d8067018e) (w 0x9cc099824d0471 0x12844c68a9d0292 0x38c0428041003e 0x70442f812b052a)) (q (w 0x19c08c80c7028e 0x134c00d8357000e 0x5ea020c57d00b6 0x13c503405b829e) (w 0x2341ab885f0006 0xa7c235404f8082 0x2104063c3db00cf 0xd5c0278397073a)))))) (q (q (q (q (q (w 0x11c16740e3811a 0x1d640b0820f0412 0xe5c1ce875b090a 0x1a140f583570afa) (w 0x1382023c08d0b92 0x140c28284bd097e 0xfd43b2874317fa 0x1fc411d86930936)) (q (w 0x1a1429587c303d6 0x3e4334829b0b92 0x18a4023846b07b6 0x281400180e309f2) (w 0x134c1cb839d0eb6 0x13c2be804110be 0x11e0f5808d06ae 0x13c1cb839d018d))) (q (q (w 0x2ea2027c08d06ae 0x18a43538ac503f6 0x37c3ab40c789f2 0x1c2406382c10e02) (w 0x13e430986290356 0xae406682b0818f 0x13c3c980c705e2 0x20a433784f90b8e)) (q (w 0x5ec565818902a2 0x6840238ab102ae 0x134c2be8a070332 0x217c1cb8a050006) (w 0x11e020808d06ae 0x13e5588acb1051 0x1c9c37a843d0ec1 0x11c50280410606)))) (q (q (q (w 0x4a43a5404786ae 0x31e3a686fb0e12 0x1d4206fc5eb0d41 0x1b3a06fc0df0bd6) (w 0x1c9a06fc0df0d16 0x38e1e486f5071e 0x66406f80cd0b85 0x19a41bb860700aa)) (q (w 0x2914420830109f2 0x11c376885f07b6 0xd5c3ad83970afa 0x38c1e4804109a6) (w 0x1041ab839b0606 0xd5c1cb839d00ce 0xe5c1ce869280ab 0x19e1ab846b08da))) (q (q (w 0xf6c32a86890e4d 0xe5c18187930a56 0x15402083570736 0x1cf202ac0670792) (w 0x177433b8851094e 0x76c04e841e80cf 0x12e40334085810a 0x210406585150606)) (q (w 0x181c5a781eb010a 0xf6c250817709f2 0x11c37680410006 0xd5c269805500d2) (w 0xde4351842c80cf 0x181c5a781eb010a 0xa5429584f90b8a 0x1041ab806708d6))))) (q (q (q (q (w 0x15403480470dda 0x17144cf86fa808f 0x11c39380690a56 0x1bea023c0550082) (w 0x40c2fb80e10082 0x10d42fc4041808e 0x1a4c3b9893b0872 0x172433285f10c86)) (q (w 0x15635986ec808f 0x1a7a033c93f0715 0x20ec37640858792 0x32e0b885d0813b) (w 0x5419583630169 0x235c1548589006e 0x17142e486650f72 0x14ac32a80e5083a))) (q (q (w 0x157c28d8262816b 0x10442bf40cd8506 0x5c4106822081bf 0xac401e82b281c7) (w 0xa040708436807b 0x4a63c6872681f3 0x51e16182b50acd 0xccc00684710155)) (q (w 0x40407f84970936 0xdc30885db0f86 0x3843e8826310e6 0x69402d883a801b) (w 0x2ae18480d880b7 0x13ec36584b90591 0x1bf206cc2870942 0x9ec389414f845a)))) (q (q (q (w 0xefc4b288e882a3 0x132c231882882c3 0xefc4b28bb082ef 0x68607088728313) (w 0x6260c4825702c1 0x28c20d0c2870341 0x8b40d041ab8806 0x70638f86f30343)) (q (w 0x76e42287bb06e9 0x1f0c08882ef05b9 0xd8434942058b8a 0x14ac322839f0712) (w 0x1ec08685b2841f 0x44417b857f0bee 0x133a10ac52b0b8a 0x27ec29a42198432))) (q (q (w 0x111c3cc421f83d6 0x139c24c83370886 0x7cc05686710d1a 0x1bb2110c3a300fe) (w 0x16cc2634239900a 0xe1c1c48015065a 0x436088810d08ae 0x2e1c19f84410fe5)) (q (w 0x8ee29585c50222 0xaec15e817d03f9 0x9361ba83450c16 0x1bb2127c5270dd9) (w 0x5d4190425783e6 0x9ce05684f882eb 0x1b4214ac4490d61 0x63c0f4429f8582)))))))) (q (q (q (q (q (q (q (w 0x45c235418f83ce 0x10cc095411787ca 0xaa606d859c83d3 0x1bb2037c54900dd) (w 0x19c2d842b18116 0x9ce0f9827280cf 0xc5b1831f076d 0xad626c8bc88567)) (q (w 0xb0e2fb89550e0d 0x6000863b069d 0x199437784ed0475 0x8ec2fb42c98b92) (w 0x17143228471021a 0xe8c29584450b32 0x4363a387190b62 0xc55180231075))) (q (q (w 0xb3e03d89f08047 0xd742bf85f70c66 0x291c02083010e32 0xf6c4c980f50012) (w 0xb5637d80e11186 0x184c034816d04cd 0x1c0b6c4f90afe 0x111c22180e105aa)) (q (w 0x6c37d84d3045a 0x4c4224874b0046 0xb4402742d58866 0x1d1c248820b0a4a) (w 0x230c3c1842f0b62 0x3d4020871905aa 0x13e003801b0006 0x132c1f4836509a5)))) (q (q (q (w 0x16c436087470e7a 0x3d6393871905aa 0x13c00d86fb01c2 0x364509404f8082) (w 0x15f42698ab1054a 0xa96001801b0416 0x1bec15285b10e8d 0x1d2c020871905aa)) (q (w 0x13e02782a58036 0x82c06a82d10f11 0x12842d887470922 0xb5400d896509a6) (w 0x10438c80070006 0x3d2003c2a5009e 0x1c9c07282a50082 0x1e00d86fb000e))) (q (q (w 0x394003822d02d9 0x134c00d86fb0e4e 0x1b241d8865a809f 0x35610582090e8e) (w 0x824072c14301e5 0x164c1d886df0d92 0x15f43a687470cb6 0xe4421540f385aa)) (q (w 0x210401183db00b6 0x1428885130ade 0x6c4dc816b03c2 0x12b410584a10afa) (w 0x39436f402389a6 0x1c6420785930d92 0x1d34079820b0046 0x13c00382d50afa))))) (q (q (q (q (w 0x196c44786ca800f 0x3542d387470047 0x1bec3a582870e7a 0x36416a80070036) (w 0x1c3a582d509a6 0x16a2003c01b0df6 0xa1c011404f816a 0x6c37d863517a6)) (q (w 0x1d1c10587470e66 0xb4c05486c90762 0x196c3a684750dbe 0x1c39986350b12) (w 0x6c12486fa80b7 0x144424381e08153 0x2ccc00e83350e5e 0x82c2488abb17a6))) (q (q (w 0x1d2c399801b09ee 0x1a4c10a84c6803b 0x1ccc38c83a30192 0x112400e8747088e) (w 0x1c02d84330262 0x284c4ee817a816b 0x1d3206ac01b1546 0x1fc43648b8116ca)) (q (w 0x2a406a81e70412 0x172429586650b8a 0x743a380b50256 0x10cc09884490e96) (w 0x1e003873300b6 0x126c1ce85010569 0x4fc2f18665092e 0x35c03484a101c2)))) (q (q (q (w 0x734219844b0246 0x6c37d812b0636 0x5a4399401d800e 0xc0c2a8405b8036) (w 0x7c132842b04f6 0xc74004401f81b6 0x104216842f07ca 0x184c33b801e8153)) (q (w 0x7e05484f90bba 0x11b446281170011 0x164c2c4839d0dbe 0x10cc4b283510cb6) (w 0x7439e815f003e 0x6c37d80070dda 0x1d3200ec05b0082 0x16c00e801f8afa))) (q (q (w 0x1c9c02786fa803b 0x7600e81310036 0x1bec29585c502e5 0x1bb400e87190036) (w 0x8b4120401d800e 0xa1c070800d0226 0x1d2c224801b0df6 0x16142fc400d803a)) (q (w 0x125c1fd833106c6 0x1db433288350aca 0x5642f385e30696 0x168c43984010276) (w 0x13e0708449050e 0x1bec00e82950e95 0x17242eb40a98036 0x2de42e980cf01fe)))))) (q (q (q (q (q (w 0xa1c00386ed00f2 0x38400e874b0892 0x2d6085801b0df6 0x136c24b800f01ed) (w 0x1704332810104ca 0xa1c2f385e30bb2 0x150405a400f8892 0x4fc3a680a90a86)) (q (w 0x34027810f001e 0x743a580070dda 0x15f400d86fb01c2 0x7a003c00d0e66) (w 0x1d2c224805b0b26 0x1232003c007003a 0x1ccc2388a410c62 0x14fc29d874d0afa))) (q (q (w 0x110422284f90c26 0x2904252849c801b 0x18c433a8471016e 0x3e0a685bf0c5e) (w 0x89c13189550a41 0x342b18183001e 0x17bc34785c90d32 0x111421984f90c26)) (q (w 0x6bc21d87270882 0x13f428a8746801b 0xe740f585630972 0x57c095873c801f) (w 0xeac1cf81fd0e32 0x101c3c2817d0456 0x1a4c007855b0a7e 0x1c9c0cd81af001a)))) (q (q (q (w 0x10ec22087090536 0x1a6430f825f000e 0x3621985590b92 0x1d22007c2030dd9) (w 0x1f142a9401b8582 0x13e0898240803b 0x170432980cd0839 0x47430d405b8eda)) (q (w 0xd8c1f140a9941a 0x19541958015006e 0x1d842fb857f0b12 0x131a00ac65b0a56) (w 0x272c195830f0be6 0x14ac2c4865b0caa 0x2d60ef86ec806f 0x1d409e803f0155))) (q (q (w 0x24ec1d0894b0092 0x3b42f686530c86 0x17742f885890cb6 0x12618486c109f2) (w 0x4f2055c27b0ef9 0x171435a861d1412 0x74a05bc52b0c96 0x17ec2db8075021e)) (q (w 0x288c133828502c6 0x33627c8613045a 0x2902067c195162d 0x35625c85650ef2) (w 0x74435a89030c59 0x1243794037806e 0x16c439f40d781de 0x2a438440d98e2e))))) (q (q (q (q (w 0x35c00a40e18e66 0x172430f81e4802b 0x1c0206bc5ef0f9e 0x1d72072c73b135a) (w 0x192c16d80370212 0x3bc0e840f38a56 0x28c2079c72701e6 0x8a44d640f5831e)) (q (w 0xa0c21f40f788e6 0x40659182cc81ff 0x3d2084c9f313e9 0x1bda07ac1710356) (w 0x117208bc6d301a2 0x1b9208ec6930702 0x45423a822d049a 0x13e43098629023a))) (q (q (w 0x1b6c15f81da822b 0x45c08a87050e72 0x4f447d806901ea 0x1bb406d87fd0b8a) (w 0x149c2fb86cd0a56 0x66a08acb3709ee 0x130c26c827b078e 0x222c08e412388a2)) (q (w 0x14ac3fe85c5027a 0xdd2098cb370d9a 0x1ce436d8629057e 0x45c09884f90e0a) (w 0x45c091824e822f 0x3d208acb37022a 0x17dc09e80db00d2 0x44c08bc52b0b8a)))) (q (q (q (w 0xe9407186c48247 0x24ec2fc40e3873a 0x38c39b85990882 0x160c250860f0606) (w 0x14ac3e182ef0c8a 0x38c5cc873a81c7 0x18a422881230e72 0x8ec37d40e389f2)) (q (w 0x1f0c276874b05de 0x44c098c5f70a56 0x45409080e30277 0x11cc1028700827f) (w 0x4f42fb811d06d2 0xfe208ec52b0b8a 0x2ecc1d281438866 0x6bc2ce824d0776))) (q (q (w 0xa0c177822d06ea 0x1c1439c86f70e3a 0x13dc25180e3027e 0x19142e281150242) (w 0x184c314852b0f86 0x72c2e4869909f2 0x45603f875c81c7 0x566071813f8dda)) (q (w 0x14f415d82cb02c9 0x18cc4fa85fb0992 0x16f42d985b70cfa 0x1cb20afc1ef002e) (w 0x18ac2dd834f0032 0x57c0ec82af0a3e 0x42c0f781ed02bf 0x149c10d81d5021e))))))) (q (q (q (q (w 0x1c1439c82ef041e 0x38c376807f02b2 0x19143e186290c0e 0x14ac27c868f0b8a) (w 0xdfc27b84a30d9a 0x45c08e40e389b2 0x38c36687fd0226 0x2d5c10f413f827e)) (q (w 0xbbc4f9827b0dee 0x18a40cd8375075e 0x13e449582c10f86 0x1ce4071873b0a56) (w 0x2112071c13f0e0a 0x1c3c37f87570582 0x56606d8278827f 0x3142a3827b05f9))) (q (q (w 0x5643b385e50f9e 0x1bc2062c1130582 0x1a405741598342 0x3a4452861c815f) (w 0x1e43c687270c32 0x192c06d806900e6 0x44c29586ef0eba 0x596071871882c7)) (q (w 0x1cc3c680370e4d 0x58a01bc0db00d2 0x59409186ed01c6 0x10cc12d876e82c7) (w 0x128c079812b0682 0x38c0b187190942 0x5960f4872682c7 0x3cc37780af0eb9)))) (q (w 0x5ae3288398815f 0x5b65d680c50dd9 0x13620b9c7090e9a 0x5b4390417b82c6) (w 0xca437941838e06 0x52c39082c10306 0x38e0bd80e30e06 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,3320756248072293531654),(2,1941675),(3,193),(6,544998782803574839),(7,132503030833198),(9,6125540257300004097690147737665578),(10,7600878276729348227159),(13,8389140535),(14,13024441748165763801148),(15,1794172),(16,136903090692231),(17,1085464275340427320),(18,968387731620216967),(19,508963938672181296),(20,4169432583403486060591),(21,126456119214201),(22,1139547611030298790),(24,8892398123648451731622),(25,74962256293718162583183475),(26,118209782145162),(27,38385657121834441727571550243706298383),(30,172627352502283),(32,14698537099),(33,76473745654660274002067534),(34,2072666),(35,307036333783809437562472767516),(36,517970587902730319),(37,9335174029561080242357),(39,36574212310867286673514518),(40,1135043459901522009),(42,11677589526),(43,119858981978135),(44,62871226962398280093360264),(45,1042382087327481035551121268758),(46,936862535705043083),(47,623997044287575753677516210291),(49,72845898136035275971076235),(51,100953238713375303077060622),(53,1085468127255666827),(54,12987642854854053462032),(55,9187514493733734596722),(59,74962256289203565623779375),(62,9150666024533581373487),(64,15791237168294919634970),(66,116004584243214),(67,574474001590606476478321647761),(72,10552519508139992268847),(74,1117024663345430617),(76,113811735830663),(77,138550679928855),(78,91268995694638),(79,1288161449453944846),(80,9150666030035837517881),(81,1117024664419754118),(82,309521584107542003042698534952),(84,4464630029828544454721),(85,12416589889),(86,1950094376000937998),(87,571994192244786449170117124174),(89,824254949143666803),(90,1121528812326428718),(91,34759975013198054190891014),(92,66498742345067554189582476),(93,8855301932278665314322),(94,116562393989269),(95,8043748803868984664179),(96,138552827674704),(97,931007081019790585770514645048),(98,8523220017001278431297),(99,1441290435868229814),(100,27381162063),(101,9187564043223428407471),(102,2454456319081410992220804017700870),(103,74962256293718160435437683),(104,745501),(105,4462657536921223530864991035064458),(106,70424393622580326555901990),(107,563013179702435886),(108,1080990368231374936),(111,48384350740502),(112,8043645173793991360599),(113,74962293187201911351672923),(114,10552672637126943146071),(120,8523382168583600005267),(121,65894353195179198655455310),(122,1040432130981806222),(123,563016479982411831),(124,8855419003328786866231),(125,9187460451637516640371),(126,4169342507561641214001),(127,299615947250624829472532520986),(128,6287799533827022899667315317899304),(131,8523364149785433104498),(132,117277610981842682296803375),(134,1080977168387498039),(136,157236270325771),(138,6107553839),(139,127005875363866),(141,8486488680436113793171),(142,856730678662685817208570503194),(143,544759813722733556204414746766),(145,127005875363931),(146,68725584298006),(147,1135026965750415424),(148,1040445323443552342),(149,127008090284239),(150,131955758317680),(152,1116992769253564442),(157,136351656403023),(159,777502516148304386026661371930),(160,104584702257691367991533587),(161,100955858443754551472939025),(162,119860593344590),(163,14020939695027904684058),(165,119860592492571),(166,222104838832168),(167,1080963973845483571),(168,12415672368),(172,7084369445964820774938),(173,31131758528153741401669642),(174,940939006552489657315124281395),(175,685564712868342685824621216499377659640068617810430688099081517257073324154011658),(176,9187577559523090161840),(177,74962293187201910411518043),(178,127007485272150),(180,1491035),(181,515045623493168444301780860954),(182,1040432127625879617),(183,100617059360889),(185,1135034112576774235),(186,1040455773166428295),(187,76171514199764861501964403),(189,76473708761180373658370139),(194,511825889608668849076150633834767496839222),(196,9187564043225575891120),(197,68727060791361),(198,11806208965341832503302),(199,833264898855452814),(200,1135026966689980494),(201,1080977167783157775),(203,1396179112242372646),(205,4362567736),(206,9335174032310597722319),(209,1080977172481114166),(214,110024055992072574199005227),(216,1292583674952523802),(219,9150404801458388541468),(220,8043428983966091583535),(221,9335174025159879524520),(222,11807033205447032021057),(223,1121528813870096557),(224,9150512902146452209690),(225,1121528813870252205),(226,238056146706497),(227,1085495068377948360),(231,9187523502031762809013),(234,96725207695351221758156814),(239,1121528812326477993),(241,792729752825872427),(248,4362461201),(250,114859759901061978576855105),(255,157236001693725),(259,9187564043225642967215),(263,5302231054),(264,75264118755188602257924300),(265,544997682688041007),(267,1121523862846480534),(268,1085494517749325969),(269,1288149354020200470),(270,7084382987553988771984),(272,4575301480472933425196),(274,19647073908766206983225350),(279,1878069771338743868),(280,1010260021163242775189194899466),(281,968375087236817043),(282,9187564036076602826866),(283,100617327632498),(284,1044962120432017454),(286,1441214007528063023),(287,9187564032779745616045),(290,136351656190009),(291,117279825469335655615569980),(293,321),(295,11677589530),(296,1837662170402979919),(297,9335174030107010637969),(299,95665095450673),(302,172627688046621),(304,193522167373904),(308,75264524642109967430238414),(309,76171514199764864320585902),(311,193522167414871),(312,1288168046523809879),(313,62126769430542),(314,517290344743233387603466977292448157933625),(329,27506161805062804009533446),(332,9335174030109829619916),(335,1134986275297140752),(336,15975668589031089176598),(337,5111783787106088958546264502444146),(339,27506161805062804009533455),(340,83020845875255),(341,4094099511),(344,113809185431598),(345,8523377660581765038215),(347,3355787290),(353,972895723186774042),(354,932341891634405515),(355,950360137830416499),(356,544985587993083959),(358,767611684168065468537604784168),(359,224855429701647),(363,1139543210769096880),(364,76171514199764862038941876),(365,119858981683227),(367,1441220604597829680),(368,11806956639301739094081),(369,15054128479049953583133),(370,175926222979120),(371,6107512851),(372,9187514494833447780466),(373,828762948495548531),(374,1288168042363060238),(375,193522167308361),(377,105562780868657),(378,34457559077345613054541847),(379,27447713802),(380,1085497266796888209),(386,4169432579004432842799),(389,119859652853787),(394,1085481323139809415),(396,8560329705974331482318),(407,35737886449686),(410,9187564043225575850098),(412,138553095847963),(413,1121528813870252208),(415,409875949904388119),(417,13577312604387119996975),(418,66524816007216),(420,62126769504273),(437,101167351169050),(438,9150512907648506642489),(439,292764765326098446),(440,1121528812863619241),(442,1441218405574606903),(445,1135039612819472525),(446,69519986919880963575038067),(450,75264524642104469267742834),(467,9298280541962477576307),(471,563016480049340476),(473,623997044324473768516387455091),(476,1135039611141693582),(479,1121528813870227632),(481,117112015798416),(482,8120885328),(483,138551351279677),(485,27506272503542194532073478),(487,828762947891388531),(488,75264524642109967228846253),(489,1121528812863414441),(490,175926223011895),(491,569518312461471699435135221875),(492,175930249584696),(494,118211795902578),(495,4464621021529241034800),(496,117112149532786),(499,337599989511213498460909761747653250383937),(501,544997683157803063),(502,1080983771161509969),(504,100065692704902),(505,9335174030110903435477),(507,1085463728873414795),(508,100955858448327420332859409),(510,864726865804648462),(511,968374536943755379),(514,614090802635648843658031538223),(517,43435071766575),(521,69823509831548704830636170),(523,6174761047),(528,14629969947),(529,712718),(530,68727194787895),(531,3210089275188874231826),(536,131949717766256),(551,981898531509198990),(552,1499200),(554,400862149821415430),(556,41210936123061253877660359395440779290),(572,1558308699096408138),(577,139103053766856),(578,121510733349021),(580,75264524642054433703206972),(581,139103053611165),(583,1441214007528095791),(585,96768432914478),(587,23623073880),(588,23623073872),(592,1859699),(601,616564265785070719723181228206),(602,1558357079218675799),(608,8523382166934332252302),(609,8892371076209278574706),(617,1794162),(620,2072690),(622,166590642618382),(626,4132561606655254822952),(627,193521630511183),(636,432),(639,76473708761179823164465352),(642,1657386792259289136),(657,16443531378),(659,5301985306),(660,9298140911122440904730),(661,428),(662,62129386946608),(664,27381145676),(665,562999985562910734),(674,4132561606655254863912),(675,1414199008578510898),(676,136905641074802),(677,136905640812658),(679,226506979254320),(681,11806956639300933394492),(688,1693419988130267224),(690,1693419987324829752),(701,1711436585663037500),(703,180238),(704,972895731307700371),(708,753752),(709,222654258888719),(710,48383813435409),(712,26391433527334),(719,563016481593065532),(721,48383880544278),(725,1504246261309030447),(726,8043753311868605218931),(728,7584022607),(729,213856219643910),(730,8486466158039661658246),(731,216055242899462),(732,213308745809960),(733,222652312666118),(734,224851335921670),(735,224853617901608),(736,3449143),(738,3514655),(739,3547451),(740,413),(742,9187564043225643262066),(746,14362534027),(750,420),(752,508955141706661902),(753,3383583),(758,3547423),(762,3186983),(763,213014),(764,37480131907821365445066780),(767,8523377665534265466995),(769,932341339932188806),(771,3547439),(772,9335174029561080512725),(773,11437526296992653131814),(774,544997683224911928),(775,1040455772025577647),(778,3383611),(779,4026941466),(780,517964540790104090),(786,103915594293390),(788,3547457),(789,3318091),(790,224306345467980),(793,224306009833544),(794,8389353560),(798,21475369013),(799,1040432681274704047),(800,3383631),(801,3481935),(802,3514703),(805,3514715),(806,824250001341431923),(810,3514711),(812,3383643),(813,720976),(814,1396163716999209010),(817,136904768463029),(825,8120705084),(827,3449191),(831,1085494518957662409),(832,4132561611054912176172),(839,3416435),(841,753744),(851,4362567728),(852,8486488679886492393677),(857,5301985302),(858,6107537434),(861,1585403424384073820),(863,63225945579546),(865,1950177400337350670),(870,3408064),(881,1085462629361762350),(883,131956025983003),(885,1504264403250921542),(887,745494),(899,50583642456090),(902,63225609928730),(905,4362534960),(910,43435071823920),(913,2914878327861411119119),(914,19647147745284298423623686),(917,745527),(928,3506368),(938,1135041810433212531),(942,745486),(945,8389353559),(948,1288165847500521494),(953,193519952724033),(955,9298280537012527595635),(957,48383880544270),(959,62126769504303),(960,824257699667894444),(966,1040449725315334286),(969,116562259992721),(972,4575283473772280610860),(980,19193880590),(982,15200662114419358572592),(983,8523377664984039940300),(990,1121528814205984944),(991,1044962122311065775),(993,3514721),(995,562999986569617456),(997,1666395641519685651),(999,3416379),(1002,1040449725382910154),(1013,1040432131183337622),(1014,1117010367546597430),(1015,3416445),(1018,414379548592275504),(1022,3416411),(1027,1040432130981970062),(1034,126454307012635),(1037,8855414550312466382990),(1038,3481969),(1042,981898531508961418),(1044,1135039612819210412),(1048,1918659564040838266886),(1053,96218408665226),(1056,132505379938511),(1058,1414193508939915290),(1060,1121528813870399654),(1061,68723839221802),(1065,101167351906355),(1097,9298280541963484373200),(1102,19193372694),(1103,1040449725517127830),(1107,1657386792527921231),(1124,8486475169637500305608),(1127,109413756493959),(1131,157236001693722),(1136,1121523315976364201),(1137,8560329705974331457736),(1138,1040455772629557383),(1140,1121530463808970968),(1142,9150553451042149302470),(1144,7464233779847732961745848897241160),(1145,1085497266327126161),(1148,1121528814205984976),(1152,1135039612819472588),(1154,1842129483595890698),(1173,8389140528),(1177,1121523315976626377),(1181,1504253408134668358),(1193,1135039612752363721),(1197,75264524642109965081100456),(1200,1540294300318351379),(1201,9187564032779745624237),(1202,136903762043084),(1207,175930249584688),(1208,1139547610493149365),(1209,111229698818183583326920775),(1212,1121523315305275561),(1219,1135039612752437449),(1220,19193880631),(1222,1044962122311327951),(1230,1842034374364004401),(1231,157236001693710),(1236,9298280541962209190092),(1253,12618090910408166268998),(1256,119861331747017),(1261,576949579437753854169768378502),(1271,1135007172125237302),(1272,27447746566),(1273,1441220608355999797),(1275,9335174030110903369933),(1280,1085463729074946190),(1284,2878034390303264333830),(1299,4362469405),(1303,120410348683342),(1308,1040455773166624934),(1312,1396179110161997862),(1322,113259361722383),(1323,12322888959833724805134),(1329,1288142753594990614),(1337,131955220938833),(1340,136354072313945),(1345,968374537145409671),(1346,138553096110173),(1353,193521630543951),(1354,9335174027362191507637),(1356,132505379938449),(1364,16644751449),(1370,792729752825061391),(1377,1080977172481056822),(1391,8486470661086043488339),(1401,569518312424582741825109966982),(1404,9298276032309361516649),(1416,62871780364736984255660168),(1428,1040432681274720431),(1432,136901614297260),(1433,16913219699),(1434,8486430115490425069607),(1453,224308761436232),(1454,828762948831068275),(1460,8523413693231168536719),(1461,4612104892776360001542),(1468,26105569286),(1475,213858702778378),(1479,157233853874183),(1480,68727060570159),(1481,234211372563652614),(1485,157236270325807),(1489,1121528812259319953),(1491,62126769537071),(1496,1121528813870317752),(1506,1135039612819316912),(1508,16913219677),(1514,157244793684015),(1532,1139547609419407541),(1534,138555109113945)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2362182 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x24046844f100d 0x21447641838132 0xbec17f834700d2 0xc6c3d787d50732) (w 0x227c06d85a2810b 0x2141ce884107ba 0x38c09584330226 0x5ec0b9408582c6)) (q (w 0x14407f870081c7 0x14608987630eae 0x1bc438880f70e1d 0x38c393817b00a2) (w 0x1463998163010a 0x21618d81070305 0x2634219815701a9 0x1bb206ac12b1472))) (q (q (w 0x128406740e3822e 0xb9a07bc113049e 0xa443bf40ff869a 0x1c6c38f81230dda) (w 0x149c07140f781ee 0x41e53c85b081c7 0x3dc091c7150e6a 0x2e1c2dc40f780a2)) (q (w 0xaf415d803903f2 0xadc38e875d0dde 0x1bfc3a8822d0c2e 0x111419f40398226) (w 0x3e437e41638592 0xa4a0b9c05101f3 0x1e64453855b0f96 0x10b418183c90dd6)))) (q (q (q (w 0x36c39381f7085e 0x1914342868f00f6 0x10cc222844107be 0x1d743778693078a) (w 0x16c429585c90d9a 0xe42c181730746 0x192c08e417380a2 0x70408981730a56)) (q (w 0x14409180f70226 0x47608980e281ef 0x154c16080450e75 0x48e27c86290e6a) (w 0x5ce0fd83b10f59 0x1bbc08b80370dd9 0x44c1bf84a30eba 0x48a0bdc0f7006f))) (q (q (w 0x2ba0bdc17b00a2 0x5ec07b837f0946 0xa0c0b2860c815f 0x1ce439a86f707d6) (w 0x3dc02880af02cb 0x262437840af82f6 0x1c0c27c80e30bda 0x56207bc30b0e0a)) (q (w 0x3dc1858705006e 0x1bba057c0af0e1e 0x38c37e80f782c6 0x1b9c3a887350e36) (w 0x47438f415980a2 0x18ac07f858a82c7 0xa2c14782bd029a 0x1bb43bf8ba700e6))))) (q (q (q (q (w 0x52c3ae81170d6a 0x1c5207fc163023a 0x1bea07fc0ff020e 0x56407f874b021a) (w 0xc0c49d410780a2 0xb0415f842f0bf2 0x1114220872701b6 0xcbc0cd86450866)) (q (w 0x14ac2d883eb0d26 0x1ce437b83ed0506 0x14407f81070e2a 0x13643ab40ff82b2) (w 0x4360b68430820f 0xe741d683cb02d5 0x199435a82610876 0x36c3c687270b92))) (q (q (w 0x1e403986ef00d2 0x45c37681f307fa 0x14408681130e96 0x14409180ff015e) (w 0x1e341f88412821b 0x183208ec08b0566 0x23c1f341238fda 0x474027881b01b6)) (q (w 0x1d44095831b0866 0x13e03e86ed0dfa 0x13c393809508b1 0x3fc05780510142) (w 0x4a2027c113021a 0x1bbc03480db01de 0x25637f807d8eba 0x4ac21982450c19)))) (q (q (q (w 0x47614186fa815f 0x47409180ef0ddd 0x13c04a80af0e4e 0x180a027c10d01fe) (w 0x1a43ae408f811e 0x4340278164812b 0x1bc2027c05101fe 0x1c14381845101ee)) (q (w 0x1142028c04f0e1e 0x1f437840af809e 0x13c3828051015e 0x1460f581e2809f) (w 0x1914087810b02bd 0x13e4303857f0a56 0x83c29381ed03de 0x11ec24c407d85de))) (q (q (w 0x14c412840af873e 0x3de05782890b7e 0x1724332807d0e41 0x15ec23d84e480fb) (w 0xb0429d89f30b3e 0x7540f781ed00fa 0x1a9427c86070c52 0x424495407d8b92)) (q (w 0x1fc03c872116f2 0x1f627c862900fa 0x196c2f686450285 0x1f207fc4f90a56) (w 0x1f629386cd0d1e 0x17dc058853d0f95 0x16fc5bc85b30c66 0x1cc15e868f0b72)))))) (q (q (q (q (q (w 0xa3c1d483ad00f2 0x9cc5d386cd0516 0x84a058c77f0426 0x9d438041098746) (w 0x402086c2830aba 0x40615e82bb03f2 0x19944f880af0c59 0x37c2e485f700f6)) (q (w 0x7e439140df8afe 0x47638e857f03ee 0x33202dc0ef00b5 0xbb2066c10b00f6) (w 0x1d2c2cf872100fe 0x7ac13d863f0dda 0x14ac353819b0b8a 0x11b4027857d078e))) (q (q (w 0x1fb40ff86e48253 0x19942e2858904de 0x4ae39385c90a56 0x211409f859f0e01) (w 0x66c2e381b7020a 0x120c1e3813f89f2 0x1b5c06686d28287 0x17dc2bf8a630dca)) (q (w 0x171421780db113a 0xc5c0a140cd8a56 0x199424b8433019a 0x128c09485c90256) (w 0x1d2a066c46d009e 0x1c9c2e4866504de 0x1aea094c4a10cfe 0x121409485c90cca)))) (q (q (q (w 0x336236804f019a 0x20ea094c429058d 0x23ca095c80700a6 0x1340498359041a) (w 0x4a423580310256 0x45c307816f0206 0x1f2018c4a102ea 0x1bb2026c7190946)) (q (w 0x114c3a5804d0062 0x13c066857d09ee 0x1f631682508063 0x2bc0878139120a) (w 0x1c7c3ab80e301be 0x14ac2e285c90cca 0x183c46783228127 0x13406186ed04f6))) (q (q (w 0x1c9c47184b90126 0x114c2e486990062 0x13c250857d09ee 0x133418c89528063) (w 0x13c2be80310cfe 0x8b412e40318942 0x27ba026c6ff0dca 0x187c1e3813f06ea)) (q (w 0x13e42e3804d0b92 0x24e1d280fe809b 0x187c027857d018d 0x1d1a018c0310b92) (w 0x30e03f83fd03e6 0x30c058c0b10e35 0x128406786ed0e96 0x149c16640c38062))))) (q (q (q (q (w 0x5f42dc85f516f2 0x290415e82bb01d6 0x53c1a28375065e 0x187c38d86fd0142) (w 0x2862ee85c10b92 0x31e1b389731275 0x43409083d90bf1 0xfd4063857d009a)) (q (w 0x114c1778a930b62 0x199430f84a1009e 0x19142e486a50d0a 0x13625180a10a56) (w 0x66c172822d0201 0x1341b686f3080a 0x17742e085c90c3e 0x30c3a584a30142))) (q (q (w 0x6cc34040318062 0xc60188708809b 0x239402080f10011 0x15ec198804c8143) (w 0x14ec49584770ac2 0x1a9434c874d0582 0x9bc2be83630b92 0x199427b843b078a)) (q (w 0x284393874b0b92 0x13602784a10062 0x28637d828301a9 0x14ec0c283310ac1) (w 0x10ec02d857d0e02 0x13dc25183c504de 0x172434c86650bba 0x13425080a10e4e)))) (q (q (q (w 0x136018804f0e96 0x17e418183cd0835 0x153c1ce83ad0732 0x19941e2826f0876) (w 0x28629586550b92 0x2e441fe82bf00d2 0x1bb40f98ba70e96 0x13c22980cf0e8e)) (q (w 0xc402680330e4e 0x289c05040c38942 0x13041f780fd12de 0xf142e4861f08a6) (w 0x22c13986ec8143 0xa2c35e80a100d2 0x16c37e812302e6 0x1d2c2e485dd0876))) (q (q (w 0x13401987270186 0xc601884a1009e 0x5c4019c3cf0011 0x134c0188708809b) (w 0xb3c2fb4031809e 0x39c2de404f8afe 0x9ca027c04f01d6 0x1c7c3a8805b80fe)) (q (w 0x1ccc06886de8117 0x36c05986ec8143 0x1d2c377802b1736 0x14ac2e287330e32) (w 0x31e1ff802a8187 0x1d2a061c0310185 0xb6c09840cd81c2 0x15f406186f70de6))))))) (q (q (q (q (q (q (w 0x97c09d87328187 0x30e061857d0e32 0xe7418e83c50e4d 0x13fc1ad83970736) (w 0xff2001c003062a 0x1a404487a90372 0x1bb43a085c50006 0xc43a5802b0132)) (q (w 0x1bb2001c6fb0186 0x34011408983c6 0x1d2c141834503d6 0x9401540038006) (w 0xe2be80028047 0x1bb406d80b30145 0x171404587690dfe 0x42437340258a56))) (q (q (w 0x149c058408b8296 0x2a41f6408b8116 0x2a639383c50876 0xbbc22083a311e1) (w 0x1bcc0d186fd1526 0x1bb405480c70df2 0xc2c180250116 0xc42e486850cca)) (q (w 0x1ce401c871e804b 0x4f455a870c8073 0x55c00b817d1726 0x7ac19782bb057a) (w 0xd1414183750c16 0x8b403b86ed0072 0x187c001802504be 0x170429585c50b92)))) (q (q (q (w 0x282200bc0310bba 0x186423c80e906c2 0x11c431940258022 0x1de03a813c8073) (w 0x2fc3938aa90199 0x5c01880030146 0x1832045c6fb002f 0x3e40458283001a)) (q (w 0x15f400180170e96 0x362a2857a8007 0x19643f7815d0a8d 0xb0430f86210c2a) (w 0x22e001874c802f 0x11ec145828f0019 0x24ac1d7819b0d4a 0x1d2c29d82c10b92))) (q (q (w 0x1592006c4f70116 0x2be43ab8bfd0522 0x22e2e486990ea6 0x27cc2bd80a50e8d) (w 0xf640c0874b0a76 0x1a9404582c11256 0xc400685c90c3e 0x222001c7090006)) (q (w 0x136419c400d83d6 0x5bc13b40898006 0xc26980888117 0x7e40fb82248113) (w 0x41a051c71d00ea 0xc26c40a58006 0x1c4c02882b68153 0x5bc541827b0446))))) (q (q (q (q (w 0xdaa015c02b0116 0x8c294405184f6 0x17dc06d802b0dda 0x8c13887268047) (w 0x171439d875d00d2 0xc404480a50a56 0x2a42fb809b0152 0x8e00184d30112)) (q (w 0x66a015c0990dd9 0x19cc39c403180a2 0xb0401882c10226 0x10cc16140518046) (w 0x6f2044c4730c6a 0x14401185c90c3e 0x134a011c00309a6 0xfc00040518006))) (q (q (w 0x652b838d06be 0x1c1a01fc1b10279 0x1d8c222844105ea 0x1bbc388812708e6) (w 0xc26c87050d6a 0x144011830b0e1e 0x1b4419c858c8007 0xfcc18040238e42)) (q (w 0x13740eb405192ca 0x1bb40a48a550172 0x2a540aa81bf0406 0xdcc1bb81eb030e) (w 0xbfc1df89f709d2 0x55c265893300a2 0x872028c0031092 0x9a419d8bb1040e)))) (q (q (q (w 0x22e265831907a2 0x128404580511665 0x25c44ad40518006 0xcec10c8155041a) (w 0xfca04cc4cb0386 0x26454c83190896 0xf1c3fa40998996 0x264599409b950a)) (q (w 0x14600184a100a2 0x8ba052c3710709 0x4dc3108a85078e 0x15cc13d825505be) (w 0x26a054c54b0cc6 0x52405482d90172 0xcec0f5837b1126 0x240417f88f909be))) (q (q (w 0x29421984cb09b2 0x136405284330046 0xfe4036409b8006 0x178c32087c30122) (w 0xb94376861f0c4e 0x9ec19a81eb040e 0x148c18c406d9762 0x136426588e900da)) (q (w 0xc028809b073a 0x19c40e283be80db 0x261c01187730602 0xe741e1806d0866) (w 0xc02884d90136 0x152c0a885728047 0xcec10c81eb02aa 0xc02884cb0386)))))) (q (q (q (q (q (w 0xf1c244406d8046 0x40c2944091950a 0x1bb43a68091026a 0x20a45e280870392) (w 0x136405582a30f7a 0x112c204840d0ae6 0x2a641e085490b9a 0x132c028802300da)) (q (w 0xbcc28240238006 0x14625c85c90d0a 0x1b65fc8171031d 0x1c4a028c0510e8d) (w 0x1442bc827b05e6 0xc0118a730e8e 0x21e219865a80a3 0x1460118a7300a2))) (q (q (w 0x4a404180350859 0x20e39583ec806b 0x1c6a048c3a30e31 0x2b0c04886e701c6) (w 0x28a041c0230106 0x2d72048c75d0022 0x5c42508b69031e 0x5c4016409b97f2)) (q (w 0x63c01a84b68147 0xd60b884a116ba 0x15d413d83050e8d 0xe2c18185ad0a9a) (w 0x1fc5cd85e90c86 0x1cd40d38220814b 0x25e42c180a502aa 0x16fc01c40a597f2)))) (q (q (q (w 0x110c1468289004e 0xc140f981a7088e 0x1c5438d81550052 0x9e5fc8979014a) (w 0x18a42f6823d013d 0xa603f85ab0c8e 0x1f0c10d84550ee5 0x189c03980790bc6)) (q (w 0x7cc11e836f0c3e 0xd74014871b0296 0x15342d683010606 0x12e42bc857104f6) (w 0xd437685ff004e 0x64c3bd402797f2 0x1a0c0d640298dce 0x2b403982f70026))) (q (q (w 0x123c1a18243036a 0xd7401481f3047a 0x17b440e821b12ca 0x19c433586290c0e) (w 0x28c37684330ee6 0x4e12f84a3004e 0x16ac38a814b016d 0x3b4322865b0832)) (q (w 0x14ac2e2821b01d2 0x28c04d40278e4e 0x4e00980270dda 0x4e4330820f0901) (w 0x1a4c08e804f07ea 0xb6c08781130cb6 0x12ac0f340278842 0x1a406d81eb085e))))) (q (q (q (q (w 0x12e43ae86ef0a5a 0x1bdc02b811c8053 0x1152014c0130052 0x171409e807500f6) (w 0x9c295865b0bee 0x15c42a6830106ba 0x3e42ff85830052 0xc02880830026)) (q (w 0x20c00981450046 0xa6001802300a2 0x1bb40f9840b0e31 0x20c00980f90052) (w 0x21c001802300a2 0xa9c3ae40298106 0x171437b814108f2 0xd6295864b0caa))) (q (q (w 0xd446b80270dcd 0x10e421a852b0b8a 0x3cc38a40278cb6 0x4c0148727004e) (w 0x128c00185830106 0x154a009c0510046 0x1c840c882c1002e 0x1b9a00bc7150e36)) (q (w 0x38c30f833905c2 0x1afa00bc0170b92 0x1b9c3a986fd0582 0xce404885f6804f) (w 0x1bea014c73b0e02 0x1c9201ac1130d7e 0x66c0fc81f701d6 0x1bdc35f871d023a)))) (q (q (q (w 0xa601482c1006a 0x1c5439082c10069 0x4c00b80270052 0x2e4437640138046) (w 0x1d1c1d18721018a 0x95c3e3401787da 0x38c3904027818a 0x9e3a38113004e)) (q (w 0x1cd4160824b0aa5 0x136400b80270e76 0x2e3a009c0230026 0x47439a401780f6) (w 0x5a438a86f700ae 0x1c9a009c0130046 0x11e422f80b315be 0x192c06d83810dda))) (q (q (w 0x14ac377875d0a4e 0x214c15b40238226 0x166c28881990ad6 0xae410184eb1402) (w 0x2fe41e9803102aa 0x1a4376843308da 0x149c32d869301b6 0x1c6401186ef0eba)) (q (w 0x8ca011c0030226 0x8c5994027852e 0xa626c874c8047 0x8d40ef823f02a9) (w 0xa340a380f6806b 0x178c3e787ef0cca 0x1fc5cd85330bca 0x11cc08980350dda)))))))) (q (q (q (q (q (q (q (w 0x1f0c04040358e32 0x49424c803981b6 0x1c9c1748035073a 0xa4160876308e6) (w 0xc00980230226 0xe409240238e66 0x32201ac3a31526 0x1d41eb80a70b7a)) (q (w 0x1bbc3ae80db0022 0x1c6201cc3ff0e32 0x4c01c86ed022a 0x36418389ca8073) (w 0x3a42de86330c5a 0x1ad4237803b0022 0x105c23c86ef0eba 0x14ac32a864b0226))) (q (q (w 0x8c00980390e4e 0xd43a340138e66 0x13643a682c108e6 0x4c01187190226) (w 0x136407240138e66 0x1c9c3b1852b0b8a 0xaf4300819e8047 0x1c3442280e70b76)) (q (w 0x1c6437d8b9b0222 0x44c377875d0022 0x13e42e3852b0b8a 0x1d32008c0130e66) (w 0x8c08984d90112 0x136400d873a8047 0x4c00880230dee 0x25943aa842c8023)))) (q (q (q (w 0x2b2009c3bf02c2 0x16ac323801303d6 0x55413681c3073a 0x21242be81cf0eee) (w 0xc0c3df86ed11c2 0x6e26584a1095e 0x6a011c0990115 0x12843df86ed00fe)) (q (w 0x1284011401b8996 0x8c25083b28047 0xc008801b0047 0x7ac13d81768037) (w 0x1c6201ac96f07b2 0x15f4008401b8036 0x2a4c1e3801c8073 0x1a3200ec46d090a))) (q (q (w 0x1fc0f98505015a 0x10cc36186468077 0x1461d185e10716 0x1a4403812b023d) (w 0x4a43a3801d00a2 0x12840b8860f0606 0x1d1a00ec00309a2 0xe8c01d40518036)) (q (w 0x12e400e86ed00a2 0x7601c801b0022 0x139c18184330965 0x2b432386710b56) (w 0x1fc3a383a303e6 0x7425087bf0dda 0x15200ec01b0006 0x11c21984190136))))) (q (q (q (q (w 0x160c09683a30b62 0x1f201dc72708a6 0x37c05780ed13e2 0xb043a640518ea6) (w 0x187c01d80510aa6 0x38c08285c90cca 0x44001801d0e4e 0xb04517401d8036)) (q (w 0x1c6c2e4861f0aa6 0x134c008801b003a 0x205401f401b8022 0x1417c401d8dba) (w 0x1b1c00483f7041a 0x10cc1d388c8800b 0xee23684610b12 0xfe1ed844b1191))) (q (q (w 0x4cc09782590179 0xd5408c806108d6 0x7423f86dc80a3 0x25c0a48050803b) (w 0x2401f80050602 0x15622683a680a3 0x14400280710039 0x16001803f0e8a)) (q (w 0x129c00c8b6b0e99 0x18c0aa82170972 0x196c2c4839d0742 0x55c0b383550866) (w 0x42c3268009085e 0x15fc09e80db021e 0x19dc29585c507fe 0x83402c40198bba)))) (q (q (q (w 0x1ac01786c91532 0x24c00c80690012 0xffc01d8325000a 0x15401f83010236) (w 0xc008801b0afa 0xdf4005818c800b 0x187c06d81ef03da 0x172429386b307fa)) (q (w 0x46c00286ed00fe 0x1622002c0110036 0x1f43a2400b8c5a 0x6418480008033) (w 0x4f407480ed13e2 0x1994229820f0afe 0x14ac32285c50b92 0x2c4b085bc8003))) (q (q (w 0x1954349839f0706 0x2e03a807b0a56 0xb0406f81390061 0x18b402440198e8a) (w 0x24ec4b085bd003b 0x1d400580190612 0x1954322800100f6 0x15f400287270a56)) (q (w 0xbaa000c01b0022 0xe8c0334005853a 0x19142bf80db0e8e 0x2de4018400b8a56) (w 0x2a4c3a982c1048e 0x172435286650c3e 0x24ac4ce8b5a8033 0x16c43a6863d088e)))))) (q (q (q (q (q (w 0x642e4861f0e8e 0x401c800b00f6 0x6621e80d88017 0x4f407689f10039) (w 0x14ac2e2820f0afe 0x4841cf80468077 0xc244b080bb003a 0x11a024c52b0caa)) (q (w 0x199402483a305c6 0x72023c3090b92 0x1d42de8047015e 0xc244b0803b00f6) (w 0x14ac32a85c90cca 0x400587270032 0x1c6400d801108a6 0xaa2000c01109a6))) (q (q (w 0x5dc0c4801304f6 0x1c8404986d1041a 0x1bec2e4861f006a 0x2c250826a8017) (w 0xc01180030afa 0x42c0bf84268017 0x3bc46b81970cba 0x170429585c5045a)) (q (w 0x35c3a640138bba 0x6e0e586fb0033 0x8c41608477048d 0x13c5c3873d0e9a) (w 0x149c359810f0df6 0x187c229801b0dda 0x14ac32285c90d4a 0x15401f830106ba)))) (q (q (q (w 0x7621287208037 0x16f200dc01b0de6 0x258407689f100ee 0xc2405780df0c5a) (w 0x4c37c8701002a 0x19542e285c90cca 0x2cd400640138a56 0x24ac425806902ae)) (q (w 0x1c84116899f032e 0x6c39380130de6 0x17742e285c10072 0x44001800b0a56) (w 0x437d400b8002 0x6a40858830801b 0x1afc01e827f04fa 0x1c7416083d91096))) (q (q (w 0x171c2e4861f0ea6 0x14ac2e2801709f2 0x16c00c4013845a 0x2c01c800d0026) (w 0x2e01c800d003a 0x1bb2006c4d30021 0x774376401182e2 0x5604686ec8027)) (q (w 0x5e200bc2010dd9 0x189437640198396 0x7658886ec8037 0x1bb2011c9db0dd9) (w 0x1fac376403980d6 0xf63c086ec8077 0x1bb201fcb290dd9 0xb1437640478986))))) (q (q (q (q (w 0x13e15086ec8093 0x1bb2028c0cb0dd9 0x23c3764057831e 0x1600286ec80b3) (w 0x1bb202dc06d0dd9 0x134376406181ea 0x18e04286ec809b 0xc02001c0070005)) (q (w 0x19e07d89650c12 0x1ae382830b0111 0x187c23981f50c69 0xf52036c5c90d4a) (w 0x172430f82810556 0x172430f803480e3 0x1d60038708806b 0x1d1c03bcb910e99))) (q (q (w 0x1c269806a80f7 0x1c6038807480d7 0x258a03ec4d30e09 0x1d8c03e407f801e) (w 0x1c388806b0e4e 0x210435489a880d7 0x1b6036873280fb 0x1c9a040c351072d)) (q (w 0x1c1418580890ec6 0x1bea041c0070e22 0x5c00e408580e2 0x19405c81490f26) (w 0xbc36f82ff0916 0x8400380fb00ce 0x1a40aa801b0afa 0xafc002804b0eba)))) (q (q (q (w 0x21402281130062 0x16d200bc0750006 0x1a400b8727096a 0x21402280210eba) (w 0x5e001852b0c96 0x1d1c3a68bc90315 0x6940a9805e8037 0xf640f5827b0926)) (q (w 0x1d342e4861f1256 0x2ccc00380410e12 0x760018085002e 0x1c243a682f31255) (w 0x1c00e82b10e8e 0x12401e4017802e 0x134c00d8082803b 0x16a00bc01709b2))) (q (q (w 0xb45fc8b5d012a 0x2140088003008a 0x175404e401b802e 0x128451c802d80c2) (w 0xd2414f402f8022 0x13413d87470336 0x6c01782b1002a 0x5c042802108a2)) (q (w 0x18c016401b8006 0x5c042801109a6 0x13c27c402d8036 0xfc01d827b01b6) (w 0x11440168059046e 0x5c04280110036 0x6e5798824802f 0x1544b285810601))))))) (q (q (q (q (q (w 0x1b8c01181ba805b 0xac2da801b00a6 0x2200dc0170afa 0x5541a98023804e) (w 0x112c1da807f072e 0xac00b801b0532 0xbe21187268037 0x10c00d80690532)) (q (w 0x141bf8017000e 0xca018c0850006 0xed428780130ade 0x5401884e905ae) (w 0x214002802b0036 0xc00b80070086 0x34c060401386fe 0xe641ce83bd0292))) (q (q (w 0x16d4193846508d2 0xee400389a9005a 0x4c59980410012 0x21401580170006) (w 0x541da8080802b 0x5600b80131666 0x2ccc020802b0011 0xba00dc0850026)) (q (w 0x9c0aa402b805a 0xbfc1da807d00fe 0x54034801b0056 0xc0098b33000a) (w 0x72002c085002e 0x5c01c8155001e 0x4e1f0806e801f 0x210403f80b502a9)))) (q (q (q (w 0x134c11a82370026 0x134c11a800f0012 0x5c00280030042 0x12844244005810a) (w 0x1400880170006 0xe440e1400f810a 0x144598823900ae 0x3c02380030996)) (q (w 0x5c04280050022 0x1d42be8077000b 0xcac186400f8e8e 0x129c2968733016e) (w 0x5342c884bf055a 0x18dc2ee867702b6 0x1cc03c858b0b6e 0x42c06e85f68023))) (q (q (w 0xaf4008873c8027 0x2e9c3bf83fd0486 0x141bf800703e6 0x3c03a80130e8e) (w 0x1d426c807a801f 0x7a007c00f000a 0x4600287471722 0x4600880370e65)) (q (w 0x1d1c0028b910051 0x21400780750022 0x1c9c02e8022801f 0x94c012821102aa) (w 0x1bbc3ae83bd1746 0x1ccc5ea80a10226 0x10c2be80850042 0x1b343fe800f06fe))))) (q (q (q (w 0xc29585c5000e 0x641e74011800a 0xf64364827b1746 0x1c243a6800903e2) (w 0x3c0428021000e 0x142e4861f0082 0x1d32002c0110006 0x14004c08300da)) (q (w 0x166a002c0030022 0x13ac0e181bf033a 0x71c25088e102aa 0x10c4b8857d13a2) (w 0x1d32008c4cb06fe 0x440018075006a 0x2140018007000a 0x134c0044005801e))) (q (q (w 0xe001800509b2 0x1bc2002c00d0de1 0xc03880070016 0x1c400380048013) (w 0x403a40058006 0x2600180070012 0x1c001800100d5 0x2426c8009000a)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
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
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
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
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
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
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h29 h31 h53 h55 h59 h61 h76 h79 h95 h97 h112 h117 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u93 := (R u29 Z1447 29)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u12 := (R (R (R Z3935 u53 53) u76 76) u117 117)
  have u17 := (R (R Z4007 u53 53) u117 117)
  have u81 := (R (R Z4008 u53 53) u117 117)
  have u33 := (R (R Z4093 u53 53) u117 117)
  have u48 := (R (R (R Z4136 u53 53) u112 112) u117 117)
  have u50 := (R (R Z4143 u53 53) u117 117)
  have u114 := (R (R Z4144 u53 53) u117 117)
  have u16 := (R u48 (R u15 (R u12 Z784 12) 15) 48)
  have u47 := (R u63 (R u48 (R u15 Z2392 15) 48) 63)
  have good : Claims4 f s2362182 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1211,(R u98 Z2145 98),Z3524⟩,⟨Z323,(R u12 Z1400 12),Z2354,Z3816⟩,⟨(R (R u12 Z590 12) u16 16),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2881 u55 55),Z4049⟩,⟨(R u18 Z981 18),Z1962,(R u125 (R (R Z3175 u93 93) u117 117) 125),(R u18 Z981 18)⟩⟩,⟨⟨(R u65 Z126 65),Z1234,(R (R Z2196 u47 47) u59 59),Z3615⟩,⟨Z402,Z1438,(R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117),Z3866⟩,⟨Z671,Z1792,(R (R Z2935 u59 59) u61 61),Z4113⟩,⟨Z1052,(R u48 Z2016 48),(R u63 Z3266 63),Z1052⟩⟩,⟨⟨(R u65 Z221 65),(R u18 Z1297 18),(R u48 Z2235 48),Z3680⟩,⟨(R u65 Z446 65),(R u29 Z1504 29),Z2655,Z3906⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R u98 Z1839 98),Z2977,Z4155⟩,⟨(R u82 Z1114 82),Z2056,Z3333,(R u82 Z1114 82)⟩⟩,⟨⟨Z282,(R (R Z1363 u31 31) u59 59),(R u125 Z2308 125),Z3749⟩,⟨(R u15 (R u12 Z518 12) 15),(R (R Z1629 u16 16) u31 31),Z2767,Z3957⟩,⟨Z936,(R u34 Z1910 34),(R Z3092 u59 59),Z936⟩,⟨(R (R Z1177 u95 95) u119 119),Z2100,Z3458,(R (R Z1177 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1216,(R u98 Z2154 98),Z3546⟩,⟨Z333,(R u12 Z1406 12),Z2364,Z3830⟩,⟨(R u29 Z628 29),Z1763,Z2898,(R (R Z4074 u53 53) u117 117)⟩,⟨(R u82 Z998 82),(R (R Z1982 u47 47) u55 55),(R Z3199 u61 61),(R u82 Z998 82)⟩⟩,⟨⟨(R u65 Z130 65),(R u29 Z1242 29),Z2211,Z3619⟩,⟨(R u1 Z408 1),(R u29 Z1452 29),Z2624,Z3875⟩,⟨Z700,Z1799,Z2946,Z4120⟩,⟨(R u18 Z1077 18),(R u48 Z2025 48),(R u63 (R u48 Z3270 48) 63),(R u18 Z1077 18)⟩⟩,⟨⟨(R u65 Z231 65),(R u18 Z1306 18),(R u48 (R u12 Z2242 12) 48),Z3691⟩,⟨(R u65 Z452 65),Z1515,(R Z2670 u50 50),(R (R Z3913 u53 53) u117 117)⟩,⟨(R (R (R Z828 u76 76) u79 79) u112 112),Z1854,Z2994,(R (R Z4159 u53 53) u117 117)⟩,⟨(R u82 Z1121 82),Z2064,Z3341,(R u82 Z1121 82)⟩⟩,⟨⟨Z300,Z1369,(R u125 Z2322 125),Z3760⟩,⟨(R u15 Z525 15),Z1644,Z2793,Z4017⟩,⟨Z950,(R u34 Z1924 34),Z3111,Z950⟩,⟨(R (R Z1181 u95 95) u119 119),(R Z2112 u97 97),Z3464,(R (R Z1181 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1223,(R u98 Z2163 98),Z3578⟩,⟨(R Z347 u79 79),(R u12 Z1413 12),(R Z2377 u112 112),Z3841⟩,⟨(R u15 Z633 15),Z1777,(R (R Z2907 u119 119) u128 128),Z4078⟩,⟨(R u82 Z1009 82),Z1991,(R u125 Z3209 125),(R u82 Z1009 82)⟩⟩,⟨⟨Z194,(R Z1259 u17 17),(R (R Z2222 u111 111) u123 123),Z3639⟩,⟨(R u1 Z421 1),(R (R (R u29 Z1469 29) u31 31) u61 61),(R (R Z2642 u119 119) u123 123),Z3882⟩,⟨Z720,(R u34 Z1811 34),(R u125 Z2956 125),Z4127⟩,⟨(R u18 Z1088 18),(R u48 Z2031 48),(R u63 (R u48 Z3274 48) 63),(R u18 Z1088 18)⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1323 82),(R (R Z2275 u76 76) u112 112),Z3718⟩,⟨Z491,Z1541,Z2681,Z3917⟩,⟨(R u82 Z907 82),Z1880,Z3007,Z4163⟩,⟨Z1135,Z2077,Z3385,Z1135⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z1389 u95 95) u123 123),(R u48 Z2331 48),Z3764⟩,⟨Z554,(R (R Z1654 u95 95) u128 128),(R (R Z2801 u114 114) u117 117),Z4035⟩,⟨Z961,(R u98 Z1938 98),(R (R Z3118 u123 123) u128 128),Z961⟩,⟨Z1190,(R u34 Z2119 34),Z3489,Z1190⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1227,Z2179,Z3595⟩,⟨Z363,Z1425,(R u48 (R (R Z2459 u16 16) u47 47) 48),Z3858⟩,⟨Z653,Z1781,Z2912,(R (R Z4109 u53 53) u117 117)⟩,⟨Z1023,(R (R Z2009 u111 111) u119 119),Z3221,Z1023⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z1286 u81 81) u93 93),(R u48 Z2228 48),Z3651⟩,⟨(R u65 Z437 65),Z1500,Z2647,Z3886⟩,⟨(R u15 Z735 15),(R u98 Z1828 98),Z2965,Z4131⟩,⟨(R u82 Z1103 82),Z2043,Z3321,(R u82 Z1103 82)⟩⟩,⟨⟨Z275,(R u82 Z1331 82),(R (R Z2297 u47 47) u61 61),Z3733⟩,⟨(R (R Z509 u66 66) u76 76),(R Z1548 u93 93),(R Z2696 u114 114),Z3950⟩,⟨Z922,(R (R Z1901 u97 97) u117 117),Z3071,Z922⟩,⟨(R (R Z1155 u31 31) u55 55),(R Z2089 u33 33),Z3434,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨(R u15 Z317 15),(R (R Z1393 u95 95) u123 123),(R u48 Z2342 48),Z3794⟩,⟨(R (R Z561 u76 76) u79 79),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2872,Z4044⟩,⟨(R Z966 u81 81),(R u98 Z1948 98),(R (R Z3122 u123 123) u128 128),(R Z966 u81 81)⟩,⟨Z1200,(R u34 Z2132 34),Z3498,Z1200⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1212,(R u98 Z2148 98),Z3540⟩,⟨Z329,Z1401,Z2361,Z3817⟩,⟨Z618,Z1746,(R Z2883 u55 55),Z4067⟩,⟨(R u18 Z983 18),Z1965,Z3177,(R u18 Z983 18)⟩⟩,⟨⟨(R u65 Z127 65),Z1235,Z2198,Z3616⟩,⟨Z404,(R Z1441 u76 76),Z2594,Z3868⟩,⟨Z678,(R Z1794 u97 97),(R u125 Z2943 125),Z4114⟩,⟨(R (R (R Z1071 u81 81) u93 93) u117 117),(R u48 Z2019 48),(R u63 (R u48 Z3267 48) 63),(R (R (R Z1071 u81 81) u93 93) u117 117)⟩⟩,⟨⟨(R u65 Z225 65),(R u18 Z1299 18),(R u48 (R u12 Z2236 12) 48),Z3684⟩,⟨(R u65 Z447 65),(R u29 Z1509 29),Z2656,Z3907⟩,⟨Z817,(R u98 Z1840 98),Z2978,Z4156⟩,⟨(R u82 Z1115 82),(R Z2058 u112 112),Z3335,(R u82 Z1115 82)⟩⟩,⟨⟨Z283,(R (R Z1364 u31 31) u59 59),Z2309,Z3756⟩,⟨(R u15 (R u12 Z519 12) 15),(R (R Z1630 u16 16) u31 31),Z2768,Z3958⟩,⟨(R Z940 u17 17),(R u34 Z1916 34),(R Z3093 u59 59),(R Z940 u17 17)⟩,⟨(R Z1178 u119 119),Z2102,Z3460,(R Z1178 u119 119)⟩⟩⟩,⟨⟨⟨Z88,Z1217,(R u98 Z2157 98),Z3553⟩,⟨Z336,Z1407,Z2374,Z3831⟩,⟨(R u29 (R u15 Z630 15) 29),Z1766,Z2901,Z4075⟩,⟨(R u82 Z999 82),(R (R Z1983 u47 47) u55 55),(R Z3200 u61 61),(R u82 Z999 82)⟩⟩,⟨⟨(R u12 Z158 12),(R u29 Z1247 29),(R (R Z2217 u111 111) u123 123),Z3620⟩,⟨(R u1 Z411 1),(R u29 Z1453 29),Z2630,Z3879⟩,⟨Z711,(R u34 Z1800 34),Z2947,Z4121⟩,⟨(R u18 Z1081 18),(R u48 Z2026 48),(R u63 Z3271 63),(R u18 Z1081 18)⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1316 82),Z2252,Z3697⟩,⟨Z455,Z1538,Z2678,Z3914⟩,⟨(R u18 Z891 18),Z1867,Z2995,(R (R Z4160 u53 53) u117 117)⟩,⟨Z1129,Z2065,Z3353,Z1129⟩⟩,⟨⟨(R u15 Z302 15),Z1370,(R Z2324 u111 111),Z3761⟩,⟨(R u15 Z529 15),Z1646,Z2794,Z4019⟩,⟨Z951,(R u98 Z1932 98),Z3112,Z951⟩,⟨Z1182,(R Z2114 u97 97),Z3465,Z1182⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1224,Z2166,Z3579⟩,⟨(R Z348 u79 79),(R u12 Z1414 12),(R u48 Z2446 48),Z3848⟩,⟨(R u29 (R u15 Z634 15) 29),Z1778,(R (R Z2909 u119 119) u128 128),Z4103⟩,⟨(R u82 Z1010 82),(R (R Z2005 u111 111) u119 119),(R u125 Z3210 125),(R u82 Z1010 82)⟩⟩,⟨⟨(R u1 Z195 1),Z1264,Z2223,Z3641⟩,⟨(R u1 Z423 1),(R (R (R u29 Z1470 29) u31 31) u61 61),(R Z2644 u123 123),Z3883⟩,⟨Z721,(R u34 Z1812 34),(R u125 Z2957 125),(R (R Z4128 u53 53) u117 117)⟩,⟨(R u18 Z1089 18),Z2034,Z3317,(R u18 Z1089 18)⟩⟩,⟨⟨(R u65 Z239 65),(R u82 Z1325 82),Z2276,Z3719⟩,⟨Z492,Z1542,Z2682,Z3944⟩,⟨(R u82 Z910 82),Z1882,(R Z3015 u114 114),Z4164⟩,⟨(R (R Z1151 u31 31) u55 55),Z2080,Z3412,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R u15 Z314 15),(R (R Z1390 u95 95) u123 123),(R u48 Z2332 48),Z3773⟩,⟨Z558,(R (R Z1655 u95 95) u128 128),(R (R Z2802 u114 114) u117 117),Z4038⟩,⟨Z962,(R u98 Z1942 98),(R (R Z3119 u123 123) u128 128),Z962⟩,⟨Z1191,(R u34 Z2122 34),Z3491,Z1191⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1228,(R (R Z2191 u47 47) u59 59),Z3596⟩,⟨Z387,Z1427,(R u48 (R (R Z2460 u16 16) u47 47) 48),Z3860⟩,⟨(R (R Z667 u79 79) u93 93),Z1789,Z2922,Z4110⟩,⟨(R u29 Z1025 29),(R (R Z2010 u111 111) u119 119),(R Z3229 u128 128),(R u29 Z1025 29)⟩⟩,⟨⟨(R u1 Z207 1),Z1288,(R u48 Z2229 48),Z3665⟩,⟨(R u65 Z440 65),(R u29 Z1501 29),Z2652,Z3900⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),(R u98 Z1829 98),Z2966,Z4132⟩,⟨(R u82 Z1107 82),Z2044,Z3325,(R u82 Z1107 82)⟩⟩,⟨⟨Z276,(R u82 Z1332 82),(R (R Z2299 u47 47) u61 61),Z3735⟩,⟨Z512,(R Z1551 u93 93),(R Z2697 u114 114),Z3951⟩,⟨Z924,(R (R Z1903 u97 97) u117 117),Z3085,Z924⟩,⟨Z1156,Z2091,Z3437,Z1156⟩⟩,⟨⟨(R u15 Z318 15),Z1394,(R u48 Z2343 48),Z3799⟩,⟨(R (R Z563 u76 76) u79 79),(R u98 Z1735 98),Z2875,(R (R Z4045 u53 53) u117 117)⟩,⟨(R Z967 u81 81),(R u98 Z1950 98),(R u127 (R u125 Z3151 125) 127),(R Z967 u81 81)⟩,⟨Z1202,(R u34 Z2134 34),Z3500,Z1202⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1213,(R u98 Z2151 98),Z3542⟩,⟨Z330,Z1403,Z2362,Z3826⟩,⟨(R u29 (R u15 Z621 15) 29),Z1752,(R Z2884 u55 55),Z4069⟩,⟨(R u18 Z985 18),Z1971,Z3196,(R u18 Z985 18)⟩⟩,⟨⟨(R u65 Z128 65),(R u29 Z1236 29),Z2200,Z3617⟩,⟨Z405,(R Z1444 u76 76),Z2598,Z3873⟩,⟨(R Z694 u16 16),(R Z1795 u97 97),(R u125 Z2944 125),Z4118⟩,⟨(R (R (R Z1074 u81 81) u93 93) u117 117),(R u48 Z2020 48),(R u63 Z3268 63),(R (R (R Z1074 u81 81) u93 93) u117 117)⟩⟩,⟨⟨(R u65 Z226 65),(R u18 Z1302 18),(R u48 Z2240 48),Z3686⟩,⟨(R u65 Z449 65),(R u29 Z1510 29),Z2664,Z3908⟩,⟨(R (R (R Z825 u76 76) u79 79) u112 112),(R u98 Z1841 98),(R Z2990 u50 50),Z4157⟩,⟨(R u82 Z1119 82),(R Z2059 u112 112),Z3337,(R u82 Z1119 82)⟩⟩,⟨⟨Z293,(R (R Z1366 u31 31) u59 59),(R u125 Z2310 125),Z3758⟩,⟨(R u12 Z522 12),(R (R Z1631 u16 16) u31 31),(R (R Z2776 u50 50) u53 53),Z3959⟩,⟨(R Z941 u17 17),(R u34 Z1918 34),(R Z3094 u59 59),(R Z941 u17 17)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2103,Z3462,(R (R Z1179 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1218,(R u98 Z2158 98),Z3572⟩,⟨Z342,(R u12 Z1411 12),Z2375,Z3832⟩,⟨(R u15 Z631 15),(R Z1768 u33 33),Z2904,Z4076⟩,⟨(R u82 Z1000 82),(R (R Z1984 u47 47) u55 55),(R Z3201 u61 61),(R u82 Z1000 82)⟩⟩,⟨⟨(R Z164 u2 2),(R u29 Z1248 29),(R (R Z2219 u111 111) u123 123),Z3632⟩,⟨(R u1 Z417 1),(R u29 Z1455 29),Z2636,Z3880⟩,⟨Z718,(R u34 Z1801 34),Z2948,Z4122⟩,⟨(R u18 Z1083 18),(R u48 Z2028 48),(R u63 (R u48 Z3272 48) 63),(R u18 Z1083 18)⟩⟩,⟨⟨(R u65 Z233 65),(R u82 Z1319 82),Z2257,Z3704⟩,⟨Z459,Z1539,Z2679,Z3915⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R Z1875 u33 33) u53 53),Z3003,(R (R Z4161 u53 53) u117 117)⟩,⟨Z1130,Z2067,Z3375,Z1130⟩⟩,⟨⟨(R u15 Z305 15),Z1375,Z2329,Z3762⟩,⟨(R u15 Z530 15),Z1649,Z2795,(R (R Z4029 u53 53) u117 117)⟩,⟨Z952,(R u98 Z1936 98),Z3113,Z952⟩,⟨Z1184,(R Z2115 u97 97),Z3467,Z1184⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1225,Z2170,Z3589⟩,⟨(R Z352 u79 79),Z1421,(R u48 (R (R Z2457 u16 16) u47 47) 48),Z3849⟩,⟨(R u29 Z638 29),Z1779,(R (R Z2910 u119 119) u128 128),Z4104⟩,⟨(R u82 Z1011 82),(R Z2006 u111 111),(R u125 Z3211 125),(R u82 Z1011 82)⟩⟩,⟨⟨(R u1 Z200 1),Z1265,(R u48 Z2224 48),Z3642⟩,⟨(R u1 Z424 1),(R (R (R u29 Z1471 29) u31 31) u61 61),(R (R Z2645 u119 119) u123 123),Z3884⟩,⟨Z722,(R u98 Z1826 98),Z2958,Z4129⟩,⟨(R u18 Z1094 18),Z2040,Z3318,(R u18 Z1094 18)⟩⟩,⟨⟨Z244,(R u82 Z1328 82),Z2283,Z3722⟩,⟨Z504,Z1545,Z2690,Z3946⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1887,(R Z3016 u114 114),Z4165⟩,⟨(R (R Z1153 u31 31) u55 55),(R Z2086 u33 33),Z3415,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨(R u15 Z315 15),(R Z1391 u123 123),(R u48 Z2333 48),Z3774⟩,⟨(R (R Z559 u76 76) u79 79),(R (R Z1656 u95 95) u128 128),(R (R Z2804 u114 114) u117 117),Z4039⟩,⟨Z963,(R u98 Z1943 98),(R (R Z3120 u123 123) u128 128),Z963⟩,⟨Z1192,(R u34 Z2128 34),Z3495,Z1192⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1229,(R (R Z2193 u47 47) u59 59),Z3613⟩,⟨Z388,Z1429,(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3861⟩,⟨(R (R Z668 u79 79) u93 93),Z1790,(R (R Z2933 u59 59) u61 61),Z4111⟩,⟨(R u29 Z1037 29),Z2011,(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),(R u29 Z1037 29)⟩⟩,⟨⟨(R u1 Z211 1),(R u18 Z1290 18),(R u48 (R u12 Z2230 12) 48),Z3668⟩,⟨(R u65 Z441 65),(R u29 Z1502 29),Z2653,Z3901⟩,⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),(R u98 Z1836 98),Z2968,(R (R Z4153 u53 53) u117 117)⟩,⟨(R u82 Z1109 82),Z2047,Z3327,(R u82 Z1109 82)⟩⟩,⟨⟨Z277,Z1337,(R (R Z2300 u47 47) u61 61),Z3739⟩,⟨(R u15 (R u12 Z513 12) 15),Z1606,(R Z2699 u114 114),Z3955⟩,⟨Z934,Z1905,Z3087,Z934⟩,⟨Z1161,Z2093,Z3452,Z1161⟩⟩,⟨⟨Z319,Z1395,(R u48 Z2344 48),Z3800⟩,⟨(R u12 Z581 12),(R u98 Z1736 98),Z2878,Z4046⟩,⟨(R u18 Z971 18),Z1955,(R u127 (R u125 Z3153 125) 127),(R u18 Z971 18)⟩,⟨Z1205,(R u34 Z2135 34),Z3505,Z1205⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1215,(R u98 Z2152 98),Z3543⟩,⟨Z332,(R u12 Z1404 12),Z2363,Z3829⟩,⟨(R u15 Z622 15),Z1754,Z2897,Z4073⟩,⟨(R u82 Z997 82),(R (R Z1979 u47 47) u55 55),(R Z3198 u61 61),(R u82 Z997 82)⟩⟩,⟨⟨(R u65 Z129 65),Z1239,Z2205,Z3618⟩,⟨Z406,(R Z1446 u76 76),(R (R Z2619 u55 55) u59 59),Z3874⟩,⟨(R Z695 u16 16),(R Z1796 u97 97),(R u125 Z2945 125),(R (R Z4119 u53 53) u117 117)⟩,⟨Z1076,Z2021,(R u63 Z3269 63),Z1076⟩⟩,⟨⟨(R u65 Z227 65),(R u18 Z1303 18),(R u48 (R u12 Z2241 12) 48),Z3688⟩,⟨(R u65 Z450 65),Z1513,Z2665,Z3912⟩,⟨(R (R (R Z826 u76 76) u79 79) u112 112),Z1852,Z2992,(R (R Z4158 u53 53) u117 117)⟩,⟨(R u82 Z1120 82),(R Z2063 u112 112),Z3339,(R u82 Z1120 82)⟩⟩,⟨⟨(R Z296 u66 66),(R (R Z1367 u31 31) u59 59),(R u125 Z2319 125),Z3759⟩,⟨(R u15 Z524 15),Z1643,(R (R Z2778 u50 50) u53 53),Z3960⟩,⟨Z948,(R u34 Z1922 34),(R Z3096 u59 59),Z948⟩,⟨(R (R Z1180 u95 95) u119 119),Z2106,Z3463,(R (R Z1180 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1222,(R u98 Z2160 98),Z3575⟩,⟨Z345,Z1412,(R Z2376 u112 112),Z3835⟩,⟨(R u29 (R u15 Z632 15) 29),(R Z1769 u33 33),(R (R Z2906 u119 119) u128 128),Z4077⟩,⟨(R u82 Z1007 82),Z1985,(R u125 Z3208 125),(R u82 Z1007 82)⟩⟩,⟨⟨(R (R Z191 u66 66) u76 76),(R u29 Z1254 29),(R (R Z2221 u111 111) u123 123),Z3635⟩,⟨(R u1 Z420 1),(R u29 Z1464 29),(R (R Z2641 u119 119) u123 123),Z3881⟩,⟨Z719,(R u34 Z1810 34),(R u125 Z2955 125),Z4123⟩,⟨(R u18 Z1087 18),(R u48 Z2029 48),(R u63 Z3273 63),(R u18 Z1087 18)⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1322 82),(R (R Z2271 u76 76) u112 112),Z3716⟩,⟨(R Z484 u2 2),Z1540,Z2680,Z3916⟩,⟨(R u82 Z906 82),(R (R Z1877 u33 33) u53 53),Z3004,Z4162⟩,⟨Z1132,Z2076,Z3382,Z1132⟩⟩,⟨⟨(R u15 Z308 15),Z1381,(R u48 Z2330 48),Z3763⟩,⟨(R u15 Z531 15),(R Z1653 u95 95),Z2799,Z4030⟩,⟨Z960,(R u98 Z1937 98),Z3117,Z960⟩,⟨Z1187,Z2117,Z3488,Z1187⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1226,Z2174,Z3591⟩,⟨Z353,Z1424,(R u48 (R (R Z2458 u16 16) u47 47) 48),Z3854⟩,⟨Z651,Z1780,(R Z2911 u128 128),Z4108⟩,⟨(R u82 Z1012 82),(R (R Z2008 u111 111) u119 119),(R u125 Z3212 125),(R u82 Z1012 82)⟩⟩,⟨⟨(R u1 Z205 1),Z1277,Z2226,Z3644⟩,⟨(R u1 Z426 1),(R (R (R u29 Z1473 29) u31 31) u61 61),(R (R Z2646 u119 119) u123 123),Z3885⟩,⟨Z723,(R u98 Z1827 98),(R Z2962 u123 123),Z4130⟩,⟨(R u18 Z1095 18),Z2041,Z3319,(R u18 Z1095 18)⟩⟩,⟨⟨(R Z270 u2 2),(R u82 Z1329 82),Z2285,Z3724⟩,⟨(R (R Z507 u66 66) u76 76),Z1546,Z2691,Z3949⟩,⟨Z917,Z1893,(R Z3017 u114 114),Z4167⟩,⟨(R (R Z1154 u31 31) u55 55),(R Z2088 u33 33),Z3432,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨Z316,(R (R Z1392 u95 95) u123 123),(R u48 Z2341 48),Z3787⟩,⟨(R (R Z560 u76 76) u79 79),(R (R Z1657 u95 95) u128 128),Z2859,Z4040⟩,⟨(R Z964 u81 81),(R u98 Z1944 98),(R Z3121 u123 123),(R Z964 u81 81)⟩,⟨Z1197,(R u34 Z2131 34),Z3496,Z1197⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1231,(R (R Z2195 u47 47) u59 59),Z3614⟩,⟨Z399,Z1433,(R (R (R (R Z2537 u81 81) u97 97) u114 114) u117 117),Z3864⟩,⟨(R (R Z670 u79 79) u93 93),Z1791,(R (R Z2934 u59 59) u61 61),Z4112⟩,⟨(R (R Z1046 u17 17) u53 53),(R u48 Z2013 48),(R u63 Z3265 63),(R (R Z1046 u17 17) u53 53)⟩⟩,⟨⟨(R u1 Z212 1),(R u18 Z1293 18),Z2231,Z3670⟩,⟨(R u65 Z443 65),(R u29 Z1503 29),Z2654,Z3903⟩,⟨(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47),(R u98 Z1837 98),Z2969,Z4154⟩,⟨(R u82 Z1113 82),Z2053,Z3328,(R u82 Z1113 82)⟩⟩,⟨⟨Z281,Z1341,(R (R Z2302 u47 47) u61 61),Z3745⟩,⟨(R u15 (R u12 Z517 12) 15),(R Z1628 u31 31),Z2753,(R (R Z3956 u53 53) u117 117)⟩,⟨Z935,(R u34 Z1906 34),Z3091,Z935⟩,⟨(R Z1176 u95 95),Z2094,Z3456,(R Z1176 u95 95)⟩⟩,⟨⟨(R u15 Z320 15),Z1399,(R u48 Z2345 48),Z3813⟩,⟨(R (R u12 Z588 12) u16 16),(R u98 Z1739 98),(R Z2880 u55 55),Z4048⟩,⟨(R u18 Z972 18),Z1958,(R u127 (R u125 Z3162 125) 127),(R u18 Z972 18)⟩,⟨Z1210,(R u34 Z2137 34),Z3521,Z1210⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
