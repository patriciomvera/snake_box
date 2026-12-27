import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s2575820 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 1876070) (lf 155655) (lf 155655)) (lf 3288670247) (lf 15906480269) (lf 3277117)) (node (lf 43432789811215) (lf 35737416622121) (lf 139103053766861) (lf 9663873040)) (node (lf 10330428900450345598996) (lf 1515577) (lf 139104127639757) (lf 15369224222)) (node (lf 87971601793166) (lf 1441187618913452064) (lf 139104060407996) (lf 119859250413626))) (node (node (node (lf 4764917767) (lf 138554572243056) (lf 4764917767) (lf 4764917767)) (lf 58827026571307) (lf 62127843434513) (lf 3359055)) (node (lf 96217938911371) (lf 106114751766673) (lf 1089996469384528034) (lf 138548129792016)) (node (lf 85231410240267290920763402) (lf 1414163272303001626) (lf 131957100495022) (lf 13825761358)) (node (lf 53328528777241) (lf 1728707) (lf 3293449) (lf 12885737536))) (node (node (lf 1812062219) (lf 8633913991695749628042) (lf 16309182611) (lf 3490145)) (node (lf 6493974569610265067656) (lf 102816619585683) (lf 1908841) (lf 16107044888)) (node (lf 120409073868947) (lf 68723839311931) (lf 133605898215603) (lf 100067235512366)) (node (lf 352291) (lf 50033081294923) (lf 3440927) (lf 15705071722))) (node (node (lf 15944059559947) (lf 15906218125) (lf 120960977617050) (lf 3408241)) (node (lf 14161240211) (lf 12685090997) (lf 130307900137643) (lf 128653330300956)) (node (lf 103914654638229) (lf 139100906021037) (lf 16443580601) (lf 12214362166)) (node (lf 1876149) (lf 8634004080183119200394) (lf 3309867) (lf 14630518874)))) (node (node (node (node (lf 1204359) (lf 16241279077) (lf 1204359) (lf 1204359)) (lf 3825606697) (lf 1504246261309063182) (lf 3440961)) (node (lf 25840603750407) (lf 62126769446959) (lf 138553297944780) (lf 95667175669776)) (node (lf 17044376608787) (lf 11511025036863824265240) (lf 139104396091565) (lf 133051511095326)) (node (lf 18144022470681) (lf 869298094524989600) (lf 3227907) (lf 12483084346))) (node (node (lf 11208351879) (lf 90067113590792198824411146) (lf 101553310987325458780586000) (lf 3342673)) (node (lf 113810124955783) (lf 132504104607913) (lf 958565) (lf 11677319192)) (node (lf 102815008792731) (lf 103916399648923) (lf 1657386792527724592) (lf 1335392)) (node (lf 53328528744465) (lf 1876173) (lf 3522833) (lf 138551351017536))) (node (node (lf 5033385995) (lf 7315234859) (lf 1728711) (lf 3211625)) (node (lf 7674638256168252850312) (lf 6863008549520194945170) (lf 16175145129) (lf 10940022812)) (node (lf 8043618171440365453450) (lf 35738221977629) (lf 133605831098546) (lf 13087653934)) (node (lf 1466531) (lf 99739700883462732043010058) (lf 3178789) (lf 16241942642))) (node (node (lf 95117487743115) (lf 1360113478899417126) (lf 1810525) (lf 3539313)) (node (lf 46730922074131) (lf 1499191) (lf 1062978719843958954) (lf 10603487262)) (node (lf 8117288054694580748428) (lf 106115557073053) (lf 2072701) (lf 12214599734)) (node (lf 56628540203047) (lf 5436448843) (lf 3457327) (lf 128657491050586)))) (node (node (node (node (lf 1335435) (lf 15704342630) (lf 1335435) (lf 1335435)) (lf 15637749927) (lf 13893165199) (lf 3547567)) (node (lf 96216999387275) (lf 62126769446929) (lf 193520556802128) (lf 13087408144)) (node (lf 32437539397651) (lf 12953526455) (lf 8855504637150434525356) (lf 12215148598)) (node (lf 18144022437905) (lf 106115221553312) (lf 3350935) (lf 138550948364346))) (node (node (lf 13745036271623) (lf 96218878664843) (lf 131955422773452) (lf 3391835)) (node (lf 7600842263877932630150) (lf 1466419) (lf 2007269) (lf 548888)) (node (lf 102814874558603) (lf 103366643826858) (lf 16175145169) (lf 15704342563)) (node (lf 106113677910173) (lf 56630151012359) (lf 3522841) (lf 14631329882))) (node (node (lf 10403045515) (lf 11879686315) (lf 1558296054712647754) (lf 3457387)) (node (lf 3422740499) (lf 4094074931) (lf 59930564976683) (lf 105563585773596)) (node (lf 51131384569883) (lf 95509714816837451367415836) (lf 16443662517) (lf 15369355310)) (node (lf 10773348927599370633250) (lf 113813212455051) (lf 3309861) (lf 13825212494))) (node (node (lf 112711552868493) (lf 11879702699) (lf 53332555816989) (lf 3187075)) (node (lf 12080816274) (lf 3691307031) (lf 62129722712109) (lf 102265185058846)) (node (lf 1302559) (lf 139100905906333) (lf 1711436585662906428) (lf 128655075131446)) (node (lf 100617059377319) (lf 14832738507) (lf 3309875) (lf 827488)))) (node (node (node (node (lf 873787397950750854) (lf 131957099724906) (lf 873787397950750854) (lf 873787397950750854)) (lf 12416524425) (lf 53331750412361) (lf 3211591)) (node (lf 113809185431687) (lf 106114751783081) (lf 193520556703776) (lf 9664512016)) (node (lf 50029859659795) (lf 864792845495992488) (lf 1974447) (lf 12886237248)) (node (lf 53328528793617) (lf 680003) (lf 3547567) (lf 119859653066816))) (node (node (lf 9664798854) (lf 129205167055019) (lf 50033483997203) (lf 3318163)) (node (lf 1187857) (lf 102816619602099) (lf 6913024071) (lf 786456)) (node (lf 120407194820755) (lf 1548349) (lf 64329148424243) (lf 16241279011)) (node (lf 105563922088092) (lf 4899528713) (lf 3490077) (lf 1876163))) (node (node (lf 13624369291) (lf 12685025453) (lf 121510733439179) (lf 3244397)) (node (lf 5570453523) (lf 4094074901) (lf 1630362445917274154) (lf 119857237147676)) (node (lf 85837127663781805736280076) (lf 139101174472891) (lf 942183) (lf 133052584837166)) (node (lf 1482921) (lf 120410416439435) (lf 3309863) (lf 128656685744206))) (node (node (lf 1171471) (lf 792729753094504590) (lf 53332555767837) (lf 3416479)) (node (lf 30238650343447) (lf 12349530290) (lf 110016824868412175078228012) (lf 113260301500446)) (node (lf 1288047087694561294) (lf 9298023808193998979228) (lf 139104127525053) (lf 105565599039546)) (node (lf 819750800968704162) (lf 15906513101) (lf 3391803) (lf 16107044960))))) (node (node (node (node (node (lf 155659) (lf 15705350250) (lf 155659) (lf 155659)) (lf 3825541159) (lf 8707854109071898132620) (lf 3350935)) (node (lf 43433863553039) (lf 26941189333009) (lf 121510733389981) (lf 85771570872336)) (node (lf 10330428900450345598984) (lf 35737953558553) (lf 139104127639725) (lf 10604036126)) (node (lf 10738720910) (lf 1441187618913386528) (lf 3162371) (lf 12483035194))) (node (node (node (lf 9597689991) (lf 138554706460786) (lf 9597689991) (lf 9597689991)) (lf 58827831877675) (lf 62128917192781) (lf 3408207)) (node (lf 113810124955787) (lf 132504104607917) (lf 827491) (lf 10469212184)) (node (lf 85232590957988797898440714) (lf 1414163272302936090) (lf 1974385) (lf 14630469667)) (node (lf 53328528777233) (lf 1859779) (lf 3195149) (lf 128655746220096))) (node (node (lf 2885804043) (lf 1417261) (lf 133605361344659) (lf 3514795)) (node (lf 7674566190327676371080) (lf 133603213631667) (lf 62129454243913) (lf 16241279000)) (node (lf 120409073868939) (lf 68723570860085) (lf 134156727894226) (lf 102266258800686)) (node (lf 417827) (lf 58829979639883) (lf 3473695) (lf 16107044931))) (node (node (lf 24740957921293) (lf 8707709976289488486540) (lf 120960977551514) (lf 3457393)) (node (lf 14161436819) (lf 16443187381) (lf 15772442827) (lf 131951865233436)) (node (lf 103914654638221) (lf 139100906021021) (lf 2007225) (lf 13087719478)) (node (lf 1026919682631073954) (lf 8634058123378647646346) (lf 3359023) (lf 14630559834)))) (node (node (node (node (lf 1335431) (lf 16242221170) (lf 1335431) (lf 1335431)) (lf 11879653543) (lf 1504246261309030414) (lf 3473729)) (node (lf 43432789794823) (lf 62125695688721) (lf 121510666272924) (lf 100065222246416)) (node (lf 17044376608779) (lf 106115288719541) (lf 132507057627309) (lf 138549069316126)) (node (lf 18144022470673) (lf 106115490054320) (lf 3260675) (lf 128655343566906))) (node (node (lf 13355835527) (lf 90068884478223274941366282) (lf 132505178595533) (lf 3277139)) (node (lf 113811198697607) (lf 132503030800529) (lf 1876195) (lf 12214255640)) (node (lf 120407194837147) (lf 103916399583387) (lf 1657386792259289136) (lf 1335397)) (node (lf 53330676293657) (lf 15302492354) (lf 3277079) (lf 13825065027))) (node (node (lf 9597722763) (lf 4094042157) (lf 1720518) (lf 3309929)) (node (lf 7674638256168252833928) (lf 8929061900174174208146) (lf 131957033566376) (lf 95667980976156)) (node (lf 8043618172539877081226) (lf 68723839311925) (lf 2007157) (lf 113261375242286)) (node (lf 1859747) (lf 99740291179273090748661770) (lf 3195173) (lf 16912449603))) (node (node (lf 112709673787531) (lf 1360113478899417102) (lf 53332555817045) (lf 3342709)) (node (lf 29139004497941) (lf 3825655859) (lf 1941613) (lf 10940039198)) (node (lf 8117414157133615939732) (lf 139101174472877) (lf 68726792364093) (lf 12214640694)) (node (lf 56628003266567) (lf 6241755211) (lf 3506479) (lf 131956025983066)))) (node (node (node (node (lf 1597579) (lf 16107044966) (lf 1597579) (lf 1597579)) (lf 12416589993) (lf 936862535504150670) (lf 3178821)) (node (lf 113809185431691) (lf 106114751783085) (lf 1585320401323032608) (lf 113259361976336)) (node (lf 32437539397643) (lf 12416639145) (lf 9298240007367613317292) (lf 12482723875)) (node (lf 35736342749209) (lf 1597507) (lf 3416479) (lf 12885450816))) (node (node (lf 40133852274697) (lf 102815948431499) (lf 114912791199888) (lf 3473755)) (node (lf 7600842271574581174410) (lf 63225878437907) (lf 7047274595) (lf 1597464)) (node (lf 120407060603019) (lf 103366643826842) (lf 16175145137) (lf 15704809578)) (node (lf 106113677910161) (lf 12027628456416746422278) (lf 3244315) (lf 786499))) (node (node (lf 11476787339) (lf 12684992683) (lf 1558296054712647706) (lf 3506539)) (node (lf 5570224147) (lf 7852171315) (lf 58830516477995) (lf 10469531676)) (node (lf 51131384569877) (lf 106115557187765) (lf 139104664576181) (lf 11677777966)) (node (lf 1384611) (lf 129207314784459) (lf 3326245) (lf 13825253454))) (node (node (lf 112711552966797) (lf 11879702695) (lf 68725718605909) (lf 3219847)) (node (lf 12080873621) (lf 11437233557518980268054) (lf 68726792478765) (lf 105563719991326)) (node (lf 17044242358287) (lf 7084401006900703232156) (lf 1711436585126035516) (lf 131953610063926)) (node (lf 96218610196615) (lf 15906480331) (lf 3359031) (lf 1876064)))) (node (node (node (node (lf 1105927) (lf 133056611369066) (lf 1105927) (lf 1105927)) (lf 15637749897) (lf 62127843434569) (lf 3375433)) (node (lf 96217938927759) (lf 97318524493969) (lf 1859683) (lf 128652524994576)) (node (lf 32437673615371) (lf 1531963) (lf 1925327) (lf 1335363)) (node (lf 53330676293663) (lf 811075) (lf 3383707) (lf 12885688384))) (node (node (lf 11275411590) (lf 129205167022219) (lf 12470512450370236071954) (lf 3375457)) (node (lf 26939175854093) (lf 100617462112403) (lf 6913024039) (lf 1875992)) (node (lf 102815008776331) (lf 35738222026805) (lf 7718330451) (lf 16241680498)) (node (lf 105563922088080) (lf 7047094345) (lf 3522845) (lf 835651))) (node (node (lf 13624500363) (lf 15906250925) (lf 121510733439131) (lf 3342701)) (node (lf 12013707411) (lf 12416622771) (lf 1630361895557480490) (lf 10469769244)) (node (lf 103914654638235) (lf 103916399665309) (lf 942135) (lf 138550143057966)) (node (lf 1876137) (lf 129207314768011) (lf 3326247) (lf 131955220676686))) (node (node (lf 25839664226315) (lf 1450033) (lf 68725987057741) (lf 3506557)) (node (lf 10256632912558071889926) (lf 101167352135846) (lf 110016824881924623227781164) (lf 119857371365406)) (node (lf 88521357615247) (lf 1581121) (lf 139104597410012) (lf 12482797626)) (node (lf 783718705347707014) (lf 14027432077) (lf 3473723) (lf 16241279072))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 16107044965) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 2751782921) (lf 1695823) (lf 3375425)) (node (lf 25840603750411) (lf 62125695688745) (lf 139103053766813) (lf 86871082516496)) (node (lf 10330428900450345582600) (lf 35737953542169) (lf 130307900154029) (lf 128653464518686)) (node (lf 10671571086) (lf 1441187618644951072) (lf 3187075) (lf 12483076154))) (node (node (lf 11208302727) (lf 58827831894059) (lf 62128917192777) (lf 3457359)) (node (lf 113811198697611) (lf 132503030833297) (lf 860261) (lf 10603446296)) (node (lf 87421711769747) (lf 1414162721943142426) (lf 1657386792527921232) (lf 14631067738)) (node (lf 53330676293661) (lf 11953940565911115726914) (lf 3375377) (lf 131954281152576))) (node (node (lf 5033287691) (lf 3288703019) (lf 1089990970752647314) (lf 3539297)) (node (lf 7674638247921714299016) (lf 133602945163411) (lf 62129454243881) (lf 16912449560)) (node (lf 6862900449933387776138) (lf 68723570860077) (lf 134156727894194) (lf 105564793733166)) (node (lf 1368227) (lf 50033081278475) (lf 3490079) (lf 16107724912))) (node (node (lf 9887797121271134789642) (lf 1433647) (lf 990912328639266970) (lf 3482023)) (node (lf 945853788618653843) (lf 12685058197) (lf 15772442795) (lf 133051376877596)) (node (lf 121508719763613) (lf 106115557138589) (lf 1908921) (lf 113261912113206)) (node (lf 1368103) (lf 8634058124478159274122) (lf 3408175) (lf 15369715802)))) (node (node (node (node (lf 1597575) (lf 16912449637) (lf 1597575) (lf 1597575)) (lf 12416524455) (lf 1504245711217672206) (lf 3506497)) (node (lf 43433863667727) (lf 62126769446957) (lf 138553297944732) (lf 102264245534736)) (node (lf 32437673631771) (lf 12416639157) (lf 139104127393965) (lf 11678277678)) (node (lf 35736342749213) (lf 106115490054304) (lf 3293443) (lf 131953878499386))) (node (node (lf 13356032135) (lf 90068884532266470469812234) (lf 114912858316945) (lf 3342675)) (node (lf 113811198828687) (lf 132504104607889) (lf 1908965) (lf 12482723864)) (node (lf 102814874558611) (lf 102816351084699) (lf 16175177961) (lf 835619)) (node (lf 53330676293649) (lf 1630279) (lf 3375385) (lf 13826023502))) (node (node (lf 10403029131) (lf 7315267629) (lf 1794139) (lf 3359083)) (node (lf 1812111379) (lf 1482805) (lf 1925227) (lf 100066027552796)) (node (lf 1286173) (lf 68723839311917) (lf 13724904574675183108148) (lf 119858445107246)) (node (lf 368681) (lf 99740291233316286277107722) (lf 3227941) (lf 16913031292))) (node (node (lf 95118293082253) (lf 1360113478899384334) (lf 53332555817037) (lf 3252619)) (node (lf 46731190542357) (lf 3825655847) (lf 68727060930667) (lf 95668115193886)) (node (lf 8117414155484147122316) (lf 139101174472861) (lf 1711436585663037532) (lf 15369420854)) (node (lf 88858040197222780681601030) (lf 7315529805) (lf 3522863) (lf 133055537627226)))) (node (node (node (node (lf 1335443) (lf 16241279078) (lf 1335443) (lf 1335443)) (lf 11879653513) (lf 1712209) (lf 3227973)) (node (lf 87420906365063) (lf 97318524526737) (lf 193520556802080) (lf 119856431841296)) (node (lf 50031738724379) (lf 12953526453) (lf 1974507) (lf 12483584058)) (node (lf 53328528793625) (lf 581699) (lf 3482023) (lf 13087801408))) (node (node (lf 9740205152083120300038) (lf 129205167038635) (lf 131955422773392) (lf 3490139)) (node (lf 7600842271574581174406) (lf 92487031301390908245950482) (lf 7047274567) (lf 13825064984)) (node (lf 120409073885339) (lf 103366643761306) (lf 1085497268139327664) (lf 16107044899)) (node (lf 106113677893777) (lf 13893165191) (lf 3277083) (lf 1597536))) (node (node (lf 13624270987) (lf 11611234445) (lf 1558296054712582170) (lf 3539307)) (node (lf 3422773267) (lf 4094107701) (lf 1630362445917470794) (lf 13087506460)) (node (lf 85835946946058649289785356) (lf 106115557187757) (lf 16980549813) (lf 128654538260526)) (node (lf 1417379) (lf 120410282221707) (lf 3162407) (lf 15369617486))) (node (node (lf 774704907479523466) (lf 11745452199) (lf 68725718605853) (lf 3375485)) (node (lf 17044108140563) (lf 101717107957927) (lf 68727060930605) (lf 10603749406)) (node (lf 1288047087694594070) (lf 9298023808194401697964) (lf 139104664527037) (lf 133053121708086)) (node (lf 100616656707719) (lf 13758980237) (lf 3211577) (lf 835680)))) (node (node (node (node (lf 2617368583) (lf 138554169589866) (lf 2617368583) (lf 2617368583)) (lf 8560118009301034123400) (lf 62128917192783) (lf 3162443)) (node (lf 113810124972175) (lf 106114751783057) (lf 63229100089443) (lf 131951059927056)) (node (lf 50029859659787) (lf 33539064422427) (lf 1925295) (lf 1597603)) (node (lf 18143888220177) (lf 1630403) (lf 3178761) (lf 12885729344))) (node (node (lf 11275468937) (lf 8633913991695816810658) (lf 16309248211) (lf 3408225)) (node (lf 82209907429036952849072140) (lf 133602945179827) (lf 6912794663) (lf 835608)) (node (lf 120407194820747) (lf 35738222026797) (lf 7718199347) (lf 16912449571)) (node (lf 105563922071696) (lf 12101532530700077023240) (lf 3359007) (lf 1597542))) (node (node (lf 7453250302387237781643) (lf 12684992653) (lf 121510733373595) (lf 3285391)) (node (lf 14161191059) (lf 12685058227) (lf 15906726115) (lf 15369207836)) (node (lf 121506840682651) (lf 139100906021045) (lf 843831) (lf 102266795671606)) (node (lf 1482925) (lf 8634058124478226456770) (lf 3162411) (lf 133054732320846))) (node (node (lf 43431850270727) (lf 35737416622125) (lf 53332555702301) (lf 3539325)) (node (lf 31337759285257) (lf 12349530278) (lf 139104396091627) (lf 10603986974)) (node (lf 87971601793166) (lf 35738221944865) (lf 139104597409980) (lf 13087752250)) (node (lf 819750800901554310) (lf 15906611405) (lf 3506491) (lf 16912449632))))) (node (node (node (node (node (lf 1138823) (lf 16108003440) (lf 1138823) (lf 1138823)) (lf 7046766631) (lf 1504246261309063238) (lf 3408193)) (node (lf 43432789794827) (lf 35737416622097) (lf 139103053652125) (lf 10939924496)) (node (lf 1269787) (lf 35737953443865) (lf 139104396091597) (lf 131951999451166)) (node (lf 1318945) (lf 106115557171377) (lf 3195139) (lf 15369453626))) (node (node (lf 13355786375) (lf 58827026554891) (lf 62128917192721) (lf 3490127)) (node (lf 96217938911367) (lf 106114751733905) (lf 893029) (lf 1335320)) (node (lf 87421711769739) (lf 103916399648939) (lf 1657386792527921200) (lf 786467)) (node (lf 35736342700049) (lf 1679555) (lf 3490065) (lf 133053792796736))) (node (node (lf 2885902347) (lf 4094009387) (lf 7852433491) (lf 3359079)) (node (lf 7674638256168252850316) (lf 133603213598867) (lf 13282128667113555558440) (lf 86871887822876)) (node (lf 8043492070650799079562) (lf 68723570860061) (lf 134156727763122) (lf 11677491246)) (node (lf 1400995) (lf 58829979607051) (lf 3522847) (lf 16241279043))) (node (node (lf 86321394720907) (lf 26941189349391) (lf 120410617757850) (lf 3506545)) (node (lf 15944596496403) (lf 16443220149) (lf 15772246187) (lf 138548935098396)) (node (lf 6936696433977169445004) (lf 139101174472885) (lf 16376463544) (lf 119858981978166)) (node (lf 56628003282983) (lf 1679437) (lf 3440943) (lf 14630568026)))) (node (node (node (node (lf 1204363) (lf 16913309820) (lf 1204363) (lf 1204363)) (lf 11342766217) (lf 113813078204559) (lf 3522881)) (node (lf 87420906365067) (lf 62126769446953) (lf 138553297830044) (lf 105562780467216)) (node (lf 50029859676187) (lf 106115288719529) (lf 9298240007368016167084) (lf 12214255651)) (node (lf 53328528793629) (lf 106115489988768) (lf 3326211) (lf 133053390143546))) (node (node (lf 891803995215036551) (lf 102816082665643) (lf 132505178579089) (lf 3359067)) (node (lf 7600770206283894702214) (lf 8855234388183685070992) (lf 1941733) (lf 12885426200)) (node (lf 120407060603027) (lf 846779546229620890) (lf 16175177905) (lf 1335398)) (node (lf 88521357631633) (lf 56630151028807) (lf 3424537) (lf 14630469699))) (node (node (lf 11476770955) (lf 7315365933) (lf 51133398212635) (lf 3391851)) (node (lf 1812127763) (lf 3825639475) (lf 59930565173291) (lf 102265050841116)) (node (lf 51129237069837) (lf 68723839311901) (lf 16980549875) (lf 11677728814)) (node (lf 434217) (lf 120410416455883) (lf 3260709) (lf 119860592590926))) (node (node (lf 112710479126669) (lf 1360112928808026126) (lf 68725987057755) (lf 3449251)) (node (lf 46732801155093) (lf 3825655831) (lf 62129722712141) (lf 100066161770526)) (node (lf 8117414157133615890572) (lf 139100905971869) (lf 1711436585663037500) (lf 12214648886)) (node (lf 88859811120682653817520134) (lf 14027432139) (lf 3162419) (lf 138553095848026)))) (node (node (node (node (lf 1597587) (lf 16912449638) (lf 1597587) (lf 1597587)) (lf 15637815465) (lf 53331750412365) (lf 3342661)) (node (lf 96216999387271) (lf 132503030849709) (lf 1585320401323032608) (lf 9664462864)) (node (lf 32437673615379) (lf 12953526441) (lf 1974479) (lf 12885426211)) (node (lf 35736342749201) (lf 614467) (lf 3514795) (lf 113262583201856))) (node (node (lf 92918464454791) (lf 102816082649227) (lf 1728595) (lf 3539291)) (node (lf 7600842271574514024582) (lf 92487031319405306755432466) (lf 7047274535) (lf 14630469656)) (node (lf 102815008776339) (lf 102816283967642) (lf 1990771) (lf 16107462768)) (node (lf 88521290514576) (lf 113263053914246) (lf 3375389) (lf 1597541))) (node (node (lf 11476885643) (lf 15906218155) (lf 1558295504352788506) (lf 3178861)) (node (lf 5570256915) (lf 7852204085) (lf 1630362445917470762) (lf 113260167282716)) (node (lf 85837127663781805736280084) (lf 106115557187741) (lf 1135041812513980596) (lf 131953073193006)) (node (lf 1417385) (lf 129206375243915) (lf 3211559) (lf 13825261646))) (node (node (lf 918828891648401546) (lf 11745419407) (lf 68725987057749) (lf 3391869)) (node (lf 17044108140551) (lf 101167352135846) (lf 110016382146554406048989228) (lf 13087522846)) (node (lf 1288047087694594062) (lf 9298010295745849426076) (lf 139104664395965) (lf 138550679928886)) (node (lf 100617059360903) (lf 14832771277) (lf 3359035) (lf 15704342624)))) (node (node (node (node (lf 2617434119) (lf 133057014022256) (lf 2617434119) (lf 2617434119)) (lf 1400875) (lf 53331750412305) (lf 3342667)) (node (lf 113811198713999) (lf 132504104607919) (lf 1053967672365564066) (lf 133050571571216)) (node (lf 50031738740763) (lf 1414163272303001642) (lf 1695919) (lf 13825064995)) (node (lf 35736342732825) (lf 1663171) (lf 3211529) (lf 15369502784))) (node (node (lf 1138699) (lf 8633859947400709554314) (lf 14698569875) (lf 3473761)) (node (lf 82209907429036952849072136) (lf 133603213615283) (lf 13208337187768711561254) (lf 15704342552)) (node (lf 120409073901723) (lf 35738222026781) (lf 134706483585203) (lf 16912769148)) (node (lf 319523) (lf 1663051) (lf 3408159) (lf 15704342595))) (node (node (lf 1155085) (lf 15906349229) (lf 120960977617098) (lf 3375473)) (node (lf 12013756563) (lf 16443154611) (lf 15906726059) (lf 10469818396)) (node (lf 121508719730843) (lf 103916399599773) (lf 2007273) (lf 105565330604086)) (node (lf 1876141) (lf 8043708269824413548682) (lf 3244331) (lf 138552290541646))) (node (node (lf 25840603766799) (lf 26941189365777) (lf 68725987057693) (lf 3383707)) (node (lf 10330320810210796666888) (lf 12282380454) (lf 132507057873101) (lf 10604027934)) (node (lf 10738720922) (lf 1441187618913452080) (lf 139104597278908) (lf 113262180548666)) (node (lf 1384489) (lf 14832738445) (lf 3522875) (lf 835685))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x209634b828b0e9d 0x1d1227cc4a709f1 0x1a3a413c28b0522 0x209e41386890512) (w 0x191a414c41d080d 0x19fc2de46478cfe 0x5d4415c6050b7b 0x20be33f8604905b)) (q (w 0x5d2418c82b0705 0x16643074833823e 0xe142cb860c8c1f 0x47c3c148358b8a) (w 0x20e633f85e2906f 0x20ee3f3811f0f11 0x5e441ec5bd0c75 0x17de33f85f6907f))) (q (q (w 0x210640984270d31 0x210e38384270d09 0x178a422c20d05f1 0xc0417c45e3905e) (w 0x212621e845e908f 0x197a425c3ef0755 0x10b41d5484d8cfe 0x214606f8548909f)) (q (w 0x169a2e3c5990b8d 0x87c19a45a78c86 0x215641c865e90a7 0x1b8a42bc2890709) (w 0x170a42cc7eb08e2 0xbfa42dc5e90cca 0x6a424c485d83ca 0x47c0bb485f884e)))) (q (q (q (w 0x9aa431c19b10c3 0x65c34b4865844a 0xb1c00c41978336 0x19c42f748678392) (w 0xad60e882b50b92 0x5da2f7c0250075 0x3e40bc486990b6 0xb6c164486b832a)) (q (w 0x94c12b857c90db 0x21c62fb860490df 0x18f2439c54f0a8d 0x190243ac6770cf2) (w 0x21e630688778c86 0x1994312487b892e 0x17ac32186268c4b 0x21f6136840b0c4f))) (q (q (w 0x181a43fc83d092d 0x18ba440c6770cf2 0x221631d88838cfe 0x17e2443c5970bf9) (w 0x222e2df88898cf2 0x62443c8870c69 0x19d2392c7b10e4a 0x1f3400c488d9106)) (q (w 0x1c6400c488f8e7e 0x1ed400c47198f2a 0x1c5400c47298e52 0x9641bb47158efa) (w 0x118a448c38d0722 0xe0a449c481079e 0x16542f4489590f2 0x225e305826d0bd3))))) (q (q (q (q (w 0x226600980170289 0x226e1cf83a108bd 0xc822f9c67f0be5 0x12c42bd489d8562) (w 0x1c4400c489f895e 0x16642f647118ec6 0x2286149838e8bdb 0x19da451c4810755)) (q (w 0x165c2e248a58cf2 0x171605181808b2f 0xe92453c29303c5 0x12c42be48a98c26) (w 0x1cfc0f148ab895e 0x16442e9473f901e 0x4dc0bf459183a2 0x229e14c88a68ba7))) (q (q (w 0x12ac456c4b10a89 0x9b441c863a915f 0x7140e482fe9163 0x4ec09b87249167) (w 0x2840c248b5827e 0xe741d0844a916f 0x22ee05681849173 0xe0a45ec54f0a89)) (q (w 0x19fc31048bf912e 0x102c461c63b1183 0x231e33c8630918b 0x102c464c6250b85) (w 0x2336151838e9197 0x233e0e281c905ed 0x229c13982dd05ed 0xf6422f48a7919e)))) (q (q (q (w 0xd0419f86e6919f 0x1e2419f86de91a3 0x1b9419f878e91a7 0x235e41a817891ab) (w 0x236638687490031 0x22ce45c88b30031 0x1c863d687210031 0x236e25584b10a85)) (q (w 0x2376136885b02f1 0x237e243837102d9 0x1b7a0fdc1c503f5 0x23863c48703021a) (w 0x238e1a982b90661 0x239625684b10acd 0x198a473c2c105f1 0x11d43f048e98b2a))) (q (q (w 0x1932475c6db0ffa 0x894191467f8cfe 0xa1c1c248ed868e 0x23c644b838491df) (w 0x135c293884d0c99 0x23d6417864c91e7 0xe020fcc20d03f1 0xcca47bc5711102)) (q (w 0xc8247cc2db05c2 0x160a47dc38110e2 0x142e488fd8ce2 0x88411388ff83a2) (w 0x22d404a86949203 0x89413748b5827e 0x9ac2f183829207 0x16142c180048bc7)))))) (q (q (q (q (q (w 0x161632684d88b07 0x1612326c8a50cc1 0x19e42f245858b36 0xc8a482c5f90cc3) (w 0xddc1c5487190e2 0x764484c2a9120f 0x6c41c6490b83ae 0x16662cc85fe921b)) (q (w 0x12860e584ab0941 0x60a2ffc5f70ce9 0x2134310490f8152 0x198c2ca860a8c43) (w 0x198e451845e8b2b 0x17ec328c6650ca1 0x193a332c4d90646 0xc3c1c5484d8cf2))) (q (q (w 0xce42fc83229223 0x166418f45938b26 0x215642a826a8bf3 0x119a327c6610c9d) (w 0x1872330c39f0742 0xf24309861d8ce2 0x2b446c43c9874a 0xa1c34e49138152)) (q (w 0x99414489158eae 0x24564138914922f 0x119a48cc4ed0ae5 0x13b4294491b887a) (w 0x211642281fa923b 0x112a48fc3470da1 0xfdc1d54921805a 0x24961e783aa9247)))) (q (q (q (w 0xdca493c1390309 0xed4225492984b2 0x24b611287789257 0xbfa497c20d03f5) (w 0x1a9c00c4931908a 0xb841c746a78d66 0x19d42b946b38722 0x23f4309459b8b36)) (q (w 0xcc01883a5000a 0x40408180ed01ce 0xb741c64103833a 0x127a309c86d0592) (w 0x74c00c48fd8a3a 0x24ce047818083a7 0x159a49ac2c305fd 0xb0c19b49378982))) (q (q (w 0x24ee1aa83349273 0x24f61c882590719 0x125224fc4ab093d 0x109c24c4895912a) (w 0x250621e8460927f 0x118a4a1c6430ccd 0x1d6a4a2c48107a6 0xffc06249478afe)) (q (w 0x20f424a494987ee 0x119c1f884609297 0x253e1618548929b 0x5da4a8c6790b7d) (w 0x1641f049539116 0xe024aac46108be 0x166c3174957869e 0x230c248459b88a2))))) (q (q (q (q (w 0x13524acc41d0812 0x9c01d495b89da 0x18c64a8863092bb 0x25461e1810f08a9) (w 0x5dc41ec83d0931 0x2586040841f12bf 0x32c06380230075 0x2596237845492c7)) (q (w 0x114c4b3c8850929 0x250e4a1864092d3 0x14924b5c2c30a89 0x1d324b6c4c3084a) (w 0x230c203496f887a 0x20f40ba49718932 0x25ce20e8524907b 0x25d63a0855d0ea5))) (q (q (w 0x12524bbc20b03f5 0xd8c36549798c7a 0x251c23784710eb6 0xe924a3c46908de) (w 0x28c0c246178c2e 0x25f6440857292f7 0x159a4bfc8750ad9 0x8ec43349818992)) (q (w 0x191430789569307 0x261e1a08744930b 0x12424c4c3470641 0xe2a4c5c5251286) (w 0x1074248498d8552 0x19e431e851b0e96 0x150c2a5856d0cee 0xb417e498f8eb6)))) (q (q (q (w 0x13ac26e898e9323 0x1d6c23784ff0eae 0x1d443a483ab0a02 0x264e20e8528931f) (w 0xc4c2b384c11315 0x263e4c7874e932b 0xfcc4c7845f0e99 0x1d443a483ab07fa)) (q (w 0xaf44ca81e2931f 0x18f424849958a7e 0x15b433bc6770cf2 0x10744ca85450a96) (w 0x1c3426e851b0e96 0x1d5c4c784eb0ea2 0x1c3644284968cf3 0x1d6c237867912e9))) (q (q (w 0x1d441d585010a0a 0xeaa33cc74f0e92 0x1d243a8867909fe 0x151227fc98f12de) (w 0xe9233cc551057a 0xc4417e43a58c2a 0xedc01687450c2b 0xb0c3a1844b0682)) (q (w 0xedc22549758e92 0x25d41c0498f8e92 0x124432086430c1a 0x25d635481ab08de) (w 0x190c19c860d0701 0x12643ad86410afa 0xc443a281ab12ea 0xbf417f83010ac6))))))) (q (q (q (q (q (q (w 0x15743a0898f1242 0x1074354875309fe 0x25d628d87570e96 0x1d124cac54f0af5) (w 0xbf4180831112ae 0x15743a0898f1242 0x183435481a10ea6 0x107424886410c86)) (q (w 0x1b2c3ad851b0e96 0x117c23484831146 0xeac4ba874d07a6 0x1d3c3ab87510e92) (w 0x25d62b182f88c83 0x132a4c7c11f0649 0xaf42a349978422 0x265c17e49998aa2))) (q (q (w 0x267608f84549337 0xbf24cfc3d308bd 0x145432049a19242 0x102446184968c83) (w 0x107c0cc80811347 0x23164628498934b 0x119a31ac6430c69 0x20bc31749a78286)) (q (w 0x1252417c3810c5f 0x15ec3ad4985930a 0x15c24d4c46908de 0x1440c149ab8bfe) (w 0x61437649ad82fe 0x26c60408176935f 0x5da4d9c3030709 0x1282465c0811196)))) (q (q (q (w 0x83c2f744a18746 0x127e0e5849e8bdf 0x7f2165c1c90595 0x12c42ab41fd838a) (w 0x11161d084448aaf 0x8fa11ec1c70479 0xe7c1ef423f838e 0xe761ce83b687bf)) (q (w 0x902164c1c90591 0xe7c1f14241838e 0xf8e2578510876f 0xf721f0c39f07c1) (w 0xe7c1f243dd873e 0x14461cf884a87cb 0x144a265c4ad0995 0x12bc2874513895e))) (q (q (w 0x212e0e4886c8a1f 0x244a436c37b1229 0x7140fc49138146 0x23f60e588fc83f3) (w 0xf32115c1c10455 0xe5c1e543cd872e 0x8b60e0822c8797 0x1532263c4a5098d)) (q (w 0x70c15b454d8952 0x7b60df81ec856f 0x13da27dc4a709f5 0xe6421d44f7894e) (w 0x8a60e082288877 0xeca0f7c1bf03dd 0x1cc46f43b3872a 0x184e0e4861291bf))))) (q (q (q (q (w 0x240215ac1c30569 0x163400249018382 0x163e2c780048b1b 0x122c3c5870009) (w 0x162c00245898b12 0x162e2e481d0800b 0x7422e4c5cb03a1 0x173c0e845cb8b9a)) (q (w 0x7462e881d08b9b 0x16ba1dec61b0779 0x190c2dc45af8cde 0x16a630885a88b73) (w 0x16ea2d8c6110b61 0x19c42ea45bb8c22 0x174633885dc8b9f 0x161a2d1c6730b45))) (q (q (w 0x19cc2e445878ce6 0x162633685888b93 0xe922e5c66d0b95 0x197400243a58cda) (w 0x173632e85cc800b 0x16322d0c6390b41 0x180c2ed458d8c72 0x163e301858e8bab)) (q (w 0x620e2c1c50031 0x71c00c41cb8396 0x7260e48018838f 0x620eac1d50031) (w 0x1cac00c45db8e36 0x180e37580188bbb 0x62308c72f0031 0x1cdc00c461b8e76)))) (q (q (q (w 0x190e36480188c73 0x6232ec7330031 0x2c0f140198d0e 0x4600881e28017) (w 0x78a00ac01503c5 0xe8c24f41e38e3a 0x19be25588fc8cdb 0x176a0e5c3a30395)) (q (w 0x1edc2ee45db8726 0x78e3dc81e28bbb 0x1842301c6f70c05 0x1f2430d46118f7a) (w 0x18e63e286388c37 0x1972321c6d50c85 0x1a4400c465d8f82 0xe1e1c388a68033))) (q (q (w 0x188a338c19912c1 0x4544c44673918e 0x1a462ff856e8d0f 0xbfa364c02503f5) (w 0x2c0e446d58052 0x45436546eb8022 0x1c7602b823e8e37 0x8fa395c0091261)) (q (w 0x1cbe19b833304a6 0x1362399c00f01c2 0x16542944737863a 0x1ede31881768e77) (w 0x5da3dcc1e505f9 0x232620688a79192 0x115a47ec1070301 0xd342c849158c62)))))) (q (q (q (q (q (w 0x15cc446845492c3 0x26261a38475022a 0x25424dac369071d 0x23a429449b788ea) (w 0x26ee24d85489373 0xc8a39dc73b0705 0x2c46c495392a6 0x151a4dec011002a)) (q (w 0x270615889bf886e 0x204453c8a70811 0x271600481489387 0x271e0408421114d) (w 0x26ee15884371375 0x211a4e4c2c505f1 0xd642c049cb8562 0x9ec19c838e939b))) (q (q (w 0x13b41e1859a939f 0xc5418b89bc8b37 0x18c422949d18ea2 0x1494310840693a7) (w 0x1d642ac87528c43 0x275e1b1857e93ab 0x60a4ecc2b105f1 0x96415749db812a)) (q (w 0x14924eec391071a 0x41c23149df89da 0xefc22f49e1877e 0xe142ca852a93c7) (w 0x43c23a845293cb 0x1cae071872a93cf 0x112a4f4c27b071d 0x92427d49eb8056)))) (q (q (q (w 0x1d444de424989aa 0x27b61e18450937b 0x121c1d549ef886e 0x27ce21b845093e3) (w 0xe024fac5910cb5 0x13b42b649f78356 0x13de32c84f693f3 0xe3a4fdc43708a5)) (q (w 0x1b2c1b689fd855a 0x6a40d087450d12 0x10ea4ffc1870356 0x154c2a24a018c56) (w 0x28161f983e09407 0x102c20380450799 0x281e43a8494808b 0x21e424a4a098ae2))) (q (q (w 0x50c1ed84629417 0xcdc1b0823e941b 0x28461ac8334941f 0xcda509c87f02e9) (w 0x4c419a4a1590ce 0xbe250cc23b142f 0x38c3994a1b81be 0xd5411a83348e67)) (q (w 0x16fc46389e6943b 0x288616182f6943f 0x19aa4e9c9d302e9 0x120c1d5466b8b22) (w 0x28962a585669447 0x8ae2e585df0455 0x289e0c3817f0dd9 0x15ca514c3110715))))) (q (q (q (q (w 0x11fc1a3849710ea 0x28b6283857a9457 0xbfc17e82db0595 0x28c61a08380945f) (w 0xe0a519c12f08c1 0x278c4b84a358682 0x159a4f1c3ad0892 0x160251bc555061a)) (q (w 0x13a251cc50306c2 0x251428085810656 0xb0417f494587a6 0x28f61b885809477) (w 0x26f251fc67f12b5 0x2252520c36f06e2 0x221422a4a438682 0x1d0428a899a948b))) (q (q (w 0x15943a887530aba 0x25d64ba8544948f 0x1d0c1888987063d 0xac429f82c30ace) (w 0x13fc274821f12ea 0xa44d749878c82 0x1d0c18981fb023e 0x150449c82f905fe)) (q (w 0xefc083898709ca 0x1664441845108a6 0x107424886450c76 0x15743a085150eae) (w 0x291c3a98641086e 0x19044b7846f13aa 0x110c2a4496f93aa 0x1d3c4b7875a930f)))) (q (q (q (w 0x1d0c38d896892df 0x10dc1b081ab090e 0x1d144ca857d1352 0x140432086a9137a) (w 0xeac51b83130622 0x159c3a9855d0e82 0x153c3a88749148e 0x228c4ca46418e9e)) (q (w 0x1d343a8874909fe 0x13fe4ea896f0c82 0x190620e84ed1315 0x61c03989630d11) (w 0x124424a86cb083e 0x231c2cc863d0d0e 0x11443a189bd0c6e 0x10dc15882c3057a))) (q (q (w 0x14cc29885430a8a 0x1d4c2ae849f0e82 0x27543a887490756 0x1d5c264855f0786) (w 0x1d5423784c10c82 0x12cc51f863a80e7 0x190620e86410922 0x15c425c831d09b5)) (q (w 0x19fc452840708aa 0x18ec31e88c11106 0x1c6e23783c30922 0x1d0c0d58341105d) (w 0x10dc161874508a2 0x150c2a283010622 0x1d1623789d50ace 0x142e28582a50a69)))))))) (q (q (q (q (q (q (q (w 0x1254083811f144d 0x19ec441887708aa 0x14d4275856d0cea 0x1a2428589bd0556) (w 0x1d5c38d8415083e 0x19061e1846f0c82 0x1d0c38dc2c305f1 0x152c2a885630c82)) (q (w 0x1d441d589d50e8a 0x1d4c2ae87410e92 0x1d2424f83c30d52 0x1d3c3ad80730eaa) (w 0x2904365407389fe 0x190623484710afe 0x148446389ff12f1 0x14823a2c43708a2))) (q (q (w 0x150c3a289a90a0e 0xf0c2028749093e 0x21e424c47458eaa 0xeac3a286a8905f) (w 0x27542a787510e92 0x1ce27f874f00e6 0x150a3a2c943092d 0x1d242af896f893e)) (q (w 0x15b42a5896e9317 0x13b4248863d114a 0x3e40ba49a9883a 0x27fe1d6844a935f) (w 0x124431d88c1080e 0x117a513c9d5087a 0x26f251fc3fd07e6 0x14d434482ab0a16)))) (q (q (q (w 0x15b2520c415083e 0x1664452832509a2 0x124451386450c7a 0xac416187431482) (w 0x127c2ae85490e82 0x25bc2a585510ea6 0x1d544c589a90eae 0xeac51f894d020e)) (q (w 0x275421e87490ea2 0x289e24089949353 0xeac51f89a90eb6 0x27543a88749087a) (w 0x1cc3a684ff0e9e 0x278e4f1844a9353 0x1d5c4b785511481 0x6544c589e3083a))) (q (q (w 0x28fc354812b0dda 0x1d2421e83ab08c2 0x21dc329496f8ea2 0x11fc4b786ca9317) (w 0x13fc3a789d50eb6 0x26a423480730e9a 0x10f451f83aa89ff 0x11a427f899512df)) (q (w 0x1d343a887491352 0xcca039c9d500e6 0x10744ef44ff8586 0xeac4b78a269353) (w 0x15f41b1848a92df 0x15f24efc54f132a 0xd541c549e38a12 0x2740d78180944f))))) (q (q (q (q (w 0x290610b84ca947f 0x1a24523c09d0305 0x61c0ca81a90dda 0x292604e81808d13) (w 0xf2e454861d0795 0x15f2525c4c903f5 0x250c2944a4d8a06 0x29465118462949f)) (q (w 0x294e146828f0b21 0x1d2a52ac2cf0569 0x149a52bc0730a36 0x159c1c584c104f6) (w 0x1bb4489818494b3 0x25a408386ed823e 0x1104161874d0e86 0x15143a08437087a))) (q (q (w 0x1d4c24f855d0a86 0x22942b6854b0e92 0x1d2c3aa84ed0c7a 0xe323aac75b00e6) (w 0x1a2435449138622 0x1cc3a587550d13 0x1cc344874a8d53 0x1d3c52b86a9092a)) (q (w 0x1d0a354c75713aa 0x41c3a082c30dda 0x11043a684530aba 0x150c2a28437087a) (w 0x18ec4418753093e 0x153c039874b0e92 0x1aa64ea86a914ae 0x1d2c35486890929)))) (q (q (q (w 0xeaa344c74f00e6 0x19ac2a646a987e2 0xb0c42289348a9b 0x1cc28b874a8cd7) (w 0x10ac1d546898d12 0x1bb616e82c88857 0x12623a1c2b10a89 0x2362292c5251286)) (q (w 0x233c230812f1256 0x11fc3658469087a 0x1d344ea80730e96 0x1d3c344875b08de) (w 0x1d562218a32825f 0xb24189899b0acd 0x150c2a2836f0882 0x1d442bf8641128e))) (q (q (w 0x1b2c09789d508d2 0x127c3a7868908e2 0x153c097449f8e92 0x146c28b849f13aa) (w 0x1ce3a680730e96 0x27543a8874912dd 0x14aa039c073025e 0x109c49f812f9286)) (q (w 0x19064338332893f 0xbda344c8870645 0x141c1d546cb8562 0x26f42aa85668e93) (w 0x1d3e15182a913a2 0x24fa3a8c5570acd 0x159a3abc427149e 0x68c504484585ce)))))) (q (q (q (q (q (w 0x4bc24c48d988fe 0x266e08a8452928f 0x11c43bb83630d99 0x11bc52149bd88de) (w 0x261623f898493a3 0x27561a7847f1129 0x119a519c34f0d99 0x103e21f844b081e)) (q (w 0x290e237887b1469 0x28d2527c3470ae5 0x8ec19b497d92fa 0x296e2ca891c94af) (w 0x297608b811b0b1d 0x15c252fc34b0701 0x29861a5838105ae 0x298e13e82810b15))) (q (q (w 0x29961a088711469 0x299e08c811d0b19 0xe02534c3ed09f5 0x742535c33b060a) (w 0x1c42536c27d0502 0x29be3b680150022 0x29ba538c1350669 0xd8c19a4a6f8016)) (q (w 0x6b41438a4294e7 0x47c522849094eb 0x29de06c82b4948b 0x29e624a888508a1) (w 0x29ee09d81370e21 0x29ba53ec8c30811 0xa844da4a6f8eda 0x29fe1638332936b)))) (q (q (q (w 0x2572540c3650719 0x257606180c7042a 0x2a0e1b4836514dd 0x2a16065821b12c5) (w 0x1d8c3888867130d 0xafc2a88544950f 0xcd406f83309513 0x2a3631d84949517)) (q (w 0x5a40b5825d00ed 0x2a3e145826a80ef 0x5da548c11511d9 0xc0c35c4a93821e) (w 0xf610c803c952b 0xd1c47685ff1231 0xed404c8412952f 0x247411288549533))) (q (q (w 0x2a6e1f7843290ab 0x118a438c8710705 0xb7c1644a9d9246 0x214254fc5490a86) (w 0xe7422548518882 0x1522551c43f1543 0xb7c2a44aa5887a 0x23fa553c43d0a86)) (q (w 0xb242a44aa9848e 0x28d2555c43d154e 0x1ada556c29114b6 0x24141914aaf8356) (w 0x2ace28d87f69563 0x144a54aca950ed1 0x241418f4ab587fa 0x193e32784d8920b))))) (q (q (q (q (w 0xbe255bc4cb0acd 0x7ec0ec820d0596 0x79c47f4ab9945e 0x1d1448e4abb83d6) (w 0x15f41fe848a8e8b 0x15141948abd8afe 0x2b0623f8a96957f 0x26ca2e8c5d10b15)) (q (w 0xa8c51349b38512 0x2b1628a866c9587 0xe72563c3470dc5 0x14d21cec44b0056) (w 0xff42744ac98aca 0x144a565c3d308c6 0xa4517451384be 0x24141374acd9572))) (q (q (w 0x2b3e1438a34920b 0x1b2a507ca0f0665 0x1664134831f03ca 0x19b42a246cb8bda) (w 0x2b4e51181bc95a3 0x241e0eb820b120d 0x186030806311fd 0xb22031c54f12d5)) (q (w 0xfc416e84e9064e 0x2b56280857b0afa 0x15f422c832709d1 0xe841d544598af6) (w 0x150c0718ad515af 0x277a56cc54f0a8a 0x78425782c908b2 0x150c0718ad515b2)))) (q (q (q (w 0x1a1222cc54f0a8a 0x1a4a4efc083011a 0x277e4ef86f900fe 0x314064806f0371) (w 0x1d7a56ac07913be 0x2b6e3d08ad98aba 0x1f8436d89e70df9 0x197c295841d0ffa)) (q (w 0x9ac2f28839118e 0x1f5a4f3cadb0512 0x279c56ec7650aba 0x1abc435875e93cf) (w 0x171c13582890de6 0x2b7e24a86450bda 0x2b863b4855d0fe9 0x100c0c3846915be))) (q (q (w 0x3c44f3806f02ce 0x151407184371236 0x85c56a81d90982 0xe841d584cb0436) (w 0x1a4a56fc4ad0a86 0x2b8e2958427083a 0x1a5c572c4210a55 0x197c573cae30fa2)) (q (w 0x2b7c413826b1072 0x85c0398ad50982 0xe841d584cb0436 0x204a56ac4ad0a86) (w 0x2b5456fc7730aba 0x1e6c4d986b895ab 0x181432f8ae30ed2 0x2b7c413826b1072))))))) (q (q (q (q (q (q (w 0x61404a80790982 0x2b54039817f030e 0xe2c273851b09be 0x8e41968983064e) (w 0xe842b28459043e 0x132c0ec82c9042e 0x137e2a2854301c6 0x2b84273c41d0a49)) (q (w 0xde2292cadd15be 0x149256ac1690722 0xff42008ad5030e 0x29f424c4ae389d6) (w 0x2b84574c41d14fb 0x1e456e8adf15d7 0x2b540e48187005e 0xefc1f883f507ae))) (q (q (w 0x11240788ae309d2 0x15942608459066a 0x85c10d81d7132e 0x38c26581d90592) (w 0xe841d5851b0a8a 0x235a56ac4ad0a86 0x1e6c54a80f90512 0x2ba437e87690d72)) (q (w 0x149427584e9077e 0x5ec0398add15be 0x28640dc4ae380f2 0x2b8c01781d30276) (w 0xb2419483a10892 0x15142a180e303b2 0x51a571c51b0a3a 0xfc41fa83d702de)))) (q (q (q (w 0x146c29284eb09d2 0xf5e1a786da82df 0xefc27484eb0a49 0x1e456e8adf15d6) (w 0x10f4078816f0306 0x86c4cb84c115c6 0x2b54194838b0a36 0x151407181d90592)) (q (w 0x137c2b284cb042e 0x12b42a183a10756 0x1496237845282df 0x7a43f387f5102e) (w 0x197c2f6888304da 0x14943bb4ae38cd2 0x2b8c44187670ed2 0x1fe2292c1070cbe))) (q (q (w 0x1494573869d035a 0x1e404a8adb10da 0x51c03780ca8a4b 0x1440e485250166) (w 0x2b8c5734525830e 0x21b40cb87070dde 0x3240c18adb13be 0x10dc1d084590a4a)) (q (w 0x15142a180e3020e 0x1a3a292c18700e6 0x2b8e3cd86f30332 0x13040b7843d0a49) (w 0xca41c5851b0436 0x38c0ec82c915aa 0x159426582170a8a 0xe841d584df0a3a))))) (q (q (q (q (w 0x150a0b7c4ad0a86 0x22d40c144df887a 0x217c0ca86fb02fe 0x5fa292c1870d6e) (w 0x65438588b58252 0x11bc23886c50dce 0x124424c81870a4a 0xc5c3754525883a)) (q (w 0xe1256ac2db143a 0x2b543af82890356 0x183c4418453020e 0x11bc29286450c76) (w 0x1d043b486ab0eee 0x1db43b287670ee6 0x26ca573c84b0602 0x41c56a87a10356))) (q (q (w 0x18ec307888308a6 0x1af423785250c8a 0x1d4c4008813102e 0x15743eb87e70fea) (w 0x137c28d851d15ce 0x11640b785671096 0x150c07184370742 0x43436b416f8a8a)) (q (w 0x12523a9c77f0df2 0x3e446b4aeb88fe 0x1af414481ab15db 0x2543fa88130e06) (w 0xbc2ae87a100f2 0xc040fc8ae715aa 0x2544f38ade83f3 0x85c017838b00f2)))) (q (q (q (w 0x7e42b384c1132e 0x1bac078816d006e 0x260c193832d046a 0x10dc1d084591512) (w 0x112428e854501c6 0xfdc1d484350a86 0xfbc274821f07f6 0x146c26f843107f2)) (q (w 0x76455b416f82de 0x1ca0fcc2c91096 0x38c28e81f902de 0x5be28a85450a86) (w 0x7e6377855d0e05 0x205c1fdc55d0eed 0x279e20e84089307 0x2b563cb808d0de5))) (q (q (w 0x8a6114858d0bc1 0x202c008800b0c35 0xa64149800a8bc3 0xa6414986ea95cf) (w 0x44005871495df 0x4fc19b4af18f0e 0x2bc600a8af095e7 0x111257ac13b0669)) (q (w 0x443014af788b6 0x1c0400a87010016 0x4400a87188c07 0x1c6257cc79f0016) (w 0x1c6257dc0a1014e 0xcc257ec1370276 0x9e257fc2db05c2 0x1f6a580c213041a)))))) (q (q (q (q (q (w 0x1b9a581c41f084e 0x1512582c46f08e2 0xf40174b078cde 0xf62b18542805f) (w 0x2c263c184710d9d 0x101a585c8c10811 0xf0c20444078786 0x2c3e092817e961b)) (q (w 0x62588c4411541 0x2c4e053809b0142 0xf8258ac4451241 0x61258bc467129a) (w 0x7dc17f4b19814e 0xc5418b800a9637 0x23c04a88b2963b 0x2c8609f8334963f))) (q (q (w 0x612591c02b0309 0x11fc3f74b258162 0x15f2582cb050db2 0xd4c1c64b278a9e) (w 0x2cae1388afe9653 0xcc21f1c3fd07c5 0x152c4df4b2d86ba 0x23ae58288ea937f)) (q (w 0x1c12582c3170721 0xf8c2bf4b2f89da 0x25c13c43e38afa 0x2cce14d81f31663) (w 0x27c41fb88a30915 0x2cde4cb8566966b 0x107424b4b398aae 0x2cf61b18a709677)))) (q (q (q (w 0x160259fc3590715 0x15643814b35966a 0x2d0e02c81449683 0x2d162aa835d0af9) (w 0x14d25a3c5590e11 0x2d043844b498426 0x2d361e186fa9697 0xc8a5a7c3c308a9)) (q (w 0x20e42fb826b0082 0x89426b4b51844a 0x2d5623786fa96a7 0x15225abc4690b01) (w 0xc445134b598882 0x2d7618882f696b7 0xe421c3c3870721 0x2d8614c8b5f861e))) (q (q (w 0xb7c29f80e30595 0x2d961e1881c96c7 0x2d9e149836b0715 0x180a5b4c20b05f9) (w 0x180a5b5c36906ca 0x180a5b6c2a90546 0x22ca5b7c317062a 0x2dc60c2813b026e)) (q (w 0x19724d7c189135d 0x200c58e8011002a 0x1bf25b9c317062a 0x65e0cb8685035a) (w 0x2dd63b9841d0ec9 0x2dde15082a714dd 0x12625bcc08d0ec9 0xdcc2c04b7b883a))))) (q (q (q (q (w 0x19ba5bec40100de 0x38457b466f8746 0x12b6256899695ef 0x1aa20cbc19715c5) (w 0xe843544997873e 0x142e217850a8d53 0x2552375c0150dd5 0xe5c1e549559136)) (q (w 0x2a763308a9c8797 0x2cda114c1c10451 0x6944ea4ae391ca 0x2aee0df8aba93ab) (w 0x2d259bc07116f9 0x1baa059c0b3000e 0x147c55040b583c6 0x251624089448dd7))) (q (q (w 0x2cda3a7c29f0e9d 0x1e1c5784b3787fe 0x2df60fb8a2e95e3 0x2dfe00380090289) (w 0x1da24e2c0071389 0x2e060d9868b084e 0x11fc5c1c8770929 0xc2c1b3838a970b)) (q (w 0x1f7c20f86a0970f 0x2e2e185838a9713 0x2a825c6c0df0595 0x240fd4b8f886e) (w 0x229448c4b918596 0xb7c5c64b938c7a 0xbf25c6c18505f2 0x4ac3cc4b9595c6)))) (q (q (q (w 0x2e660d086d0972f 0x2a025cdca1b02fd 0x7dc0e24b9d8362 0x10843e84b9f85fa) (w 0xb7c17c4ba18d2e 0x2dac1c64ba38ace 0x2e9e1e18456974b 0x2d6a5d4c3c309b5)) (q (w 0x1c741994bab8546 0x238e1a981dd11c6 0x1602488c2a91221 0xbd41984bad8a12) (w 0x540e54baf84f2 0x72e255800b0022 0x7125d8c2b90169 0x78c0088bb3802a))) (q (q (w 0x2ede1498a26976b 0xe2a5dcc5cd0c01 0x51a5ddc3170532 0x166545833500b2) (w 0x55c07380eb00c1 0x2e4c59d406182b2 0x163a0acc47f028f 0x4d42314bbd81ee)) (q (w 0x2464326891c977f 0xcd41af8bb08c9b 0x12842744bc1866e 0xa841538bb09787) (w 0x2f1e0fa82f6978b 0xcba5e4c2c30661 0x2ec417c432f825a 0xeaa5e6c1f51797))))))))) (q (q (q (q (q (q (q (q (w 0x117402c4bcf9172 0x2f4601482fc80b3 0x15c25e9c28b0d09 0x1d424dfc453137e) (w 0x146c3824bd58992 0xc3418981ca97af 0x2f6e1ae833297b3 0x2f7602b805b1235)) (q (w 0x1a9a5efc89706fd 0x2c35d8011002a 0x1ccc2a34be18d76 0x44005865c97c7) (w 0x2b925f2c803002a 0x170c46588e9096a 0x2042108861023e 0x2a2e1178a8a9197))) (q (q (w 0x2f9e00a800b038d 0x54008800b0e41 0x1fc4a94be98faa 0x1d4e3bf86f90ea6) (w 0xbf43eb81e90ec9 0x39c47f4beb83ca 0x1ec05d815501d6 0x17f42f485b904de)) (q (w 0x1ee13f83230bf6 0x141c05dc3ef0a69 0x118a073c51507c2 0x41c08a87cf1146) (w 0x1a4c35a8beb00f6 0x1eac3e9871f0faa 0x7fc1b686d70672 0x6c00680e7062e)))) (q (q (q (w 0x1f6428c874b044a 0x2fa415484c90a2a 0xd643bf836b06ce 0x39e0fa8adc80f7) (w 0x61413481071561 0xdb403d875317d6 0x87401b86930046 0x1d2c3bf822501ce)) (q (w 0xd6428a87d90a32 0x132418b82a90672 0xdac1b38be90e42 0xdc35a8693033a) (w 0x1b5c39080e7043a 0xaa4264831706da 0x8e1b5836717d2 0x107c04183c31345))) (q (q (w 0x39e2ac861080f7 0x5563ba85590edd 0x1b6213fc5590fcd 0xf860bb8861021a) (w 0xfbe112864f10c9 0x1c5432285ed10c9 0x20c20f83310926 0x2fa40e380190e52)) (q (w 0x54008800b17ca 0x61c2aa80b503c6 0xe342b3874f08d2 0x145c297858111ca) (w 0xab415185150a66 0x14be4c6838b04f6 0x17822dcc4c11449 0x72c05a88bd0ab6))))) (q (q (q (q (w 0xd9c1b588e5002a 0xbdc53745fb8a5e 0x5400581c50bf6 0x78c4728011016a) (w 0x17ee297836706d6 0xe410e8b8d03f9 0x10bc0588009036e 0x14d421585190756)) (q (w 0x3c2b385750a9e 0xdb41ac8009002e 0x14bc2648b0503b6 0x159a01cc5fb0552) (w 0x6dc58241fd8a9e 0x14bc1b685fb0552 0x193e11286648857 0x4543f6849d0fcd))) (q (q (w 0x166433f832309b6 0x124a24ec6450c76 0x1f82249c49d08e2 0x2a8224ec7d10786) (w 0x2c8c2254665800e 0x2a74222866503a6 0x19940a4474b83b6 0x15643c74665888a)) (q (w 0x102a3a7c8890646 0x188c1378753897a 0x1a7a311c74f0bca 0x188e31180830ab2) (w 0x188c3b7855b1029 0x1d3e2ac87888c47 0x188e31182250f1e 0x206c47fc5591021)))) (q (q (q (w 0x4f40118623131b 0x41c0bd8b8d0cca 0x1cc21983a70e96 0x14d428c84151536) (w 0x10ac28b85670aea 0x14541b683590672 0xe4154852f160a 0x8e2fd84c903fa)) (q (w 0x14d4215c42f0755 0xaa40ed852f0aea 0x159c217c5fb0992 0x132401185150f82) (w 0x26042fd44338bf6 0xf0c11284928c47 0x1c54321872900e6 0x10544aa87210e4a))) (q (q (w 0x4c1d385190a2e 0x10bc29a800d0742 0x10cc31185770aea 0xdb41ac83390046) (w 0x14bc58281870a2a 0x13240fe80390552 0x156c53740238bf6 0x54005861b0622)) (q (w 0x12bc05a88bd0022 0xc5c18a85090396 0xd6419840398046 0x10ce2ae8610885f) (w 0xc5418b831114de 0x157453744938046 0xc5c2bac3110a5f 0x15f22bbc023062a)))))) (q (q (q (q (q (w 0x15dc40045fb86b2 0xc5c18a84930016 0x157440044938046 0x29bc24980110aef) (w 0x8c18a83170622 0x542ba88008927 0x8c18a83170926 0x15d628c80728927)) (q (w 0x2052311c0830fb9 0x554332c55b0aba 0xdac59380230622 0x1dba01cc0390926) (w 0x1dc20aac5590ab6 0x1ca2249c75d044a 0x1c8600880150016 0x1d2e0d181a10d01))) (q (q (w 0x1f0608a811f0d8d 0x26063b88b0d0ec9 0x6460c881950d2d 0x216e135885b10c1) (w 0x1c8254dc0790305 0x2c30847218fe6 0x2a764008011002a 0x10222f0c0150bc1)) (q (w 0x216a313c26b0c4e 0x8940cc8ab180fe 0x10f44a68bce97d7 0x2cec046883e97db) (w 0x9a40218aa8907f 0x6cc1c74bef84da 0x2fce15f8a0297e3 0xe0a5fac2351791)))) (q (q (q (w 0x64c1c04bf78512 0x81c2634bf98606 0x2343e84207896e 0x2ff604688dc97f7) (w 0x2ffe48b88270f49 0xe3a600c4ed16a5 0xa841c74c03853a 0x301e3448454980b)) (q (w 0x302608f807f02ed 0x162a558c2251561 0x183c4fb4c0b89ea 0x25861a58960981b) (w 0x185a116c0430459 0x1d0a607c47b08ee 0x8b413647438a96 0x740f7422d84d2))) (q (q (w 0x126200ec26904d6 0x4a451f4c11884a 0x11dc20e83c8947f 0x2474608846f08f6) (w 0x229447488771232 0xe0c303860b0c1a 0x162c2e7801c8793 0x30462378496803b)) (q (w 0x24d2499c1271265 0x46c2c14c138052 0x13de2e584f6982b 0x115260bc29115c9) (w 0x26fa268c57309a2 0x30424dfc8a5118e 0x2e0c2fe4c11884e 0xd1c086847f0642))))) (q (q (q (q (w 0x47c2378a129833 0x125c2758b569427 0x183447488770a52 0x18c44a84b578c16) (w 0x306e2de817692a3 0x15fa60ec4711335 0x11c45c1457f8a9e 0x45c60a4c1f8bfa)) (q (w 0x308618a838c982b 0x194a611c46f0ae1 0x2142c64c259706 0x38c1644c278112) (w 0x149c1dd84c69853 0x93e125824f0a52 0x2274237811f137d 0xf0c4ce4c2b823e))) (q (q (w 0x2d441e484d8985b 0x181433f822509da 0xf261a082890706 0x29525a8c225063d) (w 0x30be191831f01aa 0x30c657182df1671 0x18142fb89d90641 0x7f2619c11f0706)) (q (w 0x132c51b4a419482 0x280e15e8a02946f 0x218227dc9f509f5 0xb3c53b49f5811a) (w 0x30d60f882fc94ef 0x9ba61bc4b30a4d 0x12dc1364c398f72 0x30f618882f89877)))) (q (q (q (w 0x285a61fc22f1761 0x9540b64a17846e 0x16242d981229883 0x2ee65dc83509887) (w 0x311629f854102dd 0x2c0c349841d0d39 0x311e0448a669607 0x1264237841f0f9d)) (q (w 0x2de43774c49892a 0x312e046817896f3 0x2f9e0f1801117cd 0x31361d585070b01) (w 0xaac05a4c4f93e2 0x236c4054c51854a 0x178640585e098a7 0x315614380830bc5))) (q (q (w 0x170a5d6c3611759 0x138450249b99372 0xa244c944e180b6 0x281643b84989327) (w 0x2cea62bc1c505ed 0x2cea62cc9931286 0x2592097c41d025e 0x2d543854c5b8786)) (q (w 0x1b8c08787ea96ab 0x2cec43c885698bb 0x1a2c2ae869898bf 0x25464a88a9298c3) (w 0x11e623e84790c2d 0x2a4a23ec469092d 0x41c60d4c638b8e 0x107c53a4c1b8c0a))))))) (q (q (q (q (q (q (w 0x3196345877714eb 0x319e3e781150dad 0xbf2634c9b10d2d 0x9b41c281e50602) (w 0x31b61a08c2a98d7 0xc8a637c55d0f11 0x18342fe838304ce 0x31c6474852684cf)) (q (w 0x2f6e0088bb117b5 0x2d2639cb830bd5 0x123c2324c7585be 0x11961d0839f074e) (w 0x52e00380090295 0x1d7263bc33904c5 0xa1c5584c79823e 0x315e0e48c5698f7))) (q (q (w 0xbbe17682ef17f9 0x9ba5fec36117e9 0x6fc137485390a6 0xb5c2b74c7d8382) (w 0x16242d9812085af 0xf0c370412181ae 0x31fe15f83328b67 0x32063ec84ed0fb5)) (q (w 0x4400580150c85 0x2c00a86389907 0x69436b4c858022 0x83e10786c8990f) (w 0x1b2640e846f0fd1 0xdd61ba825d02d1 0x1e9a2a8c5510acd 0x1b42644c7a10ab2)))) (q (q (q (w 0x8944c74c8b831e 0x323623886d0931f 0x2f9a647c88d0ad9 0x4340bb4c9184a2) (w 0x325663186369927 0x271e1e1810f138d 0x1e2c3828c090d35 0x2340c783e0992f)) (q (w 0x1e043e786fb0db2 0xdac1b381ca9933 0x11c443f8a929937 0x7741b383e29527) (w 0x2f4e5e98706993b 0x206264fc2e70a89 0x1c2a650c78d044a 0x2152651c79110c2))) (q (q (w 0x1f4434b8ba10106 0x325664a89b6994b 0x17e632282250bf1 0xabe0ec81dd055d) (w 0x329e3bf808d0de1 0x32a61c88b6913b9 0x1a4a482c2251209 0x1a52655c7db0516)) (q (w 0x232a656c6831526 0x2da41c54caf904a 0x325e64b87e89963 0x1e92602c3551809) (w 0x1aba659c6c10356 0x1d7265ac19b032a 0x32de3b2876713ea 0x32e60cd81ab0d49))))) (q (q (q (q (w 0x32ee355855d0d79 0x54008800b0e49 0x6540c786a28e4b 0x1a940d086c6997b) (w 0x201c6424cbf997a 0x1f5c2ac87dc990b 0x1c963f287249983 0x2fc2661c5590f41)) (q (w 0x2f9c2174bf18542 0x1a8c0d48682885f 0x684641474b8e96 0x11fc3ef4c8397c2) (w 0x11bc5c44cc58dae 0x3212663c499092a 0x1192664c2a1055a 0x6d458244659132))) (q (q (w 0x308c6514ccb854e 0x191431e85c7114a 0x33360da83909947 0x1a92667c03501fd) (w 0x1a02668c1990352 0x334e6688685032a 0x335635a81a10dad 0x335e36081a10dc5)) (q (w 0x320c5f081a10db9 0x1f7c64085728dbb 0x5dc3188b4e9907 0x59a66dc10719b3) (w 0x19e405a416781e2 0x2c0a66ecac505f2 0x2d266fc2a10546 0xa841c44ce191ca)))) (q (q (q (w 0x6d44fe4389836a 0xeac2af850a93fb 0xda423281b70962 0x2d4151893d0716) (w 0xbe415e84df0962 0xc44671c5150cda 0x5745bf8aa099cb 0x752673c46708be)) (q (w 0x339c1cf83db1342 0x10f446d80b5127a 0x268617c82bd058a 0xbf4225802d1541) (w 0x33a6132852099cf 0x26861888ce51342 0xddc0ad81651281 0x76415483910716))) (q (q (w 0x339a4a0c30f03ae 0x26864d0830f087a 0x109c42ac28b10a9 0xa840624ce580fe) (w 0x248c02680510076 0x11940a28b7f036e 0x10f448d845f02ba 0xe7e1cf8924828b)) (q (w 0x2d449e82c5028a 0x2a9c21e88db154a 0x51628d866d0622 0xe341c582a7036d) (w 0x11960eb81d906ee 0x117c0ae815f1225 0x11941cf843d1236 0x514187843d11b6)))))) (q (q (q (q (q (w 0xc4455b41459342 0xe7c5b18ce6873f 0x1454188892585f2 0x2ade13289309343) (w 0x100c0fd800707c9 0x2b5c298848d05fa 0x159c1b4825d04be 0xbe41518b630716)) (q (w 0x148418888e519ba 0x14c41888ce68a63 0x2e2462486948a63 0x14c2663c499198e) (w 0x14c60a282651342 0x159a1c4c3690711 0xbf4673821116c6 0x333423249a185f2))) (q (q (w 0xfcc05d4ccd854e 0x32aa05dc51507ba 0xefc05d8b030812 0x9b4137821f00ba) (w 0x191431d85ed1182 0x56c4ef80b3198e 0xe441c58ccd02c6 0x82c459826508ca)) (q (w 0xb140f2821103ea 0x14c418782f905fa 0x1fba059c145032a 0x1d1205dc791023e) (w 0x145c1cf41458516 0xbf40fd892b16c6 0x14c6059826505f2 0x14c24dac1b51369)))) (q (q (q (w 0x104402e45318622 0xeac5b183d10896 0x4c0ed851715c6 0xe441c5816302b6) (w 0xb140fa820b1166 0x119411e82f905fa 0x75c05982650a36 0x30f2059c531061e)) (q (w 0x2ce059823d8586 0x252a1cfc515073d 0x2e8c3a8446588d2 0x107c34f45318622) (w 0x14cc5144cc78fba 0x292c00482cb05ba 0xbf42988c3104ca 0x14c618888e505f2))) (q (q (w 0x2072525c08d15d1 0x14c266ec791044a 0x2eac5e545318166 0x14c45e5c31111ca) (w 0x238e15c88e299d7 0xae4676c4cb0ea1 0x2cc675831105f2 0x7645ea45318a62)) (q (w 0x15644094ceb861e 0x1252678c81f19df 0x2ce417e4b939726 0xc3c0ed81d919e7) (w 0x2ce059853119d6 0x14c631d841f1615 0x24c2585c559102d 0x241267ac0b50016))))) (q (q (q (q (w 0x2c5d94cf7811a 0x2ca0f1c01103c6 0xdac5264bb38072 0x33ee5b18ae299f3) (w 0xbf467ec54f15c5 0xc440598bb319ff 0xe7c16f82ca9a03 0x2684673872b05f2)) (q (w 0xc44132852104ca 0x2d421cfcd011766 0x1fb437289a1983e 0x26843f34c1f8f1e) (w 0x307c2ac87890dbe 0x28a419c836d131a 0x37c0fd88930416 0x15545b182cb1256))) (q (q (w 0x22e41588ae30756 0x239428d82f905fa 0x1e024c6c265032a 0xc444c649a19612) (w 0x2ecc0598d01073e 0xbf41058bb0873f 0xd644558b3f05f2 0x6dc4f889cc931b)) (q (w 0x22e44c68bc504b6 0xc44514891305f2 0x2cc1cf83591156 0x6de5c285fc8167) (w 0xce45b58b510d8e 0xac415e8b6d1452 0x1454382831105f2 0x152c6518c48873f)))) (q (q (q (w 0x1a144ef86fb0672 0x33344a08a290ace 0x1bc41cf82a90992 0x2d2c05983110e16) (w 0x12d4205439f8166 0x1be45e989df0a56 0x33344924b098e0e 0x107418887031612)) (q (w 0x23a405986f90e0e 0x126431d863f1182 0x1be41cf8707083a 0x332c5b5439f8166) (w 0x33345b549259226 0x180a584c0b3071a 0x2c24185830f136a 0x32fc66886850166))) (q (q (w 0xe7e059839f030e 0x1a14301c1b51249 0xe7a492ccbf19a2 0x1d5c3424b098a2e) (w 0x125259fc70717a6 0xac423f83470bf2 0x2cfc30182f90d8e 0xc44378870b09da)) (q (w 0x2f5c0598b090e0e 0x2cc492839f0166 0x17e63e08320873f 0x2d1c188802319fd) (w 0x8e1cf80b30e06 0x2d2a1cfcceb1795 0xc4405980230e36 0x2f841b28cbe8047)))))))) (q (q (q (q (q (q (q (w 0xe4412c8681199a 0x22c2059c187071a 0x180e03f893f0516 0x2496367810f0f01) (w 0xe2a540ca8117c1 0x302413d85bf0b26 0x47c11281991562 0xabc1738a288b27)) (q (w 0x1afc67286809613 0x2cfe35686c50d82 0x127a5a3c5590d85 0xa2c0cc8603096e) (w 0x23043a9826c8c07 0x1d4e334865f0bda 0x1b02572c28b15ca 0x1a0435e85150c06))) (q (q (w 0xddc51446038046 0x2dae4728cf29697 0x2f845b6c3651225 0x30643518389036a) (w 0x2cc66682f90562 0x180c05c86ad0d8a 0xb40fd40b38046 0x1a8c4ec8c188c07)) (q (w 0x333454049d9997a 0xbf21c4c1b50712 0x1ada540c2f91722 0x1afc340859319c6) (w 0x8c0598b3f0d5a 0x1a042c986b71282 0x2cc35f86ad167e 0x2d1c01183890046)))) (q (q (q (w 0x1ab436286bd13b2 0xddc65840b38046 0x8c352438983ae 0xe4059c3110166) (w 0x164c67f80b28b27 0x1b0c2ac86bc8167 0x2ce18880230166 0x2d1a24fc28b093d)) (q (w 0x2cc01186bd047a 0x2ce434826a8047 0xaa42c9cce105f1 0x2e741c6839106d2) (w 0x5240c248698362 0x10f40fd800717a2 0x5264e48ce705fa 0x8c43482650a2e))) (q (q (w 0x25040eb89089283 0x8c43482f9057a 0xe441548a8090d3 0x159a484c1b1173a) (w 0xb741c582df0a66 0x242417c890b1502 0x14ce434802304ca 0xa2c29585b911b1)) (q (w 0x206434d86e1068e 0x21522dcc78b103a 0x331434186e30106 0x2b1a341cb0308fe) (w 0x1b2e11286cb123a 0x1a7427982830569 0x15cc25482d301aa 0x15c45a883231232))))) (q (q (q (q (w 0x1b2c13d838b0672 0x14dc17482250d06 0x51206ac5991606 0x1a34367878d08fe) (w 0x2a3a06acb0301aa 0x33743ef88210106 0x22942dc80d50d42 0x18fc31e85ed11d2)) (q (w 0x35658184990c8a 0x17120a2c9190fd5 0x6c46544283824e 0xb4e13285330046) (w 0xbe415e83890291 0xb4c13280230a36 0x24ac48381fa8713 0x35417e8ae316c6))) (q (q (w 0xbe415e874b0a66 0x3561c4826505a6 0xbe415782dd0715 0x99429980d516d6) (w 0x49c5e88c5681ab 0x2c3c45c817f0306 0xe2658f818285a7 0x35401181b31736)) (q (w 0x14ce5e888b281ab 0x3522dcc12702fd 0x10f44f540d58622 0x30601d80c08b8b) (w 0xe22341c3691199 0x188c34f46cb961e 0x21561328bfe8c47 0x24ca434c2a71991)))) (q (q (q (w 0xc345d148cd835e 0x241e1638be291b3 0x271a27bc4a709ed 0x129c27d418b8316) (w 0x24263308a5089f7 0x1d420e6c1cd049d 0x16419a424f8622 0x1d464728b3880b3)) (q (w 0x182485c8e51861 0x6944c24061833a 0x63e0c78a92833b 0xe7a499c41f0811) (w 0x24ea1cfc0d5047a 0x2dc249dca2704a2 0x25060bd813f162a 0xbe417e82b90ea1))) (q (q (w 0xe7e1cf80d50622 0xe7a4c2c44513d5 0x10ba06ac0d5047a 0xabc5c5439f816a) (w 0x137433642af86ce 0x1376128823e885f 0xc824e3c2a716bd 0x250449d49d98b32)) (q (w 0xbf417c898d0582 0x2c94208844a9277 0x3c06f80e3030a 0xbe449d82cb0012) (w 0x6cc01c82af0622 0xc4401c82fd19fa 0xabe01180d504ca 0x60c0288b9b0a65)))))) (q (q (q (q (q (w 0xabc188841182fe 0x13b43fb42af8046 0x24ee1d085428a67 0x2fc24c6c8cd0e51) (w 0xd5c5384a2786aa 0x76410b824e94a3 0x29c616081c8849f 0xa6414983651909)) (q (w 0x2282547c391071a 0x20943fc48a186d2 0xa2c34c4a938366 0x10845724ac79026) (w 0xc844e0899a95cb 0xe2a58ac5f71106 0x2122149c3690526 0x193c23488eb077e))) (q (q (w 0xd1c08684ed152e 0x1b6c3c186fd0fee 0x193e23a89be86d3 0xda63fe83690ff1) (w 0x2ce63c18ca50fed 0x1d6e3ad82af0ff9 0xad42eb800103dd 0x2d4a000c1c30b92)) (q (w 0x80400084a3094e 0xc8c137824b05a2 0x17a41128865131e 0x16fc2e18889109a) (w 0xc3c61a4001823e 0x2cec4428b4e8387 0x27d2100c11508e2 0x1c82000c08d0002)))) (q (q (q (w 0xf0c31342d1936a 0x32d465c86f2861f 0x175e0d4868e8947 0x58e06481630189) (w 0x22163bc81ab0d59 0x24c259fc1af02fd 0x21dc5bd4b478582 0x11bc5038c2296a7)) (q (w 0xbfc0718a2e96bf 0xcd41b08bda96d7 0x2e4604d81bc970b 0x2e165c2823317b5) (w 0x23c0298a730379 0x178a539c18502fe 0x2ae25cdc21f0672 0x165442b4ba38a6e))) (q (q (w 0x175e2eb86ae9767 0x22ca5e2cc8b0de5 0x111c1e54bd38272 0xcda1e5c45508a6) (w 0x32343cc4bd7838e 0x6940cd86c697b7 0x66c37c46c7978a 0x66c3814bc58f2e)) (q (w 0x2e9c3cb4be18f42 0x21f25f1c7a30f32 0xe0243ec4b5096e 0x27ec55042d785ae) (w 0x2fc659d863b1106 0x101a4c3c2c5130d 0x2ffe22b86738ce6 0x152260cc4451541))))) (q (q (q (q (w 0x283a60fc2c50e56 0x38c17c4a0f8392 0x312628c89309863 0x2f3a5e9c13d17a5) (w 0x6ac3404bcf8902 0x2d3c37c4681835a 0x61c0bf4c578e0a 0x2c8402981849917)) (q (w 0x31b64448c6c991b 0x17f41c089cb0641 0xca41c549cb8c1a 0x32961588b509947) (w 0x141611a85051785 0x32a600484451255 0x25ea4c2c0091309 0x8dc19b4cb1827a))) (q (q (w 0x2d661628b58997b 0x118a662c3d508bd 0xc8a664c3d50286 0xa2444b4ccd8b32) (w 0x33144aa489790ae 0x33461448526998b 0x9a22c2c21f0b09 0x44c2c144cf899e)) (q (w 0x319c19141118222 0x1936148864c8227 0x7840ed831911c9 0x4dc09d86388633) (w 0x338e4e7891c98cf 0x339640387c50755 0xe8c1d08017153d 0x33ce06e80f099d7)))) (q (q (q (w 0xe3267fc0a90309 0xd046034d01963a 0x3374041830e9a07 0x207435087df0fde) (w 0x19ce3398b4e861f 0x1dc43668a970ee5 0x2d3c3f74a978eee 0xf72682c81d0fbe)) (q (w 0x31bc3ae43dd87e2 0x5160a287e89a0f 0x22944638d0508a6 0x18ac10485cc9a13) (w 0x28d453082450952 0xe042b884470876 0x342e08f84528c57 0x1f9a318c8330c62))) (q (q (w 0x1a4a686c7670aba 0x1be43ec87cf17d6 0x89442d4beb8fa2 0x1ae40c886fc9a1f) (w 0x1574408419199a6 0x284c3e74cd38ee2 0x2f143e84d118fa2 0x1fdc0cd87a2978b)) (q (w 0x34560cd87989a27 0x1932339c11f0ce5 0x1fdc34b83411742 0xad2326c79b0ff2) (w 0x223448c4d1781a2 0x127437e8341133a 0x1e6c3fc87e10fee 0x346e31a89ca9a33))))))) (q (q (q (q (q (q (w 0x1c1268acd150df5 0xd946104d139a26 0x273e4e7891886cb 0x1da2317c62f169d) (w 0xd1c6034c218aba 0x2b6a68ec3c3022a 0x1e6268fccbb0356 0xc1c3624aaf955e)) (q (w 0x341418e84d909f6 0x183c441867f070a 0x191431d833d0676 0x1cf440e8495112a) (w 0x1e9420e874489f7 0x13cc2a64d2193a2 0x82439a8805088e 0x28c448c8c230ae6))) (q (q (w 0x1cda279c34114c2 0x13cc3d2891909da 0x2d3c1e184511a42 0x19fc44186450c1e) (w 0x125431e88a50c76 0x1e641a0814489e7 0x153420e86768a9b 0x30b43794d218fd6)) (q (w 0x220c51a87990f46 0x1254322863b0c1e 0xc8c069862a9a47 0x47c4198d0b0682) (w 0x13cc38287310f46 0x171c2cc8883114a 0x191431d863d0c1e 0x19dc48c462b892a)))) (q (q (q (w 0xd040cd8707083a 0x1bcc20e8a448cef 0x344c1e186770f4a 0x189a315cd210c56) (w 0xc545f446278106 0x84c13d874519be 0x320c19c838d071e 0x1f7c24a863d114a)) (q (w 0x2e7233bc7d90fb6 0x27a43a24731862a 0x338c0a247458672 0x9ec514876493d3) (w 0x23a4688852901f2 0x6d431f8b030d6a 0x11a433b849502ca 0x1f6c3ef8c81091a))) (q (q (w 0x29140ca86b4948b 0x30b43834a458df2 0x1cdc5a74b9d8fd6 0x1cde33f88830786) (w 0x1a543b3808110d5 0x2c0c48e827b1452 0x19142e38165036a 0x2472616c63f11d2)) (q (w 0x23a445289cf939e 0x347266fc63f0c7a 0xd0462a4ce3844a 0x3e44164d11844a) (w 0x22744df482d97f2 0x136c4dd8450913b 0x17dc1e1822516a2 0x1fda4ddc67f1106))))) (q (q (q (q (w 0x28d430289bb13a2 0x14c424b4d138682 0x1a5a298c41f0106 0x69e34086b9034e) (w 0xc3a340c2a91609 0xc6c5c486a1050e 0x181c2fb889c861f 0x21fc4d8489d8c0a)) (q (w 0x1a2468549b1883e 0x27f43454689823e 0x3542ba4b899506 0xa7c5f580729a4b) (w 0x1aca14fc27b055a 0x157434c8a9d055a 0x1a043418d251712 0x1a0c1b287208d67))) (q (q (w 0x15743b343658d02 0x6d454285349713 0xffc1fe83f7055a 0x1e5c1a08c82855b) (w 0xc843a1857097d7 0x320e31e8b3a8e87 0x1a62693c4410591 0x34a60c381b51362)) (q (w 0x34ae48c89bb0ce9 0x323e2768c8f169d 0x223648c888d169d 0x30aa666cccd0cf9) (w 0x34be2df8d2d9112 0x34c60ca80f9107d 0x1a2a597cb2f0e0d 0x2b8469489b10aba)))) (q (q (q (w 0x34a60da8187023e 0x2672699c51d00e5 0x1ca386c19b0e1a 0xa246994d359636) (w 0x18ae3158d189a6f 0x1ad45f581ab140d 0x1fe2503c7d10f2e 0x34ac3fb45338a66)) (q (w 0x6ac5214beb8ff2 0x348669087e09a33 0x22340d7809b11f9 0x19363fc864d0fee) (w 0x1be45e28c6d12f1 0x15142cc8ca491fb 0x14642a5864500e6 0x6ac4bcca09092a))) (q (q (w 0x1f645038bc58682 0x281e3e887970d6a 0xac4228888716a1 0x152c2a18545086e) (w 0xf0c4dd86750ae2 0x31b63cd87f70682 0x347c5ac8b1f0309 0x18ec0838495034e)) (q (w 0xf0c4dd8225180e 0x1a6c0d78a84994b 0x344c13d82870a6a 0xd0465286bf0356) (w 0x339a652c66d18da 0xe243474d13807a 0x10dc53c81870352 0x15743af8b591a26)))))) (q (q (q (q (q (w 0x1abc3d187a10786 0x14640398c6d194a 0x1ca652c66d140e 0x1e6c63683410c9a) (w 0x2e5418089f68c9b 0x191435f8cd30c1e 0x282424a84f30a96 0x2d641c44d2b8682)) (q (w 0x61c0d38d1f0713 0x19b429b84691a56 0x25640c38a9a9a57 0x1e8c3d283c309e6) (w 0x14dc652864d1a56 0xffc1fe83f7091a 0x11a43368a070912 0x1fa45e28d2089e7))) (q (q (w 0x13cc35b87990fc2 0x13ce3368469140e 0x1f443e788fd0f2d 0x23f663685748c9b) (w 0x27d421b89ed0e09 0x14642af80730a86 0x9ec2e388830a6a 0x125469186450c76)) (q (w 0x11a432688fd0946 0x34541a0897891fb 0x23f43cc87e10fd2 0x19b4279864d0c56) (w 0xff41fb853708d2 0x150427444f38912 0x30bc67382f9043e 0xc0c183824d0eca)))) (q (q (q (w 0x22944fb85730602 0x191431e860f0b32 0xd040d58495112a 0x1f443e987970d6a) (w 0x150442e462b8a6e 0x61403c839d117e 0x28d43b4889d020e 0xd043fa82890aba)) (q (w 0x61458f86968a83 0x87c5ac810718aa 0x28d42748769113a 0x1cc14485410aba) (w 0x15061a087f50a3a 0x69c2ae86cb0ed1 0x14543fc8541030e 0x11a4315879b0fea))) (q (q (w 0xc7c1758c2e8a83 0x70469b84f685d7 0x15cc104824d05d6 0x16644528a3114c2) (w 0x191431e84a90c1e 0x133424a88951412 0x1b2c68f42eb8682 0xbac0c381a709ef)) (q (w 0x5740c1485d88d2 0x209c13648fd830a 0x102c22084bd163e 0x1cc47e8079073a) (w 0x14543d2841d0a3a 0x18ec3af85ed1182 0x11a424a855d0c8a 0x13dc34748278f42))))) (q (q (q (q (w 0x1abc41381870352 0x123429b854110ba 0x13cc234862b07ce 0x13de24483fd07e2) (w 0x145403982890fd5 0x6ac1a088950a3a 0x13dc35b87990fc2 0x1fe227bc4f308d2)) (q (w 0x227451a85151a6e 0x1ae41a0811f0326 0x11a43f0879b0dfa 0x11a41f382ea8a83) (w 0x18ae4fa8d3285d7 0x171c17587990de6 0x150425184950c8a 0x11a427984f70c9a))) (q (q (w 0x2ce2175c4890a6e 0xe3413d831705a2 0xc6c5f58339071e 0xb461b287f90fa2) (w 0x228439082991609 0x6c439882d100e6 0x61c0da8c688533 0x157419c87691226)) (q (w 0x19d433687f50e86 0x18dc44185c70b32 0xa6437e811f133a 0x1f443fb83c308d2) (w 0x2fa214cc48d0fc2 0x1cc40d886810d06 0x332c4da8be885a3 0xb4433b81a90d26)))) (q (q (q (w 0xb4639881b10d6a 0x1a0c692852f1539 0x332c4b143658d02 0x1942d1864889e7) (w 0xf1401984f5040e 0x2fc294826d017a 0xa2c298849f0106 0x23a432285a90bda)) (q (w 0x6a420e84910c7e 0x13b439b89188067 0x18ec31e88a519a6 0x19656f841d0922) (w 0x194169c31105a5 0x6c439882d106ca 0xa7c52242d188d2 0xce407c87651452))) (q (q (w 0x171c2cc8c2b02ea 0x47c24a86450c7a 0x11a435a86f9032a 0x21844998684853f) (w 0x334c2e388c10786 0xabc4ef86450c76 0x14640c88073092a 0x2eea27bc469055a)) (q (w 0xa4c5478c8502ca 0x2f9413d891c8a53 0xe1a297cbbb1452 0x18fc474852f02ca) (w 0x19e4294841d0922 0xc44234866f0526 0x13dc032802300e6 0x123423482d1053e)))))))))) (q (q (q (q (w 0x19614c84890752 0x18f447488a513d1 0x1fac20e84910c7e 0x11a40d8873106ca) (w 0xabc65b429f8fd2 0x14643f380730aba 0x1074616874485a3 0x229416887eb028a)) (q (w 0x1254322863d0b8e 0x1fa414f86fb032a 0xa6403287cf0d6e 0xbac246831b08d2) (w 0x1f3c20e87ea80cb 0x6c41698c20828b 0x6d465786968533 0x644465429f830e))) (q (q (w 0x9ec3908ccb0d2e 0xa7c5b68391127a 0x1fe457083110a3a 0xa6437e87f50a2a) (w 0x1943f087d10fea 0x2a7214cc2eb091a 0xa7e3988ccb136a 0x2ddc27942d18d32)) (q (w 0xcc168855d0d16 0x53456e8adf1976 0x343415787310362 0x147428a8073055e) (w 0x8e0118d328067 0x3e4225895d0d15 0x2fc4509843713d6 0x10740ca867112d2)))) (q (q (w 0x2b7c65d811f1a52 0xffc1fb851503f2 0x8c686846915ba 0xa641f383ff0066) (w 0x11a4246848907ee 0x2062011c2eb00ca 0xf0c4ad4033973a 0x1f844fa86fc80cb)) (q (w 0x66c4b3899c8533 0x150c2af853485a7 0x148c27d866d04f6 0x20741e18451086e) (w 0x18ec44187ef0fbe 0x11a436281ab092a 0x5d7 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,18943669410329915909079727572120764447),(2,14794586003383372562438),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(14,411078048925814595148352666896638757109794),(17,76171292748756839090331707),(23,7305743910389175926919),(25,7018308004812538888719964559761467),(28,16980517057),(30,133605831098553),(34,827043686533867342118183862342),(44,66800641758581733673123996),(48,3166841946425577600608726120151796729356886022),(49,1139544311555645623),(50,109412398870107956041179215),(57,1425454),(59,544755278406032920444406988938),(61,264948488252807814148411097105),(89,14508844018487257410519054),(90,1026919683100868776),(93,9298140900131283918875),(96,53198934889708114599313542),(106,1135013221251162159),(115,80273610948723),(129,381132867843024945416319464148066944294922),(136,117570471193471488559898630),(137,777492238729148972721857060906),(144,1683603422718953213516427619811334),(151,34155991763780352463994912),(162,8855419053355559501905),(163,309519165923789313519502458912),(164,4929135621205381327846222836523164),(165,981886983952621703),(170,1491059),(172,309519165923789306371401580573),(177,62871116281940435107168392),(179,56826155070416369027793036),(183,1099011915513610422),(197,34156102417216046910119953),(199,3579078221848289452046),(200,10604380193),(203,105563720646689),(206,563003284097794077),(211,9664208929),(219,1418702608608264221),(225,106115154436265),(226,873790146729820294),(227,873792345753075846),(228,873796743799586950),(229,124806650757288),(230,13578424996245335941165),(232,14905419600110310195234),(233,873791246241448070),(234,873793445264703622),(241,1026919682631073959),(246,10846928735012546469894),(247,10847144912192706764806),(252,12215107614),(253,95668787273862),(254,139104530268344),(256,279806791223248854758038175773),(259,197919140020263),(263,11678310537),(276,163425616307353245215308726278),(277,2150183021712667094620374800023562),(278,747805852612901954708832616486),(286,133603616317623),(287,1053937981860438154),(288,1053944579064422538),(292,7383693401798483610300883088785451),(295,9298248990374592127145),(307,1059696320886729280101571313679),(319,14630674522),(321,932333094467510411),(329,869295894897729693),(332,708167594758010030823435526176),(335,869282149794193510),(342,8892326051758547902609),(343,106115153797167),(346,282280554095039643588122443794),(347,11289920815357093109778),(356,837769598330101906),(357,1089973376486105234),(360,869282149793841168),(361,29319845736432572427624479),(363,940931148534630622182609690656),(373,188590986498660443068097733820271229622858697943818299),(375,23878388113937700028153887),(391,41875428490876226608705872226968625199),(396,15369502902),(407,6936818042713054355603),(434,76171218835658860878078049),(436,5111768931523496732508957430251567),(442,41875144472763757057525538908229812372),(452,8966135533954680479889),(462,14094549135),(463,76472970675220451356410024),(466,14647165200672710262850),(473,1468216364308684806),(475,1053962173263995018),(478,15200585535083281694728),(484,20771479611373918284407259527203119136),(485,470970237928200221631537325737655631298570),(486,12175328519691929477130),(491,702630267789516861),(494,1053963823470985419),(495,981897982156300426),(496,86446239585456102966550542),(497,9335151511563211866284),(498,1053962173398212746),(503,32644945066125572801159182),(509,138550679928935),(515,12322906976431257542726),(519,986402128183582863),(520,101167351988383),(533,1085492868549197969),(535,1941731),(537,80273610948663),(541,1522279351851835410),(546,133055538421906),(556,1139544312159944886),(562,157794750439456),(572,123314123386407213708361757),(574,1585388571379499040),(585,8633913996085943459883),(590,981897975645864011),(591,4169432588349073522705),(592,1982691),(593,105563720261665),(598,16108036263),(611,1621353597059530792),(613,16108036264),(615,91277921253052160548397094),(616,7708172341677700124820318760296474),(622,1053939631262097546),(623,134156727894235),(624,130305953980587),(627,4169450606599229530144),(636,13429788191944845393964),(639,1094478076094898330),(642,8929282590301354418349),(645,1085495067303846033),(647,1135039063399415980),(648,15302533323),(649,1135039063399170237),(658,106394770266988047676219471),(664,29319845682389375690997777),(665,1080992561818869856),(678,7707909931336695836263705259753531),(680,133606233538741),(683,138554908754100),(698,1974318),(699,1876023),(703,139104530170044),(705,14351864145614343323654),(706,1860080661596823626),(707,14499438098204019736582),(708,14647012050793696149510),(709,14315123789751604543522),(710,14942159955973048975366),(711,15089733908562725388294),(712,15089887040847405711394),(713,828762948831117480),(714,3023169),(715,3514655),(716,3547451),(717,309519165923766794971811274812),(720,3318025),(723,3514641),(724,3547409),(727,3449113),(728,3547417),(729,8633778838071021232156),(732,87971601817739),(733,3547421),(734,3383583),(738,133605360787591),(739,3547423),(740,14499591230488700059682),(741,14647165183078376472610),(742,14794739135668052885538),(743,3186983),(744,11031603344631304355874),(745,102815075917971),(746,3350823),(747,864770299802419233),(749,80273610948675),(750,80273610948709),(752,1089970077414260850),(753,19647258394225192691040270),(756,3481903),(758,3547439),(759,1368201),(761,3383607),(763,3383611),(764,94906506713487256108621874),(765,1139544861982597307),(767,3121467),(769,109413085282471),(775,3547457),(776,80273610948710),(777,7121280982050149761170),(778,12953510054),(779,15052993570294320398402),(781,1089951383434608754),(782,3187019),(784,34156139369251542462447686),(785,8929151952371149299727),(786,3481935),(787,24181431311148993462222865),(789,86446866482031630240448543),(791,11843291631065303212058),(792,27808651527885493341773846),(794,3514715),(796,1080944184179867760),(800,73449401725068866288173190),(801,702641815480746012),(803,3383655),(807,1032515441575152628214060523546),(808,3481963),(814,1053922586415644778),(816,14698438810),(817,9335079442422691348674),(818,1982519),(821,1094477526070575238),(822,1917155),(823,1859759),(825,264946977058590268120166260767),(828,133605830877365),(831,3383659),(832,132504104542368),(835,11585118278274758623261),(836,27808651527886044909617183),(840,1418702609883955260),(851,80273610948632),(852,125359158354123),(857,76171218835647865559982096),(867,864778000343506977),(868,9298212975316300472413),(869,824246703410618513),(874,100617260490887),(878,6641602578040792817697),(885,14094295174),(886,851282596369686674),(902,240188176272882659873069162527),(904,819735405792378934),(906,837749804301860922),(908,864771402066083904),(909,133603213639863),(910,1053937981860438171),(912,98967590600800),(914,981883686357368922),(916,80273610948704),(917,116010759078035),(919,8633918497494601515146),(920,106115020087453),(921,1053958323832209555),(925,34156139261156903793066016),(927,1135006073687965820),(932,1139543212782551234),(933,85771571437601),(935,12483190842),(936,9298249016213182513319),(937,111527207249060129654824974),(938,1094495670428213395),(939,4169450602747650113553),(941,1135013221251793020),(987,1562766664964194318),(988,12349530151),(992,711654509138894875),(1042,783705507583754289),(1044,12322934001327489499206),(1045,2629919),(1046,19647258425742143007178777),(1047,176478126473248),(1048,1292568831210160160),(1049,10551947470165694996502),(1050,1292568830941724704),(1051,837722313356206107),(1052,3383599),(1053,981886980193509403),(1054,3579028655864109285398),(1055,279803768724178316658479456278),(1056,1080943082252017745),(1057,8855148803293056737310),(1058,127556033904821),(1059,12282380345),(1060,133605428519114),(1061,837771247731761298),(1062,3416427),(1063,1026935627898699921),(1064,133605830647955),(1065,91280836198934013349773326),(1066,1080969473349263407),(1067,11806425149669892284448),(1068,8855419025868775497821),(1069,225322920576877649162462814222),(1071,1585329197751148561),(1072,10551947470165694996494),(1073,86441775180659589822799886),(1074,11142315338119512449038),(1075,8965991420966902775942),(1076,869293696008462448),(1077,10551974489564368805902),(1078,1080959577744744497),(1079,139104596893867),(1080,19647258443765338347929626),(1081,139104530088114),(1082,3121505),(1083,3514721),(1084,2892097),(1085,1445708812874547232),(1086,31738103154494604124217358),(1087,1292586425543950368),(1088,3121473),(1089,3383643),(1090,864793389546553377),(1091,2842939),(1092,3416379),(1093,2580767),(1094,309519165923766794971609792538),(1095,1134987379708313724),(1096,76169447916704787734986908),(1097,1139531116141191322),(1098,3579082717203525926944),(1099,34154552733070276633559054),(1100,878304192523108507),(1101,14765744323),(1103,16980418780),(1105,1139536064883155138),(1106,3416445),(1107,24181431311140196295327758),(1108,14315123807345938333762),(1109,16980418748),(1110,133606032556210),(1111,16309330098),(1112,1589797059895279630),(1113,100615112966278),(1114,102815075917981),(1115,96217939001483),(1116,195),(1117,113811198828698),(1118,139104530219186),(1119,19647258394225192422604814),(1120,3383631),(1121,2892111),(1122,3579028681705249832974),(1123,3416411),(1124,23879015370781403396653070),(1126,87421711687819),(1127,990912328639307915),(1128,1134992872366907451),(1129,837755299443515453),(1130,8929061886975671803965),(1131,19647110820264355939139598),(1132,15570755765),(1133,16309330130),(1134,14508844000472858901004302),(1135,9334975834338937225364),(1136,837756402579324955),(1137,8633945524040772264110),(1138,1876152),(1139,102816686727315),(1140,3481969),(1141,138553096110173),(1142,94905289007684416478355482),(1143,11806208971939372072977),(1144,19647110820272602746191886),(1145,34156139382775536758947882),(1146,2974017),(1147,37783211921949166198521888),(1148,102816753819802),(1149,19647258443769736931311642),(1150,121506706464910),(1151,15704416362),(1152,2170465435547780508135207559380998),(1153,11142315338119445266446),(1154,32340979549720044529565710),(1155,9003105611335123452051),(1156,1026941125120991386),(1157,9298249016213182505127),(1158,869298094524850333),(1159,113810192195719),(1160,1085473625686335657),(1161,106115490046112),(1162,1292583126337929242),(1163,1080943079768596527),(1164,14020088508102268911676),(1165,133605361270938),(1166,13577366650333239574576),(1167,7084252354570109820987),(1168,14094229639),(1169,125359158337730),(1170,8043618171433854951451),(1171,120407194755214),(1172,7084401006900703273116),(1173,14094557319),(1174,7084387452663326171179),(1175,101716503879814),(1176,100617260744838),(1178,133603213631654),(1179,16376070249),(1180,1094477526070542490),(1181,134156727894211),(1183,1585329197751205905),(1184,599219503048451557601918017682),(1185,3023201),(1186,9335110971468977643707),(1187,4169432588351288246304),(1188,8154384215269987958920),(1189,157786428899360),(1190,120410617782426),(1191,1094498968359362743),(1192,264946977058585738679398146062),(1193,18136064199188913963876366),(1194,8634067138824709456076),(1195,11806479192865420607517),(1196,4169401060405050687502),(1197,13356005721448725102666),(1199,3579028655864109285390),(1200,123617277192009961460531234),(1202,12765709902292852490266),(1203,190771777732640),(1204,3579082731498653351962),(1205,1099011914909311159),(1206,13577312604388663763017),(1207,1139544311690125506),(1208,3579028681705518579744),(1209,13577312604388730871887),(1210,133605830877362),(1211,97318457368710),(1213,113810125045899),(1214,309517654212968340240143351840),(1215,1589839395724034140),(1216,827014676003959742973000204302),(1217,16912924796),(1218,133055537864839),(1219,1094498968963309715),(1220,4612172457219889520669),(1221,2974049),(1222,5866771760855215292512),(1223,94904624852840169098043423),(1224,109413756493959),(1225,111225344855148633803726895),(1226,139104530301148),(1227,15302631627),(1228,133604757135541),(1229,12765561280206010277917),(1230,12765561280205473407007),(1231,1058466873409683661),(1232,981886983817895994),(1233,29319845686895725909377038),(1234,3579082724901046706193),(1235,986403780672577675),(1236,111225787599529900205940815),(1237,1418702609883824188),(1238,10738720907),(1239,10551785325185745502233),(1240,29319845682366284873023505),(1241,96718234826095207838384153),(1242,106114483200145),(1243,104576695564619044209549341),(1244,1292595222710714416),(1245,8377236837509392865375709563412527),(1246,57128644878783260614418486),(1247,1032515441575152628765896966170),(1248,134156726722611),(1249,24181431311140196295327761),(1250,981886983818403975),(1251,869295344739156113),(1252,133603012305043),(1253,129361814499863264477052954),(1254,1139540462862344379),(1255,7708226831593123118503808989888592),(1256,37782510941170765541015584),(1257,27808651527870649867649046),(1258,563003284097728541),(1259,1139544860908806301),(1260,1950091627960090650),(1261,87971601719431),(1262,72542670448848202592682128),(1263,927828394320977935),(1264,120960976511003),(1265,1139544862318100653),(1266,34155991687204313848217632),(1267,12322934001327489499150),(1270,12765628834750780817487),(1271,12766097217358431739983),(1272,1139536064882950301),(1273,1558361475721683018),(1274,86441553765684210439553055),(1275,11806353092076122865689),(1276,14020088509751939129436),(1277,1558361475721682970),(1278,1085473625686122641),(1279,1720391),(1280,1801502528748806162),(1281,1139544311555612853),(1282,235851754373152),(1284,4612208489316651335712),(1285,176478126571552),(1286,1058466873409495179),(1287,5132029044302060292531397067882630),(1288,1139516821147566234),(1289,309514329630138465305336471574),(1290,73449401720555920811966598),(1291,846779546028187787),(1292,1058449279075721355),(1293,101167351947411),(1294,1058452027854921882),(1295,10588994098295986184221),(1296,1094477526137757862),(1297,1026942225773772957),(1298,15570763893),(1299,869297544030838929),(1300,106115490046128),(1301,37782916796570231252451357),(1302,1139544862318362829),(1303,1089973376687325330),(1304,11806479192865622130720),(1305,6715317473095985897526),(1306,11806479192865622065184),(1307,1139542659402473640),(1308,1139539913106481325),(1309,102816619479187),(1310,1139540462862180509),(1311,932347937874485393),(1312,1139544312495145137),(1313,309514329630138468605683433504),(1315,113810192195729),(1316,932333094467485841),(1317,34155733428288629485338655),(1318,1139544861915447469),(1319,14020088505352482938909),(1320,986394433816969373),(1321,123616834470152191827386402),(1322,282280554205729115229634494482),(1323,1058448728715903115),(1324,111230178284951948858630252),(1325,11843372707404541722672),(1326,123615100291544634567647238),(1327,11806479192865420779552),(1328,114859759342597481028821024),(1329,117269494144196338226946082),(1330,37781330205425513064038426),(1331,122407096840658888262115334),(1332,13429788193594314203180),(1333,11806208973589042167833),(1334,122105197422654854925770786),(1335,819754099772031030),(1336,7158178974346951868550),(1337,9334917295240497021067),(1338,309514329630133965006056054801),(1339,282280555164973319511150526504),(1340,3579082731498653696032),(1341,6899902026121131114550),(1342,3579028681705518268430),(1343,1094478076094660755),(1344,73146875104243433854058664),(1345,7121294492848293650486),(1346,8597119583838905966732),(1347,601707171482019217629267410998),(1348,133605830910133),(1349,846779546028318867),(1350,226505905635360),(1352,94905289007702009469853725),(1353,72542670403805058888892465),(1354,100062001111097),(1355,41875550224940676663520618621694238746),(1356,936862535503716487),(1358,98967590600806),(1359,8966135548799832473746),(1360,14094549126),(1361,120410348871814),(1362,133605831172274),(1363,133605831172277),(1364,16616688737389691836617105506075492358),(1365,8966135553747634798738),(1366,309519165923712737481087778833),(1367,981890278393331745),(1368,264946673646399610962649014289),(1369,13892403296),(1370,1135039063399309484),(1371,100617260417071),(1372,8929061901823105974406),(1373,2089335797133173826439968242941962),(1374,1139544860774596764),(1375,626471413319534464676559814811),(1376,309519165923789295375412863002),(1377,1085473625619234989),(1378,1974499),(1379,1080943082251624495),(1380,1085497266528526512),(1381,8670987648569556943002),(1382,8929061901823105974415),(1383,96718677547955175890878481),(1384,134156727959730),(1385,68916926165309426488320144),(1386,7600923336362504347663),(1387,15302549708),(1388,105565330923584),(1389,12886392896),(1390,13825917006),(1391,16107618416),(1392,1491040),(1393,134156526223527),(1394,34155991790794801254899726),(1395,8412584591307564245127),(1396,4169401053257889218574),(1397,1585335794820972573),(1398,160949132097932079029763121166),(1399,564559297937638673671957897362),(1400,837768498281513018),(1401,986391134678106271),(1402,846779545692659851),(1403,133055739748507),(1404,864790096045736000),(1405,7084337941660231131200),(1406,7084391984856363483200),(1407,102816753819818),(1408,833262149740863630),(1409,1080977169931051089),(1410,106114684625056),(1411,1099011912761753775),(1412,74055561757846763080106128),(1413,16912449651),(1414,12322906976431257542670),(1415,87971601817747),(1416,133604488405126),(1417,788217355763310608),(1418,8377239354492949303023205873852442),(1419,8634062630277010899082),(1420,96217939001479),(1421,100617260753031),(1422,1026926830329102471),(1423,824246152782291087),(1424,986391685037899935),(1425,109412078534791),(1426,62266099893248066233385094),(1427,139104530301116),(1428,869297544769216672),(1429,842274847292006575),(1430,1139513522210095274),(1431,8855491084563197567006),(1432,6494042137350181625991),(1433,788223404620783751),(1434,9335115476167445463228),(1435,76472122120488911333630093),(1437,12987016787981905813536),(1438,1139531114798727325),(1439,87421711761553),(1440,10604142622),(1441,7490215850328657715346),(1442,139104060137653),(1443,842273747310370950),(1444,8892393620597372297385),(1445,623980117333641117526459252892),(1446,8043492043707663343646),(1447,12765628834750780792858),(1448,11585037196439035723823),(1449,1932106369059119136),(1450,9298140884736309698590),(1451,794833976715789493584905240608),(1452,133605830877331),(1453,869297544702066861),(1454,106115154460838),(1455,4612208489316584226848),(1456,869295345141883040),(1457,134704335896755),(1458,9298212923638247186507),(1459,1139516820946280621),(1460,101167352127657),(1461,1089987120784138406),(1463,869296444452093982),(1464,842273746303697030),(1465,1053948428093325418),(1466,8855364996965891448886),(1467,7121262966551994310710),(1468,7600878300365559554063),(1469,1585329197751590944),(1470,8929061901823173083271),(1471,837756402579759239),(1472,58337386136415646721384502),(1473,235851754471456),(1474,76472970648196653763477643),(1475,1139516820879220912),(1476,119858982084698),(1477,869298094457921712),(1478,74055635513298410416627854),(1479,13825523795),(1480,7084337942760615280783),(1481,37783101309056312685330464),(1482,134156526223543),(1483,7084265882967285121088),(1484,7084252339176946802713),(1485,57128054056024804384047118),(1487,7158165463547801387146),(1488,927820695659610193),(1489,6863013049819072610419),(1490,58337459954917691727519774),(1491,12765628834200420999194),(1492,13355924648408021327914),(1493,1085473625619226797),(1494,1139543211641364653),(1495,465521978879489530049099808910),(1496,8412557571359201657000),(1497,13614206068893428342816),(1498,8412526040113757872262),(1499,869297544769167533),(1500,2515266397298923014271456770277404),(1501,106115489980585),(1502,1012654900665982928595003260938),(1503,990912328102273181),(1504,68915671624569631903293594),(1505,1090000867967975594),(1507,828762948696875143),(1508,1094478076094898346),(1509,1085473625619226792),(1510,68915671629080378624761991),(1511,139103523545307),(1512,101167351849095),(1513,986388934379659398),(1514,9298249016762938327209),(1515,58639802135318488211865734),(1516,124806986391724),(1517,8043645193034236928064),(1518,133605361016971),(1519,19647258430254539801411598),(1520,864777996719628321),(1521,856725237389638869256136818714),(1523,1026919682631098536),(1524,927840490828922958),(1526,133605965389978),(1527,3367548648892260790728930442054176270729756678),(1529,1139544311555645621),(1530,8966176069101918019757),(1531,11806425149670160719904),(1532,11806208974138932191257),(1533,927794302950825999),(1534,9335147005211651268781),(1535,264946674495093971136369180698),(1536,109412398870107956040917039),(1537,869298093920878737),(1538,869297544030847121),(1539,27808651491857247890653210),(1540,86441553675605619815735313),(1541,960679253586773158480243392546),(1542,15975317252734481530905),(1543,123315045737123898500644930),(1544,106390084321065885076029457),(1545,1094477526070321287),(1546,117570471193471488694116358),(1547,13577312602188029632529),(1548,1089990970416709766),(1549,1445740694684819470),(1550,12765583798204147130397),(1551,1094498966547316883),(1553,14020088509750865256508),(1554,199567870754848),(1555,122406174417886809864421391),(1556,950361788171845811),(1559,52174511276858908223245567086349860904),(1560,116010826260627),(1561,3732416480631746550397719739105311),(1562,101167352111273),(1563,13577312604388663779376),(1564,11142662183460473749518),(1565,11142306355109513519118),(1566,12953510066),(1567,68915671624574580175495336),(1568,66497856833793073716871316),(1569,1825580289944514897476308764278790),(1570,1094503916228755635),(1571,1002758937318736161087940681743),(1572,132503433527430),(1573,10551893420373096783894),(1574,9335137994166320513212),(1575,9335137994164575633565),(1576,8892357563211104788625),(1577,15369650290),(1578,23878683284360327426474001),(1579,856725236946700783730016108570),(1580,279807093454708262015361998880),(1581,104576695564622343550132250),(1582,8855419025868774957083),(1583,279803768724178326555694850080),(1584,12214992912),(1585,15975290212992829071374),(1586,41874373622328765723465496250787741743),(1587,8855279415932480438384),(1589,792372905793825371783038238734),(1591,12482723895),(1592,1914091971288039472),(1593,166582521921568),(1594,1103507265045233832),(1595,8707655931444491026493),(1596,6863008500583537827867),(1597,264946673867810079443064709137),(1598,166029410197518),(1599,1094478076094881946),(1600,8855491110951476633678),(1601,15348200029416728420384),(1602,1080962878159519856),(1603,7600761173241754034209),(1604,16241918016),(1605,10671570977),(1606,8080520683829738029195),(1607,309520072839559989372977274906),(1608,1026919682966642856),(1609,10551803340134145040398),(1610,309517351944682983435171766286),(1611,5801348568476083368658189708288032),(1612,5801308950768048777652101878333487),(1613,1139535513248047272),(1614,9335151511563211907253),(1615,1094498966950027442),(1616,8855491099955487432747),(1617,7121285486749288890523),(1619,7600896314764337471503),(1620,133055538389127),(1621,8855364976073895190575),(1622,4421951574413229725848783705735182),(1624,120410416078987),(1625,1080969471202172961),(1626,105559626096671),(1628,86867928686625),(1629,1490968),(1630,842270998598467723),(1631,86871888371745),(1632,16242032718),(1633,12885844032),(1634,8634067138824709456011),(1635,8929151952371149709393),(1636,990912328303599755),(1637,106114214764689),(1638,1715904447336759322),(1639,46528334586882875688620297865438298118),(1640,13577312604388730609711),(1641,15704965226),(1642,927827291655487521),(1643,1080949679992872993),(1644,264946977058585738679398121486),(1645,383793754338753357110657146894),(1646,9298212957725321977899),(1647,874044004309795995606527475792),(1648,828761299496566952),(1649,309517351981630540618521763869),(1650,16107798640),(1651,115462546849975),(1652,131957100494895),(1653,133603750527158),(1654,9298249016213182513320),(1655,16107069552),(1656,16242311280),(1657,14161445013),(1658,8412539555311089189032),(1659,264943046905883796468719206431),(1660,1139544861915488429),(1661,8855387517168890831015),(1662,1139544312495145127),(1663,113810125045895),(1664,8412584595705275089031),(1665,309512818472836928721450778650),(1666,856730678146176996341057290266),(1667,12483739706),(1668,69291121041790809157195973726378098714),(1669,12765561280206010277919),(1670,14631223386),(1671,264946673646399610962649014286),(1672,309517351501898090115840081937),(1673,1094498968359518391),(1675,282280554095039643588122443799),(1676,309514329630138468605683433497),(1677,104881066652667023689252890),(1678,309517351981630540618521722909),(1679,105565330874401),(1683,8966067981611013931187),(1686,1032515439619671655611281924127),(1687,710651029405472784137509625887),(1688,279803768724178321057532600345),(1689,1925166),(1690,100617260425262),(1691,129200200097841)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2575820,get4 s2575820 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2575820 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbac41089ff1051 0x20741e18451086e 0x220c46087ef0fbe 0x1b140d584950c76) (w 0x30ec29542eb88d2 0x23f403980790512 0x18ac38543878a3a 0x1454410841d070e)) (q (w 0x171c2f6848d0fde 0x125431f88e90c8a 0x11a436287df0356 0xff43d482eb102e) (w 0x248c3fe848907ce 0x3412175c023101e 0x18ec0c08883020e 0x10744ac849100f2))) (q (q (w 0x6c439883651042 0x1fbc40e83c308d2 0x6544b343658fbe 0x11a41b2870b133a) (w 0x1f7c3f7881d0786 0x1d6c1fd43658d8a 0xbac1b288170a3a 0x8e011848d0ffa)) (q (w 0xbae29a89290af9 0x301a1b2c33f1395 0x1b5a1c3c115067e 0xfee3e887cf183a) (w 0x1e6c36d818d0df9 0x276432244f38d8e 0x19b445e44f78562 0x279227dc3210562)))) (q (q (q (w 0x14a63cd87f91742 0x14be0d385d70f35 0x166464b82250649 0x1f0422986370b8e) (w 0x349c2a145418636 0x300a2bec66d160e 0x321c3cb45a3836a 0x18ae43b89ca8baf)) (q (w 0x2d3c31b859909f5 0x1f443fb86db022a 0x6e4065854089f7 0xbf40a485ef09e6) (w 0x132412c851900e6 0xbac1b982c90aca 0xac416e84370882 0x11a433688bd0a86))) (q (q (w 0x8c2a78abd0636 0x122c1ff83fd07ee 0x16644dd811285d7 0x44e11286450c76) (w 0x12442eb841d1965 0x27bc2a14541892a 0x175e3368cd315ba 0x266c22885b307f5)) (q (w 0x220c3368543086e 0x13ec17585410c76 0x8c2a78abd0672 0x44c24a42eb88d2) (w 0x2c521fdc7d919aa 0x44c37085b3822a 0x107466b41138c76 0x44c1fd84950922))))) (q (q (q (q (w 0x15f41888b948227 0x1cc2a78039193a 0x13ec17580390226 0x2af419c831b08d2) (w 0x3262089c0230a9e 0x132428c80730292 0xc040fe85c70636 0x183c4fb83030ece)) (q (w 0x1b640d084950c8a 0x2af419c87e108d2 0x1e6435b80230a9e 0xc0c3b38b950293) (w 0x191430789f70602 0xce42348799092a 0x684011854f157a 0x44c3f086b70db2))) (q (q (w 0x157417e876685d7 0xc5c0fe82110fce 0xe464e836b0e4a 0x153c55e811305d6) (w 0x303431b41138046 0xce41b684510f3e 0x22ac21b83010786 0x236c47288030d76)) (q (w 0x27c43f987e50faa 0x44e01184690226 0x106c1d784c30779 0xe0452980fd0c2e) (w 0x3b428a87f90706 0x18142db815701d6 0x1e6c08a819f162a 0x1f4435c86db0fea)))) (q (q (q (w 0x153c3f887b30e4e 0x6ac44a40ed8672 0x1b4437180fd8512 0x147403985b30d46) (w 0x3b428a85410c76 0x182076c3390a9e 0x2e8404180bf0062 0x61c0d98a930d2e)) (q (w 0x1c9c3d987f10722 0x342a018c7f90fa2 0x222446385f91382 0x1bf40c482990b7e) (w 0x4543e880730062 0x1b6c2d985b70b4a 0x7fc18b8a410a3a 0x33e401c86b90e42))) (q (q (w 0x157436640318a9e 0x6262d986df055e 0x1b74153c2a71609 0x18ec24a81870e96) (w 0xd9c0188d330312 0xce42a780ed19f2 0x225469b87ea8063 0x68419c87990292)) (q (w 0xc43f086b70db2 0x153c55e848b07ce 0x3b623480230226 0x3ac1d8811102ad) (w 0x196430e85cb008a 0x4bc12684f90cae 0x230447484c112e6 0x18ec31f81fd0b76)))))) (q (q (q (q (q (w 0x2cec0ff83170c8a 0xd9c3f58725083a 0x684076803919f2 0x1f8435b86d90fce) (w 0x1ebc3f187230f9e 0x2af41f383390062 0x153c2b484690916 0xc608984cd0046)) (q (w 0xdb403980fd0f3d 0x22ac672851d0672 0x27c428a87f30d76 0x8c0898031090e) (w 0xe9c244402388d2 0x8e45c80228063 0x2fda022c10f135d 0x157436f40eb9102))) (q (q (w 0x28402e40ed8d9a 0x1a3403d878280bb 0x3f63bf878b00e6 0x44615f822f0169) (w 0x482089ca170c81 0x11445a7804100fa 0x18ec46088830812 0x1061e1841f092e)) (q (w 0x1c1437a86e90d0a 0xcd4088833280fb 0x1e8c03d868e8223 0xaac57841218f2e) (w 0x219c3974149854a 0x15c09681c682af 0x1e0a0c4cbc909fe 0xe243ae424d910a)))) (q (q (q (w 0x19b407e81af0aba 0x3f6234824d0f12 0x344c126c43714f1 0x1bc40cd8c6f0eba) (w 0x1de41e1878301fa 0x8c234877f0f16 0x3f628c866d091a 0x2b8466983c314f1)) (q (w 0x14c4181868a8557 0x32ec30783c3070a 0x2b8424a864519a6 0x157c29a827b18a2) (w 0xaac21b85490a86 0x1c62155c66d1512 0x23340c085d3012a 0xaac3cd8121035e))) (q (q (w 0x1464234807315ba 0x12241fe83f70752 0x48607e848d0252 0x482155c2c312e9) (w 0x3f409482ab1916 0x1a2a090c48d0cda 0x171c4ef807d10d6 0x32ec29a864518a2)) (q (w 0x15242a1855f092a 0xf0c2988a79086e 0x2b74570866d19a6 0x8c234807305d7) (w 0xfdc1d48a89029a 0x123407e848907fa 0xdb628c81210cda 0x2f840fc819b15b1))))) (q (q (q (q (w 0xaac090836d15c2 0x1d9a07ec66d01fa 0x1e043f3855d0556 0x3f6011866d01fa) (w 0x341a090c1b11169 0xdb6039878301aa 0x484039819105d5 0xea4544814d08d2)) (q (w 0x122415683fd07ee 0x8c28c866d06da 0x2f2a156c0fd091a 0xdb41ab82ad1222) (w 0x3f424680230a32 0x1d3406a8b88855b 0xab43f385190fc2 0x107440c40fd81fa))) (q (q (w 0x2cec1be891c855b 0x194c33f88770cbe 0x4a402e42eb883a 0x1e6c54a852880bb) (w 0x4b40e3833086db 0x285c089837d90ce 0x6ac50589b28227 0x1e5c3ed87650d6a)) (q (w 0xf0c15643898fa2 0x1afa156c40d0816 0xe9e3b888191a62 0x315a1dec5330ff9) (w 0x20821d3cb4f074e 0x31621fdc7a917ee 0x1e0c03984ed110a 0x1e2c3c887790f1a)))) (q (q (q (w 0x3ac48c441b8efe 0xf0c5d0862681d7 0x13e63fb87f90d2e 0x55c1bec13106f9) (w 0xa240468aec82af 0x1fe454a86fd0d72 0x1ae40c9879b0ed2 0x260227dc79b0dfa)) (q (w 0x32ac3ab452985e2 0x1f7c64087db0d26 0x209427c45338fa2 0x14a462544f98ff2) (w 0x17b42e388c104de 0x1f424b86450c76 0x13e4581852993be 0x59c0c381b50a66))) (q (q (w 0xccc10f804f057e 0xdf40ab833514fe 0x13e0398357029a 0x14cc0da8c051a01) (w 0x1f5437c86b5032a 0x13e20abc3570fa2 0x5740da8335043e 0x64466d437d86ae)) (q (w 0x2c7412889b5066a 0x2341be838f071a 0x11a43f987f70dfa 0x87c294425186ae) (w 0x5740da83351606 0xd5c0a68469030e 0x6440bb807c86fb 0x247439f407d93be))))))) (q (q (q (q (q (q (w 0x21a4602841d16e6 0x18cc2e388e900fa 0x84c13d83a70c6e 0x137419a407d862a) (w 0xe3c1c6807d020e 0x1c0ab825106fa 0xd5c0a68469009e 0x612027c12100e6)) (q (w 0x4a458c407d8252 0x9462ae875c82af 0x23f444280411625 0x1c4c0a6846902e2) (w 0x12e403240418ef6 0x18ec460867f1052 0x104378819b1676 0x1de420d825116b2))) (q (q (w 0x1dfc3c583c308d2 0x1063c187910f1a 0x2bc45dd816516c1 0x19e406a80730526) (w 0x1e0c02082510622 0x71a020c66d0f12 0x8dc02e414d846e 0x219c2e98bd680bb)) (q (w 0x55c089805d02ca 0x161419a405d8252 0x323c2b681070cea 0x1492128c4ed0786) (w 0x175c4418ae10c76 0x2cec1c1879a86fb 0x2ccc1148197048a 0x152405a8aa10036)))) (q (q (q (w 0xe6406b821f008e 0x21dc2cd84d9086e 0xce41af860f0cfe 0x94433e86750cf6) (w 0xdf42a58c8f0ada 0x19b41e18adf09da 0x2a24669898304ca 0xea41ee805d0cda)) (q (w 0x1042448add07fe 0x11a424680fd0046 0xcda02ec0fd0a42 0x2c6c0c4815f029a) (w 0x2d6429080d78586 0x3f4020805d0cda 0xe3a02ec023091a 0x2eec573811102ba))) (q (q (w 0x13a088c3570226 0xea402e8111047a 0x8c0208a890912 0x10633680fd091a) (w 0x12345c48b5901ad 0x8c02087810fce 0x10607e85210cda 0x8c683404f8a2a)) (q (w 0xcd40b2817e80bb 0x2cec57040d78252 0x17ac43b817f030e 0x87c03e807904d6) (w 0x1cc234828901ae 0x35e56f8adb0252 0x316453083071815 0x183c452858318be))))) (q (q (q (q (w 0xf14387876b0ebe 0x18f407b80f5072e 0x20fc5258d310c8a 0x2b7c0fc8cbb092a) (w 0x35c27d89830946 0x35e03984690712 0x3f60d5830318bd 0x1474246851501ad)) (q (w 0x214a06bc04100ba 0x5dc2058107097a 0x1dbc2f685c71182 0x34c40ca86450c76) (w 0x7e465d8491011a 0x2b7456f8ae1083a 0x48428a807306ae 0x11a406b851d00ba))) (q (q (w 0x8b206bc041091a 0xc1c18284b70ba2 0x317c09785ed09ea 0x1ab4442864518b2) (w 0x147403982890922 0x1e1438984cd08d2 0x1e3420e87790f12 0x1e443c1804f0efe)) (q (w 0x24e2027c0410046 0xaac2728bc902be 0x44602080d7091a 0x354699404f809e) (w 0x35c02781110f06 0x3434027c0410046 0x7942ef822c81af 0x13d451085cb0bda)))) (q (q (q (w 0xc0418383050c8a 0xa2462f8b3b18b2 0x44428a87ea8223 0x11a43cc86b7155e) (w 0x1fbc39187e3099a 0x14743a687cf0fc2 0x104011878101ae 0x14743a680d5009e)) (q (w 0x10402780d70fc2 0x1b444a887a28083 0x3565a68704809f 0x61206bc3c31349) (w 0x2902088c17f1722 0x62c37e41898426 0x1b6c3fb87f90d2e 0x13c3cc418b8fc2))) (q (q (w 0x26c462e8c17009f 0x130413c8079195a 0x13a11ec1fd19fa 0xc04580838100f2) (w 0x18fc30788e9047a 0x2c0c2a081f90c8a 0x2b740c484f30316 0x2a1410c81fc809f)) (q (w 0x6e40c4804f0196 0xfdc1ff80b50222 0xce41b083270752 0x2a2455e8abf0916) (w 0x11a428c866d160e 0x13e020854f00ba 0x2d42648b4903f9 0xfdc290866d117a)))))) (q (q (q (q (q (w 0x122c2bc835d06c2 0x153c02e8319157a 0xdb2027c04f0082 0x1e920c5c79b034e) (w 0x62c3a58895025e 0x2852097c38910aa 0x2524047817b012a 0x86c097817b8196)) (q (w 0xffc1fb84690982 0x7a40d388be8317 0x21543b4879b0fea 0x1a3c2dd806083d3) (w 0x1c5c3c986d10d5e 0x1d2c2a088950c8a 0x74c03c801b03d2 0xcdc083813b0306))) (q (q (w 0x6f42e9885503fe 0x2b6a030c12f094a 0x1e40f4874b112a 0x6f403083290302) (w 0x5ec19c807310aa 0x13940c581fd0432 0x1cc23485150312 0xffc1fb83390a3a)) (q (w 0xd741b081cb0916 0x13c22c805d157a 0x4ba030c0410a9e 0x1bca097c4c1150a) (w 0x19143cc86d118c6 0x277c0f48541112a 0x7f410c80cb10aa 0x6e428a8189025e)))) (q (q (q (w 0xffc0e5806109e6 0xce41ae836107ee 0x14740398abd0916 0x11642a7805d08d2) (w 0xeaa027c041009e 0xd642fd88ab07fa 0x1042a7805d009e 0xd8c45583aa809f)) (q (w 0x10402e804f090e 0x13fc02b8bc8809f 0x1760048b1080af 0x694336824d0a85) (w 0x1de42a784690d9e 0x1dfc3c0878b0786 0x27c401180410f06 0x18601187870082))) (q (q (w 0x14543c682891129 0x1e0c0d28abd0672 0x1de42a784690d9e 0x18428e80730046) (w 0x1e1c4f840618082 0x8e020802300c2 0x19b45fe8bd905f1 0x2e52030c0630586)) (q (w 0x18401183110072 0x8e020804f0a9e 0xc4020c54f0a85 0x8e01183a30742) (w 0xeac018c3a31275 0x227c4ca854f0a0e 0x18615e8ce0809f 0x32e36f83470f11))))) (q (q (q (q (w 0x1dfc3c589510d9d 0x2264330412f8f02 0x62e23787ec82f7 0x5fc07080510c35) (w 0x183c5fc41d38306 0x1f2440583aa83d3 0x8f615d82f88437 0x1dd415782890f4d)) (q (w 0x1fb2128c7fb0cca 0xc4c61f42bb9546 0x2c6c17e8a2f04f2 0x312193c00903ee) (w 0xc342f080690076 0x202c3328775064e 0xdb6046840a864f 0x14d428b82a5198d))) (q (q (w 0x10542b085570a12 0xe26183896086fb 0x2d721d1cb670bc1 0xb9c16f8a2904e6) (w 0x1dd43d382af00e6 0x155a173c7fb0cca 0x132c2b382e70746 0x148c3fd82af00e6)) (q (w 0x19943ba87a70622 0xabc0398311186a 0x1fec33287750f4e 0xb9c28c881e85cf) (w 0x1dd43d382af00e6 0x1262173c7fb0cca 0xb7c57143a3998e 0xbf428c82cb05bf)))) (q (q (q (w 0x3c332877505f2 0x242c0a18b84874f 0x202c1d3851f1832 0x7dc0f882f90a32) (w 0x3c332877505fa 0x71461886ea874f 0x1f2417e81f7074e 0x333a1d3c6650eea)) (q (w 0x44438443dd819a 0x18142fb8321021a 0x237c37288d513ee 0xb2c06f80db0436) (w 0xb9c1bd87fb0562 0xc4c18685e10602 0x19943ba83a70d86 0xbfc3ba40db8f1e))) (q (q (w 0x9840b6410d8cca 0x1b9438684690b02 0x61410083c30e12 0x37440d841d0fda) (w 0x9dc3ee8aa301c2 0x207c28f86eb0a3a 0x4340fb81c50a32 0xc342f087c901b6)) (q (w 0xe9c36181ab0626 0xb9c3fd86650eea 0x8043f640db8f1e 0x31243ee8aa3103e) (w 0x1fec33287750a3e 0x1b940d5851d1036 0xc4c18685e106e2 0xe9c33287750d86)))))))) (q (q (q (q (q (q (q (w 0xbd40e282e70ff6 0x36c3c787c903ee 0x36e1d386650eea 0xb2c5b580090dd5) (w 0xe9c18680db021a 0xe1206dc6650eea 0x25c34f40dd96ae 0x37413d8291175e)) (q (w 0x207c28f87dd083a 0xd8454585190c36 0x178418080db045e 0x1b0c0d58313061a) (w 0x1fec3328775074e 0xfe421840db85ce 0x244034832704c6 0x37413d82910d3e))) (q (q (w 0xc0428c881f083a 0xb9c3fd86c30356 0xc342f080db0462 0x19943ba83a70626) (w 0x1f7206dc51f0fba 0x1fec36181ab16f6 0x207c06ec51f05ce 0x27dc30688770a32)) (q (w 0x1b0c18080db0672 0x36e17387fb074e 0x2e605c851f198d 0x2e434f8295064d) (w 0xc342f087fb082a 0x19943ba83a70626 0x1fec0d584988173 0x2e605c86c305ce)))) (q (q (q (w 0x9ec3c78339175d 0x183c1c28a310702 0x6ac18080b90c8a 0x208c17387fb0d86) (w 0xc342f0823101b6 0x19943ba83a70626 0x1b9419c81668173 0x1b0c0d589570702)) (q (w 0x331c41782e70ff6 0x14402580a10376 0x3c05c8091014a 0x6ac186830106f6) (w 0x19943ba83a70d86 0x36c41182e70ff6 0x2ac04b83a28097 0x21dc17387fb0356))) (q (q (w 0xa4440f40518c1a 0x28628f80ae8123 0x6ac05088bb0745 0x21dc17387fb0d86) (w 0x11bc15d40ab8c1a 0x1fec0d5809f092a 0x186c306887705ce 0x1b0c06d882300a2)) (q (w 0x23ac24b409f8096 0x49409c8cc7015f 0x27c05080ab015a 0x183443b80510c36) (w 0xb9c3fd86c30356 0xcba028c04b01b6 0x24434f409f8582 0x27c30d80970a32))))) (q (q (q (q (w 0x1b943c78339045e 0xe144ab8a310702 0xc342f0830100a2 0xe9c36181ab0626) (w 0xb9c3fd86650eea 0x14602580db1046 0xe1440f8cc714b5 0x206c13d8297052a)) (q (w 0x8bc28e8baf0a3e 0xc4c18685e10602 0x1fec1d386c30356 0x14406d882305ce) (w 0x432048c6650eea 0x7dc1d3830d0596 0x25e33287750c36 0x8bc048825904f1))) (q (q (w 0x178430d81f7012e 0x1dd41d38313061a 0x12e028804b0cca 0x2294551818b1231) (w 0x1474303881f1036 0xce44fb851f0a32 0x1b0c18082e70ff6 0x2406d8823074e)) (q (w 0x21dc06e404b8096 0x2ebc3c740918c1a 0x2441c28a3104f6 0x6ac1808519103e) (w 0x19943ba83a70d86 0x36c41182e70ff6 0x432025c04b00a2 0x17dc18f82b104ea)))) (q (q (q (w 0x1e3c1a08a310c0a 0x208c025821f045e 0xc342f0830101b6 0xe9c36181ab0626) (w 0xb9c3fd86650eea 0x14609a8bc08097 0x2ee2048c20304d1 0x2fbc123831d0212)) (q (w 0xe0c134891d05aa 0x183c2f688e9070a 0x191431f84b7098a 0x25e24c883d128e) (w 0x2242d083dd184d 0x28619a878e813f 0x8842788c3709ad 0x7c1018aa88157))) (q (q (w 0x9b413580cf008e 0x171c2f6817902ee 0x3d418440b985aa 0x162c2e485830bea) (w 0x199439c87c71012 0x91c3dc826881b7 0x12c3ac86650eea 0x42628a881a81bb)) (q (w 0x2e404685170fb9 0x1f1c40483850706 0x12c3ac82e70e72 0x1fec24c86450c1e) (w 0x4141dc8034821b 0x3ec182838105b2 0x142ce8a630b56 0x33c01080490b06)))))) (q (q (q (q (q (w 0x312c1b6840902ee 0xa0428b87dd011a 0x16c4460810d050e 0x191431d860f0b8e) (w 0x1ce43e388090932 0x1d6417387fb0cca 0x309426c40218096 0x185c1e18a6908d6)) (q (w 0x10642c78c430cb6 0xdf443740fb882e 0xbf407d803f047e 0x87c13781e5003e) (w 0x208c28a83351036 0xcec1a583490f1e 0x1ce43e38809059a 0x148c3fd86650eea))) (q (q (w 0xb9c13e808d0042 0x312c06785ed020e 0xce402587590b8e 0x1254461840c81f7) (w 0x2ee40f78c0f097a 0x11c085804904de 0x17b40468c150b1a 0x16442e38c4b019e)) (q (w 0xc7405040498b9e 0x12400f826f043e 0xce407d8a6d14c6 0x1ce43e388090702) (w 0x8420c808d0cca 0xb9c13e82810ff6 0x171c62585ed020e 0x1263ee804b0eb2)))) (q (q (q (w 0x3dc2c680471871 0x29b42e485f50612 0x1dd439c87c71012 0x1d6413e82810cca) (w 0xb9c18080cf0096 0x3ee18286c28143 0x171c62580490142 0x1d6404682e70bda)) (q (w 0xb9a024c7dd0096 0xbf43ba40a181f6 0x1b45e640fb8cca 0x305423c878f0dca) (w 0x3140508a630b22 0x7ec012801b0052 0x2024405830101f6 0x19943ba87390f8e))) (q (q (w 0x1d6413e82810ff6 0x132413d82e70096 0x31403783aa80db 0x202c0fd80250052) (w 0x3ea012c04b0f92 0x1b94012c0250aca 0x1324036838102a2 0xeaa014c27b05ce)) (q (w 0x1f244058cf50a16 0x19943ba88d90096 0xeac283855680db 0x236403683130ace) (w 0x1f2440580290a6a 0x125413d86650eea 0x331c20a80490c8a 0x1fec01087dd0832))))) (q (q (q (q (w 0x14d426480248053 0xc4c036402584f6 0x15bc2a5852d0ace 0x2584372802509d6) (w 0x1f1c4048c0f15d6 0xa0433287750e72 0x1254173804b0eb2 0x1d2429a40258ff6)) (q (w 0x15ea024c7c91016 0x124036c52d0abe 0x125423480251046 0x181c30688a510ee) (w 0x106466384150052 0x9ec3fd80210fba 0x16444b082d68053 0x944114049981e))) (q (q (w 0x1fec24a846900da 0x1243a48822804b 0x1254012853509d6 0x16f445286050c76) (w 0x9f401481770b7e 0x1f24405827b0502 0xb9c39c87c71012 0x1d640468cc7082a)) (q (w 0x843ee84190096 0x278405940258ff6 0x2ee43f6822507de 0x164430b847908d6) (w 0xb542b484690ff6 0x1d6417383850706 0x20243e387390096 0x12618386c28053)))) (q (q (q (w 0x118c3f6406d85ce 0x136408383bf0786 0x1b401482470166 0xe141c180b90caa) (w 0xb9c39c87c71012 0x11a40258759011a 0x11e423581228053 0x142c785b50c2e)) (q (w 0x33c00f804700db 0x5dc136826b10ca 0x18142de88391896 0x202427e881b0052) (w 0x2343fd87390f8e 0xa6275804b0eb2 0x33c00f80470b1d 0x312c0bb826d04d6))) (q (q (w 0x28604685bd1072 0xbf412b8bcd03f5 0x25843c781ff00a2 0xe141c18a350602) (w 0x1b943f680a10c0a 0x208c4ea8c0f08de 0x1f1c404880b0052 0xb9c33287750e72)) (q (w 0x105c20c804b0eb2 0x943fd80210fba 0x202402489608053 0xb9c1c283830e72) (w 0xce42c08823181e 0x1fec3e388090706 0x422024c46905ce 0x11c2358c4310ca))))))) (q (q (q (q (q (q (w 0x185c23c80cf003e 0x312c0bb826d04d6 0x18142de88390142 0x1f1c40480290092) (w 0x12c3ac808d0e72 0x843ee84170832 0xe12010c0250ff6 0x2254322860f0172)) (q (w 0x2340128021092a 0x1ce43e388090fba 0x12c3ac82e70ff6 0x2a82010c7090a2e) (w 0x1b92012c0090e56 0x272c095887715d6 0x6144908107088a 0xd0455c8acd145e))) (q (q (w 0x9417387fb0f1e 0x1dd402580210a2e 0x20bc47740298cca 0x2f4434f8cc70602) (w 0x1d6417387fb163e 0x19943ba80210096 0xbf4180819c808f 0x60c03e89410dca)) (q (w 0xb9c3fd8047030a 0x12601086650eea 0x2dc46648b1f15a5 0x2a840e98c190c36) (w 0x145c01280290092 0x1dd402582e706f6 0x202c1d580210cca 0x4ec53940298f92)))) (q (q (q (w 0xb9c1bd8ab90c36 0x12633287750096 0xbfc2158c511591 0x1f44a081bd05fa) (w 0x145c02381850306 0x1dd4173837b168a 0x202c1d585070cca 0xa441180490f92)) (q (w 0x158c5c640478042 0x6144908af7145a 0x1240238acd145e 0x8433287750096) (w 0x208c3e4880b0756 0x145c01240218052 0x19943ba804b0042 0xa60948b3e8043))) (q (q (w 0x13ac2b585811045 0x72023c4690672 0x12dc458401d8122 0x12642f849f00fe) (w 0x183c1c280b90705 0x30542cb81748123 0x9a42c580db0bd6 0x1f1c4048225067a)) (q (w 0x207c12882e70e72 0x2ce02587590042 0x109404fc09f02e9 0x2ac24c81d101b6) (w 0x16bc2cb88770cbe 0x179c2f58839109a 0x1ce43e388090bca 0x207c12888150092))))) (q (q (q (q (w 0x21404487fb0042 0xc1c182804b0eb2 0x303c5dc40b985ce 0x19140ba849502a2) (w 0x3fc2d685b10b7a 0x109430b803501d2 0x74406d85a1012e 0x2e406e8bef0b22)) (q (w 0xc1c17e81e50166 0xe141c18301060a 0x1dd439c87c71012 0x2241f382e70cca) (w 0x12428d881b010a 0x207c12888150d86 0x1fec02587590042 0x25e3e4880b0756))) (q (q (w 0xc1c0e880db013d 0x1ce43e38809060a 0x94440a804905ce 0x2243fd8021103e) (w 0x27e0258759010a 0x185c01a80ef0209 0x161c2c781d10b3e 0xd60428089184e)) (q (w 0x3d408080cd02e9 0x12fc26785268167 0x186426281e70766 0x27c0598587006a) (w 0x21dc0558499084a 0x191c33f85af11d2 0x182c30685bd1072 0x206c04b86050c12)))) (q (q (q (w 0x12404480850a36 0x1fec39c87c71012 0x1d64010881f04a2 0x1b0c20288150096) (w 0x1f2440583ab07ce 0x2f4c1e78a98806b 0x6bc37284710fda 0x125449f84150d3e)) (q (w 0x1fec33287750932 0xb2a024c021103e 0x286c256894111b2 0xe1418082fd05f2) (w 0x60c02486450c1e 0x1e401a8709030a 0x94417386650eea 0x12c3ac8021103e))) (q (q (w 0xd63e4880b0756 0x25e30785ed18d5 0x2740c280490305 0x1a7c3e4880b0756) (w 0xd404b8645127e 0xb9c025875904a2 0x8440f86650eea 0x12dc29340498ff6)) (q (w 0x18141368383008e 0x5dc2e185bd0bd2 0x8440f825105ce 0x11e40a804b0eb2) (w 0xd4407b811b01b5 0x7943008c0f11ba 0x54417e85cd0b22 0xe0c1808305060e)))))) (q (q (q (q (q (w 0x1ce43e38809070a 0x2ac24c84250d86 0x206c02388150caa 0x125402487090a36) (w 0x25c33487fb0c8a 0x1d64010881f04a2 0x19943ba82e70096 0x89c036409f806a)) (q (w 0x9ac43280f701ea 0x18142de883902f2 0x146c40d8047013e 0x1b0c39c87c71012) (w 0x1f2440583ab07ce 0x126421284950cd2 0x94401a80970c8a 0x1dd4173804b0eb2))) (q (q (w 0x1fec010881f0cca 0x126201ac0490e12 0x23404880478c8a 0x1ce43e388090e12) (w 0x10743ac825105ce 0x207c3fd80350fba 0x2352024c04b0042 0x60c17e81af1282)) (q (w 0x1e43118301030a 0x183c04b83850706 0x12401284990c8a 0x94401a87dd083a) (w 0x19943ba8021103e 0x12c3ac82e70ff6 0x840d586c28043 0x295a010c7fb05ce)))) (q (q (q (w 0xc0c1c040358276 0x12e20e88c48093 0x2f0a036c34f17ed 0x4fc231405980b2) (w 0x2ae2378450813f 0x2502059c6d51261 0xb040e240b98e36 0x33617e82f903ee)) (q (w 0xbf206dc31305f1 0x26a205cc1370172 0x37624a863f11d2 0xf7a074c98b00c9) (w 0x2ac437e40ef87e2 0x114a07dc6970fee 0x41c45d40ff820e 0x42628d866c820b))) (q (q (w 0x2182085c5091479 0x612086c11f122a 0x24058893101be 0x156454e40b1801e) (w 0x4e644583228247 0x59e3fa85590ff5 0xcd20c5c1931059 0x11bc24a41d386ae)) (q (w 0x80e1808c5e8403 0x2112097c9a1025d 0xc542a8421b85c2 0x94621384968463) (w 0xf8a12bc47108a9 0xcc2130c1dd0aaa 0x2b1464f83330e3a 0x98e15f81dd0a2a))))) (q (q (q (q (w 0xe3c1c682131921 0x95e08a82568427 0xa5e22f8b4308c1 0x239a15dcbc919e1) (w 0x8dc1f1863905c6 0xaec11c822f17ce 0x8e60fb81f1100e 0xb061ae83611909)) (q (w 0xbe211cc1f10472 0x201c5d88c8505c2 0x2a9467842cd83e2 0x1f6c40c89b70fd6) (w 0x220c28f851d0cde 0xbe418089570c0a 0xca46338707031a 0x1e9411c882103ee))) (q (q (w 0xb341af86e306aa 0x8e449c8cf08473 0xaea11cc2cd04a6 0xbe211cc239045e) (w 0x8e45d88c85061a 0x33c211cc1f1100e 0x1e3211cc239126a 0x1e6a15dc7eb023e)) (q (w 0xa2413442cd996a 0x11650f804485af 0xe5c1cd84d50f7d 0xb8e2ac802085b3) (w 0x5da173c5951325 0xc2603f84271372 0x3c0a08733162d 0xb9e1738bf6863b)))) (q (q (q (w 0xc9e18981f505f9 0xcd2197c30315d9 0x2bd21a4c3630252 0x23420643518476) (w 0xe8e1b0833086fb 0x33b21d3c4030755 0x1af21d9c2b90586 0xee638187f5032a)) (q (w 0x1ae437e81930599 0x220461142cd8946 0x8ec02c43dd8706 0xf7e5aa86fc80b3) (w 0x1fe21ebc3d70f35 0x23aa1f7cb031742 0x3021f8c1430262 0x2f52034c00700d2))) (q (q (w 0x242c17e40c18626 0xb0c05a83130182 0xf0c45340c18572 0x35e23780d687f3) (w 0x102667e82af02cd 0x1a5c3fb80831209 0x3ec3f0440d8f06 0x1f4467186da8837)) (q (w 0x1e0c3f087f70ffa 0x1084205443191d6 0x83447c8be68817 0x2edc0f88bb08843) (w 0x1baa22ac2fd05f2 0xbe45ca81f716c6 0x59a22cc31105fa 0x964670447980c2))))))))) (q (q (q (q (q (q (q (q (w 0xe4410589dc890f 0xc7c1a387fc8913 0x1794171888919fa 0x1fd40f2822504d2) (w 0x20940d886db1566 0xbe415882fd0912 0xabc3fc87830622 0x6cc523448b80e6)) (q (w 0xb74243448b8916 0xc444898391138e 0x82c1508ce0890f 0x2a0428d83688543) (w 0xbe40398ce106d6 0x1fd40fe82e286d3 0xda40eb821106ee 0x122c17e82a10716))) (q (q (w 0xc4417c8487036a 0xbf416f8073055e 0x59a0fec31105f2 0x302408387e117da) (w 0x9b42f5859702ee 0x1a5c412818700fe 0x122c37e81fd0912 0xbf40f287830ff2)) (q (w 0x1cc157831111ca 0x116403982af0fa2 0x2d9c51b8be883fb 0x12b45ae42a18622) (w 0x7f2118c2bd0462 0xabc3e842df8a2e 0x308a16fc07305be 0x22941908d0b0a72)))) (q (q (q (w 0x47c2df8889118e 0xb7a1b4c46f10c2 0xbe20fec1fd0a32 0xa8216fc2b90616) (w 0x7f41ac851f1776 0xc4438d81668543 0xa8403981fd055e 0x1c6c12783b28543)) (q (w 0x93e1888a2905f2 0xd5439080c101b5 0xc4447288e3049e 0x1f4403982af0a36) (w 0x7f41508073055e 0xd4c1398b8a81b7 0xbdc0f881f7176a 0x239406d8bb70182))) (q (q (w 0x36e0fe82a10622 0xe4127c0c105f1 0x7f406d8bab11ca 0x2eac12740db8622) (w 0x158c2a241fd8072 0x93e16182f9158a 0x22b2150c02d1269 0x24e412984210396)) (q (w 0x13fc170820d0586 0x94e16182f905fe 0x6340ba80f50d69 0x177c09f85890df2) (w 0xb5c11687cf0086 0x1b5c2de88390c9e 0xd7c30286070fbe 0x2f7c1bf824317fa))))) (q (q (q (q (w 0x2bfc14483390396 0x1c7c3ed87971792 0x133428d84e50f56 0x1cc497866d0036) (w 0x93c18d80db0cde 0xbe4106830103ca 0x94c08382c305fe 0xf3c209401b8556)) (q (w 0x6363368aa48087 0x98a0e5c2891941 0x245a3420d8a32 0x93e0928b3e845b) (w 0x3312131c0091545 0x11d468e42ab919e 0xbde0c9832e85c3 0x2cd2034c1d700d1))) (q (q (w 0x86401d430b9156 0x8ae0e0822a8433 0x162197c13b1919 0x12a41e540599432) (w 0xc26145830886d7 0x2b9205cc0b90821 0xd4402c43778106 0xd4601c86b280b3)) (q (w 0x1fc143883102ed 0xece046807286ff 0x15ea1e5c1431979 0x12c4257880b0046) (w 0xd64455839e8823 0x10861888b68873f 0x70c23ac3110b25 0x11d20e1c31116ce)))) (q (q (q (w 0x121e5ad8a2906a6 0x28dc23a8b671501 0x10861888a410842 0xc4403984090c29) (w 0x10840e1cb870386 0x16422e80ee8813 0x96c4e685211786 0x324423a8a111792)) (q (w 0xd64105827305be 0x10140e1840905fa 0x16618888e501b6 0xbe4301853f0895) (w 0x1640ee81d70ea2 0x242a0e1c31115c6 0x16418882f900c2 0x1d444e4872880c3))) (q (q (w 0x70c03081d903ea 0x16403982af0622 0x2722030c31105fa 0x13b451541c38622) (w 0x190c12dc41d0417 0x223c31c865d0e2a 0x22440c381c30e52 0x8c423a8293176e)) (q (w 0x7c402c831101b6 0x70e030861503ee 0x1640e1890b05f1 0x18428e86150622) (w 0xbf467d8aa080c3 0xc4406d840505f2 0x2dea0e1c061000e 0x19ac3a842318c76)))))) (q (q (q (q (q (w 0x1c02c8b0904e7 0x70c17e8ae300c2 0x70c47284550622 0x76413941c38622) (w 0x184003805903f6 0x121a139c31105fa 0xbf413981f1053a 0x1164139c1c30622)) (q (w 0x75c6658b4a8527 0x18540fd897703b2 0x1640e182730526 0x7f402cc061000e) (w 0x162030c31111ca 0x33dc3c141c38a2a 0x10343fb81b30dfa 0xe4406d8c3d0562))) (q (q (w 0xabc51483390622 0x1860e1806103ca 0xaa418884791879 0xabc03080590546) (w 0x14543fb40618c2a 0x164030857481b7 0x1863db845280b3 0x70e1a08d2f10c5)) (q (w 0x1a520b5c37502d5 0x1a3434786a11486 0x7f608f8ba683af 0x9ce1f0892502ed) (w 0xa4e22082c70a91 0x2d214ecb650fdd 0x22f42bf899504be 0x16fc4268ba88547)))) (q (q (q (w 0x15fc12f8994855f 0x1a5c58181d685bf 0xbde17b86b883af 0x1da2188c0f91425) (w 0x2fec37e42f785ee 0xe4623787de86eb 0x1e421f0c05903f1 0x102646886cf069e)) (q (w 0x276a1c8c3910f9d 0xd044be440d835e 0x1e9420e87968843 0x116620e878c88ab) (w 0x125424c8419181d 0x11d61e983aa88bb 0xc841588aa50cda 0x20044248461020e))) (q (q (w 0x2fb223cc43d0f7a 0x151c1588321020e 0x11e423485710a96 0x22944448801087a) (w 0xad4001822a88f3 0x15c11f8bc88007 0x8ae666857280af 0xb14220866d0a91)) (q (w 0x121e63c8766847f 0x95612e82551791 0x84a12ec91b0045 0x84e1998335057e) (w 0x2ca215fc05918c1 0xfb426a4489862a 0x53c05e43e987d2 0x109c2d3887704a2))))) (q (q (q (q (w 0xfb64618406829f 0x1a8c35c81a50d5d 0x122e0cf86da880f 0x322224fc9ab0645) (w 0xd4c63f44a384a6 0x5f604a817c86a7 0xb32256c12b02fd 0x132602c8187121e)) (q (w 0x1bca267c11f08ad 0x164083811f19fe 0xa1c03f809089ab 0x139609f8cfe89bb) (w 0x13c640b834f0dbd 0x1eec39687ff09b9 0x13d638184dd8d32 0x205a07dc0fb0f05))) (q (q (w 0x1ffc3fa87890792 0x20ac41944f98f76 0x245be44fb9462 0x33f45c6856689fb) (w 0x1c0c18080a905fa 0x191430784dd070a 0x21b44a384990982 0x145c420881304ca)) (q (w 0x205c3078ace89bb 0x1e2424c84dd0c8a 0x137628b88410d32 0x126427284f50c89) (w 0x1374495801b088a 0x145c00484051082 0x1396202801a89bb 0x13d617e8cfb05f1)))) (q (q (q (w 0x191430783850602 0x99428b886d0932 0x137417184e51256 0x142e28b84f48a0f) (w 0xbd617a851b15a1 0x2a4285802f0ac6 0x142e49583b509ca 0x5a403b84011329)) (q (w 0xbc03c827302d6 0x21dc24a846905ea 0x3c4302860d0b7a 0xc041868563070a) (w 0x145c4368009000e 0x52c02c81bb076a 0x1394495843d0a16 0x141c285884309ea))) (q (q (w 0x145c17184e51256 0x10a03bc4dd04ca 0xb8c40083ab109e 0x26400683b51952) (w 0x1054502404380ee 0xedc42b8a990c1a 0x26600383a9100e 0xe141c0827b18ed)) (q (w 0x1e04100879082d3 0x52c0b6833916a2 0x125447586c9081a 0x181430685f710ee) (w 0xfcc15882df02d2 0x1c454c85450d52 0x26400583ab109e 0x3c428d866d0482))))))) (q (q (q (q (q (q (w 0x24ac00d8563087a 0xc0418683130086 0x340048007080a 0x10e03b82650a2e) (w 0x1c628b84f51255 0x160203bc04311c9 0xeac28683610902 0xbe46548bcd1216)) (q (w 0x145c006871b05fa 0x10e021807700e2 0x89451888f509b1 0x1e0c3fe83bd0602) (w 0x111400d899500e2 0xefc4cb83cf07e6 0x213c28d8a990fee 0xeac49585170012))) (q (q (w 0x147c03980430fe6 0x3ea038c00d080a 0x11143f084e50a16 0x10c3fc82890012) (w 0x24ac28f80730a2e 0x10f4171407180e2 0x10c3fa851b00e2 0x10e495851f00e6)) (q (w 0x11bc3d483270545 0x19e426a896908d2 0x1de43cc851b0cda 0x1014171801b087a) (w 0x1643d0879b0f3e 0x1324021892b086e 0x1a3c49f87a48087 0x21e45bd40718f36)))) (q (q (q (w 0x28c204cc85700ef 0x18bc4ab40fb90f2 0x5a60d08cba8297 0x2004511416b85d2) (w 0x5ac3fa41bb8f7a 0x11e431e42418aba 0x125416fc0cb04e7 0x9044b787f5102e)) (q (w 0x200418d81bb0dbe 0x84234855d0f7a 0x145c01141bb8ab6 0x6ee2ad80210376) (w 0x61c0d483511a3d 0xf0c1708a790dbe 0x10dc21e8d0d08de 0x205c65d85170fae))) (q (q (w 0x6ec2ad8021009e 0x146403982250aba 0x13e174851519a6 0x13c0ddc05d153d) (w 0xc6c2ad8021158a 0x1b7a027c51705d2 0x6a41dc8d1f05a2 0x157402787f48483)) (q (w 0x1261a08048809f 0x11a424182df0921 0x25bc1e988171092 0x10743de88010756) (w 0x13c56f855d0fae 0xc6c21e81bb0cda 0x1fd4174855b0042 0x9cc57541bb8aba))))) (q (q (q (q (w 0x288c36f80cb02d6 0x25bc1e788171092 0x200418d81bb0756 0x1fd42ad80210f7a) (w 0x5a459d416b8aba 0x1b7c06585b30c76 0xc6c2ad80210aba 0x3434237804f15be)) (q (w 0x2f20b4c2e902d6 0x2b1c041840300be 0x5bc039842f09c6 0x10d44e78cd30a3a) (w 0x5a414f82d10362 0xeac2ad80210046 0x23a42d487bd1002 0x1c0c31e88a50c7e))) (q (q (w 0x183c02487a10622 0x343423784910c8a 0x13c56f841d02d6 0xba465d87f50fae) (w 0x2434065405f8aba 0x152c2b185710672 0x1e84188870300be 0x183c65d831b0092)) (q (w 0x124431e88a50c8a 0x10740b58d0d08de 0x1fd43eb804f15be 0x90202fc55d05d2) (w 0x32ec2ae87f50342 0x86c69340bd85d2 0x19b426080410a8a 0x153c275850109ce)))) (q (q (q (w 0x17c4c189950afe 0x8c1d587f5017a 0xc6c2ad80210fae 0x2004174804f15be) (w 0x17e0b5855d0f7a 0x1042a284410dd9 0xc6c08480cb8a9e 0xba42ad802100be)) (q (w 0x15fc4f88abc82d3 0x15743de880102d2 0x156c010854f02d6 0x150c220884a82d3) (w 0x24642a2833914b2 0x146c669866d09da 0x23a445280490f42 0x191431f863d0c1e))) (q (q (w 0x11bc05e84951976 0xc6c2ad80210fea 0x5ac686804f15be 0x5a440b805f05d2) (w 0x146c66940498aba 0x125431e88a513f2 0x152c05e87f508de 0x17c0b488170092)) (q (w 0x157456f816b1a1a 0x15fa024c04f05d2 0xf2438c404f8196 0x18e42ee85db0cba) (w 0x2ab434b405f911e 0x6c44e240bd87de 0x2c3a065c183030a 0x22c412841698362)))))) (q (q (q (q (q (w 0xd5c4fe416b8516 0x2a605480ca82df 0x278a065c485177d 0x6ee28485350ac2) (w 0x268a036c60f00d9 0x119c23083bf08d2 0x18ec23e845e8483 0x5dc45385bd077e)) (q (w 0x1602120c241020e 0x2bf4251425189c2 0x454368427380b2 0xb4602c8cba853f) (w 0x22a216fc46f1a05 0x1a9a171c46b08da 0x101c46689db161e 0x69c35c8cb906f6))) (q (q (w 0x2a9401041a7830e 0x69c16886ae85eb 0xc46696802085a3 0xd4634580810ec9) (w 0x1da43b3807b0e81 0xdee3b8868b0eca 0x31d21d4c39d0309 0x4e464943b78962)) (q (w 0xfce2a480208773 0x32721b3c36704c1 0x21cc01044018aa6 0x101e01189948807) (w 0x8222fc5010755 0x69c357405d80ba 0x47c1a0832088cf 0xd9c22f8b4488db)))) (q (q (q (w 0x10f4010436783c2 0xb2e29b82ca887b 0x8215ec2bd0041 0x151c010445f8a86) (w 0x11f6433802088f3 0x82222c5370889 0x110c01044818a9e 0x110622080208887)) (q (w 0x82248c53f0041 0xb1c01042c38586 0xb161628020858f 0x1282251c91b0041) (w 0x253c01044a18a6e 0x13564ca80208993 0x8226ec9350041 0x25bc01044e19332))) (q (q (w 0x139638d802089c7 0x82273c7550041 0x2a9c01044f59556 0x142e29b8a2e8a0f) (w 0x82031c0630041 0x2afc010450d9512 0x149629b8acc8a43 0x82294ca870041)) (q (w 0x14dc57b403d807a 0x14ce29b87508a5b 0x8229aca7f0041 0x2c1c0104539917a) (w 0x137e26f80208a7f 0x822a0c96b0041 0x288401045439792 0x151e59380208a8b))))) (q (q (q (q (w 0x155a2a4c5371719 0x2f74010454f8a6e 0x154e5fa80208aa3 0x822aacbed0041) (w 0x241c010455797e6 0x159629b8bc28ac3 0x822b5c57f0041 0x19e4010456d9406)) (q (w 0x15e64df80208ae7 0x822bec5371981 0x307c010457f8cd6 0x16165ac80208b03) (w 0x26122c3c9870041 0x14dc5b545898a6e 0x163e29b8ca88b17 0x14122c9c5371831))) (q (q (w 0x214401045058a6e 0x8e01180208b2b 0x82089c1130041 0x2ff4010459d9092) (w 0x168667580208b3f 0x822d2cc450041 0x24e401041898312 0x10602080208b4f)) (q (w 0x82018c0310041 0x83401044ff89fe 0x59e29b8166841b 0x8200dc01b0041) (w 0x94c01045ab8c9e 0x6360c6802084a7 0x822d6cc130041 0xa8401045b3915e)))) (q (q (q (w 0x97612e80208543 0x82151c2a30041 0x15c01042138426 0x8fe11f802080af) (w 0x82149c2930041 0x70c010425584aa 0x13e02780208387 0x13f21a9c3530041)) (q (w 0x171401044fd8a6e 0x100620080208a6f 0x1e8a010c4070041 0x1e643798779131e) (w 0x6140b38594880f 0x156402e45b58cde 0x2b62da80ad0fea 0x16d668688eb12d1))) (q (q (w 0x104424883a303c5 0x147c33785570a42 0x55c57085b504ea 0x29c0c18187020e) (w 0x111421b81f303ee 0x2c6409f80091242 0x2b741e18bfe83c7 0x7ce1d68d0d19a6)) (q (w 0x239403a850f074d 0xf9428c800d176e 0x1d628e80070a3e 0x6f403a81f3005d) (w 0x60c0838157091a 0x2c6409f851d014e 0x14641f7843503c6 0x9e203ac4370a3e)))))))) (q (q (q (q (q (q (w 0x2eec573839f045e 0x341ac83671156 0x29c0c18157037a 0x6f20f9c1e30a32) (w 0x7cc03a427580b2 0x55c053818304ea 0xf45738ca280eb 0x5542868c5307e6)) (q (w 0x2c6413a8075037a 0x19bc053818302ae 0x157c2b1821c80eb 0x152c64741f387c6) (w 0x334c56e89830a7e 0x23ac0aa8d0d15be 0x87628f851d0a32 0x984005803703e5))) (q (q (w 0x9c4117832b043a 0x147428c8107001a 0x132c10d800a806f 0x9e41988b33052a) (w 0x2c6409f8157006e 0x6cc18c81e30a32 0xde03a80a70306 0xedc0058b2b0acd)) (q (w 0x9e459982950996 0x2c6418c8037065a 0x1d40d981e30a32 0x48a01bc0a70306) (w 0xc341968279052a 0xbf426e8b1b064e 0x2c640f18075006e 0x10cc53d4037814e)))) (q (q (q (w 0x4ec01b81371166 0x29e21e8b1680eb 0x3940b082e501e5 0x174c16385350882) (w 0x15742ad861101cb 0x1c42079c075006e 0x55407241239166 0x9dc51d40e580ea)) (q (w 0x3cc091818501ca 0x1d445b8075006e 0xa6c14a8010806f 0x39609388b680eb) (w 0x2c6445c88b70389 0x55e0f08c4c81e7 0x1e8c3cb82e10da1 0x716336857282c3))) (q (q (w 0x69a0f1c1d9146d 0x1640aa41a78356 0x2be40d3872083e7 0x8764ed898c8437) (w 0x1c42138c41d12e1 0x5a64ed8169119a 0x1bbc3af868b0d9a 0x6540d581a90342)) (q (w 0x9d63558769030e 0x117a13bc2b108f1 0x22942b7429b886e 0xd5c10942c78c0e) (w 0x27c408542e5836a 0xa7c3cc410b83be 0xcae28d8022853f 0x2c3c46689db0e31))))) (q (q (q (q (w 0xe8e0d5848a8663 0x119c1d18b990f35 0xa24638860a8747 0x16542aa43a797ee) (w 0x314406243b789ea 0x107420f87730d16 0x10f422543e38eda 0x1d8c4a683aa87cb)) (q (w 0x6e2219c76d087a 0xd4406180c516ee 0x1e4225892b004e 0x16f4377827502ee) (w 0xffc24a863b027e 0x50c247852907ee 0x9d42198107026a 0x1db41db8507087a))) (q (q (w 0x1db43b48bcf08d2 0xfd41f1897087ef 0x14441d587650ed2 0x14a429b83b5004e) (w 0xf941df8143075a 0xedc1fb859d08c2 0x1d8c13a82f50a0e 0x11d21f1c43d0eda)) (q (w 0x19b42ce876d0ec6 0x152c13b43e587c6 0x1d741a38a090642 0x1d0213bc77704ea) (w 0xeb40258b790cde 0x4fc225876504ea 0x1b3412e810704ee 0x10f451188a3132e)))) (q (q (q (w 0x19142cc846907c6 0x1db41f2876916f6 0x1dcc13a87650ec6 0xf8c08483e3158a) (w 0x1304512856e8213 0x18fc47489a909da 0x1c6212ec63d114a 0x6600c8729035a)) (q (w 0x6b6204891f0f51 0x9de2b48341172e 0x1db21f1c5591001 0xf8c2a083e58aee) (w 0x314a1fac4b10956 0xfde0f085b31852 0x181418089f70d75 0xac45a885f711ca))) (q (q (w 0x2be41a087f30b66 0x1e1c0ef81e103b6 0x14544018a9d0ab2 0x1cfc1fa851900e6) (w 0xffe0ef81e103b6 0xdcc24285170821 0xc6c1f1857b1156 0x12bc0ef84b103c2)) (q (w 0xfd43c343ff87fe 0x25ec09143f587fe 0x89434487010086 0x1f94208832b1006) (w 0xce41b9815f090a 0x1cc2bd88ab08d2 0x12bc0ef84b103c2 0x10dc2d982c50f0e)))))) (w 0x57e1fb82e918a6 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,18943669410329915909079727572120764447),(1,18943649122957368540276134029824450600),(2,14794586003383372562438),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,7084207329024163233825),(13,102816619053134),(14,411078048925822023393198867443441444667426),(16,1139540462728233074),(17,121510666289266),(18,113261980008595),(20,102815008792721),(23,7305743910389175926919),(24,16376160370),(25,7018308004812538888719964559761467),(26,1058448728715944075),(27,12550791327),(28,16980517057),(30,124258908315762),(32,139103389237362),(33,13893034119),(34,37782289539703984942719001),(35,237501021814816),(36,483383),(37,4169401053257620783118),(39,9335070435771581644914),(40,68916852234211894783967389),(43,70729097265501268822294642),(44,1581239),(46,13825630322),(47,343044507442738779007729504566237886537760),(48,27808651527870649867649038),(49,1139534963089530994),(50,109412398870107956041179215),(52,6494033124651959435403),(54,130870832168244530724995101),(56,12987588797364873723936),(57,1425454),(58,8412526042863006523531),(59,1445717609303105568),(61,264948488252807814148411097105),(62,102815008792718),(72,71946493676246668789299004826024402958),(75,130872971774374953070362638),(76,34155733428283682287116320),(79,990912328102273183),(80,8377647825138995449960361045000223),(83,8634062628074497851506),(84,8043712767375585828999),(85,12765709902292852555850),(86,96217938944096),(87,106394770266971004172107808),(88,7600882812768327196816),(89,100617260744847),(90,1026919683100868776),(92,842274297670262939),(93,9298140900131283918875),(94,39881018406490342846720119874240602144),(96,9298185936681274073260),(101,1139531115805499549),(102,7158178974896976421002),(106,8634058098081557733406),(107,37782879903088132489469969),(109,16174104672),(110,309519165923820841466545692704),(114,96217939026059),(115,80273610948723),(116,106692315775975040398090319),(117,309519165923766780676683456544),(118,12215091228),(119,995415378242396298),(121,788221754682327186),(125,13023964301730452537376),(126,279803768724178326555627741209),(127,1558330689396105298),(129,381132867843024945416319464148066944294922),(130,113811198828571),(132,120408737988662),(133,1139543209896419485),(134,27506087995559712257204238),(136,864787346394153114),(137,58639839069350577887559794),(144,106115422740637),(145,80273610948662),(151,4746623651378161906545765124399118),(156,1292566082363932698),(162,8855419053355559501905),(163,309519165923789313519502458912),(164,8892168412026620747834),(165,20771357879775374448641879478292946970),(166,7158178969948368552070),(167,8701433523733667265032464413892622),(170,1491059),(171,9335137989766529122485),(172,309519165923789306371401580573),(175,9335083931177300902002),(176,4746593936584871744530098501935146),(177,62871116281940435107168392),(179,942176),(180,58337386131912050047328310),(181,279803768724034196522601160718),(183,1085473625619013777),(189,986395533261389980),(190,720663361889640583),(196,1139542658999722098),(197,2398346975798534291481),(198,128657558749298),(199,3579078221848289452046),(200,10604380193),(203,105563720646689),(206,563003284097794077),(211,6510092321),(214,9298023806543120015419),(219,1418702608608264221),(221,76473450358120912306700461),(225,309519467786282299260091490318),(226,128655142854770),(227,873792345753075846),(228,873796743799586950),(229,72544183090809514660061227),(230,13578424996245335941165),(232,14905419600110310195234),(233,869297543829495962),(234,873793445264703622),(235,41875550185333850289895096000872448016),(241,139104328540341),(244,15975173134797290856473),(246,10846928735012546469894),(247,10847144912192706764806),(249,1581171),(252,12215107614),(253,95668787273862),(254,104576031409769848825667615),(256,1585335794821455904),(257,458071970269077539887304269856),(259,197919140020263),(261,309519165923789306921090285597),(262,132503701987442),(263,11678310537),(265,68915893008025859866706034),(268,12416262278),(269,864790096045735969),(270,5903674262249270288480),(276,163425616307353245215308726278),(277,37782916774041237999403034),(278,102816619544723),(280,1855545175393820704),(284,1080966727188471920),(286,101167352160403),(287,128655142576242),(288,542281209391555010140188172302),(292,7383693401798483610300883088785451),(294,7784962898852928110624),(295,87421711704209),(296,9335043406478376927403),(297,102816619380850),(298,842273747243212914),(299,12765583798203610259485),(301,309519165923789306371334471709),(302,874041282935375731036481249340),(304,1139542662825083061),(305,14698528915),(307,1059696320886729280101571313679),(312,4169401053257889529888),(313,842273746303631424),(314,12214255649),(315,475425196002960847925284413499),(319,14630674522),(321,932333094467510411),(329,124257364500594),(331,66499000698567076326113426),(332,708167594758010030823435526176),(333,134155586125907),(334,9298212975317508284491),(335,8043645193032022056987),(336,896319142465953906),(337,76472970823857381001461874),(339,106114214789265),(341,1053963273782313099),(342,827016490425324027076103684110),(343,10588913037351588585514),(346,282280554095039643588122443794),(347,11289920815357093109778),(349,8855419042361449373723),(350,100617462112370),(351,12953190416),(352,9335133469124001595504),(353,102816619585650),(354,100617327632498),(355,1445724207648178236),(356,837769598330101906),(357,837768498751094899),(358,12886196257),(360,270360),(361,29319845736432572427624479),(363,11142342363015744405542),(364,199027308986435),(367,309514329630111447007919161370),(368,37782879876059936313393181),(369,117269494288334069109948482),(370,68915893003505767162191986),(371,279807093454649707523289243680),(373,7362824205291480153206371719323709),(375,23878388113937700028153887),(378,124259512238194),(379,6715047224131853737998),(388,279807093454505574191325200401),(389,1139540462124155068),(391,41875428490876226608705872226968625199),(392,1032479775902164654429017956383),(396,15369502902),(398,8634062628076712738963),(403,12282306695),(407,986391685037809803),(408,7084270387666558787648),(420,1139513521471742109),(424,7600878292668978028559),(425,869297544567668850),(434,129361814499862712909275162),(435,9335133471873183473845),(436,2535585955985303143781221217329166),(437,57491484122092335728539755907505143818),(438,12322785372643577421855),(442,927828391099752463),(443,4169432591649756012561),(445,4746623651378014413705251767369760),(446,12322780866295170981919),(447,19647258389713345988214801),(451,27808651491859996669722653),(452,1012672734756945604285812719641),(456,9298140911124588765262),(462,14094549135),(463,9334921798841533825192),(465,12886179873),(466,14647165200672710262850),(467,34156139369243294849949728),(468,115462546645146),(473,95662813470735),(475,8412733231536348250226),(476,148570637919755583192276615182),(478,1135039063197065312),(484,20771479611373918284407259527203119136),(485,986391134678147211),(486,12175328519691929477130),(491,864776898751496253),(494,309520072249192106574746091552),(495,1135026963468754974),(496,12953305118),(497,1876083),(498,1876150),(500,1630361895557537869),(502,13023883251232220504134),(503,131955220938833),(504,1135009920837574749),(505,124258908258418),(506,16175112384),(508,264946674421302465400494309390),(509,792357796324581012256233742368),(512,9335133493863415980146),(513,139102315233394),(515,6369256037378551627566080588136495),(516,1135009371148263485),(517,12322933991431280402446),(518,87421711687815),(519,986402128183582863),(520,1139536614437535858),(525,4746623636869502274452596613046304),(528,37782916774043986778521632),(533,1085492868549197969),(535,1941731),(536,623992510003987374281532899375),(541,1522279351851835410),(542,14698569842),(544,14161174642),(545,120410684416114),(546,119860928594035),(554,8855365002463449587776),(556,8855274878243026100282),(558,1010265462141132823406800551968),(559,134155586912370),(562,157794750439456),(563,12885172248),(566,94905288935630121780789279),(572,134154512908402),(574,7158178972145177116786),(576,16980549746),(579,8043618185727237677083),(580,106115422920864),(585,8633913996085943459883),(590,981897975645864011),(591,37783211921946417352228890),(592,1859699),(593,120410080493682),(598,120407261962397),(611,1621353597059530792),(612,1017928977057505394),(613,16108036264),(615,12765556771658043711519),(616,7708172341677700124820318760296474),(618,139104060407922),(622,102816619479154),(623,134155586986098),(624,115461003321458),(625,1139536064748732530),(626,102816686727282),(627,990912325082046578),(632,1134992874849968189),(633,105563720744993),(635,1589869078779486234),(636,623977999019889840703725232160),(637,309512515282083774287235506198),(638,837770147750010995),(639,846779546565034098),(642,8670893063630325391475),(643,124259512262770),(645,837770147146121331),(646,124257364779122),(649,1135039063399170237),(658,6863013049819072684147),(662,121510196109427),(663,12886081569),(664,29319845682389375690997777),(665,9298239978227333652595),(667,120406120915058),(668,139103388975218),(672,1099002566443196530),(673,846779546565165170),(674,842274297670320242),(675,139104060145778),(676,74053569468954404325539955),(678,7707909931336695836263705259753531),(679,138554908246131),(680,120407999996018),(681,8670816494190054449266),(682,125359023669362),(688,9003065053099081228402),(690,1062978718233084019),(693,139102986403954),(694,1139534962821079154),(697,124257096343666),(698,1974318),(700,1032495794575179479632694444058),(702,13825368142),(703,842273747310264434),(704,1017914132777820274),(705,14351864145614343323654),(706,124257096065138),(707,1017933924591100018),(708,119856365101171),(709,950361788238839923),(710,14942159955973048975366),(711,119860660068467),(712,15089887040847405711394),(713,981897978263421043),(715,3514655),(716,3547451),(717,309519165923766794971811274812),(718,120960977551474),(719,9335110950026084720754),(720,107214867447922),(721,869298093920854161),(722,1058461923124076658),(723,842273747041992818),(724,3547409),(725,1032495794575179479080858001434),(726,842273745229897842),(727,3449113),(728,3547417),(732,87971601817739),(734,3383583),(739,3547423),(743,3186983),(746,3350823),(749,80273610948675),(753,19647258394225192691040270),(756,3481903),(758,3547439),(761,3383607),(763,3383611),(767,3121467),(775,3547457),(776,80273610948710),(777,7121280982050149761170),(779,15052993570294320398402),(784,34156139369251542462447686),(786,3481935),(789,106694455382088967451312154),(792,27808651527885493341773846),(794,3514715),(796,1080944184179867760),(803,3383655),(808,3481963),(814,1053922586415644778),(816,14698438810),(817,9335079442422691348674),(822,1917155),(823,1859759),(825,264946977058590268120166260767),(831,3383659),(832,132504104542368),(835,11585118278274758623261),(840,1418702609883955260),(868,9298212975316300472413),(869,824246703410618513),(878,6641602578040792817697),(902,240188176272882659873069162527),(904,819735405792378934),(906,837749804301860922),(908,864771402066083904),(912,98967590600800),(916,80273610948704),(919,8633918497494601515146),(920,106115020087453),(925,34156139261156903793066016),(927,1135006073687965820),(935,12483190842),(937,111527207249060129654824974),(1049,10551947470165694996502),(1050,1292568830941724704),(1051,837722313356206107),(1052,3383599),(1053,981886980193509403),(1056,1080943082252017745),(1057,8855148803293056737310),(1059,12282380345),(1062,3416427),(1063,1026935627898699921),(1066,1080969473349263407),(1067,11806425149669892284448),(1068,8855419025868775497821),(1069,225322920576877649162462814222),(1072,10551947470165694996494),(1074,11142315338119512449038),(1080,19647258443765338347929626),(1082,3121505),(1083,3514721),(1085,1445708812874547232),(1086,31738103154494604124217358),(1087,1292586425543950368),(1089,3383643),(1091,2842939),(1092,3416379),(1094,309519165923766794971609792538),(1095,1134987379708313724),(1097,1139531116141191322),(1098,3579082717203525926944),(1099,34154552733070276633559054),(1101,14765744323),(1105,1139536064883155138),(1106,3416445),(1107,24181431311140196295327758),(1108,14315123807345938333762),(1109,16980418748),(1113,100615112966278),(1115,96217939001483),(1116,195),(1119,19647258394225192422604814),(1120,3383631),(1123,3416411),(1124,23879015370781403396653070),(1126,87421711687819),(1129,837755299443515453),(1131,19647110820264355939139598),(1134,14508844000472858901004302),(1136,837756402579324955),(1140,3481969),(1141,138553096110173),(1142,94905289007684416478355482),(1144,19647110820272602746191886),(1145,34156139382775536758947882),(1147,37783211921949166198521888),(1149,19647258443769736931311642),(1151,15704416362),(1152,2170465435547780508135207559380998),(1153,11142315338119445266446),(1156,1026941125120991386),(1162,1292583126337929242),(1163,1080943079768596527),(1164,14020088508102268911676),(1166,13577366650333239574576),(1168,14094229639),(1169,125359158337730),(1171,120407194755214),(1173,14094557319),(1174,7084387452663326171179),(1176,100617260744838),(1179,16376070249),(1183,1585329197751205905),(1185,3023201),(1186,9335110971468977643707),(1187,4169432588351288246304),(1188,8154384215269987958920),(1189,157786428899360),(1190,120410617782426),(1193,18136064199188913963876366),(1194,8634067138824709456076),(1197,13356005721448725102666),(1199,3579028655864109285390),(1200,123617277192009961460531234),(1202,12765709902292852490266),(1204,3579082731498653351962),(1206,13577312604388663763017),(1208,3579028681705518579744),(1213,113810125045899),(1215,1589839395724034140),(1217,16912924796),(1220,4612172457219889520669),(1223,94904624852840169098043423),(1224,109413756493959),(1225,111225344855148633803726895),(1231,1058466873409683661),(1235,986403780672577675),(1238,10738720907),(1239,10551785325185745502233),(1241,96718234826095207838384153),(1242,106114483200145),(1246,57128644878783260614418486),(1249,24181431311140196295327761),(1250,981886983818403975),(1253,129361814499863264477052954),(1256,37782510941170765541015584),(1257,27808651527870649867649046),(1259,1139544860908806301),(1261,87971601719431),(1266,34155991687204313848217632),(1267,12322934001327489499150),(1270,12765628834750780817487),(1272,1139536064882950301),(1273,1558361475721683018),(1274,86441553765684210439553055),(1276,14020088509751939129436),(1277,1558361475721682970),(1280,1801502528748806162),(1286,1058466873409495179),(1287,5132029044302060292531397067882630),(1288,1139516821147566234),(1294,1058452027854921882),(1297,1026942225773772957),(1298,15570763893),(1299,869297544030838929),(1302,1139544862318362829),(1304,11806479192865622130720),(1305,6715317473095985897526),(1306,11806479192865622065184),(1308,1139539913106481325),(1311,932347937874485393),(1313,309514329630138468605683433504),(1316,932333094467485841),(1318,1139544861915447469),(1319,14020088505352482938909),(1320,986394433816969373),(1322,282280554205729115229634494482),(1326,123615100291544634567647238),(1327,11806479192865420779552),(1328,114859759342597481028821024),(1329,117269494144196338226946082),(1330,37781330205425513064038426),(1331,122407096840658888262115334),(1333,11806208973589042167833),(1334,122105197422654854925770786),(1335,819754099772031030),(1336,7158178974346951868550),(1338,309514329630133965006056054801),(1339,282280555164973319511150526504),(1340,3579082731498653696032),(1342,3579028681705518268430),(1345,7121294492848293650486),(1349,846779546028318867),(1350,226505905635360),(1352,94905289007702009469853725),(1355,41875550224940676663520618621694238746),(1358,98967590600806),(1360,14094549126),(1366,309519165923712737481087778833),(1370,1135039063399309484),(1371,100617260417071),(1373,2089335797133173826439968242941962),(1374,1139544860774596764),(1376,309519165923789295375412863002),(1377,1085473625619234989),(1378,1974499),(1379,1080943082251624495),(1381,8670987648569556943002),(1386,7600923336362504347663),(1387,15302549708),(1388,105565330923584),(1389,12886392896),(1390,13825917006),(1391,16107618416),(1392,1491040),(1396,4169401053257889218574),(1397,1585335794820972573),(1399,564559297937638673671957897362),(1400,837768498281513018),(1401,986391134678106271),(1404,864790096045736000),(1405,7084337941660231131200),(1410,106114684625056),(1413,16912449651),(1414,12322906976431257542670),(1415,87971601817747),(1419,8634062630277010899082),(1420,96217939001479),(1421,100617260753031),(1423,824246152782291087),(1424,986391685037899935),(1425,109412078534791),(1426,62266099893248066233385094),(1430,1139513522210095274),(1431,8855491084563197567006),(1432,6494042137350181625991),(1435,76472122120488911333630093),(1437,12987016787981905813536),(1438,1139531114798727325),(1440,10604142622),(1448,11585037196439035723823),(1449,1932106369059119136),(1450,9298140884736309698590),(1455,4612208489316584226848),(1463,869296444452093982),(1464,842273746303697030),(1466,8855364996965891448886),(1467,7121262966551994310710),(1468,7600878300365559554063),(1469,1585329197751590944),(1471,837756402579759239),(1472,58337386136415646721384502),(1473,235851754471456),(1479,13825523795),(1481,37783101309056312685330464),(1485,57128054056024804384047118),(1487,7158165463547801387146),(1489,6863013049819072610419),(1490,58337459954917691727519774),(1492,13355924648408021327914),(1494,1139543211641364653),(1496,8412557571359201657000),(1497,13614206068893428342816),(1501,106115489980585),(1502,1012654900665982928595003260938),(1507,828762948696875143),(1510,68915671629080378624761991),(1512,101167351849095),(1513,986388934379659398),(1517,8043645193034236928064),(1521,856725237389638869256136818714),(1523,1026919682631098536),(1531,11806425149670160719904),(1536,109412398870107956040917039),(1538,869297544030847121),(1544,106390084321065885076029457),(1546,117570471193471488694116358),(1549,1445740694684819470),(1550,12765583798204147130397),(1553,14020088509750865256508),(1555,122406174417886809864421391),(1559,52174511276858908223245567086349860904),(1561,3732416480631746550397719739105311),(1562,101167352111273),(1565,11142306355109513519118),(1568,66497856833793073716871316),(1571,1002758937318736161087940681743),(1573,10551893420373096783894),(1575,9335137994164575633565),(1576,8892357563211104788625),(1578,23878683284360327426474001),(1580,279807093454708262015361998880),(1581,104576695564622343550132250),(1583,279803768724178326555694850080),(1584,12214992912),(1586,41874373622328765723465496250787741743),(1593,166582521921568),(1597,264946673867810079443064709137),(1598,166029410197518),(1600,8855491110951476633678),(1601,15348200029416728420384),(1605,10671570977),(1609,10551803340134145040398),(1610,309517351944682983435171766286),(1613,1139535513248047272),(1616,8855491099955487432747),(1619,7600896314764337471503),(1624,120410416078987),(1625,1080969471202172961),(1629,1490968),(1631,86871888371745),(1633,12885844032),(1637,106114214764689),(1640,13577312604388730609711),(1641,15704965226),(1644,264946977058585738679398121486),(1646,9298212957725321977899),(1647,874044004309795995606527475792),(1651,115462546849975),(1652,131957100494895),(1655,16107069552),(1657,14161445013),(1663,113810125045895),(1667,12483739706),(1668,69291121041790809157195973726378098714),(1669,12765561280206010277919),(1670,14631223386),(1671,264946673646399610962649014286),(1672,309517351501898090115840081937),(1675,282280554095039643588122443799),(1676,309514329630138468605683433497),(1677,104881066652667023689252890),(1688,279803768724178321057532600345),(1689,1925166),(1690,100617260425262)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2575820 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22ac1b984850821 0x12c40f0851f0af6 0x57e0af84af03be 0x77c0f081db0435) (w 0xcae2348b3a8437 0x1f920afc3e302bd 0x107426f86bb1a32 0x12c4255851b0faa)) (q (w 0x57c39f87870fe6 0x76c57c80730512 0xfd440381df03c2 0x2e4a1b9c51d07c6) (w 0x137c3f2846f0436 0x201c3f984b10956 0x57c39f834107ea 0x77c0f081db15f2))) (q (q (w 0xf8c1b988030f0e 0x12ac1f1854082bf 0x57e18c815f0962 0x57e0af805907c9) (w 0x24e049884f0825 0x76e419811f1229 0x1de2049c15f0125 0x341a0d6c1ad0812)) (q (w 0x78638881df8092 0x1e943bc820b0f51 0x86e368879b0f46 0x109c48e89431821) (w 0x343463089830633 0xdce5708adf19a6 0xeaa1f1c4450045 0x57c45143ab82be)))) (q (q (q (w 0x560af801487cb 0x2a008c15f0021 0x57c271400b82be 0xfde0af892287eb) (w 0x27c21ffc15f1445 0x57c05a440982be 0x10460af8662816b 0x2b5a219c15f15dd)) (q (w 0x57c5d8443582be 0x122e0af8bcc88eb 0x2f9a246c15f0aa9 0x57c484449182be) (w 0x12be0af8c508957 0x142215c15f0855 0x57c060405182be 0xa8e0af82a28183))) (q (q (w 0x84a258c15f189d 0x57c03a421382be 0xb960af82e480eb 0x2b820afc15f076d) (w 0x25841c043b780b2 0xc3424582fc89c7 0xf4421a41dd83ba 0x12dc17881ee87a3)) (q (w 0x33c102858d0bb2 0x2fc29581bf003e 0x23a4136817902ee 0x18fc2f685c70b52) (w 0x7e145893f0c8a 0x2fe1cc8397099d 0x2ae1cc83970155 0x2fc22b81050de9))))) (q (q (q (q (w 0x1eea082c399072e 0x120449b42058aba 0x1bd40cd87b28917 0xba40ef44cf8f26) (w 0x89419f887083bf 0x4cc279877b0da6 0x1e4c083813d0286 0x1efc102876100b2)) (q (w 0x1ac40d58270867f 0x1643c98397072a 0x1f0c3d982050ec2 0x143e4a5817689eb) (w 0x13d4288c51b0f55 0x1d1c144833e8a43 0x176c1ec84a30a3e 0x1eac290823f1256))) (q (q (w 0x1e4c3e1843d09ea 0xcfe102876100b2 0x14643a344f58a2e 0xe5408388c9011a) (w 0x1bd40cd833f072e 0x8143b080590f26 0x13d43d5848d0f66 0xf9459b895489eb)) (q (w 0x1f2c20a80c50a2a 0x6f40ce8971095e 0x60c18082db034a 0x264436987ab05fe) (w 0xed401680270056 0x112c5e9813f0256 0xe5421e84f5091a 0x1643c98393072e)))) (q (q (q (w 0xcfc3d982050ec2 0x120451683aa8057 0x67428b8022833b 0x8020d2c02b0726) (w 0x2ac441863b034e 0x1643c981a50f96 0xac3d782050ec2 0x69c4b840ab8f66)) (q (w 0xe540d2c7b3083a 0x1f0c02c8793072e 0x8143b0801b0156 0xce408384fe834f) (w 0x1bd4267810c85b7 0xe641cb80790146 0x1ebc102876100b2 0x1eac0d3877b0056))) (q (q (w 0x41c0c286f4821b 0x194c31a8457017e 0x8942ed84db021a 0xe5c28887bf047e) (w 0x69c3bd83990736 0x1d84021802b0f5e 0x1b4a086c7ab040a 0x41c0c3863506ca)) (q (w 0x22dc0c1810501ca 0x69c3bd80590f26 0x1d843d5802b0f5e 0x151c3e54105840a) (w 0x1efc16c895b09d6 0x2ac3e1839b072e 0x19444e583390a3a 0x2fc08f86330c6a)))))) (q (q (q (q (q (w 0x1e4c08286f5099e 0x1ebc0d3877b00b2 0x1d8408687470056 0x147411f402b840a) (w 0x176c052802a817f 0x10c0868747017e 0x6943d582050ec2 0xe5c1ca80ab0f86)) (q (w 0x8143b080590f26 0xac2ac87ba8057 0x77419384908057 0x2ae2478954814b) (w 0x21e043811d02ed 0x2fe01580f51779 0x19441be84b91751 0x4161e186330c4a))) (q (q (w 0x1043d489650f35 0x47c0828be3086e 0x1e8422684050de6 0x89466184cd0cda) (w 0x101467441058786 0x233438c410d899a 0x8c0ce411d881a 0x11342028795033b)) (q (w 0x14c2086c10d1986 0x1e6c347846f0a5e 0x9942028025023a 0x476127811c834b) (w 0x4343d481a502c1 0xf0c11284cd080a 0x4163d08ad9020a 0x1372086c3270015)))) (q (q (q (w 0x22ca0b0c00b03ea 0xd7c0b08131025a 0x2cc2096c54306b6 0x20d40bb4161852a) (w 0xcd428984e8834b 0x8ec1ed85151596 0x81609f8184834f 0x1b2a14ac0950309)) (q (w 0x4e40ba42d9835e 0x1ff408983d68273 0x4e2089c3390f6a 0x25fc100433f823e) (w 0x93c592436588de 0x496092800f0012 0x5d2127c46f12d1 0x5e60158179188e))) (q (q (w 0x4321c9c1090ecd 0xd8419a439583ba 0xbd42c281c8872f 0xe662ac855d0212) (w 0x2e00584751659 0x1fe43f5824f1041 0x41c21b843d0b3e 0x774129844b021a)) (q (w 0x4366778adf0542 0x93e0a081430c71 0x1cc06f8009156d 0x204c2ac85870cde) (w 0x33bc24642a195be 0x82461742a18542 0x183c2cc83830702 0x11bc43d8a308737))))) (q (q (q (q (w 0x133e43b820088af 0x2c3a26dc51b047d 0x136c56f44e9830e 0x33bc02e44f599de) (w 0x16456f44f589ea 0xf0c1248ba889ff 0x5d404380be8493 0x144e01589008a23)) (q (w 0x12081c02b0205 0xac2c640058056 0xe9601583a48a43 0x185a294c02b1151) (w 0xac2c145358056 0x15560158a668a7f 0x8a22abc02b14b9 0xac55d42298056))) (q (q (w 0xf2601583c88ab7 0x30522afc02b184d 0xac048456f8056 0x28601580a08123) (w 0xb8a22ec02b08b9 0xac00f42e38056 0x1dcc18186c0803f 0xc042b382110a8a)) (q (w 0x1254322860f0702 0xb041ac88590f4a 0xae240833906c6 0x8c202801b15bd) (w 0x2084015856b089a 0x4342bf402b889a 0x308a086cadf0cda 0x10dc2a5845305b6)))) (q (q (q (w 0x2b7c23784c90a82 0x229431d8883021a 0xae01582010c7a 0xae015823915bd) (w 0x1252086c12d0b4d 0x16bc31d810102a6 0x62c4d785c10b7a 0x1b040cd830301f2)) (q (w 0x123408381350dc6 0x1dcc3fc84ff0f4a 0x40621e892109ba 0x14dc08082050e0d) (w 0x15442d38ade8203 0x40412782a10c72 0x4b665987f88203 0x1fe4080802b0fd5))) (q (q (w 0x1ca015c4ff025a 0x16454141018a3e 0x54e02c8b76825b 0x2e020c5c0590c25) (w 0x16408e419b80b2 0x81618d8276823b 0x53a0ccc1990611 0x1fc00f414f8346)) (q (w 0x7e34786f30f36 0x128a0d1c4270d19 0x3ac3c5421187b2 0x93e3bc878d0f22) (w 0x181433a857107f5 0xac412783210bee 0x1cc22f83f30a96 0x146c28f866d0a2e))))))) (q (q (q (q (q (q (w 0xa5c23484f3020e 0x10440d68cb1001e 0x164009843d07b2 0x84409984050036) (w 0x3c0038ba28423 0x9de28f800f8422 0x1a3c00f84270f35 0x7c0758b0a803f)) (q (w 0x65c47f8cef00e6 0xcd411980c0803f 0x16401f801f0672 0x7c2248092803f) (w 0x4c003893108d2 0x12840d38cb10a2e 0x50c1ec8463134e 0x7e28f821104ee))) (q (q (w 0x4c0a188930755 0x3e28f800f003e 0x1a2a00fc1550945 0x1d7c3ae8777155a) (w 0x1e0a060c7730ee2 0xef43fe86db149e 0x3c1ec801e832f 0x69e0aa815e803f)) (q (w 0x19b400f8143001e 0x19b40d3400f8a36 0x84621e8460803f 0x1642119c29302bd) (w 0x14d4307828f14d6 0x12d41d7864513ca 0x29e41388b7b08d6 0x20843fe81ab083a)))) (q (q (q (w 0x205c39e880d0a32 0xf9c12187ef053a 0x1b1405a8437087a 0xc04189803d0756) (w 0x1ea415e866d05fa 0x1f3402c8b1b03ee 0x260c28f87df0f22 0x2ec46442438a3a)) (q (w 0x21f42954271853a 0x64c36242778ea6 0x1ff20c9c0590f52 0x2be0628415015e) (w 0x1a841438083117d 0x1cc10781e5015e 0x16b43ef851d09ba 0x2bcc09b888f0086))) (q (q (w 0x1643d482c3006a 0x6a057c10d0b4e 0x1c2c0bb851d0766 0x18342de8877015e) (w 0x96408383810c0a 0x8d42a985a70672 0x2be12a80590f52 0x2bc33685630a81)) (q (w 0xc04189830d0e7e 0x67c36240af89ca 0x1c2c12981290dce 0x1643d480af0326) (w 0x4ec09381ac815f 0x8241228a548327 0x82626d805c833f 0x1e8a122c54b0535))))) (q (q (q (q (w 0xe141348255925a 0x159c30785ed0602 0x126426084b70c8a 0xac42bc429b928e) (w 0xb0620e8240857b 0xb6e237887f10c1 0x5ee44d848502f5 0x55e1b7840902ad)) (q (w 0x1de2171c42505c5 0x2dba184c799023e 0x2e921d9c191136a 0x64465f83b31996) (w 0x289c24486dc8323 0xece0c382a70d9e 0x1244578812903a5 0x6841d98731136a))) (q (q (w 0x9d20d0c187054e 0xafc0d080590092 0x61c0ca81910352 0x2c3c10e419185a2) (w 0x6460c883b6832b 0x12aa0d0c1df04e9 0x111422541a987aa 0x64404a852e83a7)) (q (w 0x64416681870306 0x87608287a2812b 0xea15fc1910745 0xee06180c7042a) (w 0x682061c8b90755 0x62063c2bf05b2 0x16e40c8809509d2 0x6615f80c7030e)))) (q (q (q (w 0x2561b8836f0021 0x1ca063c1910599 0x6ac19841a184f2 0xafc233852f032a) (w 0x31e0c38191018e 0x276c58782d903c1 0xa601488cd035e 0x334a0c3c50109a9)) (q (w 0xbb4081419180b2 0x1554536410382d6 0x6ae1178072832b 0x2dea07dc0fb0401) (w 0x20dc3f041af84ba 0x78453287fc83c3 0x8be1508638842b 0x1dca12ec2b10b55))) (q (q (w 0x1d74366877104b6 0x27d43cb425b8eca 0x72c13642bf8f32 0x316c3c541cb84de) (w 0x1450042d18f06 0x99e43b8266800b 0xbb6182859108b9 0x6940a7860d0709)) (q (w 0xeaa0a7c0810522 0x28c20d4c1330352 0x1194649429185da 0x107415086e3052e) (w 0x9060b8808d0482 0x6fe0df82d70e69 0xe1a14bc4fd00e5 0xb1c1c042a188e2)))))) (q (q (q (q (q (w 0xa240468276858f 0xfcc15581c88663 0xdc6046857486df 0xb3c146828f0005) (w 0x18142368a3517ee 0x4e42df85bd1112 0x47c1a084fb1066 0x28d4068819e8007)) (q (w 0x181423683231462 0xd042df85bd1112 0x18f4100419f823e 0x41c24643878622) (w 0xf5631d82008767 0xc4430343d98b7a 0x1f7c046827087cf 0x17b463e809084e3))) (q (q (w 0x116622c877e87f7 0x119624b88750a99 0x922233c3c305a5 0x231c42681fd0a76) (w 0x16fc28886bc8493 0xe9429a86590492 0x1ffc396846708d6 0x47c291855911fe)) (q (w 0x229a124c4170832 0x47c47f83c306e2 0x14543a7857d0492 0xc3411e42498ad2) (w 0xda41b8857c847b 0x9243a78b0b0682 0x1204018819c8493 0x112c013816286d3)))) (q (q (q (w 0x10dc0b68aa1073a 0xeac53c80f100de 0x4bc66c810700ba 0xf0c28c8073194e) (w 0x14540e2878b0292 0x1df420a841f0d1a 0x8c3c8846f0efe 0x652097c17106d2)) (q (w 0xdb404881770762 0x1c4c3c28171194e 0x29842ba85c70efe 0x18f430788c1114a) (w 0x4bc24b86450c76 0xda43c8846f0f12 0x27d425c82ae825f 0x14640398cdd04e2))) (q (q (w 0x52640b87df103a 0xe1a0b1c3690a2a 0x133c2fe41958682 0x58a157c32304e3) (w 0x4be124812f032a 0x1ec40ce416384fe 0x1c8c17686b6832b 0x155c22e42498fc6)) (q (w 0x20e40bb890303d6 0x92451886050b7a 0xa0413e839b0c8a 0x1cc04682250bc6) (w 0x1c8c3f382e90a32 0x1fbc1a087cf0fc6 0x14543f48781032a 0x33ba097c12f02c6))))) (q (q (q (q (w 0x58e4fa85bd0462 0x34ca0cac62b1675 0x7ae2be874f02c6 0x8c44418b8f03f9) (w 0xda667788ff0493 0xdb61e1846f0e19 0x13f42be83690e9d 0x1cc0b1857c86d3)) (q (w 0x4bc0f5874f06d2 0xa2413b416384fe 0x1e343bf8171194e 0x1e2422c8d3303d7) (w 0x61e0c383aa84ff 0x70c11887c51042 0x70e4fa808d0b7a 0x1f7c1a083e71469))) (q (q (w 0x1f6c3d68289030e 0x8c28e80730386 0x70e0b1812f04fe 0xa8c13fc3131869) (w 0x125c25980e886d3 0xda43c8846f01ba 0x1e2c0f580730046 0x1e243bf878d08b2)) (q (w 0x922074c66d0ae6 0x7ae40e88210486 0x47c0b88d1b0065 0x7ac1a0846f032a) (w 0x47c336857306d2 0x2042019c02301d2 0x72c15684bd0002 0x2342e185e90c4a)))) (q (q (q (w 0xba4019807313ea 0xb3c68b400181d2 0x1664518883308da 0xa3c146860f0b8e) (w 0x320448c84210cfa 0x1f4c3ef83910682 0xe9a019c7d90fb6 0xce418980730916)) (q (w 0x15ac151836909d6 0x43ed80330042 0x19b42b982e90046 0x58c09781c301d2) (w 0x1fac1988d328003 0x863f381450f9e 0xe6c32384d3097d 0x7b431086690cbe))) (q (q (w 0x176426183af12da 0xcc42b785210a52 0x46c39d828d051e 0xec40254033822e) (w 0x2d4c4e5404b8116 0x11ec23b804b0066 0x1fbc1a0846509da 0x1e04174802306d2)) (q (w 0x1f3c3f5833100e6 0x1f9c39187e3028a 0x8433685730fd2 0x609781630002) (w 0xc0cf82991a65 0x156401181870ffa 0x5c426685150ff2 0x1fd43da878305d2)))))))) (q (q (q (q (q (q (q (w 0x43f087d10fe2 0x8940cf833e8007 0xd0428c80730532 0xba40b8819d0ffa) (w 0x1f443f887b50f06 0x29da010c7f70fc2 0x2224619846d051e 0x76c2df83010446)) (q (w 0xba441984fb0272 0x34c00240338682 0x21c31a808b03fa 0xcc0cf89cb10c2) (w 0x1ff41a0888d08e6 0x1fc439382e906d2 0xdd41448d0e800b 0x8c002403382e2))) (q (q (w 0x15cc24e87e10fa2 0x843fc803300e6 0xc33687f702ce 0x43c187e103c2) (w 0x320a001c1550003 0x260c1a0846f0622 0x8c0c38add15be 0x14546868d070b42)) (q (w 0xb4a002c0010006 0x2b740a483c308de 0x8c0278d0719a6 0xdb2010cd0d0cda) (w 0x334c56e898316ea 0x19b4011804f0092 0xc68680211a0e 0x45708001000a)))) (q (q (q (w 0x5c4470850e8003 0xce425888d28007 0x18441898bc6800b 0x42c0d482cb153a) (w 0x23841dc402182ae 0x5c400280210dbe 0x23fc1128559011a 0x98c28c80730a2a)) (q (w 0x11fc36f40058e9e 0x83c06240038006 0x1bc21585250a16 0x178c34c827b0756) (w 0x8941a0800318aa 0x98c2ac88ff102e 0x1464039808d0a2a 0xe00080050e9e))) (q (q (w 0x5c40d488e112bd 0x13f43088cef083a 0x18aa002c2630ab2 0x121459d88d311c2) (w 0x7c413c402188d2 0x118c0b6805b012a 0x33cc0dc813300ce 0x1d400882ab00d2)) (q (w 0x147467781e30042 0x9fc2ac84fd0c22 0x82c0d486de8043 0x20434c8021102e) (w 0x147447f800500f2 0x1d3c0b884fd0c22 0x10742ac800104c6 0xf32002c00319de))))) (q (q (q (q (w 0x187c59d811b07d6 0x19140bb886513ce 0x16f441c88c10142 0x234144823107f6) (w 0x1ffc396800500e6 0x1d3c226855919de 0xe2be80010006 0xe00185590f79)) (q (w 0xeaa002c66f0081 0x339a010c43d129a 0x1263368033807a 0x123a025c43d0a3a) (w 0x14230894d07fe 0xc0254005887a 0x1a44190404b8002 0x1184158854b020e))) (q (q (w 0xbf2033c3f308be 0xdbc034c9210ac6 0x16f431d849508d2 0x137c010810702ee) (w 0xb043c685150cda 0x1d6046843d00ba 0xc84192834119b9 0x145433683f30562)) (q (w 0xdf2040c43d07ea 0x120c1d6859d077e 0x90404ac3ab0896 0x170c44486250102) (w 0x8408381770b7e 0x1d603a808d087a 0x11a41128341093d 0x1974447854b020e)))) (q (q (q (w 0x5ec160822f0a2a 0x1df401886611136 0x341d08013002e 0x12c039808d00ea) (w 0x36000800302e2 0x1f62009c7ad0041 0x222419182250a2a 0x632025c77f0b7e)) (q (w 0x167406283d3095e 0x2dfc013848300de 0x1e4550844b0186 0x1a4c215804b02ee) (w 0xd04009810706fe 0x14641fa80730fbe 0x13843bf87ad02e2 0x17fc1904013887a))) (q (q (w 0x152c15884690ae2 0x320426f83f300ce 0xfd43ef843d0cda 0x1a423c404b8f5a) (w 0x17dc19082b11542 0x14740398bf70c0a 0x1f7c1a083b30096 0x10f400987db07ea)) (q (w 0xc006877f0f5a 0x360b380038002 0x36a009c7b507e9 0x16fc4448323044a) (w 0x1ed4010810702ee 0x1ff41a0817106ea 0x3428c80730026 0x4e00187830002)))))) (q (q (q (q (q (w 0x152c163830119cd 0x147433683bd09be 0xfd43fe8341087a 0x2fda025c7830f6a) (w 0x1cc1ba80211836 0xfd43fe83410096 0x1fe43da878302e2 0x4001800d0026)) (q (w 0x425081a68007 0x4b42d1400d8006 0x19b402c815e8027 0x54c1c7404b83e6) (w 0xce40da838d062a 0x2a5c0cc822b0d16 0x8943bb846f09da 0x1d9c3b480730322))) (q (q (w 0x1643b9804b090e 0x14e422082c880d3 0x1d6200806f8082 0x7cc336805900d2) (w 0x147c1a8406983be 0xd1c5dd86cd0026 0x1ddc1ec88610672 0x12c3b38069076e)) (q (w 0x147c56e401380b2 0xedc2378013028e 0x1ddc025876700d2 0x4e02c87730322) (w 0x4a034c3d902e9 0x1643b7855900ea 0x4e06381df0cda 0x42424340818a3a)))) (q (q (q (w 0x3a602c810881b7 0x8c16d81871305 0x1d8c0b88b7516f2 0x1cc074851b0ece) (w 0x4c040876903e6 0x4e063805903be 0x4a040c05901b5 0x77c04040db8a32)) (q (w 0x145c5bc408183e6 0x3641e3855a8217 0x17a419289651206 0x92c1a18889118e) (w 0x1844a985bf0b86 0x11bc085886110b6 0x69c01c87670eee 0x77c3b7876b0102))) (q (q (w 0x64406d8073044a 0x4c0b880590cda 0x16457080130a2a 0x1646834013818e) (w 0x304440b40138026 0x104071818a80c3 0x146c02540818a72 0x1b3408a8a9681b7)) (q (w 0xa0c587871081c7 0x1cc3bb846f01c6 0x146c336851f0102 0x1bbc3ae81550152) (w 0x2a602c87670026 0x1da2071c28b0631 0x36c28b80590152 0x62458240a983be))))) (q (q (q (q (w 0x20421785471936 0xa2c0418c3a8103 0x97434340db86ee 0x5a43668115068e) (w 0x17b42cc80db0d16 0x1474322863d00e6 0x3a43b3846f1676 0x7cc3b780810eee)) (q (w 0x1d943b4875d0ee6 0x77c00986ef0152 0x2cea074c51500b2 0x12b43b3846f19be) (w 0x2dd4040877704b6 0x1bbc3b287690ee6 0x2060c880590026 0xb84366410b8072))) (q (q (w 0x1cc1bd849302d2 0x7c3b3846f0a32 0x7cc040810b0eee 0x1da43b280e90322) (w 0x2a40ef86ef0eba 0x293a00fc01300b2 0x15d2040c4ed08fe 0x7c403940a9844a)) (q (w 0x42e0fb807281d3 0x1ca08bc23700e5 0x99405b409b8136 0x46e13281fa816f) (w 0x2e8a096c66f00e5 0x994292412f84ca 0x51621980728273 0x1ca0a4cafb00e5)))) (q (q (q (w 0x2e7c03941539776 0x57e545807282af 0x16020b1c2650ac1 0x994116416984ca) (w 0x62645b807282e3 0x83a0c5c265141d 0x444039418d84ca 0x656132872e8223)) (q (w 0x92059c2650165 0x334039402584ca 0x2c613280b0819b 0xc720ccc23900e5) (w 0xf2c039419f84ca 0x15e1328056834f 0x1ca0d4cb1900e5 0x3cc039414d829a))) (q (q (w 0x2b6056807281e7 0x1ca01bc03700e5 0x58403940e581ca 0x44e089807282c3) (w 0x1ca092c2650249 0xda403941c38486 0x16002807283b7 0x9da039c05900e9)) (q (w 0xe43b787730516 0x146c3b2841f0106 0x6cc34587691a66 0x4c3778275003e) (w 0x1d60ef80590ee2 0x14543b980db0edd 0x125c32285ed1a66 0x1d9402c8275083e))))))) (q (q (q (q (q (q (w 0x1d43bb847f0a36 0x1a2c0d886cd0ed2 0x1bbc13a801f0366 0x77c02c87710026) (w 0x1d4266804a80eb 0x55401c80728097 0x16403a84cd0cda 0x9d40cd820a80e7)) (q (w 0x66e02c81b10d9a 0xd1c05481b70645 0x1dcc0d886cd022a 0x7c03a87770336) (w 0x4c377876904ea 0x1d9c0ef80590eba 0x1640ef80730096 0x7e01486988027))) (q (q (w 0x12e0c383f50045 0x1ce1d583cf0821 0x14e403782dd04c1 0x21dc19584d480df) (w 0x2fdc173860d09d6 0x11a42758c5880eb 0x1d419c856b0a8e 0x1bf438386f900eb)) (q (w 0xfd40ce40a98de6 0x1a2c21380c0830f 0x3060ef87730026 0x66e14a840d1389) (w 0x61455b80df025d 0x6761628ab681bf 0x1ba0d8c01304a9 0x77c3bb866d02aa)))) (q (q (q (w 0x1d7c28d87710792 0x4c13a876b0eba 0x1da408081df0ee6 0x330a0dbc51703be) (w 0x10fc30841e18026 0x3c021855900e6 0xf2440b4073836e 0x23fc2ac84f883d7)) (q (w 0x146c08081e100e6 0x3c0db8043045e 0x1ed40bd805e80e7 0x3c03980170efa) (w 0x6dc02181010026 0xb8c24c40178a36 0x3d429e853f12d2 0x17dc43b8833131e))) (q (q (w 0x1ce302860d0b7a 0x157c44482b3131d 0xc1c00e81d10bca 0xcec19e807310ae) (w 0x1af44388089010a 0x1fd43f3883b10b6 0xa24112872d0ffe 0x77c67788ff0ab2)) (q (w 0x7843a781010a36 0xe6200bcb41002e 0x1c54308805f02f6 0x4c00785870e52) (w 0x19b40db80430202 0x1c200ec0170a36 0xf442fe809310ee 0x14e415884070892))))) (q (q (q (q (w 0x1e5433681010082 0x146c00b823f0e32 0x1c600981b70086 0x9a42af828503a1) (w 0x101a039c55b1206 0x34c0688d0b110e 0x5ee00987990ef2 0x16fc06c8889080d)) (q (w 0x1de40bd81750c62 0x36600987990612 0xd0c06c8c7300e5 0x13b4237822b068a) (w 0x1c6401f80710f52 0x1e6c1848799047e 0x1e943d087a30362 0x4c3bc87170f3a))) (q (q (w 0x5c00e81010086 0x68a038c1b70a36 0x11241e8829b0126 0x40400984810082) (w 0x1c543c6877d0cda 0x3660218789047e 0xb5c25b84bb11e5 0x2e0c333417b8512)) (q (w 0x34c22941a38a4e 0x157c2de888302f2 0x72c044c0890aaa 0x13140e88a8d1072) (w 0xd341a581a3096e 0x1e44276846f049e 0x1e0c3c0828901b2 0x1e143c5878d0f12)))) (q (q (q (w 0x34e08080130e26 0x1fdc34d84270535 0x216a06cc1010026 0x109c209869500f2) (w 0x404009829b082a 0x36608080d9044a 0x1f9c4088c7b0d31 0xf44049841b01b2)) (q (w 0xc416281c90892 0x10c24080410a72 0x5c00e80d30cda 0x1c414481b70a36) (w 0x220c1b540d98202 0x18141ee84250846 0xd04521803f023e 0x197436487e9146a))) (q (q (w 0x342a08fc7f7103a 0x14d4463846b0872 0x251c0ba84250b7e 0x79c2c886c501ea) (w 0xb5c03984ef096e 0x203439e803f02f6 0x46a039c289044a 0xc0417d82b503fe)) (q (w 0x20cc42b82b101a2 0x22242cb8605064a 0x1cc2f285eb1072 0x1fbc438833b067a) (w 0x10c0ef80bb101a 0x1ce08082250512 0xd0425483dd0fc5 0x4c02f80730792)))))) (q (q (q (q (q (w 0x8fc08082890086 0x1cc3ff81ea80e7 0x8fc08f8225042a 0x404202828901b2) (w 0x7403880d30086 0x1ce0db851b002e 0x10422483d10125 0x20841a082ae8127)) (q (w 0x13d434e86390126 0x20643f582bb18f6 0x1cc3e287f91942 0x40400e807101a6) (w 0x146c33681b70086 0x210c14d401d802e 0x14e416281c90126 0xf24144870b0902))) (q (q (w 0x1c1c37e87030e0a 0x1bc437f86f30dee 0x4c3368017003a 0x40428d81b70086) (w 0x1b4423484e6802f 0x19fc33a808113f2 0x11e43d4854b1802 0x161c221849b0806)) (q (w 0x10c0078719058a 0x17e02f8728803b 0x5e28b80c7002d 0x11a038c6450401) (w 0x1e404e80971082 0x1fd43d0828901be 0x404009855919de 0x1ce0aa8043002e)))) (q (q (q (w 0x1dc41e4806f0eed 0x1d743b587690ee6 0x4040ef80130ebe 0x1be28d866d00e6) (w 0x26b404981270379 0x5a4018812312f6 0x4040ef80130902 0x1b42018c043002e)) (q (w 0x25ec08e81071582 0x38c26d81230d1e 0x1e6c3d4801d0f32 0x4c3bc87a50f46) (w 0x10c00b810103be 0x146c336806f0062 0x11bc127401d80e6 0x3c0c287810326))) (q (q (w 0x1e0c3c887150146 0x10c00b81010026 0x146c336806f0062 0x12540cb408180e6) (w 0xc8443b85f70cea 0x64c15889cb11d6 0x61455b8107024e 0x3c00b80a3003a)) (q (w 0x19b4018808100be 0x1bc021851b00e6 0x10c0ce80130202 0x145c080807300de) (w 0x4240004017818e 0x1bba00ec75f0dde 0x77c009875f001a 0xc5a04031802e))))) (q (q (q (q (w 0x78401880170026 0x77c009801c8063 0x5c025401d802e 0xb0202fc0130f2a) (w 0xb6c3cc806f887a 0x115456a805f0f52 0x1e9437987970f36 0x5c69980130ef2)) (q (w 0x1dc51a40738062 0x1bf414480a90e16 0xc37886f90e0e 0x34cc018801d00e6) (w 0x1e62039c0170026 0x5c3cb830907f2 0x8c0ed40778026 0x1e5400b856d07ea))) (q (q (w 0xf417e40818026 0x1409987190216 0xc02e8795087a 0x19ca002c0170026) (w 0x1e6423780dd096a 0x2043d4821b000a 0x1e8c22a87a10cda 0x1de43d287970f36)) (q (w 0x5c03980130006 0x8a002c031003a 0x4b40f181db09be 0x19b403340818902) (w 0x11a41ef8341087a 0x1c2c5978341028e 0x1c1c37e87050102 0x1437886f30df2)))) (q (q (q (w 0x7400b80730026 0x1bc03b40058062 0x1e6c3d1845515aa 0x4c00187a50f2e) (w 0xc400e801700e6 0x2a4385401d800a 0x1c1c37e87050792 0x7437886ff0de6)) (q (w 0x4c0398031000a 0xa412d4005802e 0x5c0ef87770182 0x1e453e401d800a) (w 0x164c1e180e1030a 0x3ca018caa10fce 0x23fa033c26317a6 0xfbc2be85590062))) (q (q (w 0x164c07081850136 0x34cc550858b00ce 0x5540028297002e 0x142c03385928063) (w 0x2b4033c017052e 0x1401881df0ed2 0x2dec46982668063 0x41c41c812b04da)) (q (w 0x61411881e503a6 0x15f43c4850b005a 0x5c012812f0272 0x2252037c2890ab2) (w 0xa2400988eb035a 0xc403781e080e7 0x25a018c00502aa 0x1be03c8b1f10aa))))))))) (q (q (q (q (q (q (q (q (w 0xc60b3803119dd 0x1e8c60883ad07d9 0x42c69981c3005e 0x22cc0ab856b0f32) (w 0x5740ad812b0d1e 0x1e5c3ca811d01ca 0x1740a48183030a 0x77c009875f002e)) (q (w 0xfd4699821a805f 0x1de00980310f2a 0x10dc31d88831839 0x27145ed8aa11676) (w 0xbc36880770f32 0x1402e8149030a 0x5c22a87970ef2 0x13a017c0310026))) (q (q (w 0x8c3b1804b0cda 0x7400b81df0212 0x76a00ec0311a66 0x13e69981e30cda) (w 0x10f4673812d0079 0x10dc07f818880ef 0xb42040caa11166 0x2040d48d33020e)) (q (w 0x11bc59d863b1106 0x5c3bf87910f02 0x2cec3e740938412 0x272c31a88770102) (w 0x3940c9810711d6 0x5c00988b30312 0xd0418088fa813b 0x70c0ab81070562)))) (q (q (q (w 0x27400381a91a6a 0x1dc011804f0126 0x22e401780170412 0x760028031003a) (w 0x1d9c52180750eed 0x1d945ba81090512 0x77c009875f0eba 0x13dc5bd402f802e)) (q (w 0x2484083820505fe 0x10f424687a91542 0x1de445c844d07ea 0x24e00980170f2e) (w 0xa7c0d682bd0d0d 0x36c347811d0da2 0x191431e85ed0b32 0x17c3d4846f1676))) (q (q (w 0x24c3cc81050f46 0x4c3bc87970f42 0x740178017000a 0x11a444a405f8062) (w 0x4ac336899f035a 0x1234673803d0186 0x22e400983f5087a 0x12c674403d802e)) (q (w 0x1f3c52187de8127 0x1f9a04ec0170efe 0x25c13b864500c2 0xfbc0eb809d0106) (w 0xf4049807305b2 0xbc45c805f0512 0x7401880050026 0x23c0c2401d802e))))) (q (q (q (q (w 0x220c0038080805f 0x125c180863b02ae 0x95a02fc46f08ae 0x61437181071a36) (w 0x17c1f7809b05b2 0x13c1e188210682 0x1f1403b80230fd6 0x4c3d287db09ea)) (q (w 0x77c3b980050f1a 0x34cc40c80170062 0x25244cf405f803a 0x30c13d8917004e) (w 0xf42258aa1073a 0x17c00987a5087a 0x77c00e8773000a 0x290a013c0170062))) (q (q (w 0x1e9400b83ef10aa 0x17c00e878d0026 0x2a8431a89fa807b 0x61408a89c51396) (w 0xf416c8b1f0dc6 0xd0427a87eb08de 0x1dcc00280931042 0xc402f87c503be)) (q (w 0x743d2878d002e 0x9c024403d8026 0xc400b803d087a 0x760ef801d0ee6) (w 0x2f2013c13d005d 0x12744c486db05b2 0x1ff469987f7077a 0x1fe401187e1009e)))) (q (q (q (w 0x4c3cd878300ee 0x743b48005002e 0x2712017c03103be 0xbfc55b8921087a) (w 0x61408383210562 0x36c34b82d9163e 0x28d430288390bee 0x24c01287fd0682)) (q (w 0x5c3e887b50f06 0xc40ef8769000a 0x1fe401782890fea 0x16009801d0f36) (w 0x4c3bc82bf0de5 0xb4285401d802e 0x5c01281d30b26 0x160638004805f))) (q (q (w 0xc000800d0211 0x600b81df0026 0x252001c5750009 0x14543d1400d887a) (w 0x189400686d111da 0x5dc2df85c31112 0x1e5c3bc8021020e 0x15640c387a915aa)) (q (w 0x400980050f42 0x1e62006c0170006 0x1ea4006801d07b2 0x1e6c0028559030e) (w 0x5c00180010f42 0x145400240018026 0x9f41408290801b 0x17dc53288770c0a)))))) (q (q (q (q (q (w 0x8418f81070bfa 0x1c1417a82250562 0x1bfc374800d0cda 0xd0400186a50df2) (w 0x1bf42ac81870e16 0x1bc400280170e06 0x7600980010de6 0x30bc1a0827d1129)) (q (w 0x1c1411280fb060e 0x1bec5aa82710a2a 0x61c3858341003a 0x1bfc37886fd0ab2) (w 0x1c0c00b80130de6 0x40ef80030d4a 0xba000c0c7000a 0x49409c81850256))) (q (q (w 0x400b800302aa 0x2a840708110803b 0xa5c00b801300ce 0xc6000801d02aa) (w 0x205a01ec5630a91 0x272c516887715d6 0x116c08383ab007a 0x142c09c8921030a)) (q (w 0x234c36f87f5025e 0xbc01287a10f12 0x1400b80130ab2 0x40aa8031003a) (w 0x77c084801d818e 0xf0c2378530805f 0x1e043c587910d1a 0x1a5c68887f68063)))) (q (q (q (w 0xa8201ec7d10ffa 0x1b9c3f7829d19ba 0x1e5c10e87988093 0x13e00b80130ef2) (w 0x140c3802918c9 0x4c3af801d0002 0x1da400b87650eba 0xc0ef802f0ece)) (q (w 0xa84249857480bf 0x1d9c00687710786 0x1da402f86cd005e 0x1d74009875f000a) (w 0x360ef80170eca 0x5c562843d0065 0x4e006801d000a 0x1428a8003009e))) (q (q (w 0x61c0148030805f 0x400980190a2a 0x1dfc3c1801d000a 0x5c0c34033802e) (w 0xa027c005003a 0xa1c4e840338066 0xc3c00c87cf0d26 0x14540098003009e)) (q (w 0xcc00b80050002 0x2cc0c2405f805e 0xb7c5a881070562 0x1a6c34a83c304e2) (w 0x1a6a030c34118aa 0x18411287e914ea 0x1454187805f00c3 0x13c019802f0032))))) (q (q (q (q (w 0x40148013002e 0xf40028003001a 0x6400285150052 0xc0278033005e) (w 0x25a2019c001002e 0x2a840c28437020e 0x1e04018819b163e 0x10c447580190efe)) (q (w 0x14540198013009e 0x400e8209002e 0xc60028003001a 0x1f3c3ec82711521) (w 0xbf201ec6d70fbe 0x12bc0628219031a 0x22cc55b8185009a 0x1840cd8b1f0856))) (q (q (w 0x824018803d0092 0x10c40e2802f0032 0x4c02780170006 0x3400085150066) (w 0x645c8005003a 0xac00040038636 0x365288000800b 0xd9c1ac8153073d)) (q (w 0xae400040138002 0x661ae8000802f 0x200ec35b0001 0x8ec000402b846a) (w 0xc623e8000805f 0x2019c1430001 0x4d4000403d8282 0x13609f80008093)))) (q (q (q (w 0x2027c13b0001 0xca4000405f865a 0x19e098800080c3 0x2039c1290001) (w 0xd5c0004077826e 0x23e19a80008103 0x2049c3330001 0xcdc000409586c6)) (q (w 0x27600182b68137 0x2051c2c30001 0x45c00040ad8356 0x2ee1ac80008167) (w 0x205ec3550001 0xd7c00040c186c2 0x31626480008187 0x2068c4dd0001))) (q (q (w 0x139400040d3941a 0x3764a2800081b3 0x206fca1d0001 0x26f400040e19472) (w 0x18e031800081cb 0x2079c50d0001 0xc11440fb9422 0x3fe59080008007)) (q (w 0x2082cb3d0001 0x2dc4000411188ea 0x45e2a08000822b 0x208ec5430001) (w 0x57c000411f8a8a 0x49e0b18000824b 0x2094cac30001 0x5c4000412b980a))))))) (q (q (q (q (q (q (w 0x4be0c58000825b 0x2098c5050001 0x484000407d80fa 0x4ce0ca80008243) (w 0x209ac5a70001 0xd400040cd819a 0x1460288000806b 0x204fc09f0001)) (q (w 0xd2400040b98172 0x4e60cc8000826f 0x209dc19f0001 0x6c000413d841a) (w 0x4fe0d380008037 0x20a0c2530001 0x16b4000414387e2 0x54e10980008293))) (q (q (w 0x202bc0570001 0x275c00041578526 0x5760b7800082b7 0x20afc3530001) (w 0x9cc0004163975a 0x5be244800082d3 0x20b8c59f0001 0x5340004189865e)) (q (w 0x62e1728000829b 0x20c9ca3f0001 0x7740004037806e 0x65e5388000832b) (w 0x2052c0a50001 0x4340004199872a 0x32e0658000821b 0x2089c1130001)))) (q (q (q (w 0x2c000419b872e 0x605780008017 0x254065848504a1 0xbd402f80a6815f) (w 0x34cc33680b30202 0x5541fa405f82aa 0x1842b1838a8167 0x340a280ab129a)) (q (w 0x1e8427881ae801b 0x157456e898319a6 0x84024856315c2 0xbd426f8507001a) (w 0x14084843d0466 0x17c0aa8d330cda 0x3606380b30202 0x8618980e905f9))) (q (q (w 0x2940a6823d0921 0x1260068021015a 0xf42ac8d350c21 0x34024809b027e) (w 0xce40ac881680bf 0x1a62059c08f0336 0x42c0b08301029e 0x2cc0198197019a)) (q (w 0x23fc3d087030dbe 0x17c08885590afa 0x14409c80591a66 0x3402481010042) (w 0x2ce085816080bf 0x68202fc05f02cd 0x75412c810b0292 0x4742b9813f06f2))))) (q (q (q (q (w 0x17c05180630b0e 0x19b4010804900a2 0x31c00680591a66 0x2b4009400d8aea) (w 0x7a45ed401381f6 0xf0c53c864501ca 0x334c6868cbb16f6 0x15ac0ad833915ba)) (q (w 0x10421b80050046 0x34cc33681550902 0x3400981f90202 0x184011856a8027) (w 0x19b400981550a72 0x4e00681011a66 0x22c08c82470005 0x21c586896509b2))) (q (q (w 0x171c46088830cfe 0x125c0a386450c76 0x107427683c308de 0x2b7466989831a1a) (w 0x4040fc8d3315be 0x2b84063800d0026 0x4e204816c8007 0x532001c5750005)) (q (w 0x492011c0ad014a 0x164a00ac0150182 0x41c4e186990166 0x2a7420e83c30336) (w 0x15f447f87030fce 0x8c09c8d330ab2 0x5601081e3002a 0x194441853b08a1)))) (q (q (q (w 0x51c59d82eb0c76 0x205c3d083c308de 0x15642be88ff0fce 0x3402c8139002a) (w 0x15d40018d330202 0x320a00ac0c702ce 0x41c19c88eb1a12 0x8c09a811d021a)) (q (w 0x14e4062805d086e 0x28c0068d330cda 0x15d409c801b080a 0x166a011c003002a) (w 0x75408981350286 0x17469a8437015a 0x14e406287210002 0x34cc33687f701e6))) (q (q (w 0x16400680230fc2 0x6c20280a30042 0xc00a85750272 0x412001c037018e) (w 0x30c248400d815e 0x184200ac051003a 0x1c5a00ec03d0066 0x742010c1c1037e)) (q (w 0x1592011c64b039a 0x9ba01bc3db005e 0x97c55a403d8a26 0xcc0178037011e) (w 0x3741d5403381a6 0x3bc2b240378942 0x66401580e10a06 0x164a015c12d01ce)))))) (q (q (q (q (q (w 0x4b401b802b000e 0x4c2015c1550006 0x39c0cc83ab07a6 0xce001812d0066) (w 0x15f42ac80990fe9 0x153c26585670602 0xcc2c98327032a 0x1640158cc3025a)) (q (w 0xae677800302aa 0xa019c0591985 0xae015803799d2 0x2da00cc01904c1) (w 0xc2c0dd404980aa 0x2a74060805d8a12 0x12202fc313061a 0xf94064846317a2))) (q (q (w 0x1114006842b0372 0x634096805919ce 0xa1c34c805f05fa 0xac019855904f6) (w 0x662024c00302aa 0x1114296801d02c6 0x9ec02f804919ce 0x554015812d0ab2)) (q (w 0x87c135401d8006 0x41c302819b1072 0xc340d28385153a 0x5da024c3010626) (w 0x1b7c2cb849502a2 0x9b445f800d0bd6 0xbf467381e5088a 0x7404b86450092)))) (q (q (q (w 0x2342ac812d0fea 0x15f400181550066 0xa0417684e2803b 0xe0a02fc45d04fa) (w 0x17a031c3850712 0x9ba032c6050c76 0x175405f81ef044e 0x7bc01e408781ee)) (q (w 0xf61408a630b9e 0x183c01e830514bd 0xa04043845d0c8a 0x5dc62580cf01ee) (w 0x20e404680650b7a 0x1814031403d80ca 0x25c322845d0142 0x205c3fa86bd007a))) (q (q (w 0x23fc2ac872d0ffe 0x15f428a82e9011a 0x554001801d0066 0x23041ea401d8056) (w 0x2d02015c3c306fa 0xf628d801d803a 0x6e404a80670025 0x334440240138076)) (q (w 0x14ca01dc4a5094e 0xc0417e811b03b2 0x3d4290802280c7 0x23740ff82d501ee) (w 0x79408d8897117e 0x1ffc02482fd0d7a 0x4b4308803f0e5a 0xa2404b86690086))))) (q (q (q (q (w 0x8043fa40239026 0x19140118817007f 0x184400787e7012e 0x204c1448043025a) (w 0x10b407880128047 0x1641d5801900d6 0xc0aa812d0086 0x21dc01f4013803a)) (q (w 0x215a00cc8170c1a 0x4c409801900c6 0x8c03c807f0d32 0x3c3f3803d0066) (w 0x1564001812d0c22 0x145c00e81550086 0x4e0638b41003a 0x6642b180c11499))) (q (q (w 0x2c7c0c281150172 0xc0aa8ce9025a 0x16240e340198026 0x6f409b800d005e) (w 0x4c058818502fe 0x60a006c00319d2 0x1cc45981bd0b12 0x2c4006804f009a)) (q (w 0x4c001801902aa 0x6140378046801b 0x1e843fa841d025a 0xc2ac857d19de) (w 0x2e200cc1550026 0x33bc3d087f50406 0x1cc47585590afa 0x340aa8019009a)))) (q (q (q (w 0x22ca006c0130006 0x66001897b025a 0x55400680130086 0x13c03b88b2803b) (w 0x340aa8043003a 0x249a006c0c70026 0x1454006401d881e 0x2459181d28047)) (q (w 0x27c0b281bc8013 0x5fc01380550312 0x4ec17481850246 0x546208050804f) (w 0x33cc193819907fe 0x4cc0bf8017037a 0x9c0038295162e 0x8c0aa80130006))) (q (q (w 0xc0968592800f 0x1c0048155000e 0x6400940078026 0x1c67f800702aa) (w 0x1740cc40078026 0x2415281bc8013 0x2e4039800d0332 0xbfc03085890306)) (q (w 0x48c02681d3005a 0x4c03b82e9009e 0x1b7c0a588168013 0x15642be88ff0fce) (w 0xc0400488eb1986 0x13403981070172 0x8c0aa8013000e 0x5542c788b28013)))))))) (q (q (q (q (q (q (w 0x1c03b804d009e 0x1e06380090026 0x5bc04780bd0021 0x1e0f980068013) (w 0x60434080530011 0x360d9817c8013 0x722008c1b313b5 0xc0078133003a)) (q (w 0x6cc524401399fe 0x5e003804a802b 0x50200cc30101b1 0x2340038177020e) (w 0x76003801b0006 0x8e35a83030ec9 0x260c57080a108b9 0x21dc302828915ba))) (q (q (w 0xec0fc88570c1a 0x182c41c88e90042 0x5c56d88570c0a 0x1c00282cd0006) (w 0x1dbc5ba82768043 0xa2404682ef15c2 0x8c0018007000a 0x1a9418186ee8047)) (q (w 0xb340108adb0046 0x1aac02f87768043 0x192011c76b0ed2 0x260c5708cbb0ffe) (w 0x18ec63e80230aba 0x170c2de85e90c0a 0x8e04688d71896 0x12010c5150041)))) (q (q (q (w 0x16f431d851516f6 0x6c379879b003a 0x9e1668021000e 0x342016c00701b1) (w 0x47410f826f03ca 0xb418083810672 0x170c2de85e90c0a 0x1c00d808d003a)) (q (w 0x264002402f8006 0x1c00d80030a2a 0x9c01780190dfa 0x860108007059a) (w 0x14144807505ed 0xc0468007030e 0x9e56d82cd15ba 0x8e18180f90045))) (q (q (w 0xac1d6824d0895 0x424686846f0786 0x260c5708cbb0046 0x2b74003800319a6) (w 0x2b6c1668021004e 0xc0c380a88047 0x2ecc4c94027800e 0x1c0018b2f000a)) (q (w 0x8e01181f88057 0x1c24c818708a9 0x1e6c00e85bd0c76 0x47a017c2cd0046) (w 0x215c136830103ca 0xce00380030512 0x15c19c80190701 0x31417a83e302c6))))) (q (q (q (q (w 0xc0028209158a 0xbc01980070146 0x170c2de85e90c0a 0xc010801d011a) (w 0xb3400380230036 0xbc1668026805f 0x1e6423789ec804f 0x28c06282f5086e)) (q (w 0x1e6c3d1866d0036 0x1c01380010042 0xb3400e85bf118e 0x158c08b402f8046) (w 0xb60038ac5005a 0x2340178033000a 0x17a4003801b0006 0x742de86050b86))) (q (q (w 0xaa00ec023059a 0x66003801b0032 0x1bec1ef80d514f1 0x2b1406282f5086e) (w 0x1bf400c801b0146 0x7437980070002 0x8c01082cd004e 0x2f6c4b487988033)) (q (w 0x1f4083804d086e 0x3440a081491242 0x2b6c00c80c702d2 0x123200ec79b000e) (w 0x1e45cd4021809a 0xc0c280930136 0xa2406383a90b4a 0x64001801d000a)))) (q (q (q (w 0x1b43664023800e 0x260c59d80fd0c8a 0x1cc4758ae11976 0x31c00e80030046) (w 0x64010804b000a 0x602011cadd000e 0x15405580ff02ca 0x844053894d00b6)) (q (w 0x9e026843d0946 0x13c2011c023006d 0x27cc22f401f803e 0x23dc302854b1106) (w 0x11bc298801f0702 0x34342ae83030786 0xc6698cbb1306 0x2d7a015c0c7000e))) (q (q (w 0x1b341a78a79048a 0x11bc298868b0052 0x1dc43bb87670786 0x31c56280030056) (w 0x1c28a8187004e 0x7400c8ae115ba 0x8400c40238046 0x87c16b4029800e)) (q (w 0x7d4302800b1072 0x22cc068885703ca 0xc4238025000a 0x1c0b880a3006a) (w 0x2e011801d0032 0x8c051866d0a71 0x16aa005c00b000e 0x317c36d87e107ae)))))) (q (q (q (w 0xc041c288eb0c0e 0xbe4144810700e6 0x28c00180050282 0x2c00380010036) (w 0xa4011801d0032 0xe8c0398c8a8003 0x8c01680190002 0x2b6a005c51b0003)) (q (w 0x1c00084050036 0x11c40ad80ec8033 0x102455e401d88d2 0x7444a83390ad6) (w 0x641448ae11a1a 0x101400d848109be 0x19b400280030002 0x428b80070016))) (w 0x23859a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,13826015424),(1,1589294),(2,16107061360),(3,1589363),(4,8892199926227688177803),(5,15772172480),(6,869282149592866951),(7,14698537099),(8,106113543577735),(9,8634062628626938192026),(10,932351236409344145),(11,139103993184450),(12,13020692544),(13,12281856078),(14,9335151479668179968091),(15,9297875141569821515792),(16,14698143858),(17,139101241606302),(19,9298212975872767680626),(24,873796743262683250),(28,16980517057),(32,139103389237362),(34,37782289539703984942719001),(37,1139539912167014514),(38,14698143899),(39,10671579275),(44,1581239),(48,12685041819),(52,37782510941152621719928854),(56,1945623765011095584),(59,10671579283),(61,264948488252807814148411097105),(64,12953559197),(68,8377637925548612413358645560205327),(72,8782530966035846037480816169443342),(78,1378164161628233746),(90,98968060395688),(93,16980123837),(95,15089589791725851959306),(99,33),(107,37782879903088132489469969),(109,11142342383908612857873),(111,129205569691802),(113,309519165923789312967598931985),(117,309519165923766780676683456544),(121,15168086130),(129,14061400650088381503712428403160176251991614070490109782900746),(132,120408737988662),(144,12953313437),(147,1099006961804787759),(148,132504104665261),(149,106114483224721),(151,626468389196880210121209200687),(158,16174719090),(169,869298092914196594),(171,15167807602),(174,132504104444049),(175,106115020046450),(181,279803768724034196522601160718),(183,12953493664),(188,1002817873374779577945752330262),(189,747749939867752461023859564586),(197,869281050081239154),(199,3579078221848289452046),(200,15705055338),(201,113810125070481),(232,14905419600110310195234),(252,12215107614),(259,197919140020263),(315,34155954793723862473629710),(339,106114214789265),(352,542281209981927381692559122446),(378,124259512238194),(396,309519165923789312967666040849),(434,4612208495364301086752),(441,623994323983066647579700101152),(457,100063209275446),(469,1671362),(492,1292601819042373664),(496,12953305118),(500,1630361895557537869),(507,14832771266),(517,12322933991431280402446),(538,1728716),(541,1522279351851835410),(542,14698569842),(559,134155586912370),(576,16980549746),(582,14698102898),(611,1621353597059530792),(616,7708172341677700124820318760296474),(623,134155586986098),(649,264949393471234821048244518918),(664,29319845682389375690997777),(666,1837523629186318408),(667,120406120915058),(675,139104060145778),(693,139102986403954),(718,120960977551474),(728,3547417),(734,3383583),(758,3547439),(761,3383607),(776,80273610948710),(822,1917155),(831,3383659),(1052,3383599),(1062,3416427),(1089,3383643),(1106,3416445),(1116,195),(1120,3383631),(1140,3481969),(1141,138553096110173),(1144,19647110820272602746191886),(1166,13577366650333239574576),(1197,13356005721448725102666),(1204,3579082731498653351962),(1213,113810125045899),(1217,16912924796),(1241,96718234826095207838384153),(1257,27808651527870649867649046),(1298,15570763893),(1305,6715317473095985897526),(1335,819754099772031030),(1350,226505905635360),(1358,98967590600806),(1374,1139544860774596764),(1379,1080943082251624495),(1390,13825917006),(1391,16107618416),(1392,1491040),(1396,4169401053257889218574),(1410,106114684625056),(1437,12987016787981905813536),(1466,8855364996965891448886),(1468,7600878300365559554063),(1584,12214992912),(1610,309517351944682983435171766286),(1629,1490968),(1640,13577312604388730609711),(1641,15704965226),(1652,131957100494895),(1663,113810125045895),(1670,14631223386),(1688,279803768724178321057532600345)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2575820 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0xf3c20983f70b39 0xc41d583b50a6e 0x96007800705ea 0xa6000800b0cda) (w 0xae144809100e1 0x131c17981cf0139 0x17c432583bb040e 0x5e448e8cd10232)) (q (w 0x16f42f988e902ea 0x26cc39686050c16 0x1c07c855d0606 0xb627680030512) (w 0x256c1a5844f01d5 0x88425984c503a2 0x5d40bc817b19a2 0x16f441c867f11d2))) (q (q (w 0xbe27686050c16 0x11bc01580891519 0xc141a6876903a2 0xbc1c28383060e) (w 0x1dac38780030512 0x10a423b84d08057 0x14d403f81730696 0xfa447885130c52)) (q (w 0x12cc25b84c5017e 0x247466882270986 0x19fc45288e902f6 0x181c30588391106) (w 0x13b414483850c0a 0x3342017c0f501ee 0x213432f84d70966 0x144c0bd85e51072)))) (q (q (q (w 0x3d40178307060a 0x1dac3b7802b01ee 0x3434276802d0e1e 0x6c66989831976) (w 0xc0038001080a 0x64002800b03f2 0x1c00084050036 0x428b80290046)) (q (w 0x33fc0974023818e 0xc026800f0057 0x41c4bd802a801f 0x3434570801d12d2) (w 0x1040938437001e 0x101400d80030902 0x3aa007c0070cda 0x2b8418c846f003e))) (q (q (w 0x2c669800f1306 0x2b7c14480291a1a 0x8c28b84050036 0xc00c80070002) (w 0x28cc075401d8aba 0x2b841b9846f0326 0x2c669800f1306 0x2b7c14480291a1a)) (q (w 0x8c28b84050036 0xc00c80070002 0xb02000c0c7003a 0x1c0c3eb87f5011a) (w 0xe4674400b8006 0x3e00b80010006 0x1454002855d0015 0x34c2005c007087a))))) (q (q (q (q (w 0x260c6868ae108de 0x3c02c800315ba 0x1c0008515000a 0x402c81f90016) (w 0x2e00080591976 0x2041c781b518c1 0x9dc366827b0516 0x1da43b38b75031e)) (q (w 0x2de43b2876f0212 0xc02c800b0dde 0x1c0008515000a 0xe2c15480b48017) (w 0x137c03085630252 0x5e09e848d05ea 0x3254630815d0dbd 0x3434570855d01ae))) (q (q (w 0x3c00b80591306 0x234336800719d2 0x400581910006 0x5e000805915ba) (w 0x3254630815d0d99 0x1641c9805901ae 0x1d943bb87710ed2 0x3c02c801716f2)) (q (w 0xc003800119d2 0xf84000400b8016 0xff421a400b8016 0x2ec2b585470082) (w 0x1c000851b0cda 0x62c36f400f8016 0x3e44e98045020e 0x117c2a58364802f)))) (q (q (q (w 0x11bc6308017086e 0x13b438187e701c6 0x2b7c570855d004a 0xc0c889831976) (w 0x19b428b800f00b2 0x400580070a36 0x43c0c586cc802f 0x10ea00cc059020e)) (q (w 0x18b41b28969088e 0xf640bb8085017e 0x318400c806901ea 0x1c00180e308de) (w 0x1da402c84ed0e1e 0x1dc43b980250ece 0x5c37786ab0eee 0x16428b851b0cda))) (q (q (w 0x2e007800b0002 0x1a62007c08302d5 0x1e404181810366 0x5e3eb881315d2) (w 0x11fc00685310d31 0x1f5c36f88170c22 0x85c5128570801b 0xc5c0a98b050672)) (q (w 0x318404181028033 0xf041e280190366 0x37c0af8a9d002e 0x1cb43ff85150006) (w 0x16c4090855d0dbe 0x2cec31e88a50c8a 0x1c28d805915ba 0xeb4041840a802f)))))) (q (q (q (q (w 0x10dc008844b18c2 0x13c03b84530c22 0x318200dc059020e 0xbc400c800f0366) (w 0x37c0af8017153a 0x230444188a50036 0x343459d863b0c7a 0x260c65d855d15c2)) (q (w 0x8400288eb15ba 0x48402c80030096 0x428a851b0016 0x137c55e400f800e) (w 0x9a00bc0bb0902 0x4e003804d0026 0x3463081b30011 0x157468683c30a62))) (q (q (w 0x55c0c8805915ba 0x19b400b801311d6 0x4674800b0242 0x260078003000e) (w 0xf0c008853118c1 0x2b742ae8d0d0c22 0x64402c8009009e 0x4c47581570006)) (q (w 0x484007866d002e 0x2b8400380010016 0xdca004c00100b2 0x16400a855d158e) (w 0x44630400d8006 0x1574686861101c6 0x164006804f1306 0x19b40ab80030322)))) (q (q (q (w 0x145c5708007000a 0x16400b80130012 0x4003800b0242 0x29ba004c00f0cda) (w 0x6cc09582a702de 0x1dbc00180db18c2 0x1d9459d86450bda 0x11c428a87730a36)) (q (w 0x48436681090ece 0x2c0048059000e 0xa9c537400d8002 0x3e02c81b30256) (w 0x1428b807b0ec9 0x1ddc007868b01c6 0x11c400180f3002e 0x1b343b481090ece))) (q (w 0x19b402c80070242 0x1da4005800d0322 0x31c004800100b2 0x1172) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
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
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2071 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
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
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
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
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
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
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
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
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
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
  intro h55 h59 h61 h75 h95 h107 h108 h111 h115 h123 h124 h125 h128
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u44 := (R u108 Z2223 108)
  have u106 := (R u124 (R u108 (R u107 Z2252 107) 108) 124)
  have u112 := (R u124 (R u108 (R u107 Z2255 107) 108) 124)
  have u100 := (R u124 (R u108 (R u107 Z2257 107) 108) 124)
  have u76 := (R u124 (R u108 (R u107 Z2259 107) 108) 124)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2575820 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4142 u115 115),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u18 Z971 18),(R u98 Z1950 98),Z3602⟩,⟨Z309,Z1187,Z2363,(R Z3895 u76 76)⟩,⟨(R Z588 u44 44),Z1394,Z2787,Z3974⟩,⟨(R (R Z774 u95 95) u111 111),(R (R Z1629 u31 31) u64 64),(R (R Z3227 u125 125) u128 128),Z4055⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4164,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1027,Z2021,Z3680⟩,⟨Z340,Z1222,(R Z2538 u115 115),Z3917⟩,⟨Z639,(R (R Z1470 u31 31) u61 61),(R u119 (R Z2855 u115 115) 119),Z3994⟩,⟨Z790,(R u98 (R u65 Z1694 65) 98),Z3357,(R Z4073 u115 115)⟩⟩,⟨⟨(R u1 Z205 1),Z1075,(R u107 Z2106 107),Z3762⟩,⟨Z400,Z1273,Z2647,(R Z3936 u76 76)⟩,⟨Z663,Z1504,Z2958,Z4017⟩,⟨(R u18 (R u1 Z836 1) 18),Z1854,Z3463,Z4094⟩⟩,⟨⟨Z249,(R u82 Z1121 82),(R (R Z2325 u111 111) u125 125),Z3827⟩,⟨(R u65 Z450 65),(R u82 Z1325 82),Z2736,Z3956⟩,⟨Z709,Z1535,(R u124 Z3112 124),Z4036⟩,⟨(R u82 Z914 82),Z1901,Z3524,(R Z4124 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4147,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z981 18),(R (R Z1982 u47 47) u55 55),Z3616⟩,⟨Z317,Z1191,(R (R Z2376 u106 106) u112 112),Z3900⟩,⟨Z619,(R Z1418 u60 60),Z2794,Z3978⟩,⟨Z778,(R Z1653 u95 95),Z3321,(R Z4059 u115 115)⟩⟩,⟨⟨(R u65 Z126 65),Z1044,Z2033,Z3696⟩,⟨Z344,Z1226,(R u34 (R u18 Z2561 18) 34),(R Z3922 u76 76)⟩,⟨Z647,Z1479,(R (R Z2883 u55 55) u64 64),(R Z4000 u112 112)⟩,⟨Z795,(R u98 Z1740 98),Z3399,Z4078⟩⟩,⟨⟨(R u1 Z212 1),(R u18 Z1083 18),(R u108 (R u107 Z2198 107) 108),Z3794⟩,⟨Z404,Z1282,(R u124 Z2691 124),Z3942⟩,⟨Z669,Z1512,(R (R Z2964 u123 123) u125 125),Z4021⟩,⟨(R u82 (R u65 Z864 65) 82),Z1874,Z3488,Z4098⟩⟩,⟨⟨Z276,(R (R Z1151 u31 31) u55 55),Z2329,Z3832⟩,⟨Z463,Z1341,(R Z2751 u125 125),Z3961⟩,⟨Z719,Z1540,Z3177,(R Z4041 u112 112)⟩,⟨Z935,(R u34 Z1906 34),Z3540,Z4128⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4153 u115 115),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1000 82),(R u119 Z2003 119),Z3620⟩,⟨Z329,Z1202,(R (R (R Z2456 u44 44) u47 47) u64 64),Z3905⟩,⟨Z624,(R u124 Z1427 124),Z2802,Z3984⟩,⟨Z782,(R (R Z1657 u95 95) u128 128),Z3328,Z4064⟩⟩,⟨⟨Z146,Z1052,(R (R Z2058 u100 100) u112 112),Z3735⟩,⟨Z349,Z1235,(R u98 (R u82 Z2587 82) 98),(R Z3926 u76 76)⟩,⟨Z652,(R (R Z1495 u95 95) u125 125),(R u119 Z2891 119),Z4007⟩,⟨Z806,Z1765,Z3439,Z4084⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z1103 82),(R (R Z2297 u47 47) u61 61),Z3806⟩,⟨(R u1 Z420 1),(R u18 Z1293 18),Z2710,Z3946⟩,⟨Z681,Z1525,(R u124 Z2995 124),Z4027⟩,⟨(R u18 (R Z900 u2 2) 18),Z1882,Z3495,(R Z4105 u112 112)⟩⟩,⟨⟨Z289,(R u119 Z1159 119),Z2333,Z3866⟩,⟨(R (R (R Z509 u66 66) u76 76) u106 106),(R u59 Z1361 59),Z2757,Z3965⟩,⟨Z724,Z1546,(R (R Z3200 u61 61) u64 64),Z4045⟩,⟨Z948,(R u98 Z1936 98),Z3560,(R Z4133 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4158,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u82 Z1010 82),Z2016,Z3644⟩,⟨Z333,Z1213,(R (R (R Z2460 u44 44) u47 47) u64 64),(R Z3912 u115 115)⟩,⟨Z631,(R Z1441 u76 76),(R u127 (R u119 Z2841 119) 127),Z3988⟩,⟨Z786,(R u34 (R u1 Z1668 1) 34),Z3339,Z4069⟩⟩,⟨⟨(R (R (R Z189 u66 66) u76 76) u100 100),Z1064,Z2071,Z3756⟩,⟨Z353,Z1262,(R u59 Z2608 59),(R (R Z3931 u76 76) u112 112)⟩,⟨Z657,Z1500,Z2922,Z4011⟩,⟨(R (R Z826 u76 76) u112 112),(R u34 Z1803 34),Z3456,Z4090⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1113 82),Z2307,Z3813⟩,⟨(R u1 Z426 1),(R u18 Z1305 18),(R (R Z2724 u55 55) u61 61),Z3951⟩,⟨Z695,Z1530,(R u63 (R u59 Z3029 59) 63),Z4031⟩,⟨(R u82 Z907 82),Z1893,Z3505,Z4109⟩⟩,⟨⟨Z300,(R Z1176 u95 95),Z2342,Z3875⟩,⟨Z518,(R (R (R Z1390 u75 75) u95 95) u123 123),Z2778,Z3969⟩,⟨(R (R Z749 u31 31) u47 47),Z1552,Z3223,Z4050⟩,⟨(R Z965 u115 115),(R u98 Z1943 98),Z3591,(R Z4137 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4144,(R u1 Z12 1),(R u1 Z12 1)⟩,(R u18 Z972 18),Z1955,Z3613⟩,⟨Z310,Z1188,Z2364,Z3896⟩,⟨(R Z590 u44 44),Z1400,Z2788,(R Z3975 u115 115)⟩,⟨(R (R (R Z775 u75 75) u95 95) u111 111),(R (R Z1630 u31 31) u64 64),Z3317,(R Z4056 u112 112)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4166,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1032,Z2025,Z3682⟩,⟨Z341,Z1223,(R u34 (R u18 Z2551 18) 34),(R Z3918 u76 76)⟩,⟨Z643,(R (R Z1471 u31 31) u61 61),Z2859,Z3997⟩,⟨Z792,(R u98 (R u65 Z1695 65) 98),Z3373,Z4074⟩⟩,⟨⟨(R u1 Z206 1),Z1076,Z2109,Z3763⟩,⟨Z401,Z1274,Z2653,(R Z3937 u76 76)⟩,⟨Z664,Z1507,(R (R Z2959 u123 123) u125 125),Z4018⟩,⟨(R u18 (R u1 Z838 1) 18),Z1866,Z3464,Z4095⟩⟩,⟨⟨Z261,Z1126,(R (R Z2326 u111 111) u125 125),Z3829⟩,⟨(R u65 Z452 65),(R u82 Z1329 82),(R u119 Z2738 119),Z3957⟩,⟨Z711,Z1536,(R u124 (R u108 Z3113 108) 124),Z4037⟩,⟨(R u82 (R Z916 u66 66) 82),Z1903,Z3536,Z4125⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4148,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z997 82),(R (R Z1983 u47 47) u55 55),Z3617⟩,⟨Z318,Z1192,(R (R Z2377 u106 106) u112 112),Z3901⟩,⟨Z620,Z1421,Z2795,Z3980⟩,⟨Z779,(R (R Z1654 u95 95) u128 128),Z3323,Z4060⟩⟩,⟨⟨(R u65 Z127 65),Z1046,Z2040,Z3703⟩,⟨Z345,Z1227,(R u98 (R u82 Z2577 82) 98),(R Z3923 u76 76)⟩,⟨Z648,Z1481,(R (R Z2884 u55 55) u64 64),Z4003⟩,⟨Z796,(R (R (R u98 (R Z1745 u66 66) 98) u100 100) u106 106),Z3427,Z4079⟩⟩,⟨⟨(R u65 Z221 65),(R u18 Z1087 18),(R (R (R u107 (R Z2222 u75 75) 107) u111 111) u123 123),Z3799⟩,⟨Z405,Z1286,(R (R Z2696 u100 100) u115 115),Z3943⟩,⟨Z670,Z1513,Z2965,Z4022⟩,⟨(R u82 (R u65 Z866 65) 82),Z1875,Z3489,Z4101⟩⟩,⟨⟨Z277,(R (R Z1153 u31 31) u55 55),Z2330,Z3849⟩,⟨Z471,(R u59 Z1345 59),Z2753,Z3962⟩,⟨Z720,Z1541,Z3197,Z4042⟩,⟨Z936,(R u34 Z1910 34),Z3542,Z4129⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4154 u115 115),(R u65 Z30 65),(R u65 Z30 65)⟩,(R u82 Z1007 82),(R Z2006 u111 111),Z3632⟩,⟨Z330,Z1210,(R (R Z2457 u44 44) u47 47),Z3906⟩,⟨Z626,(R u124 Z1429 124),Z2805,Z3985⟩,⟨Z783,Z1659,Z3331,Z4065⟩⟩,⟨⟨Z159,Z1057,(R (R Z2059 u100 100) u112 112),Z3738⟩,⟨Z350,Z1254,(R u59 Z2596 59),(R Z3927 u76 76)⟩,⟨Z653,(R (R Z1496 u95 95) u125 125),(R u119 Z2892 119),Z4008⟩,⟨Z811,(R Z1768 u43 43),Z3445,(R Z4085 u112 112)⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1107 82),(R (R Z2299 u47 47) u61 61),Z3808⟩,⟨(R u1 Z421 1),(R u18 Z1297 18),Z2719,Z3947⟩,⟨Z690,Z1527,Z2998,(R Z4028 u115 115)⟩,⟨(R u82 Z901 82),Z1886,Z3496,Z4106⟩⟩,⟨⟨Z293,(R u119 Z1162 119),Z2335,Z3868⟩,⟨(R (R (R Z511 u66 66) u76 76) u106 106),(R Z1362 u31 31),Z2762,Z3966⟩,⟨Z735,Z1547,(R (R Z3201 u61 61) u64 64),Z4046⟩,⟨Z949,(R u98 Z1937 98),Z3572,(R Z4134 u112 112)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4159,Z88,Z88⟩,(R u82 Z1012 82),Z2017,Z3652⟩,⟨Z334,Z1214,Z2488,Z3913⟩,⟨Z632,Z1447,(R u127 (R u119 Z2846 119) 127),Z3991⟩,⟨Z787,(R u34 (R u1 Z1669 1) 34),Z3341,(R Z4070 u112 112)⟩⟩,⟨⟨(R (R (R Z191 u66 66) u76 76) u100 100),Z1069,(R Z2088 u43 43),Z3758⟩,⟨Z356,Z1264,(R u59 Z2609 59),(R Z3933 u76 76)⟩,⟨Z658,Z1501,(R u59 Z2926 59),Z4012⟩,⟨(R (R Z828 u76 76) u112 112),(R u34 Z1811 34),Z3458,(R Z4091 u115 115)⟩⟩,⟨⟨(R u65 Z239 65),(R u82 Z1115 82),Z2309,Z3817⟩,⟨(R u65 Z440 65),(R u82 Z1316 82),(R (R Z2726 u55 55) u61 61),(R Z3952 u112 112)⟩,⟨Z700,Z1532,(R u63 (R u59 Z3031 59) 63),Z4033⟩,⟨(R u82 Z909 82),Z1898,Z3506,Z4110⟩⟩,⟨⟨Z303,Z1182,Z2343,Z3878⟩,⟨(R Z536 u43 43),(R (R Z1391 u75 75) u123 123),Z2779,Z3971⟩,⟨Z752,Z1606,(R (R Z3224 u125 125) u128 128),Z4051⟩,⟨(R Z966 u115 115),(R u98 Z1944 98),Z3594,(R Z4138 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4145,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z973 18),Z1958,Z3614⟩,⟨Z314,Z1189,Z2365,Z3897⟩,⟨(R Z591 u44 44),Z1406,Z2789,Z3976⟩,⟨(R (R (R Z776 u75 75) u95 95) u111 111),(R (R Z1631 u31 31) u64 64),Z3318,Z4057⟩⟩,⟨⟨(R u65 Z117 65),Z1038,Z2028,Z3684⟩,⟨Z342,Z1224,(R u34 (R u18 Z2557 18) 34),(R Z3919 u76 76)⟩,⟨Z645,(R (R Z1473 u31 31) u61 61),(R (R Z2880 u55 55) u64 64),Z3998⟩,⟨Z793,(R u34 (R Z1729 u2 2) 34),Z3392,Z4075⟩⟩,⟨⟨(R u1 Z207 1),(R u18 Z1077 18),(R Z2115 u106 106),Z3764⟩,⟨Z402,Z1277,Z2654,(R Z3939 u76 76)⟩,⟨Z665,Z1509,(R (R Z2960 u123 123) u125 125),Z4019⟩,⟨(R u82 (R u65 Z859 65) 82),Z1867,Z3465,Z4096⟩⟩,⟨⟨(R Z272 u2 2),Z1129,(R Z2327 u125 125),Z3830⟩,⟨(R Z455 u75 75),(R u82 Z1331 82),(R u119 Z2739 119),Z3958⟩,⟨Z713,Z1538,(R u124 (R u108 Z3117 108) 124),Z4038⟩,⟨Z917,Z1904,Z3538,Z4126⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4151,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u82 Z998 82),(R (R Z1984 u47 47) u55 55),Z3618⟩,⟨Z320,Z1197,(R (R Z2378 u106 106) u112 112),Z3902⟩,⟨Z621,(R u124 Z1424 124),Z2799,Z3982⟩,⟨Z780,(R (R Z1655 u95 95) u128 128),Z3325,Z4061⟩⟩,⟨⟨(R u65 Z130 65),Z1048,Z2041,Z3706⟩,⟨Z346,Z1228,(R u98 (R u82 Z2583 82) 98),(R Z3924 u76 76)⟩,⟨Z650,Z1490,(R u119 Z2886 119),(R Z4005 u115 115)⟩,⟨Z797,Z1746,Z3432,Z4080⟩⟩,⟨⟨(R u65 Z225 65),(R u18 Z1089 18),Z2276,Z3801⟩,⟨(R u1 Z411 1),Z1288,Z2700,Z3944⟩,⟨Z671,Z1515,(R Z2989 u60 60),Z4024⟩,⟨(R u18 Z890 18),Z1877,Z3491,Z4102⟩⟩,⟨⟨Z287,(R (R Z1154 u31 31) u55 55),Z2331,Z3854⟩,⟨Z472,(R u59 Z1350 59),Z2755,Z3963⟩,⟨Z722,Z1542,(R (R Z3198 u61 61) u64 64),Z4043⟩,⟨Z938,(R u34 Z1917 34),Z3543,Z4130⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4155 u115 115),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1008 82),Z2011,Z3635⟩,⟨Z331,Z1211,(R (R (R Z2458 u44 44) u47 47) u64 64),Z3908⟩,⟨Z628,(R u124 Z1433 124),(R u127 (R u119 Z2834 119) 127),Z3986⟩,⟨Z784,(R u34 (R u1 Z1663 1) 34),Z3335,Z4066⟩⟩,⟨⟨(R Z164 u2 2),Z1058,(R (R Z2062 u100 100) u112 112),Z3739⟩,⟨Z351,Z1259,(R u59 Z2602 59),(R Z3928 u76 76)⟩,⟨Z654,(R (R Z1497 u95 95) u125 125),(R Z2911 u128 128),Z4009⟩,⟨Z817,(R u107 Z1790 107),Z3446,(R Z4086 u112 112)⟩⟩,⟨⟨(R u65 Z233 65),(R u82 Z1108 82),(R (R Z2300 u47 47) u61 61),Z3809⟩,⟨(R u1 Z423 1),(R u18 Z1299 18),(R (R Z2721 u55 55) u61 61),Z3948⟩,⟨Z692,Z1528,(R u124 Z3004 124),Z4029⟩,⟨(R u82 Z902 82),Z1887,Z3498,Z4107⟩⟩,⟨⟨(R Z294 u66 66),(R u119 Z1168 119),Z2339,Z3873⟩,⟨Z513,Z1369,Z2768,Z3967⟩,⟨(R (R Z747 u31 31) u47 47),Z1548,Z3221,Z4047⟩,⟨Z951,(R u98 Z1938 98),Z3582,(R (R Z4135 u112 112) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4161,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1021,Z2019,Z3661⟩,⟨Z335,Z1216,Z2499,Z3914⟩,⟨Z633,Z1455,(R u127 (R u119 Z2847 119) 127),Z3992⟩,⟨Z788,(R u98 (R u65 Z1689 65) 98),Z3351,Z4071⟩⟩,⟨⟨(R (R (R Z193 u66 66) u76 76) u100 100),Z1071,(R u107 Z2102 107),Z3759⟩,⟨Z377,Z1265,(R u59 Z2614 59),(R (R Z3934 u76 76) u115 115)⟩,⟨Z659,Z1502,(R u59 Z2928 59),Z4015⟩,⟨(R (R Z829 u76 76) u112 112),(R Z1824 u44 44),Z3460,(R Z4092 u115 115)⟩⟩,⟨⟨Z244,(R u82 Z1119 82),Z2311,Z3823⟩,⟨(R u65 Z441 65),(R u82 Z1319 82),(R u119 Z2727 119),Z3954⟩,⟨Z701,Z1533,(R u63 (R u59 Z3036 59) 63),Z4034⟩,⟨(R u82 Z910 82),Z1899,Z3517,Z4111⟩⟩,⟨⟨Z307,Z1184,Z2344,Z3879⟩,⟨Z579,(R (R (R Z1392 u75 75) u95 95) u123 123),Z2781,(R Z3972 u112 112)⟩,⟨(R (R Z772 u75 75) u111 111),Z1620,(R (R Z3225 u125 125) u128 128),Z4052⟩,⟨(R Z969 u115 115),(R u98 Z1948 98),Z3595,(R Z4140 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4146,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z974 18),(R (R Z1979 u47 47) u55 55),Z3615⟩,⟨Z315,Z1190,Z2375,Z3899⟩,⟨Z618,Z1411,Z2793,Z3977⟩,⟨Z777,Z1643,Z3319,Z4058⟩⟩,⟨⟨(R u65 Z118 65),Z1039,Z2031,Z3686⟩,⟨Z343,Z1225,(R u34 (R u18 Z2560 18) 34),(R Z3921 u76 76)⟩,⟨Z646,Z1478,(R (R Z2881 u55 55) u64 64),(R Z3999 u112 112)⟩,⟨Z794,(R u98 Z1731 98),Z3397,Z4076⟩⟩,⟨⟨(R u1 Z211 1),(R u18 Z1081 18),(R u34 Z2125 34),Z3784⟩,⟨Z403,Z1280,(R Z2671 u60 60),Z3940⟩,⟨Z666,Z1510,(R (R Z2961 u123 123) u125 125),Z4020⟩,⟨(R u82 (R u65 Z862 65) 82),Z1872,Z3467,Z4097⟩⟩,⟨⟨Z275,Z1132,(R (R Z2328 u111 111) u125 125),Z3831⟩,⟨Z460,(R u82 Z1332 82),(R u119 Z2742 119),Z3960⟩,⟨Z718,Z1539,(R (R u124 (R Z3119 u123 123) 124) u128 128),Z4040⟩,⟨Z924,Z1905,Z3539,(R Z4127 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4152,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z999 82),Z1997,Z3619⟩,⟨Z328,Z1200,(R (R Z2381 u106 106) u112 112),Z3903⟩,⟨Z622,Z1425,Z2801,Z3983⟩,⟨Z781,(R (R Z1656 u95 95) u128 128),Z3327,Z4062⟩⟩,⟨⟨(R Z139 u75 75),Z1051,Z2053,Z3733⟩,⟨Z348,Z1231,(R u98 (R u82 Z2586 82) 98),(R Z3925 u76 76)⟩,⟨Z651,(R Z1494 u95 95),(R u119 Z2889 119),(R Z4006 u115 115)⟩,⟨Z805,Z1752,Z3434,Z4083⟩⟩,⟨⟨(R u65 Z226 65),(R u18 Z1094 18),Z2285,Z3803⟩,⟨(R u1 Z417 1),(R u18 Z1290 18),Z2707,Z3945⟩,⟨Z680,Z1516,(R u124 Z2992 124),(R Z4025 u112 112)⟩,⟨(R u18 Z891 18),Z1880,Z3493,Z4104⟩⟩,⟨⟨Z288,(R (R Z1155 u31 31) u55 55),Z2332,Z3861⟩,⟨Z475,(R u59 Z1351 59),Z2756,Z3964⟩,⟨Z723,Z1545,(R (R Z3199 u61 61) u64 64),(R Z4044 u115 115)⟩,⟨Z941,(R u98 Z1932 98),Z3553,Z4132⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4157 u115 115),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u82 Z1009 82),Z2013,Z3641⟩,⟨Z332,Z1212,(R (R Z2459 u47 47) u64 64),(R Z3909 u112 112)⟩,⟨Z630,(R u124 Z1438 124),(R u127 (R u119 Z2840 119) 127),Z3987⟩,⟨Z785,(R u34 (R u1 Z1666 1) 34),Z3337,Z4067⟩⟩,⟨⟨Z173,Z1063,Z2064,Z3741⟩,⟨Z352,Z1260,(R u59 Z2603 59),(R Z3930 u76 76)⟩,⟨Z656,(R (R Z1499 u95 95) u125 125),Z2912,Z4010⟩,⟨(R (R Z825 u76 76) u112 112),(R (R Z1795 u100 100) u115 115),Z3451,Z4089⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1109 82),(R (R Z2302 u47 47) u61 61),Z3810⟩,⟨(R u1 Z424 1),(R u18 Z1303 18),(R (R Z2722 u55 55) u61 61),Z3949⟩,⟨Z694,Z1529,(R Z3016 u106 106),Z4030⟩,⟨(R u82 Z906 82),Z1888,Z3500,(R Z4108 u115 115)⟩⟩,⟨⟨(R Z296 u66 66),(R u119 Z1174 119),Z2341,Z3874⟩,⟨Z517,(R (R Z1389 u95 95) u123 123),Z2776,Z3968⟩,⟨(R (R Z748 u31 31) u47 47),Z1551,Z3222,Z4049⟩,⟨Z960,(R u98 Z1942 98),Z3589,(R Z4136 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4162,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1023,Z2020,Z3670⟩,⟨Z336,Z1217,(R Z2537 u115 115),Z3915⟩,⟨Z634,(R (R Z1469 u31 31) u61 61),(R u127 (R u119 Z2852 119) 127),Z3993⟩,⟨Z789,(R u98 (R u65 Z1692 65) 98),Z3352,Z4072⟩⟩,⟨⟨Z194,Z1072,(R u107 Z2103 107),Z3761⟩,⟨Z378,Z1268,(R Z2617 u55 55),(R Z3935 u76 76)⟩,⟨Z660,Z1503,Z2948,Z4016⟩,⟨(R u18 (R u1 Z833 1) 18),Z1852,Z3462,Z4093⟩⟩,⟨⟨Z247,(R u82 Z1120 82),(R (R Z2323 u111 111) u125 125),Z3826⟩,⟨(R u65 Z449 65),(R u82 Z1323 82),(R u119 Z2730 119),(R Z3955 u115 115)⟩,⟨Z707,Z1534,(R u124 (R u108 Z3111 108) 124),Z4035⟩,⟨(R u82 Z912 82),Z1900,Z3521,Z4113⟩⟩,⟨⟨Z308,Z1185,Z2345,Z3881⟩,⟨(R Z587 u44 44),(R (R (R Z1393 u75 75) u95 95) u123 123),Z2782,Z3973⟩,⟨(R (R (R Z773 u75 75) u95 95) u111 111),(R (R Z1628 u31 31) u64 64),(R (R Z3226 u125 125) u128 128),Z4053⟩,⟨Z970,(R u98 Z1949 98),Z3596,(R Z4141 u115 115)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
