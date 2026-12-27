import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2083891 : Store4 := (node (node (node (node (node (lf 1138823) (lf 14564335817) (lf 136349643374616) (lf 1138823)) (node (lf 100615582834835) (lf 14564384967) (lf 100615582834835) (lf 100615582834835)) (node (lf 126456052375686) (lf 127008828350631) (lf 126456052375686) (lf 126456052375686)) (node (lf 35737953558553) (lf 16443662549) (lf 35737953558553) (lf 35737953558553))) (node (node (lf 10403029131) (lf 14832771277) (lf 1982578) (lf 10403029131)) (node (lf 7969822186296669536392) (lf 136904298930389) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 97318524477583) (lf 4501501009324950700106) (lf 97318524477583) (lf 97318524477583)) (node (lf 549472143847800858) (lf 4722911483303528562744) (lf 549472143847800858) (lf 549472143847800858))) (node (node (lf 113809185431691) (lf 123709085573265) (lf 113262583201856) (lf 113809185431691)) (node (lf 121508719763613) (lf 6510321693) (lf 121508719763613) (lf 121508719763613)) (node (lf 131953275027600) (lf 7584211051) (lf 131953275027600) (lf 131953275027600)) (node (lf 1581245) (lf 16376496316) (lf 1581245) (lf 1581245))) (node (node (lf 10134659219) (lf 117661972979858) (lf 133055940280416) (lf 10134659219)) (node (lf 106113677893785) (lf 15101305049) (lf 106113677893785) (lf 106113677893785)) (node (lf 1548473) (lf 132506990543024) (lf 1548473) (lf 1548473)) (node (lf 1745101) (lf 3187075) (lf 1745101) (lf 1745101)))) (node (node (node (lf 4764917767) (lf 15638012041) (lf 123155772080156) (lf 4764917767)) (node (lf 118209782161559) (lf 1777753) (lf 118209782161559) (lf 118209782161559)) (node (lf 129205167055019) (lf 127008761233574) (lf 129205167055019) (lf 129205167055019)) (node (lf 12953526455) (lf 8121147507) (lf 12953526455) (lf 12953526455))) (node (node (lf 11476787339) (lf 1695823) (lf 131953073193006) (lf 11476787339)) (node (lf 3959660571) (lf 123709622395033) (lf 3959660571) (lf 3959660571)) (node (lf 96218677297294) (lf 130307900137643) (lf 96218677297294) (lf 96218677297294)) (node (lf 103366643826842) (lf 136905574121656) (lf 103366643826842) (lf 103366643826842))) (node (node (lf 113811198697611) (lf 132505178579089) (lf 123159127523406) (lf 113811198697611)) (node (lf 8117414157133615939724) (lf 14832803997) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12282388627) (lf 7449960551) (lf 12282388627) (lf 12282388627)) (node (lf 576496490458316832) (lf 1007735) (lf 576496490458316832) (lf 576496490458316832))) (node (node (lf 14161207443) (lf 16443416787) (lf 133056342933606) (lf 14161207443)) (node (lf 123708011454617) (lf 1013430876934635680) (lf 123708011454617) (lf 123708011454617)) (node (lf 2007229) (lf 4501537042520552914994) (lf 2007229) (lf 2007229)) (node (lf 12027736546106405347334) (lf 105562780467216) (lf 12027736546106405347334) (lf 12027736546106405347334)))) (node (node (node (lf 13355901063) (lf 129206509478091) (lf 1523770) (lf 13355901063)) (node (lf 963870386017198214) (lf 66526963769369) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 128655344124075) (lf 136904835915977) (lf 128655344124075) (lf 128655344124075)) (node (lf 136902151184567) (lf 7986896999) (lf 136902151184567) (lf 136902151184567))) (node (node (lf 7453250302387237781643) (lf 1712209) (lf 123157516910646) (lf 7453250302387237781643)) (node (lf 102265051635858) (lf 9150593986187708924056) (lf 102265051635858) (lf 102265051635858)) (node (lf 62125695688721) (lf 129758144315562) (lf 62125695688721) (lf 62125695688721)) (node (lf 35738222026781) (lf 1007731) (lf 35738222026781) (lf 35738222026781))) (node (node (lf 927837190347636870) (lf 132506252353681) (lf 136353267253326) (lf 927837190347636870)) (node (lf 35736342732825) (lf 1843407) (lf 35736342732825) (lf 35736342732825)) (node (lf 16308920467) (lf 7449927727) (lf 16308920467) (lf 16308920467)) (node (lf 106115288670369) (lf 8658034801) (lf 106115288670369) (lf 106115288670369))) (node (node (lf 86321931657363) (lf 14832803989) (lf 136355146301546) (lf 86321931657363)) (node (lf 1368103) (lf 15705358563) (lf 1368103) (lf 1368103)) (node (lf 531455546046693398) (lf 134156727894194) (lf 531455546046693398) (lf 531455546046693398)) (node (lf 127008023109831) (lf 136349106503696) (lf 127008023109831) (lf 127008023109831)))) (node (node (node (lf 110511187370119) (lf 128656552321162) (lf 1835104) (lf 110511187370119)) (node (lf 119307817394327) (lf 136904298930391) (lf 119307817394327) (lf 119307817394327)) (node (lf 495422350444281894) (lf 131957033582792) (lf 495422350444281894) (lf 495422350444281894)) (node (lf 16711622809) (lf 7986798647) (lf 16711622809) (lf 16711622809))) (node (node (lf 112160656171146) (lf 62128917192721) (lf 136351656640566) (lf 112160656171146)) (node (lf 103914654638235) (lf 67075712827418) (lf 103914654638235) (lf 103914654638235)) (node (lf 132503030849681) (lf 132507057873101) (lf 132503030849681) (lf 132503030849681)) (node (lf 12685107357) (lf 1007675) (lf 12685107357) (lf 12685107357))) (node (node (lf 7674638247921714299016) (lf 7718232147) (lf 136353804124246) (lf 7674638247921714299016)) (node (lf 53328528744465) (lf 576514084792107088) (lf 53328528744465) (lf 53328528744465)) (node (lf 1515699) (lf 132507057856689) (lf 1515699) (lf 1515699)) (node (lf 106115221553312) (lf 8657969217) (lf 106115221553312) (lf 106115221553312))) (node (node (lf 117108525703317) (lf 531473140380483606) (lf 117108525703317) (lf 117108525703317)) (node (lf 127005338427527) (lf 4353927054535982596134) (lf 127005338427527) (lf 127005338427527)) (node (lf 101167352135830) (lf 16712114419) (lf 101167352135830) (lf 101167352135830)) (node (lf 1035941177416278150) (lf 113259898847256) (lf 1035941177416278150) (lf 1035941177416278150))))) (node (node (node (node (lf 1204359) (lf 15638077641) (lf 1277980) (lf 1204359)) (node (lf 118207768879251) (lf 14564384919) (lf 118207768879251) (lf 118207768879251)) (node (lf 1400875) (lf 127558852821190) (lf 1400875) (lf 1400875)) (node (lf 66524816023607) (lf 16712114389) (lf 66524816023607) (lf 66524816023607))) (node (node (lf 11476770955) (lf 15906513101) (lf 2031736) (lf 11476770955)) (node (lf 7969822190145161576584) (lf 123709622493337) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 96768768688294) (lf 4501501008774590709802) (lf 96768768688294) (lf 96768768688294)) (node (lf 102816351084699) (lf 4722911483302723125304) (lf 102816351084699) (lf 102816351084699))) (node (node (lf 96216999387271) (lf 132505178595473) (lf 123158187999296) (lf 96216999387271)) (node (lf 121506572181645) (lf 15101305045) (lf 121506572181645) (lf 121506572181645)) (node (lf 1466419) (lf 7584211047) (lf 1466419) (lf 1466419)) (node (lf 12953559197) (lf 16376365244) (lf 12953559197) (lf 12953559197))) (node (node (lf 10403094675) (lf 133055269986450) (lf 136354475212896) (lf 10403094675)) (node (lf 106113677893777) (lf 15101305041) (lf 106113677893777) (lf 106113677893777)) (node (lf 1515669) (lf 132506722107568) (lf 1515669) (lf 1515669)) (node (lf 14228750536) (lf 83572547584016) (lf 14228750536) (lf 14228750536)))) (node (node (node (lf 10134610055) (lf 8560262142083443769480) (lf 131951865233436) (lf 10134610055)) (node (lf 118209782145159) (lf 66526963769431) (lf 118209782145159) (lf 118209782145159)) (node (lf 129204361715851) (lf 66528037642343) (lf 129204361715851) (lf 129204361715851)) (node (lf 12416639129) (lf 8121147495) (lf 12416639129) (lf 12416639129))) (node (node (lf 11476885643) (lf 14027448523) (lf 105565330604086) (lf 11476885643)) (node (lf 102814874558611) (lf 136903761928345) (lf 102814874558611) (lf 102814874558611)) (node (lf 1450033) (lf 129207851638955) (lf 1450033) (lf 1450033)) (node (lf 103366643761306) (lf 136905573990584) (lf 103366643761306) (lf 103366643761306))) (node (node (lf 113811198697607) (lf 132506252353737) (lf 126457662455886) (lf 113811198697607)) (node (lf 8117414155484147122316) (lf 14832738461) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 16308953267) (lf 7449960527) (lf 16308953267) (lf 16308953267)) (node (lf 576496490458251296) (lf 1007727) (lf 576496490458251296) (lf 576496490458251296))) (node (node (lf 12013756563) (lf 14832836821) (lf 136354877866086) (lf 12013756563)) (node (lf 123708011454609) (lf 1859683) (lf 123708011454609) (lf 123708011454609)) (node (lf 2007189) (lf 4501537041969656250418) (lf 2007189) (lf 2007189)) (node (lf 127007486189767) (lf 113259361976336) (lf 127007486189767) (lf 127007486189767)))) (node (node (node (lf 13356032135) (lf 129206509461643) (lf 1572928) (lf 13356032135)) (node (lf 963870385950048390) (lf 136903762043093) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 128654538793098) (lf 136905372803273) (lf 128654538793098) (lf 128654538793098)) (node (lf 136901614297241) (lf 7986896983) (lf 136901614297241) (lf 136901614297241))) (node (node (lf 86321394720907) (lf 62128917192783) (lf 126456051843126) (lf 86321394720907)) (node (lf 102265051635850) (lf 67076383981642) (lf 102265051635850) (lf 102265051635850)) (node (lf 62126769446929) (lf 129207784521898) (lf 62126769446929) (lf 62126769446929)) (node (lf 12953559227) (lf 8255332411) (lf 12953559227) (lf 12953559227))) (node (node (lf 1187857) (lf 8265082710607389065360) (lf 123159664394326) (lf 1187857)) (node (lf 53328528777241) (lf 1761487) (lf 53328528777241) (lf 53328528777241)) (node (lf 102816619585683) (lf 7449731119) (lf 102816619585683) (lf 102816619585683)) (node (lf 106115490054320) (lf 8658034785) (lf 106115490054320) (lf 106115490054320))) (node (node (lf 10268876947) (lf 9003002018649834406036) (lf 136355548954736) (lf 10268876947)) (node (lf 56628540203047) (lf 16242229475) (lf 56628540203047) (lf 56628540203047)) (node (lf 531455546046595094) (lf 134156727763122) (lf 531455546046595094) (lf 531455546046595094)) (node (lf 127007486173319) (lf 1245208) (lf 127007486173319) (lf 127007486173319)))) (node (node (node (lf 110511187435657) (lf 14027432139) (lf 1884262) (lf 110511187435657)) (node (lf 6789122479188201341064) (lf 136903762043081) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 495422350444281870) (lf 136355080093896) (lf 495422350444281870) (lf 495422350444281870)) (node (lf 136902151184537) (lf 7986667575) (lf 136902151184537) (lf 136902151184537))) (node (node (lf 112160656195725) (lf 132505178595533) (lf 128655343566906) (lf 112160656195725)) (node (lf 121506840682651) (lf 1810525) (lf 121506840682651) (lf 121506840682651)) (node (lf 132504104607889) (lf 15906726093) (lf 132504104607889) (lf 132504104607889)) (node (lf 1548475) (lf 16443613405) (lf 1548475) (lf 1548475))) (node (node (lf 7674638256168252850316) (lf 133605092925651) (lf 126458870415456) (lf 7674638256168252850316)) (node (lf 53330676293657) (lf 576514084792107040) (lf 53330676293657) (lf 53330676293657)) (node (lf 1548467) (lf 132506789224625) (lf 1548467) (lf 1548467)) (node (lf 178126521466952) (lf 8657838145) (lf 178126521466952) (lf 178126521466952))) (node (node (lf 954848893111279762) (lf 531473140380385302) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 127005875298439) (lf 128108608643271) (lf 127005875298439) (lf 127005875298439)) (node (lf 101167352037526) (lf 16712114419) (lf 101167352037526) (lf 101167352037526)) (node (lf 5436416071) (lf 117657945423896) (lf 5436416071) (lf 5436416071))))) (node (node (node (node (lf 1204363) (lf 15638143177) (lf 100066027552796) (lf 1204363)) (node (lf 100615582834823) (lf 14430134423) (lf 100615582834823) (lf 100615582834823)) (node (lf 58827831894059) (lf 127558852821158) (lf 58827831894059) (lf 58827831894059)) (node (lf 66524279136281) (lf 2040053) (lf 66524279136281) (lf 66524279136281))) (node (node (lf 13624254603) (lf 15906611405) (lf 105564793733166) (lf 13624254603)) (node (lf 7969822190145161560200) (lf 136903762026649) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 96768768688270) (lf 130307900334283) (lf 96768768688270) (lf 96768768688270)) (node (lf 846779546229620890) (lf 136905641238745) (lf 846779546229620890) (lf 846779546229620890))) (node (node (lf 113809185431687) (lf 132506252353741) (lf 131954281152576) (lf 113809185431687)) (node (lf 6936696433977169445004) (lf 15101305037) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 63225878470707) (lf 7584211023) (lf 63225878470707) (lf 63225878470707)) (node (lf 1548445) (lf 15839494332) (lf 1548445) (lf 1548445))) (node (node (lf 10403111059) (lf 14564368595) (lf 128658296356966) (lf 10403111059)) (node (lf 106113677861009) (lf 15101304993) (lf 106113677861009) (lf 106113677861009)) (node (lf 2007225) (lf 1085497268139327664) (lf 2007225) (lf 2007225)) (node (lf 1630279) (lf 1179664) (lf 1630279) (lf 1630279)))) (node (node (node (lf 11208351879) (lf 1663051) (lf 1425454) (lf 11208351879)) (node (lf 963853893275631750) (lf 53332287348761) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 129205167022219) (lf 136905372803303) (lf 129205167022219) (lf 129205167022219)) (node (lf 16711622839) (lf 8121147479) (lf 16711622839) (lf 16711622839))) (node (node (lf 13624369291) (lf 14027448519) (lf 113261912113206) (lf 13624369291)) (node (lf 102814874558603) (lf 9150593986187843240136) (lf 102814874558603) (lf 102814874558603)) (node (lf 35737416622097) (lf 129758144512202) (lf 35737416622097) (lf 35737416622097)) (node (lf 102816283967642) (lf 136904768684216) (lf 102816283967642) (lf 102816283967642))) (node (node (lf 927837190414786698) (lf 123709085524113) (lf 128656685744206) (lf 927837190414786698)) (node (lf 8117414157133615890572) (lf 1008927826794610844) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12550824083) (lf 7449960495) (lf 12550824083) (lf 12550824083)) (node (lf 576496490189815840) (lf 974959) (lf 576496490189815840) (lf 576496490189815840))) (node (node (lf 14161240211) (lf 16443449557) (lf 131957099724906) (lf 14161240211)) (node (lf 1008894837687255184) (lf 63229100089443) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 1098981675520901268) (lf 134706483716275) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 113812943986823) (lf 128652524994576) (lf 113812943986823) (lf 113812943986823)))) (node (node (node (lf 7305658333200028598407) (lf 128656686547147) (lf 1687630) (lf 7305658333200028598407)) (node (lf 1253401) (lf 119311441764505) (lf 1253401) (lf 1253401)) (node (lf 128655344099466) (lf 1117024664621465800) (lf 128655344099466) (lf 128655344099466)) (node (lf 12953526425) (lf 7986896951) (lf 12953526425) (lf 12953526425))) (node (node (lf 112710479126669) (lf 53331750412305) (lf 128655075131446) (lf 112710479126669)) (node (lf 102264984453258) (lf 67076383981594) (lf 102264984453258) (lf 102264984453258)) (node (lf 106114751783057) (lf 1941613) (lf 106114751783057) (lf 106114751783057)) (node (lf 106115557187741) (lf 1007723) (lf 106115557187741) (lf 106115557187741))) (node (node (lf 97316510998665) (lf 8855446076609772716176) (lf 126458199326806) (lf 97316510998665)) (node (lf 53328528777233) (lf 15034138830) (lf 53328528777233) (lf 53328528777233)) (node (lf 133603213631667) (lf 62129856716849) (lf 133603213631667) (lf 133603213631667)) (node (lf 106115490054304) (lf 8658034753) (lf 106115490054304) (lf 106115490054304))) (node (node (lf 117108257235091) (lf 1761367) (lf 136355683172466) (lf 117108257235091)) (node (lf 100617059360903) (lf 16242262243) (lf 100617059360903) (lf 100617059360903)) (node (lf 531454995955236886) (lf 133605831098546) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 127008023044231) (lf 100065759117336) (lf 127008023044231) (lf 127008023044231)))) (node (node (node (lf 109960827576454) (lf 14832738507) (lf 1917034) (lf 109960827576454)) (node (lf 7969714099905612644488) (lf 119311441666201) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 495422350444249102) (lf 136355549880520) (lf 495422350444249102) (lf 495422350444249102)) (node (lf 1531963) (lf 2039929) (lf 1531963) (lf 1531963))) (node (node (lf 43433863553039) (lf 132505178595529) (lf 133053390143546) (lf 43433863553039)) (node (lf 103914386186381) (lf 6510321749) (lf 103914386186381) (lf 103914386186381)) (node (lf 105564995960976) (lf 16175177933) (lf 105564995960976) (lf 105564995960976)) (node (lf 12685107357) (lf 15906611389) (lf 12685107357) (lf 12685107357))) (node (node (lf 7674638256168252850312) (lf 133604958691475) (lf 128657893703776) (lf 7674638256168252850312)) (node (lf 53330676293649) (lf 576514084792041504) (lf 53330676293649) (lf 53330676293649)) (node (lf 1466517) (lf 132506990739664) (lf 1466517) (lf 1466517)) (node (lf 1679561) (lf 3178821) (lf 1679561) (lf 1679561))) (node (node (lf 1237015) (lf 531472590289027094) (lf 1237015) (lf 1237015)) (node (lf 100067236438150) (lf 128108608643239) (lf 100067236438150) (lf 100067236438150)) (node (lf 100617260679318) (lf 16443662549) (lf 100617260679318) (lf 100617260679318)) (node (lf 14564270279) (lf 123155503644696) (lf 14564270279) (lf 14564270279))))) (node (node (node (node (lf 9799024774) (lf 14564270217) (lf 113260167282716) (lf 9799024774)) (node (lf 118207768879239) (lf 972895731106496662) (lf 118207768879239) (lf 118207768879239)) (node (lf 102816082649227) (lf 127558852591782) (lf 102816082649227) (lf 102816082649227)) (node (lf 66524816023577) (lf 2007253) (lf 66524816023577) (lf 66524816023577))) (node (node (lf 10403045515) (lf 15906480269) (lf 128654538260526) (lf 10403045515)) (node (lf 1269787) (lf 136904298930377) (lf 1269787) (lf 1269787)) (node (lf 96768768655502) (lf 130307900334251) (lf 96768768655502) (lf 96768768655502)) (node (lf 103366643826858) (lf 136905574121688) (lf 103366643826858) (lf 103366643826858))) (node (node (lf 113811198713999) (lf 123709085556881) (lf 136352327729216) (lf 113811198713999)) (node (lf 8117414157133615939732) (lf 15101304989) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12550856883) (lf 7584210991) (lf 12550856883) (lf 12550856883)) (node (lf 1581121) (lf 134156258083004) (lf 1581121) (lf 1581121))) (node (node (lf 12013723795) (lf 14832804051) (lf 131956831289446) (lf 12013723795)) (node (lf 123705863905425) (lf 15101272225) (lf 123705863905425) (lf 123705863905425)) (node (lf 1548437) (lf 1990771) (lf 1548437) (lf 1548437)) (node (lf 56630687948871) (lf 95667175669776) (lf 56630687948871) (lf 56630687948871)))) (node (node (node (lf 11208417415) (lf 7181295691) (lf 1490998) (lf 11208417415)) (node (lf 963870386017198226) (lf 66526426882073) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 102266259726474) (lf 132506789404873) (lf 102266259726474) (lf 102266259726474)) (node (lf 106115288719513) (lf 8121147447) (lf 106115288719513) (lf 106115288719513))) (node (node (lf 13624500363) (lf 936862535504150670) (lf 117659958689846) (lf 13624500363)) (node (lf 85772310036618) (lf 8265118743802991411352) (lf 85772310036618) (lf 85772310036618)) (node (lf 62126769446959) (lf 129758144512170) (lf 62126769446959) (lf 62126769446959)) (node (lf 1548349) (lf 8255332459) (lf 1548349) (lf 1548349))) (node (node (lf 927837190414786694) (lf 132505178546321) (lf 131955220676686) (lf 927837190414786694)) (node (lf 1318945) (lf 1843415) (lf 1318945) (lf 1318945)) (node (lf 16308986035) (lf 7449927759) (lf 16308986035) (lf 16308986035)) (node (lf 106115557105825) (lf 70376932425838) (lf 106115557105825) (lf 106115557105825))) (node (node (lf 14161436819) (lf 16443482325) (lf 133056611369066) (lf 14161436819)) (node (lf 1008911880453062800) (lf 133606435250403) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 531455546046693414) (lf 134156727894226) (lf 531455546046693414) (lf 531455546046693414)) (node (lf 127008023060679) (lf 131951059927056) (lf 127008023060679) (lf 127008023060679)))) (node (node (node (lf 84122371432583) (lf 113263389532298) (lf 1753174) (lf 84122371432583)) (node (lf 88520954929301) (lf 123709622509769) (lf 88520954929301) (lf 88520954929301)) (node (lf 1433647) (lf 136355549880550) (lf 1433647) (lf 1433647)) (node (lf 16711688377) (lf 7986798679) (lf 16711688377) (lf 16711688377))) (node (node (lf 112159850864778) (lf 62127843434513) (lf 131953610063926) (lf 112159850864778)) (node (lf 1286173) (lf 67076383916058) (lf 1286173) (lf 1286173)) (node (lf 132504104607919) (lf 16175177963) (lf 132504104607919) (lf 132504104607919)) (node (lf 12953559227) (lf 8255266875) (lf 12953559227) (lf 12953559227))) (node (node (lf 6493974569610265067656) (lf 1728595) (lf 133055269191766) (lf 6493974569610265067656)) (node (lf 53330676293661) (lf 1843297) (lf 53330676293661) (lf 53330676293661)) (node (lf 133603213598867) (lf 132507057856721) (lf 133603213598867) (lf 133603213598867)) (node (lf 106115489988768) (lf 8657969249) (lf 106115489988768) (lf 106115489988768))) (node (node (lf 10537345173) (lf 531473140380483654) (lf 10537345173) (lf 10537345173)) (node (lf 127005875364007) (lf 1892455) (lf 127005875364007) (lf 127005875364007)) (node (lf 101167352135846) (lf 2007157) (lf 101167352135846) (lf 101167352135846)) (node (lf 963883583378350214) (lf 105563317338136) (lf 963883583378350214) (lf 963883583378350214)))) (node (node (node (lf 109961364447366) (lf 15906480331) (lf 1966192) (lf 109961364447366)) (node (lf 7969822190145161576596) (lf 136903762043033) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 97318524510375) (lf 1925227) (lf 97318524510375) (lf 97318524510375)) (node (lf 549472143847866394) (lf 4722911483303528562776) (lf 549472143847866394) (lf 549472143847866394))) (node (node (lf 96216999387275) (lf 132506252353743) (lf 136351925076026) (lf 96216999387275)) (node (lf 121506840682645) (lf 6510321741) (lf 121506840682645) (lf 121506840682645)) (node (lf 131954281685166) (lf 131957302051020) (lf 131954281685166) (lf 131954281685166)) (node (lf 12953559197) (lf 16376496348) (lf 12953559197) (lf 12953559197))) (node (node (lf 7674638256168252833928) (lf 133605092909203) (lf 131956428636256) (lf 7674638256168252833928)) (node (lf 88521223381137) (lf 576514084523606048) (lf 88521223381137) (lf 88521223381137)) (node (lf 2007219) (lf 132506990739632) (lf 2007219) (lf 2007219)) (node (lf 1745097) (lf 3162439) (lf 1745097) (lf 1745097))) (node (node (lf 47832447000599) (lf 14564384979) (lf 47832447000599) (lf 47832447000599)) (node (lf 126455515504774) (lf 128108608413863) (lf 126455515504774) (lf 126455515504774)) (node (lf 1515577) (lf 2007283) (lf 1515577) (lf 1515577)) (node (lf 15638012103) (lf 131951596797976) (lf 15638012103) (lf 15638012103))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4c609881330849 0x4c41f3812f07d1 0xd0c1a2844a8263 0xf9e10081e28267) (w 0xffa1f4c12d0399 0x1096239845f0522 0x78a23bc2ef0605 0xee41e74479853a)) (q (w 0x107c11c83e488f7 0xe2c1a183ce88fb 0x12060c1816e88ff 0x5ea241c1090251) (w 0x462242c08501ea 0x4bc0e644878206 0x103408484108913 0xe2c1c684548917))) (q (q (w 0xd041a48466891b 0x11ac1cb8458891f 0xe6c21c448d891a 0xe3c2174491871a) (w 0x10ca217c49108b2 0x11aa219c38b071e 0x10ce21984390732 0x1a235c1050235)) (q (w 0xbfc18d449382ae 0xcdc1ae42ff83fe 0x125e1bc8372892b 0x104a24cc3370659) (w 0xf6c209449b8386 0xb0c0f1449d8832 0xa5423c449f858a 0x2cc00280b0852b)))) (q (q (q (w 0x11441c7842c8163 0x11e603280928167 0x1286207839b082d 0x108a0edc3dd03b5) (w 0x108a1eec417071a 0x1052251c40f071e 0xeaa252c41f068a 0xac0d344a786f2)) (q (w 0x4dc0e944a98352 0x12b61bc83708957 0x108a257c2590569 0x118a258c41907a6) (w 0x111a259c3d107ae 0x118a25ac44307a6 0x12d625a83db07aa 0x12de1da83b90875))) (q (q (w 0x12e620f83410839 0x4a225dc0f7060d 0xd3c20a44bd81ee 0xd2c20e44bf8836) (w 0xbb420e44c1882a 0x41c09244c38842 0xd7c101831a898b 0xd0c23644c786c2)) (q (w 0xe4422b44c98692 0xf4c23944cb872e 0x5e2259c4b308be 0xd8a266c08102a6) (w 0x10a2267c201040a 0x109a268c46d069a 0x109e26883470682 0x134611e830f0415))))) (q (q (q (q (w 0x134e0ef81e104a9 0x13560818143034d 0x135e0ac81610351 0x5ca26cc1030341) (w 0x4ac0e644db81e2 0x6040c1840089bb 0x138611e81e289bf 0x138e015802d0665)) (q (w 0xefa272c1b10391 0x60c20944e7866e 0xaec1bb83c289d3 0xf140b483be89d7) (w 0x13be0e083c289db 0x5ba278c30f06b9 0x6dc1e144f38286 0x10a409683ee89eb))) (q (q (w 0x61422341318262 0x111e0f583028853 0xd7227bc26b03c5 0xa9c0f144f98636) (w 0x13f618c83a689f7 0x75a27fc10b0251 0x78a280c1d902c2 0xbac1b8424b8496)) (q (w 0x14160aa817c8a07 0xefa283c1550359 0x7f40fb450984da 0x143611c82de8a17) (w 0x5540d4816102f1 0x1446137836e8a1f 0xdd2289c28d05b5 0x5240bc451582aa)))) (q (q (q (w 0x14661c483ce8a2f 0xeaa28dc2ef06dd 0xf540e4451d82c2 0x148607081d48a3f) (w 0xa8e15482a303c5 0x92a150c2a109f5 0x83c1914245848a 0x57c0b481a68497)) (q (w 0xc2c14883a28553 0x13ee1c583ce8747 0x148e108833b0659 0xdd2292c15506e1) (w 0xdba293c36f02be 0x50c1b943818702 0x14ae0e081d48a53 0x14a213dc07f04f5))) (q (q (w 0x5641d5452986ee 0x14be0ca852a8a5b 0xb6a298c2c105b5 0xaec16d45338522) (w 0x14de0a583728a6b 0x6d60ca81b50a41 0xb7229cc1c30a41 0x434249453b8462)) (q (w 0x14fe0ca81d88a7b 0x3fa2a0c1930755 0x3fe0bb8179001e 0x78a2a1c23305b1) (w 0x79c13b45458676 0x152603481788a8f 0x7da28ec51d0785 0x152e18183050026)))))) (q (q (q (q (q (w 0xc0a2a6c1f30611 0xc341d3454f863a 0x154e1bc83be8aa3 0x14da2aac013050d) (w 0xf441cf453786f6 0xf021cfc30b0716 0x2a415b455782b6 0x1e413945598772)) (q (w 0xcb4017821684e7 0x127c1df455b865e 0x157e186835c8abb 0x5da2b0c1810399) (w 0xeaa2b1c179001e 0x71c09845658322 0x13460f584d08263 0xb6a286c3d70a19))) (q (q (w 0xf4c1d1456787b6 0x9ee146827a8747 0x12021efc3e107bd 0xe2c1d143e1871e) (w 0x9ee1cd827a8747 0xf3a240c349079d 0x83c1594569876a 0x15b611283608ad7)) (q (w 0x44a2b7c33d0ab9 0xac05745718056 0x99c28845738352 0xdc413483748a23) (w 0x15de1a585688aeb 0x9822bcc1870391 0x1bc130457b80d2 0x15fe07d817a8afb)))) (q (q (q (w 0x75226ec4dd06c1 0x15c40d34581832a 0xe3c1e745838352 0x140e0a185028b0b) (w 0xf3a2c3c1b70789 0xe541e74589876e 0x163605482b48b17 0xf3a2c7c1bd0785)) (q (w 0x340034591868a 0x16560d985808b27 0xf3a2a3c2590a8d 0x5fc0e64597875e) (w 0x166e0b083c28b33 0xaca2cec393079d 0x63c29042b38762 0x168606b85668b3f))) (q (q (w 0x13b22d1c33709d9 0x78a2d2c3370576 0xf142d3c2c90596 0x142613585088b53) (w 0x14860e181950a41 0x16ae0f7830f0605 0x70c2d6c13b03ad 0x16c60ee855a8b5f)) (q (w 0xd7a2d9c2ef0b55 0x5e22dac3610406 0xbbc19645b78316 0xdf412d836e8b73) (w 0x16f61bf83708b77 0xddc1cf45bf8296 0xc240ff83048b83 0x170e11982de83ff))))) (q (q (q (q (w 0x156a2e2c1b70355 0x171e17785b9043a 0x12521b6c36d0781 0xe8a100c201040a) (w 0x53c1b843a3830a 0x172e17785c986fe 0x4342e6c0ad0355 0x85c00282608b9f)) (q (w 0x156c18782f28ba3 0x5da2adc337092a 0x4ec0ec45d382aa 0x175e11982dc8bab) (w 0x5ea1dfc33d077d 0xb7a2ecc17d02b2 0xce419645db8512 0x177e18981e28bbb))) (q (q (w 0x178614d829303c5 0x78a2f1c3110605 0x7622f2c2ab054a 0x8841f341d98336) (w 0x6341d443e784d6 0x6ec1e145e7870a 0x16722f5c3850bd3 0x6341d5459d8762)) (q (w 0xe140e283c28bdb 0x17c61c283a68bdf 0x5e22f9c2450929 0xe442a345f5828e) (w 0x17b61bd85ec8a8f 0x15fa2b3c0db0acd 0x5540d4457f810a 0xdec0a783728bef)))) (q (q (q (w 0xf040de82cc8bf3 0xf022a9c3790aa6 0x15f41b845fb82c2 0x55407f457d86de) (w 0x17fe12c82768bfb 0x7a2240c3af0901 0x2613c82770012 0xab20f4c33b09d9)) (q (w 0xab619b82010a12 0xb322eec2110bb9 0x38c0ea460183be 0x8ee11d84e08c07) (w 0xcdc100850903c5 0x111e187844689c3 0x1532284c1990755 0x7cc183460581f6))) (q (q (w 0x8142a7460781f6 0xcf427643038606 0x18261c381e28a9f 0x9e22f1c1eb0bc5) (w 0x124c0d4460b84b2 0x18361c283aa8927 0xe9a307c3850785 0xdfc1e1461187ce)) (q (w 0x18561bf83c08c27 0xb72159c2590565 0x1a400346178472 0x40c08d4619801e) (w 0x18760c384388c37 0xb7a0d6c1090359 0xa3416f461f8522 0x188e29983f48c43))))))) (q (q (q (q (q (q (w 0xf0a312c2c10b41 0x9941b7462782b6 0x10c093426d84da 0x18ae09c81248c53) (w 0x982316c1090355 0xdec2be426584ca 0x18c608a81288c5f 0x69a319c139024d)) (q (w 0x55c0d44635829e 0x6f405580c68c6f 0x32403180cc8c73 0x12b60a784ac8c77) (w 0x18f60d5806b034d 0x182a31fc22509f1 0x83c15b460b8726 0x35606a84028c83))) (q (q (w 0xc2208ec0f10239 0x41419144db89b6 0x186e30d8330820b 0x1a129c21b04a5) (w 0x3dc0bd464380ce 0x191e07e83088c8b 0xf04324c2250599 0x6140b7464b8786)) (q (w 0x19360788118830b 0x155a327c31306b9 0x17842be45578676 0x9b41bc83710aae) (w 0x9b61bc83710a5a 0x87e197821f0665 0x14b620a803d07c9 0x164a2abc3d70b85)))) (q (q (q (w 0x9e0928123004e 0xc222c9c1ab0c7a 0x5840d345c385de 0x194e0f283088ca3) (w 0xdcc32ac26704c1 0x19460ac86508caf 0x8e611a8239089d 0x5f232cc33706bd)) (q (w 0x89419f465b81ea 0xf0c1e081090cbb 0x19860b286510cbf 0xdca331c1090665) (w 0xf0a332c63700da 0x75a32ec3c10cba 0x19840ea4667836e 0xfc00341b38366))) (q (q (w 0x3c09346618086 0x19ae32186698016 0x169c110849f0599 0x3dc20d466d84de) (w 0x19be1a68349081a 0x19c61d582050631 0xac0d446738752 0x19d60af81690552)) (q (w 0xf741cd8193081d 0x1140034677882e 0x6c04e40418082 0x19ee0db81d28cf3) (w 0x73233ec3b10841 0x19b41e2467f87b6 0xee42c6466d8782 0xe140dd83c08b1b))))) (q (q (q (q (w 0x1a0e1ed83ce8d03 0x65c1c886858826 0xd2425683ab0842 0x154420d82f1083a) (w 0x10741da82cd04d6 0x106205bc0b705ae 0x169c20180b7093e 0x8941c283630626)) (q (w 0x2de34083370bd6 0x104a2a8c3570c21 0x17940cb83f30ace 0xe141d383a90512) (w 0xa9c1d346118576 0xd643088419093e 0x1a041128551016e 0xf0a05bc3850bd6))) (q (q (w 0x139420142a7893e 0xf6c06d83c30b4e 0x104c1f982a70832 0x5fc0b081970332) (w 0xf02153c313070a 0xa9c1d544e5866e 0x2dc20883850be2 0x15462b782a0854f)) (q (w 0x100c2b7c6250825 0xf1e1e381c50382 0x1a122f8c25906d5 0x105c1cb83c30382) (w 0xa241e3833d0bc2 0xedc18985510832 0xe94273841d0692 0x12aa1e3c30d0836)))) (q (q (q (w 0x7042b746118382 0x100c0f1833d0782 0x10641e385a704d6 0x104418983a50aa2) (w 0x2de1538289016e 0x10621d2c1610751 0xa2419e82a10ace 0xfcc0cb84130576)) (q (w 0xd741c283a90332 0xa9e05b82a707ce 0xf0a1e3c3db0ac1 0x2dc1538385074a) (w 0xa9e12781e2816f 0x11da1d2c5e104c9 0x9b22a8c20503fa 0xcec2dc456f85de))) (q (q (w 0xd1c1e746258422 0xee419b841f07a2 0x14f40858411081a 0x1c10985b90666) (w 0xe04177857504ba 0x108c1ee862503c6 0x7c40f981eb0ade 0x171c1e241eb85de)) (q (w 0x9761bf857c83e3 0x1c0fa821703c2 0xbbc0f5802f02a2 0x7dc00182608703) (w 0x7d412f80068a7b 0x18942d8853c8c4b 0xbc1c083750aea 0xe060f582ef0652)))))) (q (q (q (q (q (w 0x77c0f785d10a4d 0xbbc1c0821f03d6 0x42dd81f68a7b 0x87c29e81e3042e) (w 0x7de0f582ef0702 0x16e42a282ef0b75 0xcdc18e421783ee 0x7ac17782170a96)) (q (w 0x9720f5c1f70b72 0xbbc0f581df03de 0x16fc32341eb8ade 0x7ac17780010216) (w 0x1c07c810e83ef 0xdbc1b8806f029e 0x7ac177830906fe 0xaec1e241f783ee))) (q (q (w 0x2840c283f2842f 0x3c408b8647001e 0x11ea0c2c40f0612 0x3e40038213094a) (w 0x128c2088185081a 0x52c0a7815902ba 0x8241bf83710286 0x107c18e830307a2)) (q (w 0xc242b783370846 0xcbc19981eb08ee 0x16f40a882ef03ee 0xeb4211418585de) (w 0xf1a0f5c2890516 0x80c18e41f781b6 0x9760c4852a843f 0xc0e145828f07f9)))) (q (q (q (w 0xc0c200828d08c5 0x114c14883fa8607 0xf1e14883f28703 0xc0e181838108b1) (w 0x48a1c0c2c10b19 0x3dc26341238052 0x48e091812687f7 0x108229ec227006d)) (q (w 0xe242a5c41b030a 0x37420c456f8716 0x88c19840dd87ca 0x16c603b80a48447) (w 0x16c2235c34d08d5 0x2922dcc5e50332 0x16f618d82050412 0x16fe0ee81e1055d))) (q (q (w 0x193a2e8c0dd0825 0x22c32d4625847a 0x17fe1c985fe8c8f 0x16422ebc3d70bad) (w 0xf4c2bc459187ae 0x196e1e982de8af3 0x136a26ec3d509b9 0x402744db871e)) (q (w 0xc048404d809a 0x55c332404f811e 0x2461a5824a811f 0x15e20abc1dd0ab5) (w 0xe44240424b81b6 0x156e1ec84888903 0x17622bcc3930b2d 0x7040e9459781ea))))) (q (q (q (q (w 0x74a332c1890bb3 0x3dc33946858312 0x1a1e03683748ce7 0x9a344c67302f5) (w 0x7fc18e40278056 0x3ac1f24305860a 0x8cc11b868b8832 0x1446288857c846f)) (q (w 0xcbc196802f021d 0xcb60c481d4805f 0xae2346c30d0751 0x5240bb42b984b2) (w 0x1a4630584208d1f 0x114e230860b08a5 0x3b2230c1890c21 0xe211fc243047e))) (q (q (w 0x11c02c4227844e 0x184603281a880b3 0x5e2349c3370b0d 0xc05746958112) (w 0xbb6176836a8d2f 0x18f40d5802d015d 0xdae0848592805b 0x4a234cc5d7083d)) (q (w 0x5540d3469b8086 0x174c00781788d3b 0x3c2fa469f82aa 0x1a8618182da8beb) (w 0x1a8e0a3818d02ed 0xc1a352c1650cb9 0xeaa353c2f103ea 0x8ba354c38304d6)))) (q (q (q (w 0x14341f241ed83da 0x142e141850a8a1b 0x1042355c06502f1 0x51c0bb46ad8376) (w 0x1ac607b81768d5f 0x1052359c3430835 0xa2c16d41e783ce 0x1ade0c2841c8d6b)) (q (w 0x6ec0d446b98842 0xf041ac83a88d77 0x1af60e0838503a6 0x112235fc3790751) (w 0x6dc0d346c1841e 0x1b160db83c08d87 0x10ea35ec1970d79 0x100a1d9c3b3075e))) (q (q (w 0x90c1b1443b8152 0xbe41bb85028d8f 0x1a17cc3a107c2 0x1a1d0c083010e) (w 0x3c0b486750c22 0x57c0b2817702f2 0xd4c1a6844c8a07 0x4fe09f805a8ceb)) (q (w 0xdca364c13503ad 0x2140bd46cb82aa 0x153607c854c8d9b 0x1a367c14d0351) (w 0xfc26246d18156 0x1b4e081864c898b 0xcc2318c04b0c61 0x98219cc3390422)))))))) (q (q (q (q (q (q (q (w 0xeaa1bac3750aea 0xf822bac37b032e 0x10bc1e746d581e2 0x56c0ac84aa8daf) (w 0x1b6e1ea83ce8db3 0xeb236ec1c50c25 0xde41e146df8bca 0x1b8e1a883ce8dc3)) (q (w 0xd84267822503c5 0x1b960cb81d4899f 0x43c01482fb045d 0x43e1be83c28053) (w 0x133a373c33706c1 0x92415344cf84d6 0x5dc091866a8493 0x17ea091c0f70c8a))) (q (q (w 0x99c2bd42a782ca 0x52c1bf837302f2 0x17ee2da866c8af7 0x1a22bc38908ad) (w 0x8142d3466b8102 0x1ba625386bf0dc2 0x179e2f383850ce1 0xd8a278c24f09e1)) (q (w 0x1972338c30f049e 0x13c42d446eb870a 0x56c0b081768b53 0x19140ac817c8ddb) (w 0xe0c2ef46ef81ee 0x177e0c585b08707 0x123e24784c908c9 0x11d2264c1830391)))) (q (q (q (w 0x32a23ac38d0726 0x41c2e6453d8a7a 0x1bc603e860a8b9b 0x1aca2bcc34d0af1) (w 0x1ace25c841f030a 0x12fa379c5d7086d 0x1a6a25fc4c1030a 0x12c094469b8212)) (q (w 0x1bde0af83aa8deb 0xd061a58341089d 0x8e41f5823307dd 0x30405d81a88473) (w 0x9ac10282ae8183 0xfd2157c3ab0752 0xfda1f5c4df0c3a 0xfca1f7c4df0852))) (q (q (w 0xe1428443f580fe 0x10a629a83c487ef 0x137e1d883b508dd 0x108412c83b106d1) (w 0xf12284c3ab06ee 0x18762d381e3067a 0xf0237cc22b09b9 0x14c237dc33702be)) (q (w 0x1bf621184030516 0xd3420f83370839 0x60c24446ff868e 0x6ec28183c08913) (w 0x1c0e19d85e48e03 0x19d41a38337089d 0x8e416e470586a6 0xd4c1a3844e8e0f))))) (q (q (q (q (w 0x1c2e2bb841c8e13 0xfda0fcc1f9050d 0x664253470d853e 0x1c4619b86148e1f) (w 0xec41da8421083a 0x103c26484228e27 0x47608e817a8993 0x1c5604481470b6d)) (q (w 0xd1c38bc0b7083d 0x1c6e1a984148e33 0xfda38ec12f0e2d 0x1ae420d471f8bca) (w 0x176e2ed84a68d73 0xf3a390c5a505b5 0x1c8420e4723896e 0xa2c1a3834d083e))) (q (q (w 0xd4c23d47218846 0x1b9c2da82528e4b 0x1a52129c3370662 0xeb237bc1930dee) (w 0x53c2c143ad861a 0x1ca634f80068e4f 0x1a5a395c0ad0da1 0x1b4c28246978002)) (q (w 0xa7c37b46d38d3a 0x62c0a586948def 0x1cbe1a986828e5b 0x1222243c487034d) (w 0x158c003448987aa 0x13ac15a47318952 0xa1a275c25906d2 0x13ec22d473383ea)))) (q (q (q (w 0x1cde1ed85768e6b 0x1a06340870307ed 0xe6c381c5690839 0x1a0620b86810e32) (w 0xe6c39cc34d0ad1 0x121c0c184f28e77 0x61420d835101e6 0x121e20e84170736)) (q (w 0x1bfc20f85a90835 0xf3c279c34706a2 0x1cec24384210762 0x19fc06b80dd0806) (w 0xe6c34084230306 0x112a243c3db082e 0xd4c1a8870503e2 0xf0c193851083e3))) (q (q (w 0x121c20645118782 0x19fe2bb8434890f 0x121e2088487081d 0xe4c39881550841) (w 0x1a060c984cd082e 0x115e23a845708b1 0xddc1e082250785 0x142412c85e506d2)) (q (w 0x1cc40aa84210286 0x160a1b4c193099a 0x50c2db437782aa 0x19340bd445989d6) (w 0x29c0d5818b0206 0x6ae305807d08b2 0x10741bb85790841 0xda21bbc41707b6)))))) (q (q (q (q (q (w 0x1cc40aa84210762 0x105c3408193099a 0x1166042866a86d3 0x1a740aa810d0b6e) (w 0x1bfc1d881aa88eb 0xa2c23a84210e02 0xddc1b4842307ba 0x121c208840d082e)) (q (w 0x105439b841c8357 0x1c34251436985a6 0x4621b4c36906ef 0x152a08cc3e109aa) (w 0xe663978399072a 0x61420d80f30231 0x108c1cc83b10842 0x104420783690e1a))) (q (q (w 0x466169841506a6 0x1cbc1c486d30841 0x10741da870d0846 0xb4c20a83530822) (w 0x15bc1e743698112 0x10841d8870d0846 0xd4c08c836908ea 0x6ac1698411082a)) (q (w 0x107208cc40d07b6 0x105c1cd83db0e72 0x93c33641ab881e 0xf940d586e7066e) (w 0x4b4097812b083e 0xf3a0d5c40d0232 0x80c336424f8cea 0xda632c86e7066e)))) (q (q (q (w 0x1c021ccc1470b05 0x104420f8399066e 0x46420681ab025e 0xda41a987028357) (w 0x4ac1ed871d0946 0xb4c20a812f083e 0x4640d584110e2a 0x60c2284119881a)) (q (w 0xb042eb41ab885a 0x11d61da841c87c3 0x11a208cc6ad0231 0x115626584550726) (w 0x121e211838b0835 0x101a265c3db08f5 0x5142f844cd81ae 0x374279840289ab))) (q (q (w 0xf6c38c872101ae 0x46420b840d0996 0x35c0e2840289d7 0x132c1ed87190e42) (w 0x103408c841709d6 0x13ae0ac83708997 0x132c16987250829 0x46608c840d07b6)) (q (w 0xea415282fd0af9 0x52c0bb42a58756 0x19dc1bc84a1054a 0xe4c20d842107ba) (w 0xa9608c8417072e 0x108c1c4872d0841 0xa941bb86f706ee 0xdb40d341198232))))) (q (q (q (q (w 0xc8c1908103066a 0xbb2152c2eb05ea 0x46420c42ed8726 0x3c432941198826) (w 0x87e121821e8643 0x103a19ac5230e3d 0xdde210836d872a 0x11ba1cac4df049d)) (q (w 0xece1d9843d076e 0xe521dbc6bd083d 0x12c21cac40d06ee 0xe541dbc3d7076e) (w 0xc621cac4190232 0x1af425386bf0556 0x19d4391443d8336 0xe5421e8433081a))) (q (q (w 0x46421e84b10232 0x70408c443d872a 0x1c043873288df 0xc412d837302a2) (w 0xec1668215052a 0xdfc1e183c1044a 0x14bc07280e10222 0x93c21780b108de)) (q (w 0x14bc07080e5009a 0xe5420681190d7a 0x11bc2c04151887a 0x128c127443d8232) (w 0x93c0cd85da849f 0x10f406780e50472 0xe54206811902a2 0x70432e4151896e)))) (q (q (q (w 0x4641db8150849f 0xede1da847082a3 0x1c9a21ec00f0139 0x4641ca8151036e) (w 0x56c0b4837082a3 0x5a6217872282b7 0xe56142827f013d 0x17620a8c1510831)) (q (w 0x132e08c8151031e 0x13ce1bf857b0785 0x1554003450988ae 0xb34018826b04ce) (w 0xf04112803b042a 0x5ec0a4815f0786 0xc604486950162 0xee1e9846b087d))) (q (q (w 0x14241e784f30765 0x73c088803b0062 0x1af420e84cb0256 0x14b40c785390cea) (w 0x54429780e5009a 0x74a018c119081a 0xc4237803b8282 0x4640c7852f01ca)) (q (w 0x3942ea403182a2 0x35606a83e4809b 0x1042044c08905a9 0x6dc1cc411188d6) (w 0x14b4044811c842b 0x19ec0ea812b01ca 0x63c2068675036e 0x1064018811902a2))))))) (q (q (q (q (q (q (w 0x22607285948063 0x68208ec52b0231 0x6bc20883b90876 0x54612981d30206) (w 0xe1c166821d0c35 0x4ac0e783c50782 0x1034296833702a2 0x47407280e10062)) (q (w 0xb0420141518232 0x10421ccc2dd04a7 0x33c1cc443f8772 0x464072823901c2) (w 0xe661eb841e8473 0x1c6c08e81510472 0x4640ca8419081a 0x5460ca867a823b))) (q (q (w 0xaa4081871b0235 0x4ac0db83370782 0x47404481510a5a 0xc608c8031081a) (w 0x74c08dc0e50281 0x4640db815183aa 0x4640ca8031023a 0x4761a6841c8063)) (q (w 0x12c408e82d302d1 0xc408c86bd081a 0x66e0cd86d682d3 0x46c0ea423983a6) (w 0x46401882d30472 0x46401882d30336 0x11bc25b8399084e 0xce208dc41902d2)))) (q (q (q (w 0xb3417982110052 0x1254017852106fe 0xf141e0826f0476 0x46408d83370382) (w 0x6540a840298062 0x464014846f005f 0xb6c09d80d48053 0xb0414587130472)) (q (w 0x6dc16984030846 0xa401881b50d7a 0x46435e84b10232 0x106401882d3082e) (w 0x7208dc40d023a 0x11e416680a103ba 0x6a41c3816b0d2e 0xab437d83c1032a))) (q (q (w 0xb4c0448693066e 0x46c0da86bd036e 0x7601481190062 0xba044c37f0cb9) (w 0xa408c801d036e 0x35435e86fc803b 0x740c78539009a 0x46435e84b10232)) (q (w 0xa601882d3082e 0xbe0d484a9015d 0x75407280290075 0x46400e818f0382) (w 0xabc1e1401d8832 0x714018c3850053 0xffc06d84448077 0x36e06d83f2809b))))) (q (q (q (q (w 0x46621b838f08e5 0x46e1bc82af0dc1 0xb4c12987190d41 0x64408d8420823b) (w 0x46e20b83dd0726 0xb4c0e1818909e5 0x5a633e83ce82a3 0x45c00e811b02a2)) (q (w 0x46e0e182d305ae 0x144a0a8c0cf0659 0x7420b83f304a6 0xb5c08d82d3022e) (w 0xfcc0698402831f 0x7408d818f0337 0x3b208dc2d7022e 0x63e0ea81d30276))) (q (q (w 0x45c00e811d0235 0x45c00e819b05ae 0x64401d411d85ae 0x10a201dc2d305ae) (w 0x7401d83030dfe 0x46c16982d7022e 0x70c0a8811d0386 0x114201dc413023a)) (q (w 0x192208dc3f90522 0x15941e183c10526 0xed4320411d870a 0x108c1488530836b) (w 0xfca108c3f30322 0x8e616b801d0c3e 0x8e4211811d0061 0x63c0ea841f046e)))) (q (q (q (w 0x8440e082d7003a 0x45c00e84150806 0x45c00e819b05ae 0xa441f1403185ae) (w 0xb7408d823507e2 0x187c211411d85b6 0xf9411a81410d7a 0x6240ea81d301c6)) (q (w 0x741f980310386 0x54420a82d7022e 0x1832018c0310386 0xc42094151831a) (w 0x8640f640318076 0x46c11984248077 0x84616b82db05ba 0x3661f280d907e5))) (q (q (w 0x8de1fc80d3080d 0x34e1ff80d30815 0xc211cc1c30c05 0x2c282423b838e) (w 0xe241c5846884a7 0xab6008850a8527 0x105a196c0810a2d 0xed404843398726)) (q (w 0x19e03386108123 0x13520f8c1f10ce9 0xebc176438b8762 0xa9618f82a485db) (w 0x1a1218fc39b0715 0x106a1c5c1c10282 0xe4c21041e783ce 0x113a1ccc4170727)))))) (q (q (q (q (q (w 0x4ce0998467069e 0x11221cdc66f0839 0x10621d7c45b069e 0x11fc22d43b581aa) (w 0xd2e1a5844a87c7 0x6d21f8c50d0831 0x36c20944258152 0x41c0dd869c884f)) (q (w 0x6a40a980068853 0x1c406f809a82a7 0x96e12d8372886f 0x732225c0df0189) (w 0xd561e782df06aa 0x35e20980d70805 0x35a233c1bd02a5 0x1bc2a444698da2))) (q (q (w 0x11ae0af862680df 0x11321a5c34b08c9 0xd2e1a58349069e 0x119620d83490839) (w 0x1052035c06b0d0d 0x11a2237c41d036a 0xf0a234c0d7015a 0x44c32844798b82)) (q (w 0x77419d855c88ff 0x4c60988598892b 0x105a12dc37d04b5 0xfac0e6437d87ea) (w 0x2740b180a287eb 0x58e1c784348147 0x11b21f7c3ef0855 0x6d2215c341068a)))) (q (q (q (w 0x10520dac41d0876 0x47420c44358e16 0x36606c8418823b 0x11c20dfc1bf0dc9) (w 0x8842b6416382c6 0x132e110863e88e3 0xd061a0842b0899 0x102e23684250815)) (q (w 0xb6a212c56b0839 0x164420f442b884e 0x11b60ce8722889b 0x156215ac43b0569) (w 0x135622e84090d82 0x10d2279c0d70831 0x1cb41fc4509896a 0x101c05981b10496))) (q (q (w 0x10640da844108a2 0x6d616782bb0a12 0x46a203c2cf0a11 0x112405982db0e5a) (w 0x1032228c2cf0576 0x16ac25d82eb020a 0x169c10781ef061e 0x1a641e6841d0946)) (q (w 0x12d422884190576 0x6d42038487059e 0x272082c19d096e 0x1062228c0710106) (w 0x1cb425144bb859e 0x41420384bb084e 0x101e25f83ce820b 0xb32284c3370b69))))) (q (q (q (q (w 0x171c17782250b76 0x14360ee86008a17 0x144e20a8233083d 0xaec19b853b09f1) (w 0xb7228bc2d70a1a 0xaec28b85238a26 0xb5c25a82d70a16 0x57405082108a2f)) (q (w 0xdc40ac8209050a 0x7bc1dd84770a36 0xaec2e382ef0b66 0xb240f182d7096a) (w 0x41425d85170596 0xb5c25a840686e3 0xdc425d84870772 0x101e09c850886e3))) (q (q (w 0xf3a23bc58d0811 0x13ac2d84487890e 0x146e2e382ef0776 0x101c28d8133090d) (w 0x109c21f801d0036 0xb2c16481e30976 0xb3c25a85d109e6 0x6740828371019e)) (q (w 0xf5c1ed8444820b 0xa140ac849686e3 0x99c0b0864a880f 0xb3c27582fb050e) (w 0x129c2038379074e 0x101e17884ea85f7 0xbee1bc84a705f6 0xbec2d38311080d)))) (q (q (q (w 0x4141bc83a7094e 0x13f419b82a685f7 0xde4253850d0a16 0xdc42914311859e) (w 0x109c20c44078832 0xc4c1fb8407088b 0xb3c17d83110b4e 0xaec0828379074e)) (q (w 0x67425b82b4820b 0x108c1e8841e856b 0xc46251843485f7 0x149a1e8c2cf0962) (w 0x704336440785e2 0xf44285833709f2 0xf46167850d020a 0x11ea188c4b30621))) (q (q (w 0x142c099847b8966 0xc442858433059e 0xf461e88133859e 0x33c07180e10239) (w 0xb3c15d813703ae 0x47608283d10386 0x3f224bc3bb06e5 0x7bc1438307001e)) (q (w 0x3f62d38407061e 0x3f412b84250829 0x12dc1e882bb023a 0x3f616784b1033a) (w 0x47606786c901b1 0x11b2143c4b30422 0x3f425183410966 0xa1c20c40fd859e))))))))) (q (q (q (q (q (q (q (q (w 0xb3c29083418576 0x11ea203c1c30e22 0x8e40a044258e12 0xbbc1dd84eb03a6) (w 0x103421284330b8e 0x70c38882cf080e 0x4141e880fd080f 0x1064258823a81fb)) (q (w 0xb3c230840d07a3 0xee421d819e884b 0x10640cd82108867 0x1cb415d82cf0966) (w 0x109608280fd084a 0x71c236c0310831 0x118420682cf08f7 0xb3c258810501fa))) (q (q (w 0x3f42cf834088c3 0x41421281c3059e 0x11b4206434188c2 0x3f408281c70682) (w 0x3f616784610966 0x1062071c0e30d91 0xaec08e80e30e0e 0x38e25981c30b3e)) (q (w 0x3f6082857501f9 0x1102082c297093d 0x142c265411d899a 0x159c1fc42978a1a) (w 0x14a40cf43418882 0x2a40d88257073e 0x102422f847708b6 0x67e1dc84630886)))) (q (q (q (w 0x4621cfc55107c5 0x67a059c0b30a86 0x6d428582970a2e 0x9ac16682890576) (w 0x46607e82e109e6 0xa2415d842b0831 0xb2c14a82e1096a 0x135208cc0fd0232)) (q (w 0x41607e82bb020a 0x41608282c70831 0x67e27082cb052d 0x118c1dc850b0e69) (w 0x67c22f83450966 0x3f408282cf0892 0x6d41cf85a6836b 0x118c0cf84b308be))) (q (q (w 0xee407e8105059e 0x7409b84ce820b 0x88428682b10232 0xb5c07e826b059a) (w 0x1cb4188419f820a 0x9ac28682b1033e 0x67e08282d701fa 0x33c0dac5ad01b1)) (q (w 0x70c14482bb05b6 0xb5c07e84b105ae 0xa5408c819f020a 0xc4607e819f0596) (w 0xee4059844d0829 0x1032059c2d70966 0x12cc0598031050e 0xb2c0e182950622))))) (q (q (q (q (w 0x3f414482bb033e 0x41416b8119038e 0xa5c39681328167 0x9ac28682cd0562) (w 0x2cc08282d701fa 0xc4071840c8267 0xb2c27084b3080e 0x41416b80b30266)) (q (w 0x2ce08c81c701fa 0xad2071c29909a9 0x157c178836f04ae 0x89411083790576) (w 0x2cc14c826b059a 0x8cc026410581fa 0xdc416d82d9023a 0x38c14f8289020a))) (q (q (w 0x13615d80fd0166 0x34a082c23705b5 0x41416d82d90466 0xf5c205844e81a7) (w 0x38c02686bd01a6 0x2cc14f82890576 0x2cc14d85a701fa 0x10ec26c404d81fa)) (q (w 0x8740d783b90662 0x9ac166864b044a 0x3f405983790532 0x2cc14d85a7009a) (w 0x344201404d81fa 0x1042059c41307e6 0x1734249404d809a 0x34e09583f481a3)))) (q (q (q (w 0x38e224811b0681 0x18a207ec14f0351 0x22c282410581f2 0xac368411981f6) (w 0xc2208dc69d0bee 0x34208ec1f501f2 0xbe2068c5cd0da2 0x9bc36541338306)) (q (w 0x99c2fc419f84ce 0x3cc185813283eb 0x88411284dc8267 0x53c12d421d8306) (w 0x108c10e8233859a 0xb3c02684f30826 0x13cc2918418843b 0xb3c15d821d096a))) (q (q (w 0xb3c285421d881e 0x6ac2ad844e846f 0x9ae2eb84628357 0x117a143c6f30861) (w 0x10b214bc4630912 0x9ac23942998cfe 0x116c099845e84d7 0xc3c0444133871e)) (q (w 0x34407c811d0d4e 0x15a41f6411d837a 0x19d4095812d0ce2 0xa92096c3eb039a) (w 0x4b41e48163041e 0xa5a096c6750b56 0x10c2096c12d0422 0x38c09684390c46)))))) (q (q (q (q (q (w 0x6f408e840d003a 0xbc42e440e3896a 0xb1c2d380e3025b 0x38e15d804d043a) (w 0x106208ec11d0259 0x47400e80db81b6 0x1342d382c701c6 0x42431a40e3843a)) (q (w 0x4ac2b0412d837a 0x10b40d583f90a12 0x34e069850882c7 0xa1c13582110265) (w 0x36c0f8816301a6 0x4b4206801d0b96 0xb1c25a82bb01c6 0x87402681bd0b4e))) (q (q (w 0x15cc36140d38826 0x11c411940db836e 0x38e0db818f03a2 0x38c0eb81370e4d) (w 0x6dc04482cf036e 0x12aa071c04d01a6 0x7404481b7032a 0x13406981b701c6)) (q (w 0x4742d340e3859e 0x6dc393804d01c6 0x1b0a071c04d01a6 0x4b6084811d829e) (w 0x1a5c12f806703f1 0x96c0d480db0562 0xb3c286814f036e 0x34c11b812d003a)))) (q (q (q (w 0x36e07182cf009a 0x4b62e48327054d 0x6dc36180c103aa 0x34c07180db029e) (w 0x6ec32540c1809a 0x134167837903ea 0xc4c19f40d38182 0x36e1bc85e1074e)) (q (w 0x36c13683270ca1 0x6f42d382cb0dd2 0xb2c16482c70aa6 0x30602680c101a6) (w 0x34e2fb802b0d39 0x36e16682250e01 0x304026819f059e 0x34c323811281c7))) (q (q (w 0x38c0de811b0d3a 0x38e060804d02aa 0xb3c060819f01b5 0x1a74096869e81b7) (w 0x13406d81bd0236 0x5e2026c0c101c6 0x103a060c1470ca2 0xc4c24f40db86fa)) (q (w 0x1a5407640e3874e 0x46e2d380cc8227 0x4b600080050119 0x9a099c14702f9) (w 0x137c1e74027800a 0x5f607a848282c7 0x63e37a8049000d 0x9f2018c0310885))))) (q (q (q (q (w 0xe020bac1750642 0xe1428e419f84b2 0xe1415383aa8357 0x7c610782b883a3) (w 0x108a0fac0b70845 0xa840d541f987aa 0x7e419e83bd0357 0x742108c49d0826)) (q (w 0x104c0fc84ed05c2 0x127a0e8c211093a 0x8461e282e30c9e 0x38a10ec2cf082d) (w 0xcf415081ab0776 0x12740fc81d10422 0x104c1ec841f0826 0x6ae06d827c81c7))) (q (q (w 0xf3a0e8c3eb07dd 0xd2422e41f981c6 0x89607581408423 0x8ce0a882e704b9) (w 0x8de1d584950541 0x1ca212fc2d10829 0xdd2135c1550d56 0xe6421a406b80d6)) (q (w 0x3a4297426d81c6 0xa1e08482a884fb 0x89633d822503a9 0x17214bc24306c1) (w 0x272021c043002e 0x11c16a429b8016 0x10641f0841e853f 0x185a150c403082a)))) (q (q (q (w 0x3a400e42a587ae 0xad603682608563 0x53c0ad806b0351 0xbfc116836280d7) (w 0xae60c1851e845b 0x194426b83370ae1 0x23c32a42d9854e 0x195a173c4f506e6)) (q (w 0xf0c17cc08f029e 0xad613382b485ff 0x10820b7c18102dd 0x7c620a841d03e2) (w 0x46a185c1c703f1 0xf3a02ac01b00aa 0xbc428a411b891e 0x4242e980f70c32))) (q (q (w 0x42c1994311820e 0x37c33c42138426 0xa8c00d80a481bf 0x13da151c0e7093e) (w 0x81e04d809f040e 0x17a189c329045d 0xf9c267432181ca 0xd061eb84188653)) (q (w 0x38c0b44349883e 0x86e10d822282d3 0x15e06780570ba1 0x88e00e82d30119) (w 0x5e42548067000d 0x6240db81470ac6 0xcbc1d9811a86df 0x12ac08f829305e6))))))) (q (q (q (q (q (q (w 0x19940af81770d62 0xf041e9837f054e 0x136169804c865f 0xcbe0e0836f065d) (w 0xf4c042808b0d41 0xaec12e817b019e 0x22e0c4817708d6 0x1c27f80490e0d)) (q (w 0x4d406783d30116 0x93c12e868f0cca 0xaec0e084ab02be 0x22e0c4817708d6) (w 0x1840b683bb0a79 0xcb40bc80ed00ca 0xf3a030c0070292 0x123c04482930766))) (q (q (w 0x22c07b83d30676 0xdbc0e081890956 0x32c0894149865e 0x138c10982d5004a) (w 0xdfc0b582f30666 0x25c07640258786 0x941dd816d017e 0x84c383402582f2)) (q (w 0x52c23582f30576 0xf4c0a4833f004a 0x47c03080f7019e 0x4d404580f50956) (w 0x70412e81890cca 0x16da012c423065e 0x1a2401240618296 0x10640bc86d902be)))) (q (q (q (w 0x9420c408b8312 0xa0c04c8028804b 0x73c0128151070a 0x974332808b0312) (w 0x103435e83d0804b 0x22e12c82ec8053 0xb32014c0250051 0xf0c11c833b0d52)) (q (w 0xe14375838b0782 0x62401284b30382 0xbf435f40978052 0x2ec0164099831a) (w 0x6dc36185c508d6 0x97417285a2805b 0x11ec20640bf8052 0x32e12f8025012e))) (q (q (w 0x4e00980110a09 0xbfa006c00d04a5 0x23c17880070232 0x137c06981650a4a) (w 0x34e1888178811f 0x137c34e8583011e 0x38a047c4b70376 0x62c1964097812e)) (q (w 0xc604b80308227 0xa8a08cc2d10445 0xf6c1aa4149858a 0x71c07181ca82d7) (w 0x5ee0c685e682f3 0xdfc0c4c1b705cd 0x88e274840e8397 0xe2c12e80530d15))))) (q (q (q (q (w 0x96012840d0476 0x442014c0290966 0x4dc2068215007a 0x2fc20e86650256) (w 0xa416b868b0196 0x19f40c28474807b 0x73c23c841b079e 0x107c11484a50cca)) (q (w 0xa3c1ee82e50196 0xf417d82cf082e 0xa407483f30846 0x23c0aa84b68053) (w 0x14e0e08612807b 0x25a014c02904b9 0x8dc229408f81d6 0xab40a5830905ea))) (q (q (w 0x1a2433986b100fa 0x5ec144808f0716 0x32c11483850c1a 0x9d41eb80290322) (w 0x107c1a0821d04ba 0x25e1198028811f 0x9604b808f0049 0x23e20d8397082d)) (q (w 0x9601486bd0049 0x108a014c2df08a5 0x25e20c84b10a66 0x105420c85d70e2e) (w 0x66c20c84030582 0xb3c16983f30832 0x2c401080cc817f 0x6f40684021816a)))) (q (q (q (w 0x33c06484f28163 0x33611184228197 0x108c1f983a3083d 0x3a620c841b081e) (w 0x10da088c55b08bd 0xa54228417b8106 0xdfc02684ee830b 0x5840b383948323)) (q (w 0x13423583c306e6 0xa1405041cf86fe 0x3bc0e740a184fe 0xa82077c191059e) (w 0x28400d81e3077e 0x96c1b9816102ce 0x134169846b0786 0x3bc167819109e6))) (q (q (w 0x31a050c0bf06fe 0x1b7405040218042 0x5942cd404d809a 0x2fe0c781288143) (w 0x3be06c85210769 0x204321810b017d 0x63e32286b101ee 0x62c0898485000d)) (q (w 0x64626982608227 0x73e1f981870845 0x85620181b10865 0x8760db81bd0165) (w 0x8ce10e836b08e9 0x8de1b5863704d9 0xf9c02e80470869 0x119c31c809d06ee)))))) (q (q (q (q (q (w 0x2ac03880670162 0x6f41b585cd0006 0xb4426083ce813b 0x38c002815306ee) (w 0x1b2405980d10156 0x2420a9c003019e 0xb442c984150206 0x106c20e84ad0986)) (q (w 0x75c222409185e2 0x8cc04884868473 0x33c36480e3088a 0x8e2048c465043a) (w 0x137c262800702a6 0x33c048810501a2 0x34426f4091843a 0x111410e800302a6))) (q (q (w 0x312068c091026a 0x41c01981a502ba 0xddc0b140ad815a 0x4e425c8147029e) (w 0x416048813501c6 0xf3c1bb86470731 0x34a0b1c47502a7 0x15dc25083dd031a)) (q (w 0x69c0b182cf04be 0x3440568007020a 0x4d425c80e3088a 0x33c20e80910272) (w 0x3c40b74091843a 0x53c34d840f06ee 0x1c2098143028e 0x173c09a80ab034e)))) (q (q (q (w 0x244245836b0c5a 0x8741f9819d022e 0x24436480b28123 0x199a048c0cf043a) (w 0xcfc33640ad826a 0x944123824d06d6 0xbac03581f08167 0x40c11b8323014e)) (q (w 0x13142c98417000e 0x2b423a820f059e 0xdac260841d082a 0xb440dd80b30086) (w 0x33c04880ad09e6 0x17a40ae81488167 0x122c0d386510552 0x15da068c19d022e))) (q (q (w 0x34420e80890732 0x4e405680e3059e 0xf3a068c2d1082a 0x6ec06840d38946) (w 0x24405684f30166 0xdfc0a940b3819e 0x34a068c0e302da 0x12e407180d10316)) (q (w 0x34a078c4750dd6 0x11d400380f1028e 0x1dc2e680e30156 0x34e0dc86eb0972) (w 0x3f421084df0a31 0x12e4375842301a6 0x1a6a069c1b901c6 0x1944003809b001e))))) (q (q (q (q (w 0x67408b848b0c7a 0x2b409c805501a6 0x15603b81b90b9a 0x1aec23a80d10e55) (w 0x12e403b815f02ca 0xdac32e80ad06d6 0x2741d0809281a3 0x6c06f85df0086)) (q (w 0xb242d383290492 0x27603b80ad01c6 0xe1c00382490085 0x34404e858f0c72) (w 0x6e42e6807700aa 0x15606780910166 0x1082048c58d0821 0x2760e380e30b3a))) (q (q (w 0x53c0448511034d 0x1cc01740898376 0xcc2056c0a502ba 0x8342108103092e) (w 0x96423781a10286 0x6c410a82b704ae 0x104c21f858d0152 0x2a615d84030822)) (q (w 0x2b2059c067005d 0x2ca052c0a502ce 0x294051816102b2 0xb3c16884170152) (w 0x29617082e5058e 0x105c16382d10151 0x24c10340ad859e 0xbc0ae814702b2)))) (q (q (q (w 0xb9400c80050376 0x127c16382cf058a 0x1292017c0a5015a 0x108420e859d0be6) (w 0x59415a83730aee 0xb0c33b814d09ae 0x105c10480ad01c6 0x1c1688415059e)) (q (w 0x29424f8019005e 0x1cc03382068167 0xbc00380b30376 0x6405682e5058a) (w 0x6613e80a5093e 0xdcc0c482570121 0x594211828f0d22 0x7040ea819702b2))) (q (q (w 0x105c15d840307e6 0xb9400c802501b6 0x272017c2cf058e 0xdfc0444067894a) (w 0xdfc0ab849e80e7 0x22617182d109ca 0xb4420b80670825 0x6ec0448073005e)) (q (w 0x19f40f84067859e 0x7440b8829880e7 0x1832044c14301c6 0x29c35d808909ae) (w 0x105c06d839300e6 0x29c03984168113 0xb4404481470d76 0x6401782e1059e)))))))) (q (q (q (q (q (q (q (w 0xdfc17c401980ce 0x6616781bb0032 0xbc00c80a9082d 0x6616782d1058e) (w 0xbe0ad80990dd9 0x1b82033c5a30695 0xbe25083dd005e 0x104425f86b70b12)) (q (w 0x12942d184c08113 0xc2a048c01905a2 0x105c00c80890726 0x104c21f809101c6) (w 0xc2a044c2d1059e 0xb3c0488089011e 0x23a044c413087e 0x5d2017c399005e))) (q (q (w 0x964012827d01b6 0x23e0a282cf082e 0xbc04782eb063d 0x108416784170032) (w 0x23e012840f0822 0x96400c802f0355 0x9413e82cf082e 0x22404781e70842)) (q (w 0x14c16882cf082e 0x542017c0890032 0x7e2044c4230512 0x1514039408f804a) (w 0xbc00c85ea80e7 0xc3c08f83628123 0xe1c12281e303fe 0x168c1e181a705ea)))) (q (q (q (w 0x153c033846b0376 0x1034017801905a2 0xb44252825f06a6 0x24422b816900cf) (w 0x8940174099859e 0x69c0b2810903f2 0x6423581bb0786 0x24422b867d005e)) (q (w 0x1ca04ec067059e 0x78423586bb014e 0x161c20b833f03ba 0x64168809d0132) (w 0x12aa039c2cf005e 0x11aa04cc58302ca 0x1cc01780990032 0x19f40fc80190786))) (q (q (w 0x19c167809108ae 0x2640db81f88133 0xb3c22b867d005e 0x7e204cc09100ce) (w 0x19c03980990d26 0x64167867d08ae 0xba033c091005e 0x6403386130376)) (q (w 0x108c14783f28033 0x19e0c9857e805f 0x9e2039c2c9021d 0x13433e40918516) (w 0x2760c986cc8133 0x104a052c0170879 0xabc23540a9804a 0x1112059c177015b))))) (q (q (q (q (w 0xb4401840d1804a 0x12c0be4031804a 0x774101803a81a7 0x942e8403b8002) (w 0x106c045841c81e3 0x17f42b184210286 0x38c1f4817f082e 0x19f2045c40d004a)) (q (w 0x22c1f2403d807a 0x2a409980f501f6 0x1a8a045c2d101e2 0x23a045c08b001e) (w 0x1a7a01ec48f007a 0x430282f508fe 0xf940e783e8811f 0x94071840d003a))) (q (q (w 0x22c16880f10152 0x16640a385628117 0x49c095802501c6 0x2a4045804b01ea) (w 0xa2045c2d101e2 0x8bc118813300fa 0x3c401280e30656 0x34c00e83030c0a)) (q (w 0x3ec0f985c305a2 0xd5c12a40298116 0x8ac101821b0662 0x4f41b040fd85a2) (w 0xd1c20f4103804a 0x940718103079e 0xc9422b867d081a 0x2c01480fd045e)))) (q (q (q (w 0x170c30380d30266 0x181404580fb03e6 0x1abc18681308053 0x38c07d86070052) (w 0x34c07880a9004a 0xf92014c2d10116 0x38c0bf840d07d2 0x3f635185f5004a)) (q (w 0x1b2c1af8191045d 0x194428183270656 0x5540098375027a 0x34c012800d0d3e) (w 0x40e00182d10116 0x38c33e86e30835 0x7b2082c48d004a 0xc5c263823d064a))) (q (q (w 0x40c09e83750636 0x3f4082800d02aa 0x22c069840d0052 0x2a401282d101e2) (w 0xcac0f6400d8006 0xc6c18b8651047a 0x2f409f402985e2 0x1a741ae80af0172)) (q (w 0x8bc19583250a0e 0x1140018001004a 0xb7c08840138026 0xa400982310486) (w 0xdd4068830305e2 0x554168801d02fe 0x2a401280e30d3e 0x103400680450006)))))) (q (q (q (q (q (w 0x4c082840c8027 0x4c10f86068027 0x19440bb4029801a 0x8bc047832b028e) (w 0x3ec0f986050052 0x4e00680450026 0xf2014c03b0639 0x18cc0148607091a)) (q (w 0x11400980f50d36 0x57c059400d801a 0x27407a818d02ee 0x2b2009c01d01ea) (w 0x158c168801302be 0x32009c2d3031a 0x36009843f05a6 0xa603680690a1d))) (q (q (w 0xee002816504d5 0xde421181cf0a3d 0x6bc2068031088a 0x143c2fb81ad0102) (w 0xb4401286cb0076 0xa6014815508ea 0x43406084290231 0x3423a8029000e)) (q (w 0xc1a006c43f0cfa 0x2142cb40298412 0xee02684208063 0x6ca01ec29102d5) (w 0xb60848663005a 0x1ac2022c1990dbd 0x170c21040818296 0xaf415f81da810b)))) (q (q (q (w 0x100435e83fe8117 0x162047c3d307ae 0x68c0e5401f803e 0x74c2c9804d09ae) (w 0xdfc32f404d836e 0x6dc0268137023a 0xb442868254809b 0x2fc0908301045e)) (q (w 0xb5202cc2f30212 0xc9402c809d8032 0x42405d863d005a 0x13d432e833b0c5a) (w 0x4d402681b70d8a 0x46a016c1370366 0x47c00c83050966 0xaa41c2847505ea))) (q (q (w 0xe4c09b802d050e 0x7a016c417009a 0x89c0768697047e 0x135c05080bb0a1a) (w 0x6dc0e9819503ae 0x4243528107054e 0x6dc01681d30ca2 0xaba00fc09d05a2)) (q (w 0x19ec0ea814101d6 0x6dc1c2801f02b2 0x18c03d402d8d7a 0x65c0b6404d84e2) (w 0x6a437280bb009a 0x17ac0db8385005a 0xdfc0a78188805b 0x166012840e809b))))) (q (q (q (q (w 0x1a42031c53508d5 0x3ac18180db009a 0x1ee0128417005a 0xb4181860b082d) (w 0x160a050c04d0842 0x19f4257406380c6 0xaec0af81a9014e 0x1084031869309ca)) (q (w 0x1fc1fe808f009a 0x6dc20b83030142 0x33c02c802d003e 0x11f432d40598032) (w 0x1ec06784230832 0x16401680190606 0x12cc37f859c80b3 0x134210840d082e))) (q (q (w 0xb4153801f05b2 0x640db805903aa 0x65415881d4805b 0x7e016801f036e) (w 0x107c20c81eb07e1 0x38c35e84b0805b 0x17ec1b0404d8032 0x64026834880b3)) (q (w 0x18e2f0860c809b 0x13ca03dc04d079d 0x6fc0cd407f8032 0x4d40ec408f819e) (w 0x29e14f801c8143 0xe4a052c0a50201 0x162a056c48d0c5e 0x1342c240af809a)))) (q (q (q (w 0x2e61e384228167 0x108205dc14b0841 0xdfc21040bd86f6 0x3061b98420817f) (w 0xbd2068c2ef0841 0x1340e640d386ce 0x3ae02682de81c7 0x98a076c04d05b5)) (q (w 0x13416e40f186ce 0x3ee02681c881eb 0x108207ec36705e5 0x15f421041018a6e) (w 0x4162f684208207 0x1082083c04d0901 0x13426441098d66 0x43e1b38456821b))) (q (q (w 0x1082088c36708a9 0x13427d411789d6 0x46e02684348233 0x1882035c06b0841) (w 0xbe4210411d809a 0x13602686b48243 0x137a093c3670cf9 0x2c4210413186ce)) (q (w 0x14e02984208163 0x1082099c6dd0841 0x204210407380e6 0x4de30a84208103) (w 0x108209ec70f0841 0x60407d406180c2 0x4fe093807a81f7 0xf141e1833d0c11))))))) (q (q (q (q (q (q (w 0x50e1a6840c8283 0x3220a3c2c10099 0x3b205ac63b016a 0x50c03d40c98576) (w 0x52e0d781788293 0x1bc2077c0ef0ba1 0x16c421b84170512 0x33c153813702f6)) (q (w 0x46a09bc1c50036 0x4dc19b82f1015a 0x6c0c284170592 0x111406785d10b4e) (w 0x29c11740ad8596 0x29c319413783fa 0x177c052814f803a 0xcdc10c813709a2))) (q (q (w 0x1c41648249000a 0x169c165801b030a 0x189415385bc814b 0x33c05284f106ba) (w 0xb242e882490b4e 0x46a052c44500e2 0x108c2d4838d066e 0x105c0e285b9015a)) (q (w 0x17442d3801b030a 0x29406782cb088a 0x2b60ca8206814b 0xdc03880c500ca) (w 0x2940e185af01b2 0xde00280cf0596 0x9240f1801b0641 0x4ec23840658276)))) (q (q (q (w 0xa2c30580c080e3 0x1f43218083082e 0x1d4133826f015a 0x7d420c819b00ca) (w 0x13cc1da80710072 0x33c0018005006e 0x106429f819a806f 0x13cc06783b50276)) (q (w 0xe40e181b48073 0x3cc20d4065819e 0x44049817303de 0x174409c814880e3) (w 0x1d6100841d08ea 0xeec20a85470205 0xd9436382f10836 0x105c1ee80750ce2))) (q (q (w 0xa24100829d040a 0xb2c0f18445016e 0xe42e882c90492 0x198414d805080eb) (w 0x17406180330082 0x128c038404180be 0x1f415383590416 0x28c2d8840f019a)) (q (w 0x10409c840d0bbe 0x92400d80b700ea 0xdc06785d1088a 0xe416482cb03c6) (w 0xdc2908064806f 0x66c20c40378072 0x1060e086c88073 0x1a004c2590011))))) (q (q (q (q (w 0x10e021805b0066 0x4c01740518272 0x9e2017c00708b2 0x234017801307ba) (w 0x105c12b807d025a 0xf74048401380d2 0x150420c84170846 0x99413082690026)) (q (w 0x1a412b807d05a2 0x73c01e401385a6 0x84422d402f8846 0x90407382e8807b) (w 0x17e0c5808080bb 0x19611782d109a5 0xcac08b80ef0059 0x7427e86f5062a))) (q (q (w 0x19410c80850032 0x3c000804f082e 0x4c049800b0022 0x7840ef80f104ca) (w 0xb6034826104d2 0x1aa032c0910845 0x18c41ad830705e2 0x864117801d0cd2)) (q (w 0x2c008800f0002 0x13c01682d109ce 0x3c432a80130126 0x1a4130826903c2) (w 0x106409e80648003 0x402e813d085e 0x13c132865501e2 0x1a412b807d082e)))) (q (q (q (w 0x104a000c2d30026 0xd4435c400b821a 0x63a007c40d0286 0x104c11181cf0062) (w 0x10fa008c17f073a 0x15406e4013803e 0x4ac0d78368805b 0xc60c180e30572)) (q (w 0x8e01580230895 0xb52015c1b90d9d 0x25c1f9403b8076 0x17600c844480ab) (w 0x38a032c0e50141 0xa941f2406982fe 0x12f407e406b883e 0x12608582130092))) (q (q (w 0x1c607b80470c65 0x1ea03ac4a500f5 0x10406c407d8222 0x25416b80cf088a) (w 0x90c09d86e6810b 0x36420e8415083e 0xd4c0a18095088a 0xb5c042840d068e)) (q (w 0xb5c29080d8810b 0x23616b85d101aa 0x35c21380cf0085 0x10e16b85d10cc2) (w 0x4ac01280690825 0x2460fb840e80d3 0xeb41d5815f01fd 0xfcc02a809100d2)))))) (q (q (q (q (q (w 0x4e409d801d0826 0xa2411a851307ca 0xb4c20a80ed01ea 0x15609582cf0832) (w 0x183c34a81cf01c5 0x94209812b08d6 0x10641608403038a 0x59416780550576)) (q (w 0x100c15d81c50786 0xb3c02a84190582 0x130419b84a480d3 0x26410b807b0123) (w 0xec034836d00aa 0x100c0e282cf05a6 0xb3c20c80550582 0x2440a5805880ab))) (q (q (w 0xe240444069894a 0xb0403d85a106da 0x15403484190806 0xb4c167803b0132) (w 0x183c16580628113 0xe24211818d038a 0x1a4044807b06da 0xb3c01d809900aa)) (q (w 0xdb403d406385a6 0x22601d802500d3 0x22426081c106d1 0x941b680750113) (w 0xb4c01d80630826 0x18e02a82cf0132 0x74c07081970171 0xb04201849b03ae)))) (q (q (q (w 0x107c289855701ea 0x106420a84130112 0x108c0c6812280eb 0xe441b683890836) (w 0x1294097840d00f6 0x18c03a803b083e 0xb4c167809900aa 0x2261c4807a80c7)) (q (w 0x1ec0fa80310981 0x1d4207803b0712 0x1bb402c403183ea 0x2240fa405987f6) (w 0xb3c04c80630076 0x164206407585a6 0xc403a83530122 0x2641678063016e))) (q (q (w 0xc602a82d3082a 0x1560e285a70281 0x16540a684690351 0x12ec0188003019e) (w 0xd408f80568007 0x19441408295002a 0x21c00b809b0146 0x1984279800700ee)) (q (w 0xc406780ef0b2a 0xe00182cf003a 0xc2e6859509e5 0xb3c00e8031019e) (w 0x4d429080d48007 0x16606781d7002f 0x26401d811300d1 0x174409c841f068a))))) (q (q (q (w 0xb4c00e8059082a 0x18e25d8031059e 0x3dc20d83910b21 0xfc09480af081e) (w 0x26401d80630046 0x107c1a284f300ee 0x16420a85d10272 0xb3c16984bb003a)) (q (w 0x9cc0f140238062 0xa5404f80df02ca 0xdc018406380da 0x105404c844d059e) (w 0x74089836d0976 0xde16782d30076 0x31c01a808300c5 0x1dc01b80b50042))) (q (q (w 0x17442798003019e 0xb3c25d801d00b2 0x1e40f140038062 0x31406582210036) (w 0xfc013804300ae 0x8c00180050066 0x33c02c84f30ba2 0xb3c00e84bb0062)) (w 0x7 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14161666199),(1,14429946009),(4,807172573168957123294422220872),(5,1116998272918454304),(6,13893034107),(7,11677876335),(8,71032915230472205553836089),(9,14362878075),(11,7121240445803467382817),(12,225),(14,15033811097),(15,14362878139),(18,1581239),(20,1040442028130091145),(21,102814874550419),(22,1008909132612771873),(23,5030413952354148459550161504567321),(24,1761312),(28,123155772538913),(29,15034073202),(30,1053968771675185248),(32,106114617442449),(34,136904768585881),(36,8670902060383414083699),(38,544988887400505376),(39,117659959230615),(40,4888575750432803563758522981294222),(41,14765531250),(42,16174874781),(46,12886147105),(47,1040432130981830770),(48,100615582826610),(50,1121502421832638609),(51,1121523313090437255),(53,1080943081916432416),(55,116010826260627),(56,8892371088853662294161),(57,117110606110834),(61,8188248174),(62,1035945570227609710),(63,12886179873),(64,1040432681274695794),(66,61029405171737),(69,213311766110280),(70,9664471073),(71,1121502420288675873),(76,1761403),(78,1753294),(83,1008923974544007311),(84,1499200),(88,842269348122902642),(89,67078330368055),(91,2040049),(93,12282388594),(94,16712114290),(95,2007154),(96,134154512908402),(100,121502545149984),(102,136352328237113),(104,129208120270962),(105,15705333875),(109,117659959230487),(116,9150666050929377591448),(117,53332220182560),(118,53332488683552),(119,15033565217),(125,292766964819165209),(126,15436898419),(128,136903292018802),(130,136903694671986),(131,7718396007),(132,16107061359),(135,136353804116083),(136,126458199466099),(137,100617059246218),(140,67078330368103),(142,436896997979717657),(144,9003006521148272238706),(147,1007731),(152,15704481907),(153,14765236338),(158,136903694426226),(159,7919788142),(163,544988887064510493),(167,8892339567503420366993),(181,302093037066712476841127903264),(199,581901641567992283501677453446),(207,517967289300508701),(223,136902150979741),(244,15772385485),(250,1974392),(265,1058470171138973835),(278,9150670541882943471783),(293,544988885588344857),(317,436896997308817433),(331,1085497266461343889),(345,63228093325386),(386,1117024664487215270),(393,71637525718743957326094478),(399,517967839056322615),(410,1121525514999816345),(412,14362271859),(448,53331817357341),(449,1121531013564801228),(461,128655142740079),(466,1121515618388508818),(471,1035951073422860384),(475,136355146326136),(494,16644751479),(495,3187015),(501,1116992773347090489),(507,16711876761),(543,1523835),(546,123158188458017),(547,1085494518957596873),(562,15705358447),(570,1917051),(584,136351656632407),(588,132506923581642),(592,14362787959),(604,16108044399),(605,1761376),(608,15705161839),(621,69823804902845401987997718),(622,72846488431799445993488416),(626,134156593750204),(633,123158188490785),(640,12953452704),(656,12953297049),(678,1040455772629491847),(721,16175161564),(722,16175161437),(723,14832697501),(735,1008925627905581208),(742,846779546028187787),(744,123158188392481),(750,1085496717980852429),(753,1121523315976560841),(754,136903761952921),(756,16376365243),(759,16711909533),(767,63227824889926),(773,63227824889878),(775,16711909564),(782,1085484071852146845),(789,1085463728873414798),(833,549504033108009025),(838,1121530463808970936),(862,16712081601),(874,752167662586880050),(877,549505682912428097),(887,127005875363990),(892,596758433196776899387612135456),(895,15905710127),(907,2039920)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2083891,get4 s2083891 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2083891 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (w 0x140200dc1c509e5 0x6c00e8017019e 0xc416784bb0006 0xfcc04280b28007) (w 0x23c012840f0846 0xc425d8003088a 0x302001c2cf0132 0x1ea00bc16502b2)) (q (w 0xc20b401b8212 0x8e1f9828d0043 0x1062013c00305a9 0x43c09f40238046) (w 0x6401140318006 0xd61c6807a8047 0x137201bc6db0825 0xfe08e83370462))) (q (q (w 0xc22021c0230c15 0x7942d280d30736 0x13612c804d04ee 0x119424c83370df1) (w 0xc16a804d01fa 0x61c20f80250826 0x941e58413005e 0x84001810f0846)) (q (w 0x82017c0230062 0xbc20c40438086 0x10e06d8042805f 0xbc021404d8006) (w 0x21420c402f8006 0x108a017c031005e 0x3400183dd006e 0x36012802f0076)))) (q (q (q (w 0x2043778001002d 0x61c01f400f801e 0x105c20f8465002f 0x61c1e6816b0006) (w 0x2a4011800f0796 0xbc01d800d0846 0x3601284450832 0x4ca007c0d109b5)) (q (w 0xde01180318192 0xdc20181b10495 0xde01784230822 0x3b415d80530825) (w 0xdc01fc02f0046 0x79400780e8806f 0x108c207801704f6 0xc20b802f01b6))) (q (q (w 0x1ea007c00d07d6 0xd200bc491076e 0xc20b801708ea 0x187200bc00f001a) (w 0x3e40f980150052 0x6f405880730096 0x1bfc20640158806 0x8c408484dd002a)) (q (w 0x3b423282c101d6 0x8c01d804f0846 0xfac01b8003005e 0xfc00b800f001a) (w 0x4c222400f8832 0x3420b849100f6 0x106400780850006 0xe92006c3f30032))))) (q (q (q (q (w 0x4040c685bf00de 0x3e0068003020a 0x22a009c0030139 0x17fc0fd800907be) (w 0xb4420c80ed01d6 0x105c19c80130452 0x26011800305ee 0x1c5a00ac00300f9)) (q (w 0xec420d80150686 0x1012004c00d0012 0x183c09981af01f6 0x8c07682bb0582) (w 0xb4420c800f001a 0x17400984130012 0x3e012804c8013 0x106407682bb00a5))) (q (q (w 0x64004800f0046 0x340df8038801f 0x6400780cf0012 0xce403d400987e6) (w 0x44a006c1270006 0x1c418280d30092 0x22007c00901ee 0x169c2f7401387ee)) (q (w 0x5ac2d1841e802f 0x7407682bb0022 0x341e683cb0012 0x105c14580270826) (w 0xaa008c4190006 0x6e42e680070156 0x105c20881470806 0x1e069854d0006)))) (q (q (q (w 0x1c1c080550805 0x4406984b9088e 0x34004801d0846 0x105c01382590832) (w 0x19c0c740078006 0x1a008c0090326 0xaec0f440138026 0x4c14485e501da)) (q (w 0x4e00384190012 0x1c00980b70971 0x8b41894007801a 0x90c0a782970c56) (w 0x7402380030272 0x1b5418240138012 0x514009831f05d6 0x1044211800f081e))) (q (q (w 0x2400e8413005a 0x1c20b80270ba2 0xc7c20b400f8006 0x46008840f0006) (w 0x4417585e3002d 0x10442798027001e 0x2400e8413005a 0xcc08a400f800e)) (q (w 0x90c023812500b6 0x3c25c84c10272 0x13cc2e88413005a 0x740068007019e) (w 0x44c00440078012 0x1141c183aa801b 0x3e00485e50332 0xaca006c2130019)))))) (q (q (q (q (w 0x126410685a30576 0x4600380fd0042 0x107a00bc28b0845 0x5c20980cd02d6) (w 0x8409380030222 0x3f40138011001a 0x36004801d000e 0x1c07e8335004d)) (q (w 0x3620c800d0012 0x4c4001800700f9 0x340038465001a 0x1c083841a801b) (w 0x1408a4011883a 0x24315824300a2 0x1c0938014800b 0x17740078012802b))) (q (q (w 0xd0c20a841f001f 0x54046841b069e 0x44006800701fa 0xd0c007845e8023) (w 0x174400a803d075e 0x3f4006801108b6 0x3ba003c019000e 0x100a006c0cf0082)) (q (w 0x10642908411033e 0x240018007082e 0x640018007003e 0x1c02f8008800f) (w 0x66405e868c801f 0x302008c0070012 0x18405d8001017e 0x12000c009000e)))) (q (q (q (w 0x16004801d0026 0x2e20981b10015 0x3c00580310805 0xa2c004801d000e) (w 0x105c20884190846 0x42408c40138006 0x7142728464802b 0x2c20180bf0db6)) (q (w 0x4c20d80150002 0x104420980070076 0xc21183dd087e 0x29c002801a8003) (w 0x4067807f0ba2 0xec001800907ba 0x1a0a000c43f000e 0x104c001800f0942))) (q (q (w 0x44084843f0832 0x1c004801d0002 0xea40fa8318800b 0x4f405e81990556) (w 0x14003839d0012 0x3400e40018002 0x51c20140058012 0x2420c85210846)) (q (w 0x40028003082e 0x3629080088017 0x106416086bd00d5 0x2c032800d0806) (w 0x2400e8001000a 0x2fc09085e88003 0x400380030376 0x32))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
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
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h15 h31 h79 h84 h86 h90 h95 h109 h119 h123 h125 h126 h128 h184
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u82 := Z884
  have u81 := (R u90 (R u82 Z903 82) 90)
  have u114 := (R u90 (R u82 Z914 82) 90)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u206 := (R u184 Z3826 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u45 := (R (R (R Z3971 u15 15) u79 79) u109 109)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u47 := (R u111 Z2382 111)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s2083891 := ⟨⟨⟨⟨⟨(R u65 Z24 65),(R u98 Z1836 98),Z3938,(R u65 Z24 65)⟩,⟨Z541,(R u111 Z2201 111),Z541,Z541⟩,⟨(R (R Z967 u81 81) u84 84),Z2636,(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨Z1400,(R u90 Z3001 90),Z1400,Z1400⟩⟩,⟨⟨(R u65 Z225 65),(R u98 Z1942 98),(R (R Z3978 u15 15) u79 79),(R u65 Z225 65)⟩,⟨Z615,Z2261,Z615,Z615⟩,⟨Z1161,(R Z2721 u181 181),Z1161,Z1161⟩,⟨(R (R Z1471 u31 31) u157 157),(R Z3093 u188 188),(R (R Z1471 u31 31) u157 157),(R (R Z1471 u31 31) u157 157)⟩⟩,⟨⟨Z330,Z2046,Z4067,Z330⟩,⟨Z713,(R u45 Z2333 45),Z713,Z713⟩,⟨(R (R Z1231 u84 84) u86 86),(R u63 Z2808 63),(R (R Z1231 u84 84) u86 86),(R (R Z1231 u84 84) u86 86)⟩,⟨(R u126 (R u90 Z1539 90) 126),(R (R u126 (R Z3225 u125 125) 126) u128 128),(R u126 (R u90 Z1539 90) 126),(R u126 (R u90 Z1539 90) 126)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z2112 u97 97) u109 109),Z4138,(R u65 Z434 65)⟩,⟨Z815,(R u111 Z2462 111),Z815,Z815⟩,⟨(R u90 (R u82 Z1325 82) 90),(R (R Z2909 u119 119) u128 128),(R u90 (R u82 Z1325 82) 90),(R u90 (R u82 Z1325 82) 90)⟩,⟨(R u98 Z1739 98),Z3866,(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u98 Z1841 98),Z3952,(R u1 Z103 1)⟩,⟨Z548,Z2223,Z548,Z548⟩,⟨Z1064,(R (R Z2646 u119 119) u123 123),Z1064,Z1064⟩,⟨(R u90 Z1421 90),(R u63 Z3019 63),(R u90 Z1421 90),(R u90 Z1421 90)⟩⟩,⟨⟨(R u65 Z232 65),Z1958,Z4030,(R u65 Z232 65)⟩,⟨(R u45 Z628 45),Z2267,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2736,(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨(R (R Z1496 u95 95) u125 125),(R (R Z3119 u123 123) u128 128),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨Z342,Z2053,Z4105,Z342⟩,⟨Z721,(R u126 Z2374 126),Z721,Z721⟩,⟨(R u90 Z1264 90),(R u63 Z2817 63),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R (R Z1629 u31 31) u160 160),(R u63 Z3237 63),(R (R Z1629 u31 31) u160 160),(R (R Z1629 u31 31) u160 160)⟩⟩,⟨⟨(R u65 Z447 65),(R u98 Z2151 98),Z4155,(R u65 Z447 65)⟩,⟨Z822,(R Z2487 u128 128),Z822,Z822⟩,⟨(R u90 (R u82 Z1332 82) 90),(R Z2935 u185 185),(R u90 (R u82 Z1332 82) 90),(R u90 (R u82 Z1332 82) 90)⟩,⟨(R Z1769 u33 33),Z3903,(R Z1769 u33 33),(R Z1769 u33 33)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1881,(R (R Z3965 u15 15) u79 79),(R u65 Z129 65)⟩,⟨(R Z563 u79 79),Z2242,(R Z563 u79 79),(R Z563 u79 79)⟩,⟨(R (R Z1071 u81 81) u86 86),Z2681,(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨Z1427,(R u63 Z3029 63),Z1427,Z1427⟩⟩,⟨⟨Z244,Z2011,Z4041,Z244⟩,⟨(R (R Z667 u79 79) u109 109),Z2275,(R (R Z667 u79 79) u109 109),(R (R Z667 u79 79) u109 109)⟩,⟨Z1192,(R (R Z2750 u119 119) u125 125),Z1192,Z1192⟩,⟨Z1503,(R u63 (R u45 Z3136 45) 63),Z1503,Z1503⟩⟩,⟨⟨(R Z352 u79 79),Z2057,Z4112,(R Z352 u79 79)⟩,⟨Z789,(R u127 (R u111 Z2416 111) 127),Z789,Z789⟩,⟨(R u90 Z1271 90),(R u63 Z2824 63),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z1649,(R u63 Z3269 63),Z1649,Z1649⟩⟩,⟨⟨Z486,(R u98 Z2161 98),Z4160,Z486⟩,⟨Z917,(R (R (R Z2537 u81 81) u97 97) u114 114),Z917,Z917⟩,⟨(R (R Z1364 u31 31) u155 155),(R (R Z2960 u123 123) u125 125),(R (R Z1364 u31 31) u155 155),(R (R Z1364 u31 31) u155 155)⟩,⟨Z1789,Z3916,Z1789,Z1789⟩⟩⟩,⟨⟨⟨Z176,(R (R Z1903 u97 97) u109 109),(R (R Z3972 u15 15) u79 79),Z176⟩,⟨Z598,Z2255,Z598,Z598⟩,⟨(R (R Z1151 u31 31) u151 151),(R (R Z2696 u84 84) u114 114),(R (R Z1151 u31 31) u151 151),(R (R Z1151 u31 31) u151 151)⟩,⟨(R u90 Z1436 90),(R u63 Z3036 63),(R u90 Z1436 90),(R u90 Z1436 90)⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),Z2031,Z4048,(R (R Z298 u66 66) u86 86)⟩,⟨Z700,(R (R (R u45 Z2302 45) u47 47) u173 173),Z700,Z700⟩,⟨Z1218,Z2782,Z1218,Z1218⟩,⟨(R u90 Z1532 90),(R u63 (R u45 Z3140 45) 63),(R u90 Z1532 90),(R u90 Z1532 90)⟩⟩,⟨⟨Z402,(R u45 Z2076 45),Z4122,Z402⟩,⟨Z795,(R (R Z2456 u47 47) u176 176),Z795,Z795⟩,⟨(R u90 (R u82 Z1316 82) 90),Z2898,(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨(R (R Z1657 u95 95) u128 128),(R u63 Z3273 63),(R (R Z1657 u95 95) u128 128),(R (R Z1657 u95 95) u128 128)⟩⟩,⟨⟨Z498,(R (R Z2193 u47 47) u171 171),Z498,Z498⟩,⟨Z962,(R Z2616 u179 179),Z962,Z962⟩,⟨(R (R Z1390 u95 95) u123 123),(R u126 Z2992 126),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨(R Z1795 u97 97),Z3928,(R Z1795 u97 97),(R Z1795 u97 97)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u98 Z1837 98),(R (R Z3940 u15 15) u79 79),(R u65 Z25 65)⟩,⟨Z542,(R u111 Z2203 111),Z542,Z542⟩,⟨Z1023,(R (R Z2641 u119 119) u123 123),Z1023,Z1023⟩,⟨Z1401,(R u126 Z3003 126),Z1401,Z1401⟩⟩,⟨⟨(R u65 Z226 65),(R u98 Z1943 98),(R (R Z3979 u15 15) u79 79),(R u65 Z226 65)⟩,⟨Z616,Z2262,Z616,Z616⟩,⟨(R (R Z1177 u95 95) u119 119),(R Z2726 u181 181),(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨Z1490,(R Z3096 u188 188),Z1490,Z1490⟩⟩,⟨⟨Z332,Z2047,Z4070,Z332⟩,⟨Z715,(R u126 Z2367 126),Z715,Z715⟩,⟨Z1235,(R u63 Z2811 63),Z1235,Z1235⟩,⟨(R u126 Z1542 126),(R (R u126 (R Z3226 u125 125) 126) u128 128),(R u126 Z1542 126),(R u126 Z1542 126)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z2116 u97 97) u109 109),Z4139,(R u65 Z437 65)⟩,⟨Z817,(R u111 Z2463 111),Z817,Z817⟩,⟨(R u90 (R u82 Z1328 82) 90),(R (R Z2910 u119 119) u128 128),(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3895,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1850,Z3957,(R u65 Z125 65)⟩,⟨Z558,Z2229,Z558,Z558⟩,⟨Z1065,Z2652,Z1065,Z1065⟩,⟨(R u90 Z1423 90),(R u63 Z3023 63),(R u90 Z1423 90),(R u90 Z1423 90)⟩⟩,⟨⟨(R u65 Z237 65),(R u111 Z1986 111),Z4035,(R u65 Z237 65)⟩,⟨Z650,Z2269,Z650,Z650⟩,⟨Z1182,Z2745,Z1182,Z1182⟩,⟨(R (R Z1497 u95 95) u125 125),(R (R Z3120 u123 123) u128 128),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨Z345,Z2054,Z4108,Z345⟩,⟨Z722,(R u126 Z2375 126),Z722,Z722⟩,⟨(R u90 Z1265 90),(R u63 Z2820 63),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R (R Z1630 u31 31) u160 160),(R u63 Z3238 63),(R (R Z1630 u31 31) u160 160),(R (R Z1630 u31 31) u160 160)⟩⟩,⟨⟨(R u65 Z449 65),(R u98 Z2154 98),Z4156,(R u65 Z449 65)⟩,⟨Z823,Z2488,Z823,Z823⟩,⟨(R u90 (R u82 Z1334 82) 90),(R Z2938 u185 185),(R u90 (R u82 Z1334 82) 90),(R u90 (R u82 Z1334 82) 90)⟩,⟨Z1778,Z3906,Z1778,Z1778⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z1894,(R (R Z3966 u15 15) u79 79),(R u65 Z130 65)⟩,⟨(R Z564 u79 79),Z2252,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R (R Z1072 u81 81) u86 86),Z2690,(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨Z1430,(R u63 Z3030 63),Z1430,Z1430⟩⟩,⟨⟨Z275,Z2019,Z4044,Z275⟩,⟨(R (R Z668 u79 79) u109 109),(R (R (R u45 Z2297 45) u47 47) u173 173),(R (R Z668 u79 79) u109 109),(R (R Z668 u79 79) u109 109)⟩,⟨Z1202,(R (R Z2752 u119 119) u125 125),Z1202,Z1202⟩,⟨(R u90 Z1527 90),(R u63 Z3137 63),(R u90 Z1527 90),(R u90 Z1527 90)⟩⟩,⟨⟨Z353,Z2059,Z4115,Z353⟩,⟨Z790,(R u127 (R u111 Z2425 111) 127),Z790,Z790⟩,⟨Z1273,(R u63 Z2826 63),Z1273,Z1273⟩,⟨(R (R Z1654 u95 95) u128 128),(R u63 Z3270 63),(R (R Z1654 u95 95) u128 128),(R (R Z1654 u95 95) u128 128)⟩⟩,⟨⟨(R u90 Z488 90),Z2166,Z4163,(R u90 Z488 90)⟩,⟨Z935,(R (R (R Z2538 u81 81) u97 97) u114 114),Z935,Z935⟩,⟨(R (R Z1366 u31 31) u155 155),(R (R Z2961 u123 123) u125 125),(R (R Z1366 u31 31) u155 155),(R (R Z1366 u31 31) u155 155)⟩,⟨Z1791,(R (R Z3919 u15 15) u79 79),Z1791,Z1791⟩⟩⟩,⟨⟨⟨Z185,(R u98 Z1932 98),(R (R Z3975 u15 15) u79 79),Z185⟩,⟨Z612,Z2257,Z612,Z612⟩,⟨(R (R Z1153 u31 31) u151 151),(R (R Z2697 u84 84) u114 114),(R (R Z1153 u31 31) u151 151),(R (R Z1153 u31 31) u151 151)⟩,⟨Z1439,(R u63 Z3037 63),Z1439,Z1439⟩⟩,⟨⟨(R (R Z299 u66 66) u86 86),Z2040,Z4060,(R (R Z299 u66 66) u86 86)⟩,⟨Z701,Z2329,Z701,Z701⟩,⟨Z1228,(R u126 Z2787 126),Z1228,Z1228⟩,⟨(R u126 (R u90 Z1533 90) 126),(R u126 Z3220 126),(R u126 (R u90 Z1533 90) 126),(R u126 (R u90 Z1533 90) 126)⟩⟩,⟨⟨Z403,Z2093,Z4135,Z403⟩,⟨Z796,(R (R Z2458 u47 47) u176 176),Z796,Z796⟩,⟨(R u90 (R u82 Z1319 82) 90),Z2904,(R u90 (R u82 Z1319 82) 90),(R u90 (R u82 Z1319 82) 90)⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u63 Z3274 63),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩⟩,⟨⟨(R Z507 u66 66),(R (R Z2195 u47 47) u171 171),(R Z507 u66 66),(R Z507 u66 66)⟩,⟨Z963,Z2623,Z963,Z963⟩,⟨(R (R Z1392 u95 95) u123 123),(R u90 Z2995 90),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨(R u34 Z1800 34),Z3929,(R u34 Z1800 34),(R u34 Z1800 34)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u98 Z1839 98),Z3944,(R u65 Z28 65)⟩,⟨Z546,(R u111 Z2209 111),Z546,Z546⟩,⟨Z1038,(R (R Z2642 u119 119) u123 123),Z1038,Z1038⟩,⟨Z1404,(R u126 (R u90 Z3004 90) 126),Z1404,Z1404⟩⟩,⟨⟨(R u65 Z227 65),(R u98 Z1948 98),Z4019,(R u65 Z227 65)⟩,⟨Z617,Z2265,Z617,Z617⟩,⟨(R (R Z1179 u95 95) u119 119),Z2732,(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨(R Z1494 u95 95),Z3111,(R Z1494 u95 95),(R Z1494 u95 95)⟩⟩,⟨⟨Z333,Z2051,Z4075,Z333⟩,⟨Z718,(R u126 Z2369 126),Z718,Z718⟩,⟨Z1248,(R u63 Z2814 63),Z1248,Z1248⟩,⟨(R u126 (R u90 Z1545 90) 126),(R (R u126 (R Z3227 u125 125) 126) u128 128),(R u126 (R u90 Z1545 90) 126),(R u126 (R u90 Z1545 90) 126)⟩⟩,⟨⟨(R u65 Z443 65),(R u98 Z2145 98),Z4153,(R u65 Z443 65)⟩,⟨Z820,(R u111 Z2465 111),Z820,Z820⟩,⟨(R u90 (R u82 Z1329 82) 90),(R Z2911 u128 128),(R u90 (R u82 Z1329 82) 90),(R u90 (R u82 Z1329 82) 90)⟩,⟨Z1746,(R (R Z3897 u15 15) u79 79),Z1746,Z1746⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1852,(R (R Z3963 u15 15) u79 79),(R u65 Z126 65)⟩,⟨(R Z560 u79 79),Z2230,(R Z560 u79 79),(R Z560 u79 79)⟩,⟨Z1069,Z2678,Z1069,Z1069⟩,⟨(R u90 Z1424 90),(R u63 Z3024 63),(R u90 Z1424 90),(R u90 Z1424 90)⟩⟩,⟨⟨(R u65 Z238 65),(R u111 Z1989 111),Z4038,(R u65 Z238 65)⟩,⟨Z652,Z2270,Z652,Z652⟩,⟨Z1190,(R (R Z2747 u119 119) u125 125),Z1190,Z1190⟩,⟨(R (R Z1499 u95 95) u125 125),(R (R Z3122 u123 123) u128 128),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨(R Z350 u79 79),Z2055,Z4109,(R Z350 u79 79)⟩,⟨Z723,(R Z2377 u109 109),Z723,Z723⟩,⟨(R u90 Z1267 90),(R u63 Z2821 63),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R (R Z1631 u31 31) u160 160),(R u63 Z3241 63),(R (R Z1631 u31 31) u160 160),(R (R Z1631 u31 31) u160 160)⟩⟩,⟨⟨(R u65 Z450 65),(R u98 Z2157 98),Z4158,(R u65 Z450 65)⟩,⟨(R Z825 u79 79),Z2499,(R Z825 u79 79),(R Z825 u79 79)⟩,⟨(R u90 Z1337 90),Z2947,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z1779,Z3913,Z1779,Z1779⟩⟩⟩,⟨⟨⟨Z139,(R (R Z1899 u97 97) u109 109),(R (R Z3969 u15 15) u79 79),Z139⟩,⟨Z565,Z2253,Z565,Z565⟩,⟨(R (R Z1074 u81 81) u86 86),(R Z2694 u114 114),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨(R u90 Z1432 90),(R u63 Z3031 63),(R u90 Z1432 90),(R u90 Z1432 90)⟩⟩,⟨⟨Z288,Z2020,Z4045,Z288⟩,⟨(R (R Z670 u79 79) u109 109),(R (R (R u45 Z2299 45) u47 47) u173 173),(R (R Z670 u79 79) u109 109),(R (R Z670 u79 79) u109 109)⟩,⟨Z1216,Z2753,Z1216,Z1216⟩,⟨Z1529,(R u63 (R u45 Z3138 45) 63),Z1529,Z1529⟩⟩,⟨⟨Z391,Z2063,Z4118,Z391⟩,⟨Z792,(R u111 (R (R Z2430 u79 79) u109 109) 111),Z792,Z792⟩,⟨Z1274,Z2869,Z1274,Z1274⟩,⟨(R (R Z1655 u95 95) u128 128),(R u63 Z3271 63),(R (R Z1655 u95 95) u128 128),(R (R Z1655 u95 95) u128 128)⟩⟩,⟨⟨Z489,Z2170,Z4165,Z489⟩,⟨Z960,(R (R (R Z2539 u81 81) u97 97) u114 114),Z960,Z960⟩,⟨(R (R Z1367 u31 31) u155 155),(R (R Z2964 u123 123) u125 125),(R (R Z1367 u31 31) u155 155),(R (R Z1367 u31 31) u155 155)⟩,⟨Z1792,Z3923,Z1792,Z1792⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),(R u98 Z1936 98),(R (R Z3976 u15 15) u79 79),(R (R Z190 u66 66) u84 84)⟩,⟨Z613,Z2258,Z613,Z613⟩,⟨(R (R Z1154 u31 31) u151 151),(R (R Z2699 u84 84) u114 114),(R (R Z1154 u31 31) u151 151),(R (R Z1154 u31 31) u151 151)⟩,⟨Z1447,Z3071,Z1447,Z1447⟩⟩,⟨⟨Z310,Z2043,Z4062,Z310⟩,⟨Z705,(R u45 Z2330 45),Z705,Z705⟩,⟨(R (R Z1229 u84 84) u86 86),(R u126 Z2793 126),(R (R Z1229 u84 84) u86 86),(R (R Z1229 u84 84) u86 86)⟩,⟨(R u126 Z1536 126),(R u126 Z3223 126),(R u126 Z1536 126),(R u126 Z1536 126)⟩⟩,⟨⟨Z404,Z2100,Z4136,Z404⟩,⟨Z797,(R (R Z2459 u47 47) u176 176),Z797,Z797⟩,⟨(R u90 (R u82 Z1322 82) 90),(R (R Z2906 u119 119) u128 128),(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨(R u98 Z1735 98),Z3632,(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩,⟨⟨Z512,(R (R Z2196 u47 47) u171 171),Z512,Z512⟩,⟨(R (R Z964 u81 81) u84 84),Z2624,(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨(R (R Z1393 u95 95) u123 123),(R u126 Z2997 126),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨(R u98 Z1827 98),Z3931,(R u98 Z1827 98),(R u98 Z1827 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u98 Z1840 98),Z3949,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z547,(R Z2220 u123 123),Z547,Z547⟩,⟨Z1063,(R (R Z2645 u119 119) u123 123),Z1063,Z1063⟩,⟨Z1413,(R u126 (R u90 Z3010 90) 126),Z1413,Z1413⟩⟩,⟨⟨(R u65 Z231 65),(R u98 Z1950 98),Z4029,(R u65 Z231 65)⟩,⟨Z618,Z2266,Z618,Z618⟩,⟨(R (R Z1180 u95 95) u119 119),Z2733,(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨(R (R Z1495 u95 95) u125 125),(R (R Z3118 u123 123) u128 128),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨Z336,Z2052,Z4077,Z336⟩,⟨Z720,(R u126 Z2371 126),Z720,Z720⟩,⟨(R u90 Z1262 90),(R u63 Z2815 63),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z1606,(R (R u126 Z3229 126) u128 128),Z1606,Z1606⟩⟩,⟨⟨(R u65 Z446 65),(R u98 Z2148 98),Z4154,(R u65 Z446 65)⟩,⟨Z821,(R u111 Z2468 111),Z821,Z821⟩,⟨(R u90 (R u82 Z1331 82) 90),Z2912,(R u90 (R u82 Z1331 82) 90),(R u90 (R u82 Z1331 82) 90)⟩,⟨Z1763,Z3900,Z1763,Z1763⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u45 Z1866 45),(R (R Z3964 u15 15) u79 79),(R u65 Z128 65)⟩,⟨(R Z561 u79 79),Z2233,(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R (R Z1070 u81 81) u86 86),Z2679,(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨Z1426,(R u63 Z3025 63),Z1426,Z1426⟩⟩,⟨⟨(R u65 Z239 65),(R Z2007 u119 119),Z4039,(R u65 Z239 65)⟩,⟨(R (R Z666 u79 79) u109 109),Z2271,(R (R Z666 u79 79) u109 109),(R (R Z666 u79 79) u109 109)⟩,⟨Z1191,(R (R Z2748 u119 119) u125 125),Z1191,Z1191⟩,⟨Z1500,(R u63 Z3135 63),Z1500,Z1500⟩⟩,⟨⟨(R Z351 u79 79),Z2056,Z4110,(R Z351 u79 79)⟩,⟨Z777,(R u127 (R u111 Z2414 111) 127),Z777,Z777⟩,⟨(R u90 Z1268 90),(R u63 Z2823 63),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z1646,(R (R u63 (R (R Z3247 u31 31) u47 47) 63) u191 191),Z1646,Z1646⟩⟩,⟨⟨(R u65 Z452 65),(R u98 Z2160 98),Z4159,(R u65 Z452 65)⟩,⟨(R Z827 u79 79),Z2525,(R Z827 u79 79),(R Z827 u79 79)⟩,⟨(R (R Z1363 u31 31) u155 155),(R (R Z2959 u123 123) u125 125),(R (R Z1363 u31 31) u155 155),(R (R Z1363 u31 31) u155 155)⟩,⟨Z1780,Z3914,Z1780,Z1780⟩⟩⟩,⟨⟨⟨Z172,(R (R Z1900 u97 97) u109 109),(R (R Z3970 u15 15) u79 79),Z172⟩,⟨Z592,Z2254,Z592,Z592⟩,⟨Z1129,(R (R Z2695 u84 84) u114 114),Z1129,Z1129⟩,⟨(R u90 Z1433 90),(R u63 Z3035 63),(R u90 Z1433 90),(R u90 Z1433 90)⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),Z2021,Z4046,(R (R Z296 u66 66) u86 86)⟩,⟨Z671,(R (R (R u45 Z2300 45) u47 47) u173 173),Z671,Z671⟩,⟨Z1217,(R u126 Z2781 126),Z1217,Z1217⟩,⟨(R u126 Z1530 126),(R u63 Z3139 63),(R u126 Z1530 126),(R u126 Z1530 126)⟩⟩,⟨⟨Z400,Z2064,Z4121,Z400⟩,⟨Z793,Z2435,Z793,Z793⟩,⟨Z1280,Z2897,Z1280,Z1280⟩,⟨(R (R Z1656 u95 95) u128 128),(R u63 Z3272 63),(R (R Z1656 u95 95) u128 128),(R (R Z1656 u95 95) u128 128)⟩⟩,⟨⟨(R u90 Z497 90),(R (R Z2191 u47 47) u171 171),(R u90 Z497 90),(R u90 Z497 90)⟩,⟨Z961,Z2594,Z961,Z961⟩,⟨(R (R Z1389 u95 95) u123 123),Z2965,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨(R Z1794 u97 97),Z3925,(R Z1794 u97 97),(R Z1794 u97 97)⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u84 84),(R u98 Z1937 98),(R (R Z3977 u15 15) u79 79),(R (R Z191 u66 66) u84 84)⟩,⟨Z614,Z2259,Z614,Z614⟩,⟨Z1156,Z2700,Z1156,Z1156⟩,⟨(R (R Z1470 u31 31) u157 157),(R Z3092 u188 188),(R (R Z1470 u31 31) u157 157),(R (R Z1470 u31 31) u157 157)⟩⟩,⟨⟨Z329,Z2045,Z4063,Z329⟩,⟨Z710,(R u45 Z2331 45),Z710,Z710⟩,⟨(R (R Z1230 u84 84) u86 86),(R (R Z2802 u86 86) u114 114),(R (R Z1230 u84 84) u86 86),(R (R Z1230 u84 84) u86 86)⟩,⟨(R u90 Z1538 90),(R (R u126 (R Z3224 u125 125) 126) u128 128),(R u90 Z1538 90),(R u90 Z1538 90)⟩⟩,⟨⟨Z405,Z2106,Z4137,Z405⟩,⟨Z814,(R (R Z2460 u47 47) u176 176),Z814,Z814⟩,⟨(R u90 (R u82 Z1323 82) 90),(R (R Z2907 u119 119) u128 128),(R u90 (R u82 Z1323 82) 90),(R u90 (R u82 Z1323 82) 90)⟩,⟨(R u98 Z1736 98),Z3642,(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩,⟨⟨Z522,(R u111 Z2197 111),Z522,Z522⟩,⟨(R (R Z966 u81 81) u84 84),Z2630,(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨Z1394,(R u126 (R u90 Z2998 90) 126),Z1394,Z1394⟩,⟨(R u98 Z1828 98),Z3936,(R u98 Z1828 98),(R u98 Z1828 98)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
