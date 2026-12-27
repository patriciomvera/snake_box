import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s2554803 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 103916399648939) (lf 3195139) (lf 141838208024582)) (node (lf 1220755) (lf 13758980237) (lf 1220755) (lf 1220755)) (node (lf 1035923583082487942) (lf 8120901719) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 16174686377) (lf 15839346858) (lf 16174686377) (lf 16174686377))) (node (node (lf 11342520455) (lf 466993) (lf 3162411) (lf 11342520455)) (node (lf 14563860629) (lf 925777) (lf 14563860629) (lf 14563860629)) (node (lf 32438747488267) (lf 120960977617098) (lf 32438747488267) (lf 32438747488267)) (node (lf 133602945163411) (lf 16175177961) (lf 133602945163411) (lf 133602945163411))) (node (node (lf 13624500363) (lf 118210990497927) (lf 3244397) (lf 13624500363)) (node (lf 14698111115) (lf 133605361377491) (lf 14698111115) (lf 14698111115)) (node (lf 4094042157) (lf 1859683) (lf 4094042157) (lf 4094042157)) (node (lf 30790016974886) (lf 133605831098546) (lf 30790016974886) (lf 30790016974886))) (node (node (lf 114361021612172) (lf 8560262142083443769480) (lf 114361021612172) (lf 114361021612172)) (node (lf 12081004712) (lf 1761367) (lf 12081004712) (lf 12081004712)) (node (lf 26391433527310) (lf 66527500755017) (lf 26391433527310) (lf 26391433527310)) (node (lf 66524279136297) (lf 66528238829624) (lf 66524279136297) (lf 66524279136297)))) (node (node (node (lf 9799024774) (lf 103366643761306) (lf 3293443) (lf 9799024774)) (node (lf 1237015) (lf 15906611405) (lf 1237015) (lf 1237015)) (node (lf 11879653543) (lf 14564384981) (lf 11879653543) (lf 11879653543)) (node (lf 63225610018867) (lf 7584194637) (lf 63225610018867) (lf 63225610018867))) (node (node (lf 2885804043) (lf 178126521466952) (lf 3350935) (lf 2885804043)) (node (lf 118757323341960) (lf 131955422757064) (lf 118757323341960) (lf 118757323341960)) (node (lf 11745468587) (lf 1810525) (lf 11745468587) (lf 11745468587)) (node (lf 1089973376486105234) (lf 1990771) (lf 1089973376486105234) (lf 1089973376486105234))) (node (node (lf 1417357) (lf 126457260597382) (lf 3252619) (lf 1417357)) (node (lf 14832607387) (lf 981902380739747986) (lf 14832607387) (lf 14832607387)) (node (lf 12684992683) (lf 16242229475) (lf 12684992683) (lf 12684992683)) (node (lf 101717107957911) (lf 7852679253) (lf 101717107957911) (lf 101717107957911))) (node (node (lf 3422740499) (lf 1486237360156401674) (lf 3422740499) (lf 3422740499)) (node (lf 56628003266567) (lf 48384350666774) (lf 56628003266567) (lf 56628003266567)) (node (lf 792729753094504590) (lf 136905372803303) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 12416639145) (lf 16712016089) (lf 12416639145) (lf 12416639145)))) (node (node (node (lf 13355786375) (lf 499771) (lf 3277079) (lf 13355786375)) (node (lf 12282159251) (lf 5369315398) (lf 12282159251) (lf 12282159251)) (node (lf 12416589993) (lf 16711885001) (lf 12416589993) (lf 12416589993)) (node (lf 102816619602099) (lf 16175177901) (lf 102816619602099) (lf 102816619602099))) (node (node (lf 10403029131) (lf 14228750536) (lf 3342661) (lf 10403029131)) (node (lf 118759605043336) (lf 63227757748243) (lf 118759605043336) (lf 118759605043336)) (node (lf 102816082649227) (lf 761941) (lf 102816082649227) (lf 102816082649227)) (node (lf 12148170901) (lf 63779392733234) (lf 12148170901) (lf 12148170901))) (node (node (lf 3154239495) (lf 14027399367) (lf 1490998) (lf 3154239495)) (node (lf 120958896783508) (lf 7852466261) (lf 120958896783508) (lf 120958896783508)) (node (lf 11879686285) (lf 128108608413863) (lf 11879686285) (lf 11879686285)) (node (lf 828762948696850582) (lf 136905641320661) (lf 828762948696850582) (lf 828762948696850582))) (node (node (lf 14161191059) (lf 14698504331) (lf 14161191059) (lf 14161191059)) (node (lf 100616656707719) (lf 118211661586583) (lf 100616656707719) (lf 100616656707719)) (node (lf 1450033) (lf 136904835915945) (lf 1450033) (lf 1450033)) (node (lf 16711622825) (lf 7785513052) (lf 16711622825) (lf 16711622825)))) (node (node (node (lf 11208417415) (lf 12685107373) (lf 3227941) (lf 11208417415)) (node (lf 14429905047) (lf 1712209) (lf 14429905047) (lf 14429905047)) (node (lf 15637749897) (lf 50583642456138) (lf 15637749897) (lf 15637749897)) (node (lf 133603213615283) (lf 62129655578704) (lf 133603213615283) (lf 133603213615283))) (node (node (lf 11476787339) (lf 6912925767) (lf 3211609) (lf 11476787339)) (node (lf 1270064574753816586) (lf 118211795902611) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 837765199746654346) (lf 121510666338508) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 16443187381) (lf 133605898215603) (lf 16443187381) (lf 16443187381))) (node (node (lf 14027202697) (lf 14564335817) (lf 1884262) (lf 14027202697)) (node (lf 160532187676712) (lf 14832836821) (lf 160532187676712) (lf 160532187676712)) (node (lf 15906218125) (lf 127558852591782) (lf 15906218125) (lf 15906218125)) (node (lf 3825655861) (lf 136355885252788) (lf 3825655861) (lf 3825655861))) (node (node (lf 12013756563) (lf 7315529805) (lf 12013756563) (lf 12013756563)) (node (lf 127005875364007) (lf 118211594469526) (lf 127005875364007) (lf 127005875364007)) (node (lf 11879702701) (lf 15906463915) (lf 11879702701) (lf 11879702701)) (node (lf 32989308665898) (lf 2040049) (lf 32989308665898) (lf 32989308665898))))) (node (node (node (node (lf 1138823) (lf 102816351084699) (lf 3227907) (lf 1138823)) (node (lf 14295408787) (lf 14832771277) (lf 14295408787) (lf 14295408787)) (node (lf 1035927981128999046) (lf 66526426882121) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1080961229026328744) (lf 129757540335786) (lf 1080961229026328744) (lf 1080961229026328744))) (node (node (lf 1384585) (lf 4026990640) (lf 3244331) (lf 1384585)) (node (lf 14563860617) (lf 7583965257) (lf 14563860617) (lf 14563860617)) (node (lf 1342097980676988938) (lf 120960977617050) (lf 1342097980676988938) (lf 1342097980676988938)) (node (lf 133603213598867) (lf 132507057856689) (lf 133603213598867) (lf 133603213598867))) (node (node (lf 7453250302387237781643) (lf 127007083520135) (lf 3309933) (lf 7453250302387237781643)) (node (lf 14698373275) (lf 120410953375891) (lf 14698373275) (lf 14698373275)) (node (lf 7315267629) (lf 23757373539) (lf 7315267629) (lf 7315267629)) (node (lf 30790016974870) (lf 2007157) (lf 30790016974870) (lf 30790016974870))) (node (node (lf 114361021612168) (lf 1663051) (lf 114361021612168) (lf 114361021612168)) (node (lf 1368103) (lf 47834326425623) (lf 1368103) (lf 1368103)) (node (lf 26391433494542) (lf 66527500754985) (lf 26391433494542) (lf 26391433494542)) (node (lf 8120639541) (lf 66527433523256) (lf 8120639541) (lf 8120639541)))) (node (node (node (lf 1105927) (lf 846779546229620890) (lf 3326211) (lf 1105927)) (node (lf 47832446984211) (lf 14832738445) (lf 47832446984211) (lf 47832446984211)) (node (lf 12416524455) (lf 14564384969) (lf 12416524455) (lf 12416524455)) (node (lf 63225878470707) (lf 7584194605) (lf 63225878470707) (lf 63225878470707))) (node (node (lf 5033287691) (lf 1679561) (lf 3178821) (lf 5033287691)) (node (lf 118759605059732) (lf 1728595) (lf 118759605059732) (lf 118759605059732)) (node (lf 102815948431499) (lf 6241869909) (lf 102815948431499) (lf 102815948431499)) (node (lf 7852171315) (lf 64329148555347) (lf 7852171315) (lf 7852171315))) (node (node (lf 1679501) (lf 1646665) (lf 3187075) (lf 1679501)) (node (lf 14832607381) (lf 1089988771796639890) (lf 14832607381) (lf 14832607381)) (node (lf 11611234445) (lf 1892455) (lf 11611234445) (lf 11611234445)) (node (lf 100617327796375) (lf 8121131093) (lf 100617327796375) (lf 100617327796375))) (node (node (lf 5570224147) (lf 14698520779) (lf 5570224147) (lf 5570224147)) (node (lf 100617059377319) (lf 47834259308566) (lf 100617059377319) (lf 100617059377319)) (node (lf 96768768688270) (lf 132506789404873) (lf 96768768688270) (lf 96768768688270)) (node (lf 136901614297257) (lf 16712016057) (lf 136901614297257) (lf 136901614297257)))) (node (node (node (lf 10134610055) (lf 4094124085) (lf 3244315) (lf 10134610055)) (node (lf 14429642899) (lf 5369315342) (lf 14429642899) (lf 14429642899)) (node (lf 11879653513) (lf 1794139) (lf 11879653513) (lf 11879653513)) (node (lf 100617462112403) (lf 15906480301) (lf 100617462112403) (lf 100617462112403))) (node (node (lf 11476770955) (lf 1630279) (lf 3162443) (lf 11476770955)) (node (lf 1269787) (lf 12470512451469814947858) (lf 1269787) (lf 1269787)) (node (lf 12550791339) (lf 761933) (lf 12550791339) (lf 12550791339)) (node (lf 16443154611) (lf 63779392602162) (lf 16443154611) (lf 16443154611))) (node (node (lf 11745222795) (lf 14564270279) (lf 1523770) (lf 11745222795)) (node (lf 120958896783500) (lf 14564368595) (lf 120958896783500) (lf 120958896783500)) (node (lf 15906250925) (lf 127008828350631) (lf 15906250925) (lf 15906250925)) (node (lf 101167352037526) (lf 136905641320629) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 10403111059) (lf 119860459298954) (lf 10403111059) (lf 10403111059)) (node (lf 127005875314855) (lf 118761685926086) (lf 127005875314855) (lf 127005875314855)) (node (lf 3288719405) (lf 1080992019110232232) (lf 3288719405) (lf 3288719405)) (node (lf 1116994424628740264) (lf 7785513020) (lf 1116994424628740264) (lf 1116994424628740264)))) (node (node (node (lf 13355901063) (lf 103916332548268) (lf 3260709) (lf 13355901063)) (node (lf 118209782145171) (lf 7583965261) (lf 118209782145171) (lf 118209782145171)) (node (lf 8560118009301034123400) (lf 50583642456090) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 133602810945683) (lf 62129655578672) (lf 133602810945683) (lf 133602810945683))) (node (node (lf 13624270987) (lf 5839052807) (lf 3318163) (lf 13624270987)) (node (lf 12550627475) (lf 133605361361107) (lf 12550627475) (lf 12550627475)) (node (lf 1417261) (lf 761945) (lf 1417261) (lf 1417261)) (node (lf 16443220149) (lf 134156727894226) (lf 16443220149) (lf 16443220149))) (node (node (lf 96766553849992) (lf 15638077641) (lf 1966192) (lf 96766553849992)) (node (lf 1417385) (lf 16443449557) (lf 1417385) (lf 1417385)) (node (lf 1433647) (lf 127008761233574) (lf 1433647) (lf 1433647)) (node (lf 66524279136309) (lf 2039929) (lf 66524279136309) (lf 66524279136309))) (node (node (lf 14161240211) (lf 14027432139) (lf 14161240211) (lf 14161240211)) (node (lf 127005338427527) (lf 1777753) (lf 127005338427527) (lf 127005338427527)) (node (lf 11879702697) (lf 15235375275) (lf 11879702697) (lf 11879702697)) (node (lf 32989308665882) (lf 2031856) (lf 32989308665882) (lf 32989308665882))))) (node (node (node (node (lf 1204359) (lf 103366643826858) (lf 3260675) (lf 1204359)) (node (lf 1482901) (lf 15906513101) (lf 1482901) (lf 1482901)) (node (lf 1384489) (lf 8120901705) (lf 1384489) (lf 1384489)) (node (lf 1466419) (lf 15168258218) (lf 1466419) (lf 1466419))) (node (node (lf 1646729) (lf 630857) (lf 3309867) (lf 1646729)) (node (lf 14563844233) (lf 16174948557) (lf 14563844233) (lf 14563844233)) (node (lf 1342104577746755594) (lf 120960977551514) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 837769598330101906) (lf 16175177905) (lf 837769598330101906) (lf 837769598330101906))) (node (node (lf 1155211) (lf 127008023044231) (lf 3285391) (lf 1155211)) (node (lf 120409073868939) (lf 133605092909203) (lf 120409073868939) (lf 120409073868939)) (node (lf 7315365933) (lf 23757471843) (lf 7315365933) (lf 7315365933)) (node (lf 30790016876566) (lf 8121131123) (lf 30790016876566) (lf 30790016876566))) (node (node (lf 114361021595784) (lf 6107537483) (lf 114361021595784) (lf 114361021595784)) (node (lf 30239724199943) (lf 48384350765126) (lf 30239724199943) (lf 30239724199943)) (node (lf 97318524477583) (lf 66528037642313) (lf 97318524477583) (lf 97318524477583)) (node (lf 8120639529) (lf 136905641238745) (lf 8120639529) (lf 8120639529)))) (node (node (node (lf 1543626759) (lf 102816283967642) (lf 3350935) (lf 1543626759)) (node (lf 47832446984199) (lf 15906480269) (lf 47832446984199) (lf 47832446984199)) (node (lf 11342766217) (lf 16711885015) (lf 11342766217) (lf 11342766217)) (node (lf 63225610002451) (lf 1639371844329504812) (lf 63225610002451) (lf 63225610002451))) (node (node (lf 2885902347) (lf 1745097) (lf 3195205) (lf 2885902347)) (node (lf 972878684649324680) (lf 63227757764691) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 12550774955) (lf 6241869901) (lf 12550774955) (lf 12550774955)) (node (lf 12416622771) (lf 63228563054643) (lf 12416622771) (lf 12416622771))) (node (node (lf 1171471) (lf 5973286983) (lf 3219847) (lf 1171471)) (node (lf 103364428988556) (lf 1089990970819895442) (lf 103364428988556) (lf 103364428988556)) (node (lf 15906218155) (lf 57181517660230) (lf 15906218155) (lf 15906218155)) (node (lf 101167352135846) (lf 8121131061) (lf 101167352135846) (lf 101167352135846))) (node (node (lf 10403094675) (lf 120410282221707) (lf 10403094675) (lf 10403094675)) (node (lf 96218610196615) (lf 119311441748167) (lf 96218610196615) (lf 96218610196615)) (node (lf 96768768655502) (lf 132506789404841) (lf 96768768655502) (lf 96768768655502)) (node (lf 16711622839) (lf 1121530463204868280) (lf 16711622839) (lf 16711622839)))) (node (node (node (lf 11208351879) (lf 499757) (lf 3277083) (lf 11208351879)) (node (lf 12282159239) (lf 5369282574) (lf 12282159239) (lf 12282159239)) (node (lf 15637815465) (lf 51133398278171) (lf 15637815465) (lf 15637815465)) (node (lf 133602945179827) (lf 131957301805228) (lf 133602945179827) (lf 133602945179827))) (node (node (lf 13624254603) (lf 5839069255) (lf 3162451) (lf 13624254603)) (node (lf 50031738707987) (lf 12470512453668838203410) (lf 50031738707987) (lf 50031738707987)) (node (lf 11745452171) (lf 14832853205) (lf 11745452171) (lf 11745452171)) (node (lf 12685090997) (lf 63228495937586) (lf 12685090997) (lf 12685090997))) (node (node (lf 11745222791) (lf 15638012103) (lf 1753174) (lf 11745222791)) (node (lf 990895282450497676) (lf 14832804051) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 12684992653) (lf 127558852821190) (lf 12684992653) (lf 12684992653)) (node (lf 100617260679318) (lf 134706483601589) (lf 100617260679318) (lf 100617260679318))) (node (node (lf 12013723795) (lf 1679437) (lf 12013723795) (lf 12013723795)) (node (lf 127004935774343) (lf 118761685926038) (lf 127004935774343) (lf 127004935774343)) (node (lf 7583703087) (lf 1117020816129196200) (lf 7583703087) (lf 7583703087)) (node (lf 1531963) (lf 7785381948) (lf 1531963) (lf 1531963)))) (node (node (node (lf 13356032135) (lf 499769) (lf 3309861) (lf 13356032135)) (node (lf 118209782145159) (lf 663625) (lf 118209782145159) (lf 118209782145159)) (node (lf 1400875) (lf 50583642390554) (lf 1400875) (lf 1400875)) (node (lf 102816619585683) (lf 62129655382064) (lf 102816619585683) (lf 102816619585683))) (node (node (lf 11476885643) (lf 6912794631) (lf 3342691) (lf 11476885643)) (node (lf 14698111123) (lf 120410819158163) (lf 14698111123) (lf 14698111123)) (node (lf 4094009387) (lf 761937) (lf 4094009387) (lf 4094009387)) (node (lf 16443154581) (lf 134156727894194) (lf 16443154581) (lf 16443154581))) (node (node (lf 114358739894408) (lf 15638143177) (lf 1982578) (lf 114358739894408)) (node (lf 1482921) (lf 16443482325) (lf 1482921) (lf 1482921)) (node (lf 26941189349415) (lf 1908841) (lf 26941189349415) (lf 26941189349415)) (node (lf 3825655849) (lf 66528306077753) (lf 3825655849) (lf 3825655849))) (node (node (lf 14161436819) (lf 14832738507) (lf 14161436819) (lf 14161436819)) (node (lf 127005875298439) (lf 5973401685) (lf 127005875298439) (lf 127005875298439)) (node (lf 16174686383) (lf 15839543498) (lf 16174686383) (lf 16174686383)) (node (lf 32989308600346) (lf 3162371) (lf 32989308600346) (lf 32989308600346))))) (node (node (node (node (lf 1204363) (lf 103366643826842) (lf 3285391) (lf 1204363)) (node (lf 1745045) (lf 14027432077) (lf 1745045) (lf 1745045)) (node (lf 7046897705) (lf 12691900403601495457864) (lf 7046897705) (lf 7046897705)) (node (lf 32439284441139) (lf 1941613) (lf 32439284441139) (lf 32439284441139))) (node (node (lf 1138699) (lf 696397) (lf 3277107) (lf 1138699)) (node (lf 101165137297544) (lf 16174948553) (lf 101165137297544) (lf 101165137297544)) (node (lf 102816082665643) (lf 120410617757850) (lf 102816082665643) (lf 102816082665643)) (node (lf 1089971177462849682) (lf 1085497268139327664) (lf 1089971177462849682) (lf 1089971177462849682))) (node (node (lf 11610988683) (lf 117661167575174) (lf 3309941) (lf 11610988683)) (node (lf 981886983751221386) (lf 133605361344659) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 11879686315) (lf 16309346531) (lf 11879686315) (lf 11879686315)) (node (lf 30239925518358) (lf 66528306159701) (lf 30239925518358) (lf 30239925518358))) (node (node (lf 1204243) (lf 6107521035) (lf 1204243) (lf 1204243)) (node (lf 56628540203047) (lf 48384350765078) (lf 56628540203047) (lf 56628540203047)) (node (lf 96768768688294) (lf 13282196222757367775272) (lf 96768768688294) (lf 96768768688294)) (node (lf 12416639157) (lf 136905641238713) (lf 12416639157) (lf 12416639157)))) (node (node (node (lf 11208302727) (lf 1548349) (lf 3211543) (lf 11208302727)) (node (lf 1252030384766599174) (lf 8707854109071898132620) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 15637749927) (lf 16711885013) (lf 15637749927) (lf 15637749927)) (node (lf 11289920815357093109778) (lf 16175177933) (lf 11289920815357093109778) (lf 11289920815357093109778))) (node (node (lf 5033385995) (lf 1745101) (lf 3293509) (lf 5033385995)) (node (lf 118759605059720) (lf 63228026216531) (lf 118759605059720) (lf 118759605059720)) (node (lf 11611234443) (lf 761947) (lf 11611234443) (lf 11611234443)) (node (lf 12685058227) (lf 63779392733266) (lf 12685058227) (lf 12685058227))) (node (node (lf 3154239499) (lf 7047159881) (lf 1425454) (lf 3154239499)) (node (lf 120956615032972) (lf 7852433491) (lf 120956615032972) (lf 120956615032972)) (node (lf 12685025453) (lf 56631426072614) (lf 12685025453) (lf 12685025453)) (node (lf 101167352135830) (lf 13724918087124272185396) (lf 101167352135830) (lf 101167352135830))) (node (node (lf 12013707411) (lf 13758980235) (lf 12013707411) (lf 12013707411)) (node (lf 127005338443943) (lf 119311441649815) (lf 127005338443943) (lf 127005338443943)) (node (lf 96218677297294) (lf 136904835915977) (lf 96218677297294) (lf 96218677297294)) (node (lf 16711622837) (lf 7852630109) (lf 16711622837) (lf 16711622837)))) (node (node (node (lf 13355835527) (lf 12685107381) (lf 3178789) (lf 13355835527)) (node (lf 14429642887) (lf 4966629390) (lf 14429642887) (lf 14429642887)) (node (lf 15637881001) (lf 50033349713947) (lf 15637881001) (lf 15637881001)) (node (lf 102816485367955) (lf 1974385) (lf 102816485367955) (lf 102816485367955))) (node (node (lf 10403045515) (lf 6912811079) (lf 3342675) (lf 10403045515)) (node (lf 1270046982567772170) (lf 133605092925651) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 12550758539) (lf 14832853197) (lf 12550758539) (lf 12550758539)) (node (lf 12416622741) (lf 134706483585203) (lf 12416622741) (lf 12416622741))) (node (node (lf 95667109314694) (lf 13490512009) (lf 1785946) (lf 95667109314694)) (node (lf 120958896734348) (lf 16443416787) (lf 120958896734348) (lf 120958896734348)) (node (lf 15906349229) (lf 127558852821158) (lf 15906349229) (lf 15906349229)) (node (lf 1515577) (lf 134706416484532) (lf 1515577) (lf 1515577))) (node (node (lf 14161207443) (lf 5436448843) (lf 14161207443) (lf 14161207443)) (node (lf 100617059360903) (lf 118761685827734) (lf 100617059360903) (lf 100617059360903)) (node (lf 7583703081) (lf 1117024664621220008) (lf 7583703081) (lf 7583703081)) (node (lf 33539064487963) (lf 7248511036) (lf 33539064487963) (lf 33539064487963)))) (node (node (node (lf 1122439) (lf 499761) (lf 3326245) (lf 1122439)) (node (lf 10134659209) (lf 7583965257) (lf 10134659209) (lf 10134659209)) (node (lf 32438747504683) (lf 120410684874907) (lf 32438747504683) (lf 32438747504683)) (node (lf 133603213631667) (lf 62129386946608) (lf 133603213631667) (lf 133603213631667))) (node (node (lf 13624369291) (lf 127008023060679) (lf 3309929) (lf 13624369291)) (node (lf 12550627467) (lf 133604958691475) (lf 12550627467) (lf 12550627467)) (node (lf 7315234859) (lf 6174736464) (lf 7315234859) (lf 7315234859)) (node (lf 1499191) (lf 134156727763122) (lf 1499191) (lf 1499191))) (node (node (lf 936845489046913160) (lf 15638012041) (lf 2031736) (lf 936845489046913160)) (node (lf 1482925) (lf 16443416725) (lf 1482925) (lf 1482925)) (node (lf 26391433527334) (lf 66528037642343) (lf 26391433527334) (lf 26391433527334)) (node (lf 8120639543) (lf 66528238960728) (lf 8120639543) (lf 8120639543))) (node (node (lf 7748434236364146507923) (lf 15906480331) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 819750800968704134) (lf 5973401673) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 16174686381) (lf 15839543466) (lf 16174686381) (lf 16174686381)) (node (lf 32438948806682) (lf 3187075) (lf 32438948806682) (lf 32438948806682))))))
set_option maxRecDepth 65536 in
private def p2554803 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8c2230c2a10521 0xd1c1aa446384b2 0x119e185823088cb 0xdda234c35f07bd) (w 0x39c0af446b821e 0x113c099845288db 0x11c604b82f688df 0x7020d1c1a30011)) (q (w 0x844111447383be 0x11de0dc83d888eb 0x11e6128825905ed 0x2f423dc0c10011) (w 0x8a42068430817b 0xc242334431883e 0x11f616082f288cf 0x106c0c78407084d))) (q (q (w 0x101e2158228831f 0x103606c840d083d 0xe0220dc2c305e9 0xd1c1bf441f8266) (w 0x11fe19b80ce884f 0xc24240c2b905e9 0x2440ce81ce8907 0x121e01f8380890b)) (q (w 0xc9a244c2850729 0xe402d448b8556 0x45c130448d8066 0x124622583fc891f) (w 0x117a1e3c3c707c1 0x38c1a74493878a 0xffc1fe8000892b 0xffe073834e87fb)))) (q (q (q (w 0xf424bc03f0709 0xe401d83848933 0x9861ae82608937 0x10d6215844b0869) (w 0xc9a219c44b0865 0xb64118449d8582 0xa0c23c82f5093f 0x128e13883268943)) (q (w 0x73c252c10b0201 0x124421544a783aa 0x752215c2290002 0x67c1064491833e) (w 0x10c621880d88953 0x11c2255c253048d 0xb741dd447188ce 0x12be15d8323095b))) (q (q (w 0xc8a0c7c18f01b1 0x73a258c32704fa 0xf141f044b38326 0x12de1978318896b) (w 0x99e13282670855 0x10a25cc32f0639 0x4dc25444bb808a 0x12fe1b68356897b)) (q (w 0x12fa260c01f014d 0x3d6070839501ea 0xbca25fc1370345 0x6c17a44c38492) (w 0x130e26184c585e6 0x7e2263c2a10739 0x8e417244c98422 0x133615584b68997))))) (q (q (q (q (w 0x133e1b880f306ad 0x13461e981950779 0x91a269c2a1067d 0x13561aa8357003a) (w 0x11ae1aa846b06b5 0x8a21b9c10f06e5 0x6cc1ec442f885e 0x8a226bc3bb0782)) (q (w 0x3141934435886a 0x136611c8460818b 0xdfc1be804104e5 0x137603a800889b7) (w 0x120a26fc03f04e5 0x102400044838126 0x102e20580008813 0x2200c4010001))) (q (q (w 0x101400044038806 0x101620b80d88003 0x36220bc41901b1 0x10b411440d9883a) (w 0x106622584208453 0x8a2200c44d0801 0x11242014229889a 0x105e22484168807)) (q (w 0x1022000c4450001 0x10ec21744098876 0x102e214840a883b 0xe62210c03d090d) (w 0x3f40d243ef87de 0x2412282c88853 0xd8c218442d80fa 0xb54256442f86c2)))) (q (q (q (w 0xef416b83c08877 0x112603e82c8888b 0xd62225c2ab077d 0x5341ca444d81c6) (w 0x540044487870a 0x8ec11a8266895b 0x10fe20e843e8477 0x110e1c6841d0885)) (q (w 0xe2421844e1828a 0x5c17c438b8716 0xace21a82b28863 0xb3221ac3c507e1) (w 0x138e17b82f300ee 0xc6a1c6c4410719 0xd1c1be44418556 0x139e04c82f689cb))) (q (q (w 0x102a274c23f06b1 0xa54148802b001a 0xba403582b5086e 0x9ac1be42b585ca) (w 0xb0c23d4437871e 0x9a223dc321064a 0xae14a82910056 0x46a134c28100b9)) (q (w 0x9541ab411b8046 0x9f426d44eb86b6 0x69a276c34709ca 0x13be1068209035e) (w 0x13c609b80bf0411 0xb2a279c08100fd 0x11d227ac32500f6 0xb220bbc17703ca)))))) (q (q (q (q (q (w 0xe6227bc273000e 0x73214dc29b0712 0xcd411844f9833e 0x108c09144fb866e) (w 0x10cc2034123882e 0x10fc1b3402b8056 0xd5400e80fe86cf 0x6b40d4442386ae)) (q (w 0xcfa219c1d503a6 0x8c217ec33105fa 0x118a21fc311061e 0xc82231c2d90506) (w 0x6740ea44f589ea 0x6ee0dd83d689fb 0x7c427fc023015d 0x140e13183828a03))) (q (q (w 0xf02282c2af0995 0x11241de4507858e 0x53409c44498776 0x142e27d83248a13) (w 0xfd2041c08300fd 0x111c1e7450d878a 0xf0c1df43cf883a 0x111e16982cc877f)) (q (w 0x143e1aa825d08d5 0xdda288c10901fd 0xe2a12ec25d022a 0x11aa1c5c3cd0796) (w 0x37c1ca446b868e 0x1dc004451387b2 0x4cc10640778032 0x145e1a383848a2b)))) (q (q (q (w 0x5f428cc13502d5 0x594288451b80a6 0xb4c1dd4165802a 0x1540b642db85b6) (w 0xb6e1a382da8a23 0x1476069806d01ad 0x121e2728347090d 0x147e0cc83d30779)) (q (w 0x148610480790409 0x148e179807705ed 0x149611882d90645 0x692223c44705ed) (w 0x149e1e083bb0366 0xbe417a82530491 0x1492295c2c30a53 0x3e40e945258962))) (q (q (w 0xd6c08780fe8a5b 0x14241be452f86aa 0x10642024509870a 0x14c60c581c08833) (w 0xe520aec15d03f1 0x5c1ad453382ae 0x8fc2924535802a 0xc92292c2f905ea)) (q (w 0x31606282cb05aa 0x7e229bc2d50595 0xe120c3c1870426 0xdfa109c37f04fe) (w 0xa84149427f8722 0xe1418f84de8723 0x82226fc2030426 0x14ce109837f0a66))))) (q (q (q (q (w 0x137e1de83bb09be 0x14e61c2826308c1 0x5ac0b380370959 0x14ee1048521095b) (w 0x54c1bf453d824e 0xef422284768a7f 0x150e27582468a83 0xd5a2a2c34706b5)) (q (w 0x42c0b34547868e 0xb5416445498222 0x153616285288a97 0x1442225c3c30895) (w 0x4c400480e101da 0x14c00440ed824e 0x3b40b5812780aa 0x4c00c816c81db))) (q (q (w 0x14460a680e08263 0x14f60ab81530a79 0x153e1bf804106f9 0x8c22a8c0250151) (w 0x30c19142a7854e 0x138c00282488aa7 0xcbc22b4555859a 0xd1c16d84d68aaf)) (q (w 0x694003850885b7 0x3842acc0f301de 0xeec1e083d3097e 0x83c06a455b868e) (w 0xdb42ac83568abb 0x121c0a684bf01c2 0x15661a384e5070a 0x45c08c82db0159)))) (q (q (q (w 0x38409c80ef06ae 0x135a16dc041068e 0x91c2928273045e 0x36c094842304aa) (w 0x1e4037807505b6 0x1403e819b0342 0x74a16dc041068e 0x10b426b4117822e)) (q (w 0x104216c273045e 0x2cc06a455f868e 0x3840a5814903fe 0xf5416f81a5022e) (w 0x8c421d82bb0776 0x6c26a855f04d6 0x241228243003a 0x4741a3845305b6))) (q (q (w 0x8c20a5c1850082 0x10b41a3826b095e 0x52c0d182030486 0xb220a5c041068e) (w 0x22101c247000a 0x80a16dc245058a 0x22216c23104d6 0x8ac12184db058e)) (q (w 0xf0422282db085a 0xd1c1bc80410296 0xb1c13880088297 0x135c27bc4f7095f) (w 0x84c116823f0486 0x91a2afc3470296 0x1403c80750a4a 0x36c13f83768a4b))))))) (q (q (q (q (q (q (w 0x2412280f509aa 0xaec1dd83d50a4a 0x8c4222837f04e2 0xd1c0a582130abe) (w 0xb7c2ae83f28a4b 0x91c15b83bb0786 0x9cc0018035007e 0x157c118843b0a4a)) (q (w 0x52c1bf8213070e 0xf542ac414b868e 0x8bc22282b70776 0x15040e74273868e) (w 0x3741bb8423032a 0x3cc08b83568a4b 0xf6407083bd034a 0xe3c26b82f10a4a))) (q (q (w 0x4dc12382730462 0x5340018007026a 0xd1c0a5838509ca 0xb6c13984d6822f) (w 0x9160a58347048a 0x80e1a3820309ad 0xe8c0cc816d0271 0x13940a6848701ea)) (q (w 0x11141178535070a 0x91c1a88203068e 0xd1c08b824509aa 0xf5407a41178296) (w 0x3d611782bb0776 0xa141bb811500bd 0x3d41188437051a 0x135412385350022)))) (q (q (q (w 0x52c1c284e5029a 0x91207ac117068e 0x45c07a849d007a 0x3d61a3814b070a) (w 0x45e0af817100bd 0x126c09a8033089e 0x9440a58385023a 0x3d427580e304ae)) (q (w 0xb1c26b414b868e 0x1dc03880ac8407 0x80c22484d708ee 0x95c275814b0012) (w 0x8b4129823f0486 0x121a038c34701ea 0x8ac12184f707f2 0x144207ac07107a2))) (q (q (w 0x135410984e506e2 0xb6c07a8231085a 0x1c41e983d1068e 0xd5c00e855a81eb) (w 0x13940a680e106e2 0x4e20a5c071068e 0xd5c00e80ef097e 0x1c41a380e106e2)) (q (w 0x740d0800881df 0x352101c3570846 0x916004807900de 0x1400d81d30349) (w 0x80c1a883e7048a 0x36c0a4812d0252 0x52c13e828101de 0xf4c1e882310426))))) (q (q (q (q (w 0x52e1a383c100e2 0x55c1f8832901a9 0x4a41bf838702b2 0x3561a380db0406) (w 0x3bc1bf83f90729 0x2403c806f01aa 0x52c115836f0486 0xf0c1e980f50782)) (q (w 0x2b206ac071068e 0xef40d681b107d2 0xfac0e940ef868e 0xef403e81a501eb) (w 0x52e1a384d50776 0x3840a5812d09bd 0x13541b8836901de 0x90c00e80110036))) (q (q (w 0xef416d807d0012 0x1c41a380d50776 0x116c11985388023 0xd1c008812f04fe) (w 0x12fc2648452803b 0x153c1ca8213023a 0xd1c0c2801d07f2 0x7603880110006)) (q (w 0x1224084810d00bd 0xce0a6803301c2 0x84c118823f09ed 0xf040088003070a) (w 0x3561a3801d088a 0x104272849b0065 0x4bc070837106ae 0xef41e9801101aa)))) (q (q (q (w 0xfe41a38071003a 0xdac118401180e2 0x8ac243401d871e 0xf4c019c01d06ee) (w 0x3840ca83bd088a 0x4d409784e50a5e 0xd6c08780030082 0x1c60088465068e)) (q (w 0x4e403e80fb0011 0xf4c28f83bb077a 0x2407d813881ab 0xeec1de807d0332) (w 0x3bc1ea803281df 0x5341bc80e101aa 0x11941a3835b021e 0x45a019c0710022))) (q (q (w 0xdac118827b0502 0x45c28780ac822f 0x113c2978535001e 0x139408e80e308ca) (w 0x1dc0e781bd0066 0x6cc0dc83d509ae 0x1c406f80d501de 0x3e1a3801106b6)) (q (w 0x3ec25784b708ad 0xf5426b82ab001e 0xd6c06f80d501de 0x98c0388011068e) (w 0x14ba007c03309ca 0xf6400283e7039e 0x4a416b83b70592 0x1194087800f01c2)))))) (q (q (q (q (q (w 0xd1c008835b00ee 0x10a4004407780e2 0x1da077c07d01ab 0xf94118826b0a46) (w 0xef422283d906de 0xcc272807101de 0x43c00780e1025a 0x44232834706b6)) (q (w 0x140d0852e8067 0xf0203bc35b01aa 0x4a409680770066 0x43c038800f01c2) (w 0x44232834706b6 0x3e429e81a4801f 0x126c02f403381be 0x1c61a3801100ee))) (q (q (w 0x67c297853500bd 0xf641de803300e2 0xddc116825b04be 0x44232835b021e) (w 0xe540ac815301be 0xd1c007837f0426 0xe1413184b68067 0xeec15d84570556)) (q (w 0x11941b7823107a2 0xd1c00782130022 0x4423283a10066 0xce1a3800f06fe) (w 0x74070819b0889 0x11941ad810f04fe 0xd1c007837f0022 0xf44235401d8066)))) (q (q (q (w 0xdbc118405f845a 0x1f41dd805f09ae 0x3c109801108ca 0xce00e8033068e) (w 0x1114118836f0a25 0x84c00e8033077a 0x44232800f06fe 0xfc063400f868e)) (q (w 0x7601c81668023 0x74c0e680750351 0x8404b80ae8067 0x7600e816c8043) (w 0xd9a007c00f08b9 0x214058405f846a 0x1de21f807183de 0x17a03ec2dd0375))) (q (q (w 0x4c218405f8472 0x3be07b843281ab 0xbda087c1af039d 0xf425641178492) (w 0x53609481668297 0xdfc1be80410271 0xdfc10983948273 0x66e2a1835a82cf)) (q (w 0x73a0d2c1330a75 0x64407041ad8132 0x6ee16b83d68373 0x131207dc0fb0691) (w 0x30c19241bd8582 0x1004207808e8407 0x9160be816a8487 0x6e212fc3490a65))))) (q (q (q (q (w 0x9ce10682090432 0x81213fc05502dd 0x640e74281833e 0x73a15dc19f09f2) (w 0x6600c80f10372 0xbd417c8253093d 0x67c0c883d684a7 0xb6e29f816685af)) (q (w 0xd5e18d844b07e9 0x73215ac2390569 0xa94118435b8326 0x94412c847c86cf) (w 0xdfc1d282da84b3 0xa36146839486d3 0x344066804b0671 0x174089818286df))) (q (q (w 0xccc217411380c2 0x3f404a81d286ef 0xe861d4803286f3 0x3320c3c11d030d) (w 0x126c28c43a5808a 0xe3620b838c876f 0xb261e084450591 0x57a182c305067d)) (q (w 0xd1c0cd411f823e 0x8a421c83068777 0x51c0a983808453 0xa9615282a6860f) (w 0x73400e813109b9 0x2b200ec0f90a5a 0x6d40e640ad804a 0x8dc1a64131835e)))) (q (q (q (w 0xa9e0758032846f 0xe021dec23306b1 0x8e41ff43938726 0x9fe099827e8787) (w 0x8321c9c12d0725 0xb7416b43d1826e 0xf4e19783f485bb 0x131a1eac0e702c5)) (q (w 0x6140fd43d782ea 0xf96079803287b3 0xfc41fa827909c1 0xfae02580ce87cf) (w 0x46147851d0021 0xfc619a8087019d 0x13fa1ffc085014d 0x6540d6440183d2))) (q (q (w 0x21405541ad83ce 0x105e022805c881f 0x7ea008c01101a5 0x104c05b44298316) (w 0xd041a740b78806 0xa7614e83048807 0xc160ef830107c5 0x104e10c821701c1)) (q (w 0xc3e18780870155 0x10b60c582af0769 0x55610d8155019d 0x5760c5815d0a61) (w 0x90a215c2ad0855 0x90e17482e500d6 0xf820a3c14701c1 0x4c401944318602)))))))) (q (q (q (q (q (q (q (w 0x4c600984908067 0x27604d809d0011 0x134a1f2c0dd07c9 0xa841af846907de) (w 0x6c17784aa886f 0x10e604884b285df 0xa32222c35f073d 0x6d4087415982b2)) (q (w 0x35400b8446821f 0x111e0ab8166851b 0x1432224c19d0011 0x374153444b8652) (w 0xc861608320854f 0x40220dc09b0835 0x5d40af4101821a 0x67404d84a6821b))) (q (q (w 0x121425284fc88cb 0x2fc25e446b8122 0x13c400444778012 0x81a23ec207033a) (w 0xd2424b44878892 0x2040534489807a 0xc0417a8454892f 0x674106449b85f6)) (q (w 0x6c41d2419d8266 0x220d8c1a9035e 0x1104294420d8176 0x11060d08506874b) (w 0xb3411682d3022d 0x9160298244822f 0x22169c4650011 0x67c28a419d833a)))) (q (q (q (w 0x45e08b8528893f 0xda609a8369076d 0x82402080070189 0x1ec1e04041890e) (w 0xb6426140c580f2 0x121e1808454876f 0x115c22c850508b9 0x124c10883d2894b)) (q (w 0x12b622b845d08a6 0x129622a83010949 0x12b208bc099022d 0x45e252811708ca) (w 0x11da106c0bf0419 0x5cc08f446588d6 0xa74121844301d2 0xfdc1e582790472))) (q (q (w 0x155c19f821107a6 0x114c22b8301004e 0x11641cb81bf08aa 0x9e619783a4823f) (w 0x3a411e840306f9 0xa7418c826704c6 0xf2c1c385290556 0x9e41e983f7016a)) (q (w 0x114c22b85570422 0xfec004811f0132 0xc04265411f88b2 0xaac162827988aa) (w 0x684048808100fe 0x113c22c8465023e 0x83408f43a5822e 0x75c1df83e0823f))))) (q (q (q (q (w 0x74408080a6877f 0x1b403d849b077e 0x113c08f807900e6 0x112a036c117074a) (w 0xb2c0208553041e 0x406136850a8083 0x9ca08bc30b08ce 0x45c20080e10256)) (q (w 0x45e04c84a70322 0xfc408b804108b9 0x129a020c009008a 0xeac1f041178132) (w 0x3a40b1834f0442 0xba41728243001a 0x9e01383010472 0x1174013811708a9))) (q (q (w 0x6fc00480410362 0x9e036844f08b2 0xe1c221813b0271 0x14341f983310666) (w 0x124c1ef821106c2 0x1061808453072e 0x1174020852b08a9 0xd24013809108d6)) (q (w 0x9e036845907f6 0x128c15582c104f1 0x244279404188b2 0x10400482c70342) (w 0x1b405e806d004e 0x10621d8338804f 0x9c28d819d0959 0xdd41d3406d87f6)))) (q (q (q (w 0x33c19c822b0506 0xdbc10d804902ae 0x73c15f80eb03ce 0x127c0d0807f03aa) (w 0x24048808100da 0xfec013817d0a36 0x3a60a5800880db 0xcfc25c8277085d)) (q (w 0xf841f183cd0796 0x115c070813b065e 0x73c07581d703ce 0x1cc03d849b03aa) (w 0x11640be80e900f2 0xfec013806d0166 0x184012836680db 0x114029848d07e2))) (q (q (w 0x674039c17d048a 0x3a61fd802700da 0x14341f9813f06ed 0x84426481e3055a) (w 0x124c21883df0766 0x3ac294845481d7 0x204048807f030a 0x1cc004845308ba)) (q (w 0x116407483fb004e 0x132c22a40e980da 0x2407482ab0586 0xfec013845900e6) (w 0x106c24340e980da 0x1cc00480e905f6 0x3a6013806d07f6 0x3a416381a100fd)))))) (q (q (q (q (q (w 0x1cc00480910102 0x2f4036802707f6 0xac4215402780da 0x1ce002828c80db) (w 0x3a600b801305ed 0xce2075c3d906ad 0x10208bc22b045a 0x10627683470512)) (q (w 0x50c1a683dd08e9 0xa741338443047a 0x12dc05a83cb07ee 0x117c22c80eb07a6) (w 0xdf41a0811f8422 0xce413a828904fa 0x10426182ab05aa 0xfe408b83970652))) (q (q (w 0xa741c5414388ae 0xfdc1fa845b02ee 0x50c194845f0422 0xf3c12782368297) (w 0xd0408e81f90356 0xf4c168837d0702 0x994144821109a6 0xce422c845b04c6)) (q (w 0xca415582d50632 0x10408b84c307b6 0x115c0a581430752 0xa74159811e8287) (w 0x3ac1e980b50796 0xd0417082110752 0x2d622f839706fa 0x1164075c43708b5)))) (q (q (q (w 0xbec194845f016a 0x115c13e828904ea 0x1040a182d90672 0x11c205ac143061a) (w 0x5f40b6411f8482 0x20404980a88287 0x5b6150845a8297 0x114a0bbc1750445)) (q (w 0xb541db40b5816a 0xa2413e841e8323 0x6740c88338833b 0x6ae05a81170082) (w 0x6c6111817100c1 0x3840d881d70041 0x3a4103820f042e 0xee418d80090166))) (q (q (w 0xca426182ab058a 0x57c07384588043 0xf8c1ae83a702e2 0xbec228845f03be) (w 0xdf408e81370042 0xa2c13e83930702 0x64419c82830512 0x6ac2278117016a)) (q (w 0x382010c3fb0082 0x27424880f1035a 0xe4c1c0813705a6 0x64419c828904fa) (w 0x6ac0108041022e 0x3a40894021816a 0x4dc26182c50012 0xfe41c98381061a))))) (q (q (q (q (w 0xa0c01080b5033a 0xce413e828b0512 0x115c08b80410322 0x130c0c885548043) (w 0x4c03940418042 0x1ce02280ce8027 0x27614a80e30779 0x120205ac1790299)) (q (w 0x6cc0dd409b8136 0x9ca078c1cf05ea 0x7a408d414d8186 0xfb208dc0f306da) (w 0xc0419f40f181e2 0x2a4231806482bf 0x67614283808323 0x12c06780a500c9))) (q (q (w 0x6b6157831a8357 0x7f20d8c1e7039d 0x136a0a2c145027e 0xd520d9c37d04f6) (w 0x3ea0ddc4d504a2 0x18a07dc27f0332 0x33a0ccc055003e 0x37c0c141d18102)) (q (w 0x9ac101418381ba 0x80e11c82e883af 0x5ba116c21107ed 0x474264423780a6) (w 0x7fe0c581fe847b 0x47a121c27b04d1 0x2ec066411f8456 0x9a604a8448848b)))) (q (q (q (w 0xe020cec27b0339 0x2fc039426d84de 0xbbc1ac825e84eb 0xb5c1f6427787da) (w 0x9e60e480870142 0x9e4139837104bd 0xdc1fc819f04ea 0x464058425f84d2)) (q (w 0x82406583e904e6 0x82412f807d04ee 0x72c0e4819f006e 0x14ca03ec3f904d2) (w 0xbbc1ac83490912 0xb5c16f82748197 0x16a104c26905ba 0x9cc0228119022a))) (q (q (w 0x1f603e8269017e 0x67c03e80cb07d9 0xfe413481cb0392 0x1f613481370412) (w 0x312065c1950361 0x2cc06740c5868e 0x6561a883728233 0x4c203ec07d03a5)) (q (w 0x1f40e64131802a 0x6c60f3843880fb 0x5aa08dc1810235 0xf6c01341338266) (w 0x5ae0ef8450804f 0x35a0cac2550329 0x342018c0c70062 0x1264063415582aa))))))) (q (q (q (q (q (q (w 0x82601b80c68393 0x125a12ac16b08bd 0x119c0a5425f8126 0x1fe049807e84d3) (w 0xc9a018c03101a1 0xe12139c3250a6e 0x8da13bc37d0a22 0x5ec0704237826a)) (q (w 0x1524053417982f2 0x145403a806f0402 0x4cc02a80ed041a 0x5e40d281790046) (w 0x3ec16d407581ba 0x5f40bc82050012 0x11bc0d284f10a42 0x912053c1f502b6))) (q (q (w 0x104c05340ed8102 0x6dc054407580ea 0xec14740a7815e 0x1e403780ce81f7) (w 0x5d41ce406f8352 0x5460a8805c8267 0x820bdc1ed06f1 0x142a641a5893a)) (q (w 0x806197831a836f 0x57a102c2c101a9 0x111422c4245865e 0x9e622d845f02ea) (w 0xffa077c00501dd 0x254077427b83ce 0x9fe223837e81df 0x9a145c1ed039d)))) (q (q (q (w 0xd62146c0f701f2 0xeca084c1150212 0x62c2868429062a 0x151422e4115878a) (w 0xa4419e831c853b 0xcac1968406855b 0xafe1c3822c8567 0xd041d683c108b9)) (q (w 0x6dc22e42c78556 0xe7c11083e2836f 0xa4a14fc365053e 0x14c25d423b8476) (w 0xb2e213845c8527 0x6a2160c2c108b9 0xd1c22e41a98752 0x68e0d1845c85a7))) (q (q (w 0xb320d3c3a9034d 0xadc22e42cd8752 0xb16162845c856f 0x11720cfc19f08b9) (w 0x127422e41a18342 0xb661d4834885af 0x117216dc4bd08b9 0xea427142dd8922)) (q (w 0xbbe1d484f485bf 0x117218ac3a90865 0xaec22e41bd837a 0xa06140845c8577) (w 0x117218cc52708b9 0x134422e425984b2 0xb26164845c8637 0xca18ec51708b9))))) (q (q (q (q (w 0xea41f240338752 0xa9e1d482a6864b 0x4a195c44108b9 0x8422e40138752) (w 0xc86190845c8043 0x3c2196c4a908b9 0x151c22e40f18752 0xd1e1d484ee8663)) (q (w 0x9ca098c13108b9 0x69422e42738752 0x1be1d4806e834b 0x3ba062c0c508b9) (w 0x81422e40ef8752 0xd261dd845c840b 0x2b2065c0cb08b9 0x62c0e140ad8622))) (q (q (w 0xd36052805c8623 0x7ca10dc14f0435 0x12403241f3836a 0x4fc092435182fe) (w 0x117c18082e686ab 0xfc06742e788aa 0x72c1644035806a 0x72e1668020807f)) (q (w 0xbba164c22f066e 0xa52135c22f04d6 0x79c070423b8476 0xaec0f480e083cf) (w 0xa0410b8219041a 0x4b400c800883d3 0xae40414019826e 0xce416a82528107)))) (q (q (q (w 0x84e10982308503 0xae6028804f07f9 0x94a15dc35b0741 0xaf411842538126) (w 0xaf627d832304d6 0x68604881a10515 0xcb2145c2c500fd 0x72c2a541e983d2)) (q (w 0xb1616083228397 0x50a177c01f0485 0x12540b7414380aa 0x4d609a83690682) (w 0xcb60fc802d03f5 0xd5e0bc80850199 0x2218cc2d30631 0x49c0308199008a))) (q (q (w 0x95425a82b4824f 0x49a0ccc301048a 0xcec0d64127854a 0xa5e11c8296848b) (w 0x8a21adc52d089d 0xcbc21a424f849e 0xd861078428865f 0x29e04b801f014d)) (q (w 0x1302093c17d024d 0xa1c02d4365812e 0xbbc233436780c6 0x81610281bd0642) (w 0x6f4102830b09f5 0x81608f84fa837b 0xc1ac82d90a11 0x35418f8017002a)))))) (q (q (q (q (q (w 0x17402a80c3037a 0x5e00f84670096 0xa3c00b83a304b9 0xc3410280d5063e) (w 0x119c025805d00ca 0x75c10d4017803e 0x5c23f80d3010a 0x814233804b00ca)) (q (w 0x53c0704017803e 0x53e03280d30222 0x8c40708241091d 0x1720dec04b0092) (w 0x21c0de81d781d2 0x5c05380a9015e 0x75a00bc097003e 0x21c0de41d7803e))) (q (q (w 0x7c05380af0152 0x35a0dec1d7012e 0x21413d836503e6 0x25c1a8818101c2) (w 0x12c00f8065061a 0x74a0c0c1bd08ce 0xc09880c7029e 0x1940c18015000a)) (q (w 0xe025805d00aa 0x116200ac04d07a9 0x114400a80c7801e 0x4c16481810006) (w 0x25c00b800501aa 0x154227806502e2 0x119c025801f00ba 0x51c0ce4003837a)))) (q (q (q (w 0xd9c05380af0222 0x21c074811f0462 0xc00f80970152 0xa9418683fa800b) (w 0xe00180050612 0xdac274400588f6 0x5c40b283d508b2 0x174032844f009a)) (q (w 0x2402282a5024e 0x4e0df80250006 0xa541cf823304c1 0x174032804d02e2) (w 0x58c2268458802b 0x8f4021401787aa 0x1140ba8017009a 0x7e41078356802f))) (q (q (w 0x113c149811d091a 0x5412d8251002e 0x62c009845b0542 0xc004804508a6) (w 0xc1c0324013804a 0x9ec200847901c2 0xcd400984510132 0x94022833708ce)) (q (w 0x30400281a509f6 0x1542009c0030012 0x24c04084fb08ce 0x1419b8013002b) (w 0x34c042821a800b 0x52009c04500e6 0x6bc0aa4015866e 0xb0c03f801501a2))))) (q (q (q (q (w 0xc13880090102 0x160018005017a 0x56214821d0621 0xa0c14381d10599) (w 0x1cc0044017845e 0x8c4140809b010e 0x15604c8003002e 0x1fe22f85570a19)) (q (w 0xb3411782a907f2 0x844007805500f6 0xc124800508a6 0x1ba02ac2ed04a2) (w 0xd4c0ea83150326 0xa1c142800f0366 0x15417a84a108ce 0xc12480050132))) (q (q (w 0x454007405584a2 0xc124830d08be 0xf141d9406f84a2 0xbd400782ab0316) (w 0xc641088114812f 0x114c04b809305e2 0x25e228800508ae 0x26e14283f90551)) (q (w 0x4c01c809f00b5 0xaa4141819d00e6 0x24022842107f2 0x25c22f809b0126) (w 0x154228821100de 0x924229800508ae 0xb3204dc2510006 0x8bc00bc01700f6)))) (q (q (q (w 0xbd400783f90552 0x92404b845f0136 0x84403782510006 0x1422b805508a2) (w 0x10dc063405588a6 0xc3422f82fb08b6 0xc2415282f9002e 0x5c402d401788ce)) (q (w 0x77c10782090446 0x2842288031019e 0x5c05180990126 0xc3422f8055000a) (w 0x5e233828708c6 0x52037c2b705e5 0xbcc04482d50232 0x56043806f05ee))) (q (q (w 0x1142738451054a 0x5e402c807080df 0x5a4165810280b3 0xaa40678285007a) (w 0x16c0118025013e 0x166022805300b2 0xcfc1c482d1049d 0xf5c1e98175073e)) (q (w 0x164227845b0aae 0xb841fd83db0422 0x1bc27384570532 0xbdc22980030012) (w 0x5c17981cb05be 0xc7202cc00500aa 0x5402c405b807a 0x114c0018009008a))))))))) (q (q (q (q (q (q (q (w 0x15400b84e708a2 0x5404982f6802b 0xb7a00ac055002e 0x136c115822f0492) (w 0xcbc1c382d90006 0x5e002845708be 0xe9c0be817f0271 0xf7c234835d08b6)) (q (w 0xb6400a801705f6 0x117c1978387078a 0x5e002845708b2 0x3aa02ac093036d) (w 0x117c137828f071e 0x11422c82fb08ce 0x174104801280b3 0x92412b806f80ca))) (q (q (w 0x8400a805905ee 0x1540048045000a 0x113a02cc0170006 0x5c40bc804d07aa) (w 0x21404f806500ba 0xaac1004071808a 0x28c261409788ae 0x82402e8025012e)) (q (w 0x114403880cf0166 0x2402280590132 0x8400a800308b2 0x5e00b8055000a) (w 0xbd4118807b07d5 0x15604980810906 0x1cc10d820900c1 0x114202cc0450062)))) (q (q (q (w 0x1ba038c09900e2 0x1c417b406f808a 0x11641048249019e 0x1bc0128045061a) (w 0x5c00280030012 0x60c02c4071802a 0xbdc081809f02de 0x4c01e824909ce)) (q (w 0x8c012807100c2 0xfe4186800500de 0x5c0018009008a 0x45c020403d802a) (w 0x5c1868005007a 0xbdc2a88248807b 0xc3401e80930102 0xe0200bc003002e))) (q (q (w 0x3340da80e10292 0xbd4055802300f6 0xf604080930296 0x117c020c2110a19) (w 0x9f4010803d061a 0x8c4229804b0512 0xf61948483000a 0xcba038c30b0aa1)) (q (w 0x98c1564073870e 0x8cc0628073051e 0x1ec22b845f05f2 0x154067830d0166) (w 0x1c4118803d0096 0x120c0498015000a 0xc5201ec081002e 0x139c0f680f1032a))))) (q (q (q (q (w 0x118202ac4510132 0xe041148263049a 0x4741c383890792 0x132411683d309a6) (w 0x154108850d0316 0x143422f83f908b6 0xf422b84530422 0xb8400280210652)) (q (w 0xc40da805880ab 0xbd416680870156 0x2400a80050132 0x16602a8003007a) (w 0x33c01880b306c1 0xbd404f806e8063 0x2400a8087059a 0x1402a8003007a))) (q (q (w 0x1402c84510062 0xf4004804508a6 0x16a018c0550006 0x11400b80cf006a) (w 0x154001803d0012 0xe418e40598062 0x5404f805d0076 0xf40048045002e)) (q (w 0xc602c80310006 0x8c0328111015d 0x55c07d806080b7 0x8c402d80e10436) (w 0x5401882f7047e 0xf40048045002e 0x21c04280550006 0x54c008403180b2)))) (q (q (q (w 0x8c01280e10462 0x34c104805d00c2 0x16404280870062 0xc004804500aa) (w 0x4601e8015000a 0x34c06b82090699 0xca402080208063 0x1422980150062)) (q (w 0x24022830d08be 0xc60088003007a 0x4e22580130355 0xec01c8209063a) (w 0x8c40028017002a 0xc3422f83090616 0x44001803d0012 0xa3a01cc031041e))) (q (q (w 0x4a01ac045006a 0x3c03980350192 0x83c01c805d014a 0x8c422f80450062) (w 0xc2c18684570012 0xc01e80110612 0x1600b8015000a 0x9412c803b082d)) (q (w 0x12c412984fb0012 0x30c16082c505ae 0x34a008c0050006 0x1405f80450042) (w 0x2ec040828a8027 0x1400180090346 0x5405f83d0802b 0x8840e04017800a)))))) (q (q (q (q (q (w 0x13422c80e707aa 0xa4c021831d089e 0x13341794025808a 0x119c118805d04a2) (w 0x94131826f0076 0x3840118017030a 0x115c0098219042e 0x114409b80450022)) (q (w 0x1400a80bf05b6 0x21c01082748027 0x5400280110026 0x21410b80cc8023) (w 0x11f40d3820a8027 0x3b400480bf0256 0xc06f80490432 0x115a00ac011000a))) (q (q (w 0x117c080826d00e6 0x44185830d08ce 0x4200bc005017e 0x1405f8007068e) (w 0x4404c84008023 0x4c00b801501c2 0x1409b8005017e 0x97c08881908023)) (q (w 0x4c06780e10046 0x2405d80930102 0x5400280030022 0x3840cb80828023) (w 0x2042a880230462 0x119c13480bb0126 0x44022804b0012 0xe0028003002a)))) (q (q (q (w 0x36419e814107ed 0xe2c20e83990736 0x57a002c3cb0536 0xf7c00282a307de) (w 0xc041f181e103b6 0x71c0c282c6800b 0x115a008c0e70786 0x4e22a84590a0a)) (q (w 0x99a00ac1ef081d 0xd7c002401785a2 0xd14205843c800b 0x7405a81e68043) (w 0x760be80f90236 0x57a012c4090849 0x89c19983c507ce 0x112c1914031844a))) (q (q (w 0xebc1d882ab03ee 0xa7a01ac0b3078a 0xe600184550606 0xcc414e801b01e9) (w 0x9dc138800901fa 0xb4c267832b0636 0xf60f582a68077 0x16001800508a9)) (q (w 0x140a020c3430769 0x56c07f4043870e 0x166094844e80ab 0x113a02dc0f7089d) (w 0x3e4227406582de 0x15e0ad805680df 0x108a029c053089d 0x56c089407182b6))))) (q (q (q (q (w 0x1ee0ad813880e7 0x113a041c15b0305 0x3bc2274087846e 0x25e146844e8127) (w 0x113a03ac075089d 0x50c2274099826a 0xf601e844e8137 0x115200ec01d089d)) (q (w 0x10b4169409f8006 0xafc1d340a18682 0xb3c0cc8299067a 0xc04265835d07c2) (w 0x88c04f8171060a 0x954108800508b6 0x6fc229845f08b2 0x8540b98222800b))) (q (q (w 0x19607180648147 0x29600a850101c1 0x4f409280690049 0x7040e28029001a) (w 0x39c1ea846d0a62 0x2c40408008801b 0x5d40068176804b 0x8b408e8042801b)) (q (w 0xabc2ab84c9096e 0x10e0c5809f08ae 0x564116832901a5 0x2cc1bf827f070e) (w 0x8442648429023a 0x29e16c84530316 0xff421e82b10081 0xaa020c40d080a)))) (q (q (q (w 0xcec17f822d0712 0x116c0b682fd056a 0x1164189809f0472 0xe040c383ce8057) (w 0x98c132838705fe 0x136411684d305fa 0x116c2ab816d07a6 0xac22b8211013e)) (q (w 0x29c1ed845908a6 0x1600283f9000a 0x23405c80010829 0x70c0fd832d0116) (w 0x29e18084b48057 0x2a6108815d08e9 0x23604680e5038d 0x117c04f81df014d))) (q (q (w 0x2be08580e08157 0x2ae00280ab001d 0x474229818b0991 0x2c605583f902ce) (w 0x7fc1da80b30915 0xd0408e837b0316 0x13403281c6816b 0x116c230839105c6)) (q (w 0xed405a838104c6 0x1961a084530316 0x8d4099838900d9 0xe4423082a1009e) (w 0xed41c0826308b6 0x114c0c580b5011a 0x115405880650682 0x2ac1fc83950006))))))) (q (q (q (q (q (q (w 0xc19b826a80cb 0x28422b406580ca 0x10e002809f0086 0x114a032c45300ca) (w 0x77409140438086 0x7ec015802d03b2 0xc4c04f82110992 0x23419680408057)) (q (w 0x2a410e81d903ba 0x114c0c5809f0056 0x14032813b0696 0x16002800f0086) (w 0xd22015c09d02c5 0xb6169803b007e 0x8e401fc0530131 0x84a020c09f08b2))) (q (q (w 0x38418780ad00b2 0x2404880810362 0xf416c81ed0082 0x1422883fb0126) (w 0x25402d81d2807b 0x68401f80088083 0x27c11c81ed0082 0xf4002845108b2)) (q (w 0xc9c22b403d87f6 0x8440fd80b3062e 0x2240c282eb0556 0x8e40f681d3039a) (w 0xf5a01fc263013e 0x4741a08383070e 0x27c11c810d069e 0x10c071803e8087)))) (q (q (q (w 0x116401e84d904c6 0x14228809f08a6 0x21c004403d87f6 0x1bc1ad80410122) (w 0x11440f6845b007a 0x115a01fc3fb000a 0x11406682af0182 0x240428185076a)) (q (w 0xe840e682bb0682 0x7b4001819b0066 0x14228817b013e 0x118c01b80728067) (w 0x21400a80cd01ae 0x73c0d480df021e 0xfec002845103da 0xbfc0364015808a))) (q (q (w 0x41c02f82eb05d2 0xf5c17e839f0712 0x11d40b1805102da 0x2400a808902ea) (w 0x14228817b07b6 0xcc071810d0242 0xfec22d809f007a 0x18200ac453007e)) (q (w 0x3340aa82830436 0x38403c82310092 0x15c18781cf015a 0x1c04880810362) (w 0xc940bd803f002a 0x11440f6845b007a 0x34a003c3fb000a 0x9bc187827f0672))))) (q (q (q (q (w 0x240e48047025e 0x6840708277005a 0xec16980f30636 0x1c0f680030692) (w 0x114422d803d02f6 0x26a003c3fb000a 0x117c0038027012e 0x1a00ac00508a2)) (q (w 0x142288015003a 0x87c01781fc802b 0x4840278161052e 0x1ac04784110002) (w 0x27c00282030996 0x117c01383010016 0x27c229800508a2 0x117a000c459002a))) (q (q (w 0xd0401a4005814e 0xe1c09d814500f6 0xc41f98557071a 0x78c0f284930a1a) (w 0x114c22f8397000a 0x29a002c007013e 0x117c04f8005043a 0xfe40008015001e)) (q (w 0x160fa8001800e 0x2003c12d0001 0x30c000400b826e 0x761058000802b) (w 0x2013c2070001 0x864000402d833e 0xc62428000805f 0x2019c2dd0001)))) (q (q (q (w 0x154c00040358a66 0xee0dc8000806f 0x201ec005016d 0x834000403f8826) (w 0x10e0a680008083 0x63a023c07d0001 0x141aa4049800a 0x14e03a8000800b)) (q (w 0x202bc1e90001 0x11f400040198032 0x1660f680468003 0x1609f84190009) (w 0x16e0c481d90381 0x14099833d07ed 0x58c10e81dd0052 0x340ba805b021a))) (q (q (w 0x116c228845901ce 0x5ac053400580a6 0xfe404f800d88be 0x441754005800a) (w 0x9c400583808023 0x7ac079804680b7 0x9c003803a808f 0x5408d803f0086)) (q (w 0x1c017801c804f 0xae41258406803b 0xbe00a8067057a 0x18c0a8810901c1) (w 0x7408280e08077 0x1dc23081a700be 0x9cc00f82630486 0xac026802f0012)))))) (q (q (q (q (w 0x14c04f800307b6 0x16c006835d002a 0xbf41eb83870712 0x14c0ba809f073e) (w 0x92c0c68016801b 0xebc1da82e50522 0xd641a08233048e 0x5e157805500e2)) (q (w 0x1cc25580450049 0x7600180530076 0x63401e85570359 0xc0dd8341076a) (w 0x9604f8457055e 0x36c0f880230039 0x115c001801701ba 0x13c0288025009a))) (q (q (w 0x27c1cf835d0056 0x11440b6800d02ea 0x29200bc05308b6 0x12c01d843f0036) (w 0x18c02e808302a2 0x11440128017003e 0xac028804f009a 0x5b4006839f06ba)) (q (w 0x5e029845b02ea 0x22c15982b90475 0xe4180815f078e 0x5c22f825505ce) (w 0x11440068457055e 0x14c22d809f0006 0x104000400d82da 0xfec023817b007e)))) (q (q (q (w 0x9140094001801a 0xc059801508ae 0x6401a400d813e 0xb640f680590062) (w 0x5b40068279000a 0x1fa000c00100a6 0x12d40b5821d004e 0x27c1fc845f0602)) (q (w 0x112c01b40058002 0x4c265821d0556 0xfe422f8301096a 0x1422c80010006) (w 0x8e40084001813e 0x22c010400380a6 0x14c00183c300a2 0x4341ea80290002))) (q (q (w 0x14c073809f02ea 0xc1fc845a8007 0x4007845908a2 0x1a405180488007) (w 0xd8c1e68473038a 0x95418083e307c2 0x1164073800308be 0x40298451001e)) (q (w 0x2540044003813e 0x32c05740058122 0x1c0028033039e 0x401680570016) (w 0x6 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2554803 : (runProg 5 (evenMask 217) (s2554803,get4 s2554803 0) p2554803).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H3 := by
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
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
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  intro h16 h31 h32 h48 h55 h59 h61 h62 h79 h95 h96 h97 h103 h112 h117 h123 h125 h126 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u15 := (R u48 (R u32 (R u16 Z787 16) 32) 48)
  have u14 := (R u48 (R u32 (R u16 Z793 16) 32) 48)
  have u12 := (R u48 (R u32 (R u16 Z796 16) 32) 48)
  have u8 := (R u48 (R u32 (R u16 Z797 16) 32) 48)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u53 := (R u117 Z2700 117)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have u72 := (R (R (R Z3897 u8 8) u15 15) u79 79)
  have u76 := (R (R (R Z3919 u12 12) u15 15) u79 79)
  have u78 := (R (R (R Z3940 u14 14) u15 15) u79 79)
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u39 := (R (R (R Z3969 u15 15) u79 79) u103 103)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have u47 := (R u63 (R u48 (R u39 Z2390 39) 48) 63)
  have u191 := (R (R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63) u64 64)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u167 := (R Z3684 u211 211)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2554803 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1478,Z3319,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u78 (R u76 Z486 76) 78),(R u98 Z1938 98),(R u78 (R u76 Z486 76) 78),(R u78 (R u76 Z486 76) 78)⟩,⟨(R Z966 u81 81),(R u48 Z2229 48),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R u72 Z1227 72),(R (R (R u117 Z2750 117) u119 119) u125 125),(R u72 Z1227 72),(R u72 Z1227 72)⟩⟩,⟨⟨(R u76 Z175 76),(R u32 (R u16 Z1623 16) 32),Z3517,(R u76 Z175 76)⟩,⟨(R u76 Z595 76),(R u48 (R u39 Z2019 39) 48),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1037,(R (R Z2323 u111 111) u125 125),Z1037,Z1037⟩,⟨Z1277,(R u128 Z2896 128),Z1277,Z1277⟩⟩,⟨⟨(R u65 Z239 65),Z1781,Z3813,(R u65 Z239 65)⟩,⟨(R u78 Z653 78),Z2102,(R u78 Z653 78),(R u78 Z653 78)⟩,⟨(R u18 Z1087 18),Z2488,(R u18 Z1087 18),(R u18 Z1087 18)⟩,⟨(R (R (R Z1363 u31 31) u59 59) u155 155),(R (R Z2964 u123 123) u125 125),(R (R (R Z1363 u31 31) u59 59) u155 155),(R (R (R Z1363 u31 31) u59 59) u155 155)⟩⟩,⟨⟨(R (R u72 Z403 72) u80 80),Z1850,(R (R u72 Z403 72) u80 80),(R (R u72 Z403 72) u80 80)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2170,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R (R (R Z1153 u31 31) u55 55) u151 151),Z2655,(R (R (R Z1153 u31 31) u55 55) u151 151),(R (R (R Z1153 u31 31) u55 55) u151 151)⟩,⟨Z1403,(R (R (R Z3094 u59 59) u64 64) u188 188),Z1403,Z1403⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R Z1497 u95 95) u125 125),Z3325,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z512,(R u98 Z1948 98),Z512,Z512⟩,⟨(R u82 Z997 82),(R u76 Z2253 76),(R u82 Z997 82),(R u82 Z997 82)⟩,⟨Z1239,(R u62 Z2767 62),Z1239,Z1239⟩⟩,⟨⟨(R u1 Z206 1),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3613,(R u1 Z206 1)⟩,⟨(R (R u76 Z613 76) u80 80),(R (R Z2058 u103 103) u112 112),(R (R u76 Z613 76) u80 80),(R (R u76 Z613 76) u80 80)⟩,⟨(R u117 Z1053 117),Z2329,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z1286 u81 81),Z2912,(R Z1286 u81 81),(R Z1286 u81 81)⟩⟩,⟨⟨(R u78 (R u72 Z287 72) 78),(R (R Z1795 u97 97) u103 103),Z3854,(R u78 (R u72 Z287 72) 78)⟩,⟨(R u78 Z707 78),(R Z2112 u97 97),(R u78 Z707 78),(R u78 Z707 78)⟩,⟨(R u82 Z1107 82),(R (R (R Z2538 u81 81) u97 97) u114 114),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨Z1370,(R u62 Z2971 62),Z1370,Z1370⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z1877 u33 33) u53 53),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z936,(R (R (R Z2195 u47 47) u59 59) u171 171),Z936,Z936⟩,⟨(R Z1178 u119 119),Z2678,(R Z1178 u119 119),(R Z1178 u119 119)⟩,⟨(R u76 Z1428 76),(R u128 Z3114 128),(R u76 Z1428 76),(R u76 Z1428 76)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u62 (R u32 Z1504 32) 62),Z3427,(R u65 Z118 65)⟩,⟨(R u76 Z541 76),(R (R (R (R u39 Z1979 39) u47 47) u55 55) u167 167),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u82 Z1007 82),(R u76 Z2269 76),(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨Z1262,(R u117 Z2783 117),Z1262,Z1262⟩⟩,⟨⟨(R u65 Z225 65),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3641,(R u65 Z225 65)⟩,⟨(R (R u76 Z617 76) u80 80),Z2080,(R (R u76 Z617 76) u80 80),(R (R u76 Z617 76) u80 80)⟩,⟨Z1063,(R u62 (R u48 Z2341 48) 62),Z1063,Z1063⟩,⟨(R u82 Z1322 82),(R (R (R Z2934 u59 59) u61 61) u185 185),(R u82 Z1322 82),(R u82 Z1322 82)⟩⟩,⟨⟨(R u39 Z319 39),(R u98 Z1826 98),(R (R Z3964 u15 15) u79 79),(R u39 Z319 39)⟩,⟨(R (R u78 Z720 78) u80 80),(R u34 Z2131 34),(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨(R u82 Z1114 82),Z2630,(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R Z1391 u123 123),Z2994,(R Z1391 u123 123),(R Z1391 u123 123)⟩⟩,⟨⟨(R u65 Z441 65),(R u117 Z1898 117),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z951,Z2211,Z951,Z951⟩,⟨Z1182,Z2682,Z1182,Z1182⟩,⟨(R u76 Z1440 76),(R (R (R u62 (R Z3198 u61 61) 62) u64 64) u190 190),(R u76 Z1440 76),(R u76 Z1440 76)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u78 Z1534 78),Z3491,(R u65 Z128 65)⟩,⟨(R u76 Z548 76),Z2011,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u82 Z1012 82),(R (R (R Z2297 u47 47) u61 61) u173 173),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨Z1268,(R (R (R Z2880 u55 55) u64 64) u184 184),Z1268,Z1268⟩⟩,⟨⟨(R u65 Z232 65),(R u39 Z1763 39),Z3726,(R u65 Z232 65)⟩,⟨(R (R Z640 u14 14) u15 15),Z2094,(R (R Z640 u14 14) u15 15),(R (R Z640 u14 14) u15 15)⟩,⟨(R Z1070 u81 81),(R (R Z2376 u112 112) u126 126),(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨(R u82 Z1329 82),Z2958,(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩,⟨⟨(R u72 Z398 72),(R u98 Z1836 98),(R (R Z3975 u15 15) u79 79),(R u72 Z398 72)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z2154 98),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u82 Z1121 82),(R (R Z2645 u119 119) u123 123),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R u32 Z1395 32),(R (R Z3017 u114 114) u126 126),(R u32 Z1395 32),(R u32 Z1395 32)⟩⟩,⟨⟨(R u65 Z449 65),(R u34 Z1917 34),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z961,(R (R Z2222 u111 111) u123 123),Z961,Z961⟩,⟨(R u72 Z1211 72),(R u117 Z2736 117),(R u72 Z1211 72),(R u72 Z1211 72)⟩,⟨(R (R (R Z1469 u31 31) u61 61) u157 157),(R u128 (R u127 Z3295 127) 128),(R (R (R Z1469 u31 31) u61 61) u157 157),(R (R (R Z1469 u31 31) u61 61) u157 157)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1490,Z3321,(R u65 Z24 65)⟩,⟨(R u76 Z489 76),(R u98 Z1942 98),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R Z967 u81 81),Z2231,(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R Z1230 u96 96),(R (R u117 Z2751 117) u125 125),(R Z1230 u96 96),(R Z1230 u96 96)⟩⟩,⟨⟨(R u76 (R u72 Z184 72) 76),(R (R (R u32 (R Z1628 u31 31) 32) u64 64) u160 160),Z3521,(R u76 (R u72 Z184 72) 76)⟩,⟨(R u76 Z600 76),(R u48 Z2028 48),(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R (R Z1046 u17 17) u53 53),(R (R Z2325 u111 111) u125 125),(R (R Z1046 u17 17) u53 53),(R (R Z1046 u17 17) u53 53)⟩,⟨Z1280,Z2898,Z1280,Z1280⟩⟩,⟨⟨Z244,Z1782,Z3816,Z244⟩,⟨(R u78 Z654 78),Z2103,(R u78 Z654 78),(R u78 Z654 78)⟩,⟨(R u18 Z1089 18),(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),(R u18 Z1089 18),(R u18 Z1089 18)⟩,⟨(R (R (R Z1364 u31 31) u59 59) u155 155),Z2965,(R (R (R Z1364 u31 31) u59 59) u155 155),(R (R (R Z1364 u31 31) u59 59) u155 155)⟩⟩,⟨⟨(R (R u72 Z404 72) u80 80),Z1852,(R (R u72 Z404 72) u80 80),(R (R u72 Z404 72) u80 80)⟩,⟨Z917,Z2185,Z917,Z917⟩,⟨(R (R (R Z1154 u31 31) u55 55) u151 151),Z2656,(R (R (R Z1154 u31 31) u55 55) u151 151),(R (R (R Z1154 u31 31) u55 55) u151 151)⟩,⟨(R u32 Z1407 32),(R (R (R Z3096 u59 59) u64 64) u188 188),(R u32 Z1407 32),(R u32 Z1407 32)⟩⟩⟩,⟨⟨⟨Z88,(R Z1498 u125 125),Z3327,Z88⟩,⟨Z528,(R u98 Z1949 98),Z528,Z528⟩,⟨(R u82 Z998 82),(R u76 Z2258 76),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z1248,(R u62 Z2768 62),Z1248,Z1248⟩⟩,⟨⟨(R u1 Z207 1),(R u98 Z1735 98),Z3632,(R u1 Z207 1)⟩,⟨(R (R u76 Z614 76) u80 80),Z2064,(R (R u76 Z614 76) u80 80),(R (R u76 Z614 76) u80 80)⟩,⟨Z1057,(R u48 Z2330 48),Z1057,Z1057⟩,⟨(R u18 Z1297 18),Z2920,(R u18 Z1297 18),(R u18 Z1297 18)⟩⟩,⟨⟨(R u78 (R u72 Z288 72) 78),Z1799,Z3866,(R u78 (R u72 Z288 72) 78)⟩,⟨(R u78 Z716 78),(R Z2114 u97 97),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨(R u82 Z1108 82),Z2594,(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z1381,(R u62 Z2977 62),Z1381,Z1381⟩⟩,⟨⟨(R u1 Z421 1),(R u117 Z1886 117),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z948,(R (R (R Z2196 u47 47) u59 59) u171 171),Z948,Z948⟩,⟨(R (R Z1179 u95 95) u119 119),Z2679,(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨Z1429,(R u128 Z3115 128),Z1429,Z1429⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u62 Z1507 62),Z3445,(R u65 Z125 65)⟩,⟨(R u76 Z542 76),(R (R (R (R u39 Z1982 39) u47 47) u55 55) u167 167),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u82 Z1008 82),Z2276,(R u82 Z1008 82),(R u82 Z1008 82)⟩,⟨Z1264,(R u117 Z2789 117),Z1264,Z1264⟩⟩,⟨⟨(R u65 Z226 65),Z1746,Z3661,(R u65 Z226 65)⟩,⟨Z618,(R Z2088 u33 33),Z618,Z618⟩,⟨(R u117 Z1064 117),(R u62 (R u48 Z2343 48) 62),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u82 Z1323 82),(R (R (R Z2935 u59 59) u61 61) u185 185),(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩,⟨⟨(R u72 Z329 72),(R u98 Z1827 98),(R (R Z3965 u15 15) u79 79),(R u72 Z329 72)⟩,⟨(R (R u78 Z721 78) u80 80),(R u98 Z2145 98),(R (R u78 Z721 78) u80 80),(R (R u78 Z721 78) u80 80)⟩,⟨(R u82 Z1115 82),Z2636,(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R (R Z1392 u95 95) u123 123),Z2995,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z1900 u97 97) u103 103),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z952,(R (R Z2217 u111 111) u123 123),Z952,Z952⟩,⟨(R u32 Z1184 32),(R Z2696 u114 114),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R Z1442 u96 96),(R (R (R u62 (R Z3199 u61 61) 62) u64 64) u190 190),(R Z1442 u96 96),(R Z1442 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z1548 u96 96) u126 126),Z3493,(R u65 Z129 65)⟩,⟨Z554,(R u39 Z2014 39),Z554,Z554⟩,⟨Z1021,(R (R (R Z2299 u47 47) u61 61) u173 173),Z1021,Z1021⟩,⟨Z1271,(R (R (R Z2881 u55 55) u64 64) u184 184),Z1271,Z1271⟩⟩,⟨⟨(R u65 Z233 65),(R u39 Z1764 39),Z3756,(R u65 Z233 65)⟩,⟨(R u78 Z650 78),Z2096,(R u78 Z650 78),(R u78 Z650 78)⟩,⟨Z1076,(R u48 (R u16 Z2448 16) 48),Z1076,Z1076⟩,⟨(R u82 Z1332 82),(R (R Z2959 u123 123) u125 125),(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩,⟨⟨(R (R u72 Z400 72) u80 80),(R u98 Z1837 98),(R (R Z3977 u15 15) u79 79),(R (R u72 Z400 72) u80 80)⟩,⟨(R u82 Z906 82),(R u98 Z2157 98),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨Z1129,(R (R Z2646 u119 119) u123 123),Z1129,Z1129⟩,⟨Z1398,Z3071,Z1398,Z1398⟩⟩,⟨⟨(R u65 Z450 65),(R u98 Z1932 98),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z962,Z2223,Z962,Z962⟩,⟨(R u72 Z1214 72),(R u117 Z2745 117),(R u72 Z1214 72),(R u72 Z1214 72)⟩,⟨(R (R (R Z1470 u31 31) u61 61) u157 157),(R u128 (R (R (R Z3316 u96 96) u112 112) u126 126) 128),(R (R (R Z1470 u31 31) u61 61) u157 157),(R (R (R Z1470 u31 31) u61 61) u157 157)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1495 u95 95) u125 125),Z3323,(R u65 Z25 65)⟩,⟨(R u78 (R u76 Z497 76) 78),(R u98 Z1943 98),(R u78 (R u76 Z497 76) 78),(R u78 (R u76 Z497 76) 78)⟩,⟨Z970,(R u48 Z2240 48),Z970,Z970⟩,⟨Z1235,(R (R (R u117 Z2752 117) u119 119) u125 125),Z1235,Z1235⟩⟩,⟨⟨(R u76 (R u72 Z185 72) 76),(R u34 Z1719 34),Z3524,(R u76 (R u72 Z185 72) 76)⟩,⟨(R u76 Z606 76),(R u72 Z2053 72),(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R (R Z1048 u17 17) u53 53),(R (R Z2326 u111 111) u125 125),(R (R Z1048 u17 17) u53 53),(R (R Z1048 u17 17) u53 53)⟩,⟨(R Z1282 u81 81),(R u128 Z2900 128),(R Z1282 u81 81),(R Z1282 u81 81)⟩⟩,⟨⟨(R u78 (R u72 Z275 72) 78),Z1792,Z3823,(R u78 (R u72 Z275 72) 78)⟩,⟨Z664,Z2106,Z664,Z664⟩,⟨(R u18 Z1094 18),(R (R (R (R Z2513 u17 17) u33 33) u50 50) u53 53),(R u18 Z1094 18),(R u18 Z1094 18)⟩,⟨(R (R (R Z1366 u31 31) u59 59) u155 155),(R u62 Z2966 62),(R (R (R Z1366 u31 31) u59 59) u155 155),(R (R (R Z1366 u31 31) u59 59) u155 155)⟩⟩,⟨⟨(R (R u72 Z405 72) u80 80),(R u39 Z1854 39),(R (R u72 Z405 72) u80 80),(R (R u72 Z405 72) u80 80)⟩,⟨Z934,(R (R (R Z2191 u47 47) u59 59) u171 171),Z934,Z934⟩,⟨Z1161,Z2664,Z1161,Z1161⟩,⟨(R u32 Z1412 32),Z3111,(R u32 Z1412 32),(R u32 Z1412 32)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z1499 u95 95) u125 125),Z3328,(R u1 Z99 1)⟩,⟨Z532,(R u98 Z1950 98),Z532,Z532⟩,⟨(R u82 Z999 82),(R u76 Z2259 76),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z1251,(R (R Z2776 u50 50) u53 53),Z1251,Z1251⟩⟩,⟨⟨(R u1 Z211 1),(R u98 Z1736 98),Z3633,(R u1 Z211 1)⟩,⟨(R u76 Z615 76),Z2067,(R u76 Z615 76),(R u76 Z615 76)⟩,⟨(R u117 Z1058 117),(R u48 Z2331 48),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u82 Z1316 82),Z2932,(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩,⟨⟨Z300,(R u34 Z1801 34),Z3868,Z300⟩,⟨(R (R u78 Z718 78) u80 80),(R Z2115 u97 97),(R (R u78 Z718 78) u80 80),(R (R u78 Z718 78) u80 80)⟩,⟨(R u82 Z1109 82),(R (R (R Z2615 u55 55) u59 59) u179 179),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R (R Z1389 u95 95) u123 123),(R u62 Z2978 62),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z437 65),Z1887,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z949,Z2198,Z949,Z949⟩,⟨(R (R Z1180 u95 95) u119 119),Z2680,(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨(R u76 Z1430 76),(R Z3121 u123 123),(R u76 Z1430 76),(R u76 Z1430 76)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u62 (R u32 Z1515 32) 62),Z3446,(R u65 Z126 65)⟩,⟨(R u76 Z546 76),(R (R (R (R u39 Z1983 39) u47 47) u55 55) u167 167),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u82 Z1009 82),Z2283,(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨Z1265,(R (R Z2805 u114 114) u126 126),Z1265,Z1265⟩⟩,⟨⟨(R u65 Z227 65),(R u39 Z1751 39),Z3697,(R u65 Z227 65)⟩,⟨Z637,(R Z2089 u33 33),Z637,Z637⟩,⟨(R u117 Z1065 117),(R u78 Z2362 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u82 Z1325 82),(R (R (R Z2938 u59 59) u61 61) u185 185),(R u82 Z1325 82),(R u82 Z1325 82)⟩⟩,⟨⟨(R u72 Z332 72),(R u98 Z1828 98),(R (R Z3970 u15 15) u79 79),(R u72 Z332 72)⟩,⟨(R u78 Z722 78),(R u98 Z2148 98),(R u78 Z722 78),(R u78 Z722 78)⟩,⟨(R u82 Z1119 82),(R (R Z2641 u119 119) u123 123),(R u82 Z1119 82),(R u82 Z1119 82)⟩,⟨(R (R Z1393 u95 95) u123 123),Z3001,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z446 65),Z1905,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z953,(R (R Z2219 u111 111) u123 123),Z953,Z953⟩,⟨(R u32 Z1191 32),(R Z2697 u114 114),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z1447,(R (R (R u62 (R Z3200 u61 61) 62) u64 64) u190 190),Z1447,Z1447⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u32 (R u16 Z1618 16) 32),Z3495,(R u65 Z130 65)⟩,⟨Z558,(R u48 (R u39 Z2016 39) 48),Z558,Z558⟩,⟨Z1023,(R (R (R Z2300 u47 47) u61 61) u173 173),Z1023,Z1023⟩,⟨Z1273,(R (R (R Z2883 u55 55) u64 64) u184 184),Z1273,Z1273⟩⟩,⟨⟨(R u65 Z237 65),(R u39 Z1765 39),Z3774,(R u65 Z237 65)⟩,⟨(R u78 Z651 78),Z2097,(R u78 Z651 78),(R u78 Z651 78)⟩,⟨(R u18 Z1081 18),(R u48 (R u16 Z2450 16) 48),(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨(R u82 Z1334 82),(R (R Z2960 u123 123) u125 125),(R u82 Z1334 82),(R u82 Z1334 82)⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),(R u98 Z1839 98),(R (R Z3978 u15 15) u79 79),(R (R u72 Z401 72) u80 80)⟩,⟨(R u82 Z907 82),(R u98 Z2160 98),(R u82 Z907 82),(R u82 Z907 82)⟩,⟨Z1130,Z2647,Z1130,Z1130⟩,⟨(R u32 Z1399 32),Z3086,(R u32 Z1399 32),(R u32 Z1399 32)⟩⟩,⟨⟨(R u65 Z452 65),(R u98 Z1936 98),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z963,(R u48 Z2224 48),Z963,Z963⟩,⟨(R u72 Z1218 72),(R (R (R u117 Z2747 117) u119 119) u125 125),(R u72 Z1218 72),(R u72 Z1218 72)⟩,⟨(R (R (R Z1471 u31 31) u61 61) u157 157),Z3317,(R (R (R Z1471 u31 31) u61 61) u157 157),(R (R (R Z1471 u31 31) u61 61) u157 157)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z1496 u95 95) u125 125),Z3324,(R u65 Z28 65)⟩,⟨(R u78 (R u76 Z498 76) 78),(R u98 Z1944 98),(R u78 (R u76 Z498 76) 78),(R u78 (R u76 Z498 76) 78)⟩,⟨(R u18 Z985 18),(R Z2247 u12 12),(R u18 Z985 18),(R u18 Z985 18)⟩,⟨Z1236,Z2753,Z1236,Z1236⟩⟩,⟨⟨Z194,(R u34 Z1723 34),Z3559,Z194⟩,⟨(R (R u76 Z612 76) u80 80),(R u72 Z2056 72),(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨Z1051,(R (R Z2328 u111 111) u125 125),Z1051,Z1051⟩,⟨(R Z1285 u81 81),(R Z2908 u119 119),(R Z1285 u81 81),(R Z1285 u81 81)⟩⟩,⟨⟨(R u72 Z276 72),(R (R Z1794 u97 97) u103 103),Z3848,(R u72 Z276 72)⟩,⟨(R Z670 u79 79),Z2109,(R Z670 u79 79),(R Z670 u79 79)⟩,⟨(R u82 Z1103 82),(R u117 Z2525 117),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R (R (R Z1367 u31 31) u59 59) u155 155),Z2968,(R (R (R Z1367 u31 31) u59 59) u155 155),(R (R (R Z1367 u31 31) u59 59) u155 155)⟩⟩,⟨⟨Z406,(R u39 Z1867 39),Z406,Z406⟩,⟨Z935,(R (R (R Z2193 u47 47) u59 59) u171 171),Z935,Z935⟩,⟨(R (R Z1177 u95 95) u119 119),(R Z2671 u50 50),(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨(R u76 Z1423 76),Z3112,(R u76 Z1423 76),(R u76 Z1423 76)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1500,Z3424,(R u65 Z117 65)⟩,⟨(R (R Z533 u12 12) u15 15),Z1955,(R (R Z533 u12 12) u15 15),(R (R Z533 u12 12) u15 15)⟩,⟨(R u82 Z1000 82),(R u76 Z2265 76),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R Z1260 u17 17),(R u117 Z2782 117),(R Z1260 u17 17),(R Z1260 u17 17)⟩⟩,⟨⟨(R u1 Z212 1),(R u98 Z1739 98),Z3639,(R u1 Z212 1)⟩,⟨(R (R u76 Z616 76) u80 80),Z2076,(R (R u76 Z616 76) u80 80),(R (R u76 Z616 76) u80 80)⟩,⟨(R u117 Z1059 117),(R u62 (R u48 Z2332 48) 62),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u82 Z1319 82),(R (R (R Z2933 u59 59) u61 61) u185 185),(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩,⟨⟨(R u39 Z316 39),(R u34 Z1813 34),(R (R Z3963 u15 15) u79 79),(R u39 Z316 39)⟩,⟨(R (R u78 Z719 78) u80 80),(R u34 Z2125 34),(R (R u78 Z719 78) u80 80),(R (R u78 Z719 78) u80 80)⟩,⟨(R u82 Z1113 82),(R (R (R Z2620 u55 55) u59 59) u179 179),(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨(R (R Z1390 u95 95) u123 123),(R Z2989 u50 50),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z440 65),(R u117 Z1888 117),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z950,Z2205,Z950,Z950⟩,⟨(R (R Z1181 u95 95) u119 119),Z2681,(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨(R u76 Z1436 76),(R u62 Z3194 62),(R u76 Z1436 76),(R u76 Z1436 76)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u78 Z1532 78),Z3488,(R u65 Z127 65)⟩,⟨(R u76 Z547 76),(R (R (R (R u39 Z1984 39) u47 47) u55 55) u167 167),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u82 Z1011 82),Z2294,(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨Z1267,Z2859,Z1267,Z1267⟩⟩,⟨⟨(R u65 Z231 65),(R u39 Z1752 39),Z3706,(R u65 Z231 65)⟩,⟨(R (R Z639 u14 14) u15 15),Z2093,(R (R Z639 u14 14) u15 15),(R (R Z639 u14 14) u15 15)⟩,⟨(R u117 Z1069 117),(R u78 Z2364 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u82 Z1328 82),Z2948,(R u82 Z1328 82),(R u82 Z1328 82)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R u98 Z1829 98),(R (R Z3971 u15 15) u79 79),(R (R Z352 u79 79) u103 103)⟩,⟨(R (R u78 Z723 78) u80 80),(R u98 Z2151 98),(R (R u78 Z723 78) u80 80),(R (R u78 Z723 78) u80 80)⟩,⟨(R u82 Z1120 82),(R (R Z2642 u119 119) u123 123),(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨Z1394,(R (R Z3016 u114 114) u126 126),Z1394,Z1394⟩⟩,⟨⟨(R u65 Z447 65),(R u34 Z1906 34),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z960,(R (R Z2221 u111 111) u123 123),Z960,Z960⟩,⟨(R u32 Z1200 32),(R Z2699 u114 114),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z1453,(R (R (R u62 (R Z3201 u61 61) 62) u64 64) u190 190),Z1453,Z1453⟩⟩⟩,⟨⟨⟨(R u76 (R u72 Z172 72) 76),(R u32 (R u16 Z1620 16) 32),Z3496,(R u76 (R u72 Z172 72) 76)⟩,⟨(R u76 Z593 76),(R u39 Z2017 39),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1025,Z2320,Z1025,Z1025⟩,⟨Z1274,(R (R (R Z2884 u55 55) u64 64) u184 184),Z1274,Z1274⟩⟩,⟨⟨(R u65 Z238 65),Z1780,Z3799,(R u65 Z238 65)⟩,⟨(R u78 Z652 78),Z2100,(R u78 Z652 78),(R u78 Z652 78)⟩,⟨(R u18 Z1083 18),(R (R (R u48 (R Z2456 u47 47) 48) u64 64) u176 176),(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨Z1341,(R (R Z2961 u123 123) u125 125),Z1341,Z1341⟩⟩,⟨⟨(R u72 Z402 72),(R u98 Z1841 98),(R (R Z3979 u15 15) u79 79),(R u72 Z402 72)⟩,⟨(R u82 Z910 82),(R u98 Z2163 98),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R (R (R Z1151 u31 31) u55 55) u151 151),Z2652,(R (R (R Z1151 u31 31) u55 55) u151 151),(R (R (R Z1151 u31 31) u55 55) u151 151)⟩,⟨(R u32 Z1401 32),(R (R (R Z3092 u59 59) u64 64) u188 188),(R u32 Z1401 32),(R u32 Z1401 32)⟩⟩,⟨⟨Z455,(R u98 Z1937 98),Z455,Z455⟩,⟨(R Z964 u81 81),(R u48 Z2228 48),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R u72 Z1224 72),(R (R (R u117 Z2748 117) u119 119) u125 125),(R u72 Z1224 72),(R u72 Z1224 72)⟩,⟨(R (R (R Z1473 u31 31) u61 61) u157 157),Z3318,(R (R (R Z1473 u31 31) u61 61) u157 157),(R (R (R Z1473 u31 31) u61 61) u157 157)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2554803 ok2554803)
