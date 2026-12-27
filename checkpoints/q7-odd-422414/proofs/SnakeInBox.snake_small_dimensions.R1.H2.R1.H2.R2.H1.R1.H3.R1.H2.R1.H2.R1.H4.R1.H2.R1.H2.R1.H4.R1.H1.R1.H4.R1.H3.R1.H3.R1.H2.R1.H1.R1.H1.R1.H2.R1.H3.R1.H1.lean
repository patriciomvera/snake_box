import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2404126 : Store4 := (node (node (node (node (node (lf 548875) (lf 1466419) (lf 108807751488355205487820872) (lf 133050571571216)) (node (lf 7674638256168252833928) (lf 139101174472885) (lf 134706483716275) (lf 14362632278)) (node (lf 103914654638221) (lf 5436465167) (lf 3178773) (lf 14630469699)) (node (lf 127005338427527) (lf 16711950489) (lf 3359067) (lf 127005338427527))) (node (node (lf 10134610055) (lf 4094074931) (lf 7181262891) (lf 131951596797976)) (node (lf 99516339658901) (lf 1433759) (lf 134706483601589) (lf 15033811040)) (node (lf 18144022470681) (lf 123159329702032) (lf 3326245) (lf 16643981390)) (node (lf 10994736873683535806474) (lf 1810525) (lf 3178857) (lf 10994736873683535806474))) (node (node (lf 13624270987) (lf 1396146674501730326) (lf 131957302050988) (lf 128653330300956)) (node (lf 118209782145159) (lf 696397) (lf 136905574121656) (lf 126456051843126)) (node (lf 53330676293649) (lf 981902380739747986) (lf 3440955) (lf 133055537627226)) (node (lf 15906250925) (lf 139103322218709) (lf 3375481) (lf 15906250925))) (node (node (lf 43432789794823) (lf 1414163272302936090) (lf 7583965233) (lf 126454441230366)) (node (lf 32437673615371) (lf 14027399367) (lf 3187075) (lf 133053390143546)) (node (lf 1368227) (lf 1540278906820018198) (lf 3293509) (lf 136354877866086)) (node (lf 62126769446929) (lf 133056612294818) (lf 85771570872336) (lf 62126769446929)))) (node (node (node (lf 1335431) (lf 63225878437907) (lf 132506789404841) (lf 86871619387416)) (node (lf 5570224147) (lf 139100905971869) (lf 134156727763122) (lf 16107044899)) (node (lf 8117414157133615939732) (lf 12322785372643846045710) (lf 3391773) (lf 15704342595)) (node (lf 3288670247) (lf 1117010369560772760) (lf 3539291) (lf 3288670247))) (node (node (lf 7305658333200028598407) (lf 16443154611) (lf 129207851638955) (lf 86871887822876)) (node (lf 30238650343447) (lf 35738222010401) (lf 139104664330421) (lf 16107552880)) (node (lf 18144022437905) (lf 63228026216531) (lf 3244331) (lf 14362124374)) (node (lf 129204361715851) (lf 53332555816989) (lf 3244397) (lf 129204361715851))) (node (node (lf 1155085) (lf 35737953558569) (lf 925799) (lf 138548935098396)) (node (lf 10330428900450345598996) (lf 1630279) (lf 1711436585663037500) (lf 136351656640566)) (node (lf 123705863938201) (lf 7852433429) (lf 3350935) (lf 128657893703776)) (node (lf 8707709976289488486540) (lf 1008927827197329564) (lf 3506553) (lf 8707709976289488486540))) (node (node (lf 96216999387271) (lf 35738222026805) (lf 132506990739632) (lf 136350046027806)) (node (lf 85232590957988797898440714) (lf 1712329) (lf 3293443) (lf 12885540928)) (node (lf 368675) (lf 16711868629) (lf 3440975) (lf 136355146301546)) (node (lf 132503030849705) (lf 1892455) (lf 11678122000) (lf 132503030849705)))) (node (node (node (lf 89070240874630) (lf 133603213615283) (lf 136905372803241) (lf 105563317338136)) (node (lf 10403111059) (lf 1581239) (lf 66528306159669) (lf 16912449571)) (node (lf 18144022421519) (lf 62128917192783) (lf 3440927) (lf 14362001486)) (node (lf 7046832169) (lf 1558296054712647706) (lf 3408225) (lf 7046832169))) (node (node (lf 1138699) (lf 16443154581) (lf 129207784521898) (lf 102265050841116)) (node (lf 47830836371475) (lf 1441187618644951072) (lf 1135043461982617780) (lf 102266795671606)) (node (lf 53328528793617) (lf 120410953392339) (lf 3309875) (lf 133055269191766)) (node (lf 3020251149) (lf 68725987057693) (lf 3309935) (lf 3020251149))) (node (node (lf 95118293082253) (lf 66524816023577) (lf 843855) (lf 100066161770526)) (node (lf 6789122479188201341064) (lf 127008023060679) (lf 139104664527037) (lf 12482887738)) (node (lf 106113677861009) (lf 1810645) (lf 3473729) (lf 138553498501216)) (node (lf 11745452199) (lf 193520556802080) (lf 3375485) (lf 11745452199))) (node (node (lf 44533509398537) (lf 68723570860077) (lf 1085497268139327664) (lf 12214255651)) (node (lf 120409073885339) (lf 1663051) (lf 3514795) (lf 126456722931776)) (node (lf 1417385) (lf 16711868617) (lf 3293523) (lf 138554572243056)) (node (lf 106114751766673) (lf 128108608643271) (lf 9664225296) (lf 106114751766673)))) (node (node (node (lf 4764852231) (lf 8929061900174174208146) (lf 1925227) (lf 119856968712216)) (node (lf 14161240211) (lf 1532079) (lf 136905641320661) (lf 1425475)) (node (lf 1288047087694561294) (lf 123709085524113) (lf 3178789) (lf 15435874382)) (node (lf 15637749927) (lf 120960977617098) (lf 3539297) (lf 15637749927))) (node (node (lf 5033287691) (lf 30239992635415) (lf 139104396091627) (lf 117658213859356)) (node (lf 47832446984199) (lf 680003) (lf 206716307144760) (lf 117659958689846)) (node (lf 53328528777233) (lf 133605361377491) (lf 3506487) (lf 14630559834)) (node (lf 11879686315) (lf 123709890977949) (lf 3424627) (lf 11879686315))) (node (node (lf 17043571204103) (lf 106115288604825) (lf 7584194641) (lf 10603839518)) (node (lf 32437539397651) (lf 126457260597382) (lf 139104597409980) (lf 12483076154)) (node (lf 319523) (lf 1761367) (lf 3178821) (lf 16912449637)) (node (lf 35737416605713) (lf 1859683) (lf 3506557) (lf 35737416605713))) (node (node (lf 7674566190327676371080) (lf 68723839311901) (lf 1666395641519816754) (lf 12886237248)) (node (lf 6862900449933387776138) (lf 15705137290) (lf 3211535) (lf 136352327729216)) (node (lf 1368103) (lf 15101239449) (lf 3424599) (lf 1368103)) (node (lf 132504104607913) (lf 127558852591782) (lf 9664503824) (lf 132504104607913))))) (node (node (node (node (lf 9518817198302440800262) (lf 32439284441139) (lf 108807456308923179341512744) (lf 136349106503696)) (node (lf 1812111379) (lf 106115557073053) (lf 134706483585203) (lf 15033720928)) (node (lf 103914386137229) (lf 5302214727) (lf 3424537) (lf 15033172035)) (node (lf 127005875298439) (lf 16711753881) (lf 3391835) (lf 127005875298439))) (node (node (lf 11208417415) (lf 4094107701) (lf 130307900334283) (lf 133051108442136)) (node (lf 117108525703317) (lf 864793395251757214) (lf 139104933028053) (lf 1425509)) (node (lf 18144022470673) (lf 1728595) (lf 3162407) (lf 16912449614)) (node (lf 129204361732267) (lf 53332555817045) (lf 3211625) (lf 129204361732267))) (node (node (lf 13624369291) (lf 1396146124410372118) (lf 138554371817644) (lf 131951865233436)) (node (lf 7896026205551422750854) (lf 11953940565911115726914) (lf 2072701) (lf 128655075131446)) (node (lf 123705863954589) (lf 1089988771796639890) (lf 3473723) (lf 136354072559706)) (node (lf 12684992653) (lf 139103322218653) (lf 3408249) (lf 12684992653))) (node (node (lf 9961593089371192508422) (lf 1414162721943142426) (lf 132507057856721) (lf 128653464518686)) (node (lf 50029859659787) (lf 1646791) (lf 3195139) (lf 136351925076026)) (node (lf 1400995) (lf 14430134471) (lf 3342661) (lf 138553901154406)) (node (lf 11216124826914660876304) (lf 827491) (lf 86871082516496) (lf 11216124826914660876304)))) (node (node (node (lf 1204363) (lf 92484965266054652776169490) (lf 136904835915977) (lf 11678187544)) (node (lf 5570256915) (lf 139100905906333) (lf 133605831098546) (lf 16107462768)) (node (lf 8117414155484147122316) (lf 1712209) (lf 3490077) (lf 16107044931)) (node (lf 3825541159) (lf 1117015867118911640) (lf 3244381) (lf 3825541159))) (node (node (lf 84122371432583) (lf 12685090997) (lf 129758144512202) (lf 10940022812)) (node (lf 47830836387863) (lf 11806208974138999439392) (lf 1135043461982863572) (lf 16241770610)) (node (lf 35736342749209) (lf 63227757748243) (lf 3309867) (lf 126458199326806)) (node (lf 6862972516324592599178) (lf 68725718605853) (lf 3309933) (lf 6862972516324592599178))) (node (node (lf 24740957921293) (lf 35737953558553) (lf 925775) (lf 10603487262)) (node (lf 10330428900450345598984) (lf 47834058006599) (lf 1711436585662906428) (lf 138550679928886)) (node (lf 106113677893777) (lf 1745107) (lf 3375425) (lf 131956428636256)) (node (lf 11879702699) (lf 1843297) (lf 3539321) (lf 11879702699))) (node (node (lf 1187857) (lf 35738222026797) (lf 1085497268139327664) (lf 138549069316126)) (node (lf 120407194837147) (lf 15638077641) (lf 3326211) (lf 117660629778496)) (node (lf 368681) (lf 14430150809) (lf 3457359) (lf 138554169589866)) (node (lf 106114751783057) (lf 7047274535) (lf 100065222246416) (lf 106114751783057)))) (node (node (node (lf 1105927) (lf 133602810945683) (lf 132506789159081) (lf 10201096216)) (node (lf 12013723795) (lf 1581231) (lf 68727597867093) (lf 12215238710)) (node (lf 17044242358287) (lf 53331750412305) (lf 3473695) (lf 14630469710)) (node (lf 7046897705) (lf 1558296054712582170) (lf 3440993) (lf 7046897705))) (node (node (lf 1006739467) (lf 9002857885867424759956) (lf 1941613) (lf 105563585773596)) (node (lf 30238650327047) (lf 869298094524989600) (lf 2039929) (lf 105565330604086)) (node (lf 53330676293663) (lf 133605092925651) (lf 3359031) (lf 136353804124246)) (node (lf 3288702989) (lf 105181121517887267174711324) (lf 3482023) (lf 3288702989))) (node (node (lf 94567664820362) (lf 106115288703129) (lf 1648379043383132238) (lf 102265185058846)) (node (lf 1269787) (lf 127007083520135) (lf 139104664395965) (lf 117660227125306)) (node (lf 123705863905425) (lf 2007253) (lf 3506497) (lf 15704342629)) (node (lf 11745452175) (lf 1585320401323032608) (lf 3391869) (lf 11745452175))) (node (node (lf 82209907429036952849072140) (lf 68723570860061) (lf 1990771) (lf 12482723875)) (node (lf 120407194820755) (lf 58829979639883) (lf 3547567) (lf 128655746220096)) (node (lf 1482921) (lf 14430052505) (lf 3342675) (lf 136355683172466)) (node (lf 132504104607917) (lf 128108608643239) (lf 9664315408) (lf 132504104607917)))) (node (node (node (lf 2617434119) (lf 8929061901273685835922) (lf 7315742795) (lf 123155503644696)) (node (lf 14161436819) (lf 1532063) (lf 136905641320629) (lf 1425486)) (node (lf 1288046537603203086) (lf 132505178546321) (lf 3195173) (lf 15704342606)) (node (lf 12416589993) (lf 120960977617050) (lf 3162467) (lf 12416589993))) (node (node (lf 2885902347) (lf 11437233557518980268054) (lf 132507057873069) (lf 119857237147676)) (node (lf 118207768879251) (lf 811075) (lf 206716307046456) (lf 119858981978166)) (node (lf 53330676293661) (lf 120410953375891) (lf 3522871) (lf 126458467762266)) (node (lf 12684992683) (lf 139103053766869) (lf 3506547) (lf 12684992683))) (node (node (lf 43431850270727) (lf 136902151184553) (lf 7584194609) (lf 117658348077086)) (node (lf 32437539397643) (lf 1646665) (lf 139104597278908) (lf 126456320278586)) (node (lf 352291) (lf 188022327492678) (lf 3195205) (lf 128658296356966)) (node (lf 62126769446957) (lf 106993846205060452603936802) (lf 3539325) (lf 62126769446957))) (node (node (lf 7674638247921714299016) (lf 106115557187741) (lf 1666395641519685682) (lf 639011)) (node (lf 85837127663781805736280084) (lf 6241787981) (lf 3244303) (lf 138551351017536)) (node (lf 10847144904496058220550) (lf 16711852185) (lf 3473751) (lf 10847144904496058220550)) (node (lf 132503030800529) (lf 127008761233574) (lf 126453501706256) (lf 132503030800529))))) (node (node (node (node (lf 1138823) (lf 32439284424723) (lf 136905372803303) (lf 138548129792016)) (node (lf 1812127763) (lf 139101174472877) (lf 134156727894226) (lf 15704342563)) (node (lf 121508719730829) (lf 5302214671) (lf 3522841) (lf 827459)) (node (lf 6715398561535624495238) (lf 1117015867253227720) (lf 3440987) (lf 6715398561535624495238))) (node (node (lf 13355901063) (lf 12416622771) (lf 130307900334251) (lf 136349643374616)) (node (lf 1237015) (lf 1581121) (lf 139104933028021) (lf 15436464230)) (node (lf 35736342749213) (lf 63227757764691) (lf 3309863) (lf 119861129461846)) (node (lf 129204227498123) (lf 53332555817037) (lf 3228009) (lf 129204227498123))) (node (node (lf 13624500363) (lf 1515577) (lf 138554573168812) (lf 133051376877596)) (node (lf 1253401) (lf 1745097) (lf 68727329235005) (lf 131953610063926)) (node (lf 123708011454623) (lf 1744981) (lf 3506491) (lf 138553095848026)) (node (lf 15906349229) (lf 139103053717661) (lf 3424633) (lf 15906349229))) (node (node (lf 87420906365067) (lf 12550824107) (lf 132507057856689) (lf 131951999451166)) (node (lf 50031738740763) (lf 15638012103) (lf 3227907) (lf 138550948364346)) (node (lf 1466531) (lf 118211594469526) (lf 3211591) (lf 131957099724906)) (node (lf 132503030849709) (lf 860261) (lf 9663963152) (lf 132503030849709)))) (node (node (node (lf 1335435) (lf 92487031301390908245950482) (lf 136904835915945) (lf 100065759117336)) (node (lf 5570453523) (lf 9298023808194401697964) (lf 2007157) (lf 16643981347)) (node (lf 8117414157133615890572) (lf 53331750412365) (lf 3359007) (lf 16643981379)) (node (lf 7046766631) (lf 1794139) (lf 3318163) (lf 7046766631))) (node (node (lf 92919001391241) (lf 16443187381) (lf 129758144512170) (lf 11678220316)) (node (lf 47832447000599) (lf 1441187618913452064) (lf 1135043461982863540) (lf 16644423800)) (node (lf 53328528793625) (lf 102157552558725185994768402) (lf 3211569) (lf 128657222615126)) (node (lf 1417261) (lf 68725987057749) (lf 3342701) (lf 1417261))) (node (node (lf 9887797121271134789642) (lf 66524816023607) (lf 876647) (lf 10940039198)) (node (lf 101715094446217) (lf 43435608825863) (lf 1711436585126035516) (lf 105565599039546)) (node (lf 123705863938193) (lf 14832804051) (lf 3408193) (lf 133055940280416)) (node (lf 11879702695) (lf 53332555735073) (lf 3187075) (lf 11879702695))) (node (node (lf 9346855575561) (lf 35738222026781) (lf 132506990543024) (lf 1425443)) (node (lf 120407060603027) (lf 1908937) (lf 3350935) (lf 119859653066816)) (node (lf 434221) (lf 15101255881) (lf 3162451) (lf 133057014022256)) (node (lf 132504104607919) (lf 6913024039) (lf 102264245534736) (lf 132504104607919)))) (node (node (node (lf 1543626759) (lf 6863008549520194945170) (lf 1117020816129196200) (lf 10201186328)) (node (lf 14161207443) (lf 1581215) (lf 68727597867061) (lf 12483674170)) (node (lf 1288047087694594070) (lf 62128917192721) (lf 3490079) (lf 15033172046)) (node (lf 89464347826477860678582280) (lf 1558295504352788506) (lf 3490145) (lf 89464347826477860678582280))) (node (node (lf 1812062219) (lf 1499191) (lf 68726792233005) (lf 10469531676)) (node (lf 47830836371463) (lf 581699) (lf 206716307144808) (lf 12214362166)) (node (lf 35736342732825) (lf 133605361361107) (lf 3408183) (lf 138552827412566)) (node (lf 7315267629) (lf 123709890978005) (lf 3359091) (lf 7315267629))) (node (node (lf 1171471) (lf 136902151184565) (lf 1974385) (lf 105563719991326)) (node (lf 32437673631771) (lf 127008023044231) (lf 139104127525053) (lf 119859250413626)) (node (lf 123708011454617) (lf 1745045) (lf 3522881) (lf 16107044965)) (node (lf 792729753094504590) (lf 193520556703776) (lf 3416479) (lf 792729753094504590))) (node (node (lf 114910844559497) (lf 68723839311925) (lf 64329148424243) (lf 12483584058)) (node (lf 120409073901723) (lf 129207314768011) (lf 3383707) (lf 131954281152576)) (node (lf 1482925) (lf 16711868569) (lf 3359063) (lf 138554706460786)) (node (lf 132503030833297) (lf 127558852821190) (lf 117657408552976) (lf 132503030833297)))) (node (node (node (lf 4765048839) (lf 1482805) (lf 7315742763) (lf 126454038577176)) (node (lf 10182981059645284720658) (lf 1499311) (lf 139104664576213) (lf 14362722390)) (node (lf 720663361889681550) (lf 132506252353681) (lf 3227941) (lf 16107044942)) (node (lf 15637815465) (lf 120960977551514) (lf 3309923) (lf 15637815465))) (node (node (lf 11476770955) (lf 1396146674501828646) (lf 139104127639725) (lf 123155772080156)) (node (lf 118208171532435) (lf 630857) (lf 16712114409) (lf 123157516910646)) (node (lf 35736342700049) (lf 133605092909203) (lf 3359035) (lf 128657491050586)) (node (lf 15906218155) (lf 121510733455517) (lf 3539315) (lf 15906218155))) (node (node (lf 43432789811215) (lf 1414163272303001642) (lf 7584161873) (lf 119857371365406)) (node (lf 50031738724379) (lf 5436416071) (lf 139104060407996) (lf 128655343566906)) (node (lf 417827) (lf 188022327492630) (lf 3227973) (lf 131956831289446)) (node (lf 35737416572945) (lf 133606435250403) (lf 3383707) (lf 35737416572945))) (node (node (lf 7674638256168252850316) (lf 139100906021037) (lf 1666395090623021106) (lf 1335374)) (node (lf 85837127663781805736280076) (lf 5436465227) (lf 3457297) (lf 639043)) (node (lf 127005338443943) (lf 16711950537) (lf 3490135) (lf 127005338443943)) (node (lf 132504104607889) (lf 1908841) (lf 128652524994576) (lf 132504104607889))))) (node (node (node (node (lf 1204359) (lf 63225878470707) (lf 132506789404873) (lf 85772107743256)) (node (lf 3422740499) (lf 139101174472861) (lf 134156727894194) (lf 15704809578)) (node (lf 8117288054694580748428) (lf 5302181903) (lf 3244315) (lf 15435874371)) (node (lf 1384489) (lf 1008923978503880856) (lf 3490139) (lf 1384489))) (node (node (lf 13356032135) (lf 12685058227) (lf 130307900137643) (lf 138548666662936)) (node (lf 17044108140563) (lf 35738222010417) (lf 136905641074869) (lf 15704899690)) (node (lf 53328528793629) (lf 63228026200147) (lf 3424553) (lf 123159664394326)) (node (lf 129205167055019) (lf 68725987057755) (lf 3342697) (lf 129205167055019))) (node (node (lf 7453250302387237781643) (lf 35737953558581) (lf 925803) (lf 136349911810076)) (node (lf 31338296188951) (lf 1736904) (lf 1711436585663037532) (lf 133053121708086)) (node (lf 88521223381137) (lf 6241820755) (lf 3522875) (lf 126458870415456)) (node (lf 15906218125) (lf 1135030266232520916) (lf 3449251) (lf 15906218125))) (node (node (lf 96216999387275) (lf 1548349) (lf 132506990739664) (lf 133051511095326)) (node (lf 50031738707979) (lf 13490512009) (lf 3260675) (lf 12885450816)) (node (lf 1859747) (lf 15101255893) (lf 3359055) (lf 133056611369066)) (node (lf 97318524493969) (lf 893029) (lf 10939924496) (lf 97318524493969)))) (node (node (node (lf 1335443) (lf 133602945179827) (lf 136905372803273) (lf 102264782405656)) (node (lf 12013707411) (lf 1581243) (lf 68727597867123) (lf 16644333688)) (node (lf 1302559) (lf 53331750412361) (lf 3408159) (lf 16912449603)) (node (lf 3825606697) (lf 1558296054712647754) (lf 3375457) (lf 3825606697))) (node (node (lf 110511187435657) (lf 16443220149) (lf 129758144315562) (lf 100066027552796)) (node (lf 30238650327059) (lf 1441187618913386528) (lf 1117027414004367540) (lf 16912859260)) (node (lf 35736342749201) (lf 102158438020455122562727954) (lf 3277107) (lf 131955757547606)) (node (lf 3288703019) (lf 68725987057741) (lf 3285391) (lf 3288703019))) (node (node (lf 86321394720907) (lf 66524279136281) (lf 876623) (lf 11678236702)) (node (lf 12416393353) (lf 98531217785703672605851654) (lf 139104664527069) (lf 12482797626)) (node (lf 123708011454621) (lf 16443416787) (lf 3440961) (lf 136354475212896)) (node (lf 11879702671) (lf 193520556802128) (lf 3219847) (lf 11879702671))) (node (node (lf 44533509398543) (lf 68723839311931) (lf 132506722107568) (lf 1425571)) (node (lf 120407060603019) (lf 1646729) (lf 3449251) (lf 123158187999296)) (node (lf 10773348927599370633250) (lf 15101255833) (lf 3277139) (lf 136355548954736)) (node (lf 132503030849681) (lf 6912794663) (lf 105562780467216) (lf 132503030849681)))) (node (node (node (lf 2617368583) (lf 8929061901273753084066) (lf 1117024664621220008) (lf 117657945423896)) (node (lf 12013756563) (lf 1532087) (lf 139104933028083) (lf 12886327360)) (node (lf 1288047087694594062) (lf 132506252353737) (lf 3522847) (lf 827470)) (node (lf 11879653543) (lf 121510733439179) (lf 3514795) (lf 11879653543))) (node (node (lf 2885804043) (lf 31339772796951) (lf 110016382146554406048989228) (lf 10469621788)) (node (lf 47832447049751) (lf 614467) (lf 1693419988130267192) (lf 12214452278)) (node (lf 35736342732817) (lf 120410819158163) (lf 3424567) (lf 123159932829786)) (node (lf 7315365933) (lf 139103322218715) (lf 3391859) (lf 7315365933))) (node (node (lf 43431850270731) (lf 136901614280857) (lf 7584194665) (lf 10603749406)) (node (lf 50029859676187) (lf 117661167575174) (lf 139104597410012) (lf 123157785346106)) (node (lf 123708011454609) (lf 16443482325) (lf 3547567) (lf 16643981413)) (node (lf 1450033) (lf 123709823778976) (lf 3441021) (lf 1450033))) (node (node (lf 6493974569610265067656) (lf 68723839311917) (lf 1666395641519816786) (lf 12885426211)) (node (lf 120409073868947) (lf 14631395466) (lf 3178765) (lf 133053792796736)) (node (lf 98967590600866) (lf 16711950549) (lf 3408215) (lf 138555109113976)) (node (lf 106114751733905) (lf 127558852821158) (lf 123154966773776) (lf 106114751733905)))) (node (node (node (lf 13355786375) (lf 3825639475) (lf 7181459499) (lf 128653061865496)) (node (lf 86321931657363) (lf 1499295) (lf 139104664576181) (lf 14631157850)) (node (lf 1318945) (lf 131956429430984) (lf 3309861) (lf 16241279054)) (node (lf 1400875) (lf 990912328639266970) (lf 3342691) (lf 1400875))) (node (node (lf 11476787339) (lf 1396146674501828630) (lf 139104396091565) (lf 126454307012636)) (node (lf 118209782145171) (lf 696393) (lf 136905641238713) (lf 12214640694)) (node (lf 53330676293657) (lf 133605361344659) (lf 3391803) (lf 131956025983066)) (node (lf 12685025453) (lf 139103053766813) (lf 3252619) (lf 12685025453))) (node (node (lf 43432789794827) (lf 1414163272303001626) (lf 7584161841) (lf 123155906297886)) (node (lf 32437673615379) (lf 7047028807) (lf 3162371) (lf 131953878499386)) (node (lf 811043) (lf 188022327394326) (lf 3260741) (lf 133056342933606)) (node (lf 62126769446953) (lf 133056343859362) (lf 83572547584016) (lf 62126769446953))) (node (node (lf 7674638256168252850312) (lf 106115557138589) (lf 134706483716307) (lf 14362001443)) (node (lf 103914386186381) (lf 5436465223) (lf 3522833) (lf 14362001475)) (node (lf 127005875364007) (lf 15101141145) (lf 3539287) (lf 127005875364007)) (node (lf 7084346957107568115856) (lf 66528037642343) (lf 131951059927056) (lf 7084346957107568115856))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1de63b7844b0e41 0x1dee224844b0e31 0x14323bec2e9058d 0x1dfe2a5850d8bba) (w 0x17742a54781822a 0x1e1607281148f07 0xac42aac4f30aa9 0xac427885528f0f)) (q (w 0x171c2e247898a2a 0x12dc3c6c54f0f17 0x1e46174838a8f1f 0xb1a3c9c3dd07e9) (w 0x171c2c9479586e6 0x12e41ea85c58b8a 0x1e6609983d48f2f 0x17023cdc50d0b1d))) (q (q (w 0x177429e479d8bba 0x14ca3cfc58f0a7b 0x66420b479d8f3a 0x145e27985168f43) (w 0x4cc3d1c0b70f09 0x1e9e13686428f4b 0x69e32781a70ca5 0x17da3d4c0e5022d)) (q (w 0x8f23d5c133025e 0x2a408c47ad849a 0x6f426c47af825a 0x14f42a547b18376) (w 0x9bc156825d0f67 0x10e423347b58266 0x1ee61a5877c8f6f 0xfda3ddc39b07ae)))) (q (q (q (w 0x125c24447bd82fe 0xabc3bf81188f7f 0x174c2ea85908f83 0xa54149864e8f87) (w 0x1f1e0a4865e8f8b 0x16523e4c4f50ba1 0x1f2e2a985958b2e 0x1f3e15787cd87a6)) (q (w 0x14da2b5c5b30ad5 0x1e6c1e944ef89de 0x174c2ea854c8a6f 0x1f4e2ee85808fa3) (w 0x13c42a247d58b1e 0x14fe2ea853e8faf 0x1f5c2c347d98a1e 0x1f6e3e985d08faf))) (q (q (w 0x4233cc6790021 0x19d400846838d06 0xdfc1bc82c68ceb 0x1f7e1e082c68fbb) (w 0x14ca3cac36b0f29 0x1e7412047e18bba 0x1f8e3c684b88f3b 0x97a3f2c7e10a95)) (q (w 0x13c429c47e78402 0x1fae28a82410fd3 0x14442bcc5c70af1 0x15d23f7c35f0fdb) (w 0x1fc62e085758bba 0x1cca3f9c4ef0a21 0x1fd637586b9049a 0x174a3fbc5750b1d))))) (q (q (q (q (w 0x13c428a45d38baa 0x1bbc126874e89e3 0x1a040bb45158d7a 0x1fe62ac82c28d03) (w 0x1fee332844b0cb1 0x1ff637a844b0dd1 0x13b60b784ed0a41 0x121a290c7cb055d)) (q (w 0xf7421647ff892e 0x159e2ee85669003 0x160a401c3170fbd 0x101439548058baa) (w 0x101435448078e5e 0x1fbc08c48098d4a 0x1962405c64f0d3a 0x198a406c66108a2))) (q (q (w 0x1922407c659089e 0x1aba408c26f04da 0x462409c62d04f2 0x19bc00848158f12) (w 0x1c44228872a8cdf 0x19f633e8010902f 0x20660cb819908dd 0x11b423482eb0829)) (q (w 0x198406a863e882b 0xbb4237463f8db6 0x111c353481b85d2 0x171c2dc481d8d52) (w 0x16d240fc5410b73 0x10cc23445dd8bba 0x208e3e882ac9043 0x14d2412c331058d)))) (q (q (q (w 0x16d2413c5b70baa 0x1ecc12f47c98f92 0x20ae2e684de9053 0x20b60b780030a32) (w 0x19a2417c3fd096d 0x17542db4831891e 0x20ce2e084b88b6f 0x16d627a85b508f1)) (q (w 0x20d63b4824d0de5 0xa418c8310cd5 0x8fa26fc4e109be 0x1892270c4f50a66) (w 0x98227ac24b049a 0x93434b45338f66 0x13cc2a348378d26 0x151e12784b889e7))) (q (q (w 0x17421efc16707bd 0xbac19048398a7a 0xac241dc46908da 0x10e4216483d849a) (w 0x210621c84d6907f 0x11f2421c24d0ca9 0xeec1634845840e 0x21261a984ae908f)) (q (w 0x135a425c7e5047d 0x97a426c4dd045e 0x101c233484f840e 0x214e1ab84dc90a3) (w 0x15642b6c5cd0ad9 0x215e247872290ab 0xb1a42cc24f0df1 0x9cc319485b8696)))))) (q (q (q (q (q (w 0x1e763ce84b690bb 0x8e011802706c9 0xba442fc351058d 0xb6617182d890c3) (w 0xb1a431c353058d 0xe6a432c36706da 0xb1a433c2c706a2 0xed4163486986fa)) (q (w 0xc415855890d7 0x8bc25845598586 0xc5c16344d389a6 0x21b617483d69057) (w 0xe62437c35309ad 0x92c30548718696 0xb8c16b48738d26 0x148629083d090eb))) (q (q (w 0x121218ac31507a9 0xcd41cd887786ae 0x21ee1db84da90f3 0xd7243ec2e306c9) (w 0x1e6c1e8487f8fda 0x220e05581149103 0x45a442c5d50a1d 0x9bc097825f0fb2)) (q (w 0xbac17083f8910f 0x222e1ee84849113 0xbe2446c1c509ad 0x10e1cd83990086) (w 0x223e11f87f30231 0xab2448c2790559 0x7e423448938fc6 0x225e202846e912b)))) (q (q (q (w 0x22661af87f707a9 0x11ba2c1c8850b05 0x21a2442c1d707fa 0x704221486986ee) (w 0xf52221c46f08ce 0x17418981170f36 0x227606a81149137 0x227e163833105ed)) (q (w 0x1f561c887d507a1 0x8fc3f4c7e90af9 0x1fce3f9823e9143 0x1fb408c48a3822a) (w 0x1d406848a586ba 0x2dc3f7811480eb 0x229e18783d48fdf 0x13322b1c5630585))) (q (q (w 0x1f1434b47d18fa2 0x22ae13786949153 0x193c3e2829b0d2e 0x22be22886a4915b) (w 0x1a6a2bec5970af9 0x1332458c6a508a2 0x121241cc25f1072 0x155c29d48b386a6)) (q (w 0x22d613786968a77 0x22c645883dd1165 0x1e6e1e9879b022d 0x216c458c8b1058d) (w 0x22de05b81149167 0xb0a45cc44b0d35 0x9c16b455d8aba 0x22f61fa88bb87ee))))) (q (q (q (q (w 0x1e861fa87a107f5 0x20dc12781550c15 0x125c26b48bf8d26 0x230e1ba860a9183) (w 0xe4a462c29b0d29 0x158416148c781ca 0x122c11484b08ac3 0x171425a48c9890a)) (q (w 0xe8424683cf1197 0x22a2466c4dd09b2 0xb0a454c12d027e 0xa5c349485590aa) (w 0x1a5c0fe85e8919f 0x161a468c1330262 0x1e0c2c045878b2e 0x1e0e05b823e8b03))) (q (q (w 0x97a469c3bb09ad 0x1e7e07283d10f3e 0x10b4215804505ed 0x12741e084d691ab) (w 0x236605b869291af 0x11a246dc35107ad 0x12d246ec1d707fa 0x237e35688bd07fa)) (q (w 0x45a470c40508cd 0x59410c48e380ba 0x6160b081848433 0x6aa1f0c16707c1) (w 0x59410d41ab82c6 0x85e0b282168437 0x134a10ac1650429 0x56c0d044d386ae)))) (q (q (q (w 0x10061f284008343 0x832201c3e50805 0x574105420d82ba 0x10de1f384368417) (w 0xcb2197c2b9065d 0x5640bd432d8572 0xb3e15a82ce82f7 0xa1edc15f07b5)) (q (w 0x13ac00144e989d2 0x138e271800289d7 0xa272c4e50005 0x14640b7400389ce) (w 0x146628d816e89cf 0x5ba28dc51d02dd 0x149c0ca416f8a3e 0x14762ad82c2832b))) (q (q (w 0x114a161c55f0585 0x175428444538b62 0x140e2e385028a13 0x13f20cac5c70329) (w 0x165c28544fd8b66 0x13fe2ab84fe8a17 0x166a282c5570a09 0x1734291451f8b9a)) (q (w 0x138e2e784e28a47 0x147228cc5cf0a31 0x16fc2d2451d8b9e 0x13962df84e48a4f) (w 0x157228dc5bf0a35 0x16bc00145578b7e 0xb0e2d782c28007 0x13a22adc58d0ae1))))))) (q (q (q (q (q (q (w 0x16342b044e98b1a 0x13ae2a484ea8abb 0x420b0c1610021 0x58c008416782ce) (w 0x5960b2801082c7 0x422a4c64d0021 0x18ac008455f8d16 0x15c634780108ac3)) (q (w 0x422c6c6870021 0x240bb40118bce 0x3600681768013 0xf6a007c00f02ed) (w 0x226a0bbc3e30576 0x14fc12f43db8262 0x3400481648b2f 0x166e13682ac82cb))) (q (q (w 0xaba2d2c78b0969 0xa7c32745af8aaa 0x16ce14f86928b63 0xd722dfc26f04bd) (w 0x97a2e3c4b90fe2 0x173e13685cd81aa 0x21da2cbc5970a1d 0xd3c24545d5869a)) (q (w 0xa44349434f890e 0x18ae22786a68bcf 0x13aa326c69b1166 0x2c608c80b50162) (w 0x22aa05ac7d1055d 0x1e3425d4687852e 0x75c1fe868b8562 0x19ba347c46d08ce)))) (q (q (q (w 0x1e36006800f0012 0xab23e8c3230911 0x35c44148778f1e 0x5540a7860b0c5a) (w 0x1014221489b823e 0x10cc0eb80b49157 0x2d6202846708de 0x23663e2829111b1)) (q (w 0x239613780f10d29 0x224644882ad0c5a 0x4ac31680eb0c9d 0x239e1288891026a) (w 0xd92474c48d0909 0x155415648eb85aa 0x1f6e3ed839091db 0x131c1ec843311a9))) (q (q (w 0x1f4c2dc85d108ee 0x171a477c3910b0a 0x96c3c645c7815a 0x1f6c26548f184aa) (w 0x228a3edc27301ba 0x1a5405488f3840e 0xa3c3058693117e 0x47c0aa87c50522)) (q (w 0x10c40de8444917f 0x226c055887e91eb 0x182c0a2864f0652 0x81c450487f82aa) (w 0x1a541ae824f1137 0xa4414788d90d26 0x22e645c86a89143 0x22922e3c24f0b8d))))) (q (q (q (q (w 0x182a47bc0ab0252 0x1a7419483791142 0x193435582c706ce 0x224c34386929143) (w 0x1a1e128848f0b8e 0x135c47cc4390c55 0x4f447dc6870d5e 0xf5c18e869b0bd2)) (q (w 0x182c19488a10d2e 0xd9c1bc83530d3a 0x1aac356885f058e 0x2352450c8b90c9a) (w 0xc0c1ad48fd8872 0x10dc2ae85aa91ff 0x24062d184028b57 0x23ec34d49038a32))) (q (q (w 0x182c194887f0d2e 0xd9c1bc83530d3a 0xb1c45c88a1023e 0x193435586ad10be) (w 0x8fc23a84b890ff 0x228602e88f688eb 0x5540a2860b0c9e 0x5560948882828b)) (q (w 0x193c10380f50d29 0x145c29d8155047e 0x93c05684b90b96 0xc742f482910d26) (w 0x22fc1eb40f581a6 0x239a07ac0d301ea 0x3d434b82510fc6 0x10c42086af091e)))) (q (q (q (w 0x182c45c80f58736 0xd2c1bc83530d3a 0xb1c43f869f06ce 0x193435586ad10be) (w 0x1f6e1d587da86cf 0x135a43fc0d30735 0xddc16348838946 0xe42473c367117f)) (q (w 0x13721d5c0d70756 0x228430548f7845e 0x5260a681490bd2 0x1aa2450c22f095d) (w 0xff423348fb8896 0x24162c2878b096a 0x228626b88a109b9 0x11a423381fb0641))) (q (q (w 0xbfc1e749078812 0x20142bc859106b6 0x1fdc1ad49098b0a 0xe3c17e8303079e) (w 0x241c3c647f79212 0x100a483c4a90516 0x81c34949098326 0x1e32485c29f0d2a)) (q (w 0xca43fb490d912a 0x24461e282c6921f 0x1a5c143891389ba 0x245609381330c5a) (w 0x21ba47cc8f90d5d 0x245e163886f86a2 0x1e3247cc6af11f2 0x246e0fd891983ea)))))) (q (q (q (q (q (w 0x23e645c88f90d35 0x1a5a48ec86f1141 0x6dc21b491f91b2 0xfd221bc4c70996) (w 0x248e1688921880e 0xac2492c3230721 0xa5c41b84b711ba 0x237634b826f0d2a)) (q (w 0x214247cc37311f1 0x23e4437838b0f22 0x1aa435784390796 0x1a9422786a70896) (w 0x1e46487869d08a2 0xc9c0c9851d1201 0x1e2c1c784b50972 0x23e62e885d70fa6))) (q (q (w 0x24142ab8327071d 0x131c21b84330b52 0xbf4187830d11f2 0x123c22784510616) (w 0x100c15e8436864f 0x88c27685a70b5a 0x12d425c81b70326 0x174c3c584c70996)) (q (w 0xaf61e785910b26 0x1a8c3c8848f064e 0x1aa4356866d0d32 0xc9e22784510896) (w 0x135c26e82c5120d 0x1a9435384391142 0x1abc3168451089e 0xc9c1d083a70752)))) (q (q (q (w 0xf2c239844b0d52 0x100e1ee8922864f 0x16b617282e108cd 0x1e4623682eb08d1) (w 0x11ba47cc2b10d2d 0xccc163490183fa 0x241619386ab1162 0x1aac4828403115d)) (q (w 0x18ac193844b0d52 0x241e1ee88c8920b 0x10e445982c5115e 0x112c35483270d56) (w 0x241434e87f70646 0xf7435247f78c56 0x1aac1c688d508a2 0x1fde19387f70c56))) (q (q (w 0x1212482c3dd0855 0x23f2199c49d0666 0x1a9422786a707ba 0x112c35486ab071a) (w 0x1fdc1d386af064e 0xb441fc432788a2 0x11a448d83208fef 0xff445082c508ce)) (q (w 0x135c246822f096a 0xcba48dc6ad09ba 0x2261ad835f0112 0x44432780eb0239) (w 0x22cc2038792823b 0xacc46888ac865f 0x472154c2a90d2e 0x476052811f00aa))))) (q (q (q (q (w 0x1e4a493c0eb0739 0x1e3416384090b5a 0x20040dd822f093a 0x24a621c84dd09ae) (w 0x24ae07782f50739 0xb4c464833f0cde 0xf74459832f058a 0x24b622786a71252)) (q (w 0xbfc18788550111 0xb1c19a88b08113 0xec4496862c90ab 0x1a9c1d089290d5e) (w 0x10e448e492f889e 0x24ce1d086af1263 0x242625a89090971 0x9bc15882370415))) (q (q (w 0x8840eb81fd0d2e 0x236445a820a926b 0xe6a105c221046e 0xcac105891f1122) (w 0xf341ad835f0646 0x1a5a105c3a105fe 0x4cc10382218bce 0x3ac078864f0d2a)) (q (w 0x11dc1ea83230736 0x11e4264820b0bcf 0x15d42ee85d30b2a 0x17042e185c90aaa) (w 0x14c40bb89090b96 0x14742ae85a30b3a 0x11541d086990d46 0xec4316848f075e)))) (q (q (q (w 0xe7a105c44f0866 0x1a5446f80f10846 0x132446c869704de 0x16442c985d30f16) (w 0x247a078c4330d3a 0xe6c075864f0266 0xc8c34e80f107aa 0x3c634e835b06be)) (q (w 0x99c08f82450551 0x170426483d50972 0x15e42ba85d30b26 0xc3c16580f10aee) (w 0xe84219820b05b6 0x1ab4355848f0d3a 0x24bc49983b10c5a 0x1a9422786a70d3e))) (q (q (w 0x11e2078c32708a2 0x15542ee82af126a 0x5dc34b85cb0b82 0x167429881fd096a) (w 0x17a41fe81d70656 0x11b41ad835f0aba 0xc3c18983cd08ce 0x1a64351830b05fe)) (q (w 0x82e24783af089e 0x4761af811d0611 0x17742ca85e708f1 0x24240bb85c10b92) (w 0x14742ae85a30b3a 0x113c22a86990d46 0x2372154c62d091e 0x1ab4247869d11b2)))))))) (q (q (q (q (q (q (q (w 0xf34157891e879b 0x12d41fe846903ae 0x16642c985550f16 0x1ab4247869d07aa) (w 0xc840518074879b 0x31c23384690c16 0x12d425c83fd048a 0x47416385690f16)) (q (w 0xf3408f839905e2 0xd6c1af8323014a 0x82c15482db0596 0xebc34e83a10796) (w 0x18b435686ab091e 0x1a7c49789330762 0x1144352844f0d4e 0x242203ac0f1064e))) (q (q (w 0x6aa063c51d0b46 0xf6421681b90536 0xe7419182f508ee 0x234432780eb0736) (w 0x119c234830b07aa 0x164c2e084b507fa 0x15dc2bc85750b6e 0x123c31680f100ea)) (q (w 0x24bc35589330762 0x114435283a10d5a 0xc9c34f844f0d4e 0x10e449488a080eb) (w 0x1d41a283ad0d5e 0x1144352844f0d4e 0x162c1d940758742 0xf641fa40eb8aae)))) (q (q (q (w 0x1d447d40f188ee 0x11dc046832c80eb 0x17042ee808d88f2 0x1fe42b6848f018e) (w 0xce420188b0823b 0x4742ce81768373 0x1e54305411d8aba 0x17242ca83d51152)) (q (w 0xb5401183f88417 0xe6c17a80ed0cde 0xff441280238732 0xb6c187820b096a) (w 0xebc247862d023a 0xe8434c86a30762 0x1a9c0dc86ab06b2 0x1a9422586a9089e))) (q (q (w 0x1abc1d6869f08a2 0x1aa435381b91262 0x1144225844f0d4a 0xe84193869f0d5a) (w 0x24c4353407580ea 0x476225844f0d52 0x16a42e185d3086d 0x82e2478557018e)) (q (w 0x10dc48485270b51 0x15d42e985c10553 0x82c192835b0aee 0x114417f830f061a) (w 0x123c15e848f089e 0x2462105c44f08a2 0x1edc23685e90812 0x16541e7830b0626))))) (q (q (q (q (w 0x246c45084a90b92 0x82c35784391082 0x114422786a50d4e 0x1ab433686990d46) (w 0x1a7423986a90796 0x243215ec0750896 0x6fc29086970502 0x13aa192c1d704ce)) (q (w 0xcac039805b00ae 0x169c27680f10096 0x12e4484821d0326 0x233426c848d095e) (w 0x13fc2ee878b064a 0x16642c785930272 0xc2c18d83cf0bd2 0x1e4431687b703ae))) (q (q (w 0xefc16d84070b5a 0x1abc21c83bb108e 0x113c10586a50d4e 0x19b434c86a308a2) (w 0x1a74193869f0d5a 0x11cc03a844b0d52 0x1fc4044404b857a 0xc341878451018e)) (q (w 0x64c27685a680af 0x12e448481b70446 0x170426384cb096a 0xd6c2bb85750ba6) (w 0x15c1a289070646 0x15e18782ff08a2 0x11413281f50355 0x16e400890508da)))) (q (q (q (w 0x133431681271159 0x1d402d8433125a 0x113c35389290d5e 0xc9c34f84510d4a) (w 0x15e42e9859307a2 0x124c24380890aee 0xc4c2f48057091a 0x1a64351830b061a)) (q (w 0xf7434e86ad0cda 0x113c35389290d5e 0x1aac03a844b0d52 0xc9c22886a50096) (w 0x64c16d890280af 0x12e446f81b70446 0x1a8c26384cb096a 0x16e35286ad0cda))) (q (q (w 0x2263c9840710a9 0xd6c02d832311d1 0x164c2ba85d30f16 0x1abc1e7858f0b22) (w 0xf7434e892900ae 0x113c35380890592 0x12c35584510d4a 0x1a7c03a844b0d52)) (q (w 0x1e42f44057864e 0xc4c08f803d007e 0xb4c1e783d10cde 0x22cc2c982e705c2) (w 0xe5c1ad84310af2 0xb241ee8323067e 0x22c421c85ac807b 0x15c2ea803d120e)))))) (q (q (q (q (q (w 0x1a9435383dd0112 0x1aa434e8451089e 0x12c35580750896 0x20da01ec3270d3e) (w 0x11bc48088d10b62 0x1e2c154403f87fa 0x123c2c885930ba6 0x12d401f84b88097)) (q (w 0x10cc468846c807f 0x174c26584c7115a 0x12c1e8803f0b86 0xc3c18683130bd2) (w 0xfe24786a90616 0x5dc21b82c10119 0x146c2ad851f0b52 0x64c111816f09ce))) (q (q (w 0x131c25a84b9036e 0x17742e9878b0996 0xf3c2c785910b26 0x19b4351848f007e) (w 0x1a9c0dc86ab06b2 0x1aa422886a5089e 0xba43db403f8d3e 0x1abc08e8847080e)) (q (w 0x1a9435381b9007e 0x1a7c3568451089e 0x133c233403f8d52 0x1d4225803e8097) (w 0xf4201ec327007a 0x23b42cc403f8f96 0xf7447a890480af 0xfec17283f680b7)))) (q (q (q (w 0xba417687b680eb 0xe7404c834280f3 0xdfc07a860a8113 0x1a741b388b9018f) (w 0x3c6356803d0d42 0x1a5c3278125055d 0x242207ac291053e 0x11e40bb851f0b42)) (q (w 0x75c07a8693040e 0x1aa4203882b08de 0x1e2c228844b0d4a 0x17442eb85550bba) (w 0x18b413984cb0bb6 0x1ab424783a10772 0xb6c162803d0d42 0x55c0a285e881eb))) (q (q (w 0xdfc30586870d2e 0x1a7435687bb023e 0xd0c04c803d0d42 0x3d4078811d8646) (w 0x1a841b382c50956 0x106435786ab007a 0xf447386a081e3 0x50c0a4864e81eb)) (q (w 0x51641583d68287 0xca40a1886d01e9 0xf4350869d0d3e 0x1abc24787db0c5a) (w 0x1ab434e869f0652 0x193c2e385b28287 0x23bc1bf80e50c16 0x217c34f8329091e))))) (q (q (q (q (w 0x1a8407881430742 0x1abc355869d007a 0x110a078c62b0d5a 0x3c434a414385da) (w 0x122406987e681e3 0x20ac0a141498736 0xcbc4574143858a 0x1e4a0c9c64d05c6)) (q (w 0x64c07841b785c6 0x82e055835e8373 0x3c40a1c1430c99 0x23ec0dc803d0d42) (w 0x1ab408e80c681e3 0x1aac34e803d0d42 0x94411040c7858a 0xdfc25c860b049e))) (q (q (w 0x10cc26385d70f16 0x22bc18b840708ce 0xf435080c70742 0x12ac35686ab091e) (w 0x31e35780f5058a 0xdfc30585c7119d 0x1a74063869f0652 0x1a8435686ab091e)) (q (w 0x1abc07880f5007a 0x1a82078c193018f 0x31c078803d0286 0x101c22140c791f6) (w 0x476191847a81e3 0x1a84063836d01e9 0x1e447d403d807a 0xf601e844f0d4e)))) (q (q (q (w 0x2c04c82f90739 0x3d2063c0430686 0x101c3db403d807a 0x114422786a50d4e) (w 0x18b207ac44b0d52 0x119c1d88423124e 0x50e20280b5117a 0xf40c9c37b058d)) (q (w 0x1a5c45681428373 0x15a0a1c64f0f8a 0x22b414f83d510e6 0x50c3e2830b0d2e) (w 0x193c0dc84510d4a 0x138202bc03d06b2 0x182c2a58207015a 0xe0c157869310e6))) (q (q (w 0x1f1434b88ad053e 0x75c35586af0c9e 0xba401e840f08de 0x193c46286af00ae) (w 0x64a02bc8fb0d42 0x22a430581438706 0x15e3508057007a 0xabc26681d71041)) (q (w 0x16642c885550ba6 0x2d605a830b07a6 0x10143e28697115a 0x64e47d803d115e) (w 0x18b41de8383058d 0x1a5c454813b0c16 0xef416341b98f8a 0x64c0dc803c843b))))))) (q (q (q (q (q (q (w 0x1a8402b86af0742 0x6e61b882c680af 0x8e20280230662 0x8c31683b10169) (w 0x682011c6af080a 0x22ba110c51b0a52 0x1f1434b88ad0046 0x8e47d803d0d5e)) (q (w 0xf401188a91185 0x2d620280b48047 0x8c1d081930d5d 0x8e35080570d3a) (w 0x1f1434b813f1185 0xf402b869d0046 0x128c3be40238d42 0x10e4420840508ce))) (q (q (w 0x15e457803d11f6 0x1e4418581d70f9d 0x9b447d84390f6e 0x1a5c14d813b0d2a) (w 0xf432787c50816 0x211c1df862d115e 0x1a8401180570742 0x1f0c26640238d3e)) (q (w 0x8c315405787a6 0x64e01381848047 0xfd2111c29b1215 0x21d20c9c3f70326) (w 0x64c1fb818306c6 0xe6c1ce842307ea 0xabc47288128307 0x34c08b850d0a96)))) (q (q (q (w 0x7f40fd86970306 0x11bc2f481d711a2 0xc2c180831308ce 0x112c35484050d5e) (w 0x60e22886a5007a 0x9c337833b10e9 0x119a132c3f507ee 0xbd413284230f72)) (q (w 0x996202839b073a 0xb8c154c369058d 0xfd41fb802710ea 0xaf612284c0804f) (w 0x1df434b83530562 0x11a423381d703fa 0x23441ea87cb0846 0xd0a160c42308d2))) (q (q (w 0xe6404c834b0372 0x9c1ed85e90582 0x10140c1826501a6 0x114422586a50d52) (w 0xaa2013c6a1007a 0x9c011418386e2 0xb8c45e40278d3e 0x21fc45b41b987ea)) (q (w 0xc0440542658646 0x182c34e80ab05fe 0x204c10e83830306 0x23440fe8697016a) (w 0xc2c189846f0bd2 0x10141d086af021e 0x23c447c42a9807a 0x206c26081d7048a))))) (q (q (q (q (w 0x10ec26382c7091a 0x23441a883a10866 0x174c430846708de 0xf3c2cc85910aaa) (w 0xe8435784050552 0x1a8447d88af007a 0x9e34f8023004e 0x1a5a044c0890731)) (q (w 0xf5444a85990b5e 0x75c0df830b0f1a 0x119c252891504ce 0x101403c84dd08d2) (w 0x23ec154c4391082 0x8c35088af007a 0x218407a4023804e 0x1a7c0138023108e))) (q (q (w 0x9e13782ac8047 0xaba07ac0ed0735 0x82441642c184de 0x45c12f821f00c2) (w 0x155428b84f3055a 0x8e011862a8413 0x87e09680ab1131 0x8e01e88690045)) (q (w 0x10f4169c28b09b9 0xb961fe87b685b7 0x2022173c4a50f19 0x1eda17cc4510896) (w 0x60c34e43259056 0x1aac01183a7121e 0xbe401e4327807a 0x1edc43082a88657)))) (q (q (q (w 0xcac01e844b0d52 0xf2154c3270d5e 0x39c2ac43278306 0xe5404280b90596) (w 0x15f42c3835d06b6 0xe941d1847d0b76 0x6e4194890f07b2 0x1a4c34a83270d3a)) (q (w 0x193c14f82230536 0x19b434c86a30552 0x18ac19586ab0046 0x16ec2be88fe8173) (w 0x6e419483d908fa 0x193c11183270d3a 0x2e417986a70552 0x1a8419586ab0046))) (q (q (w 0x8e01e8869115e 0xb8c0dc83631161 0x132a05cc79307ba 0x211c46040e79046) (w 0xa6e0fa84708447 0x45205ac26f0169 0x2e4457429f8152 0x8c01e862b05f2)) (q (w 0xf602880768047 0x135a05cc43f09b1 0x146429642a990c2 0x220c16341e383c6) (w 0x8741ce42f3908e 0xc9e423884085f3 0xcae25d845f0561 0xf42197c48f0995)))))) (q (q (q (q (q (w 0xa043c643438b8a 0xb141e44345850a 0x76c0ef84ec86c7 0xd9e05b811883b7) (w 0x245a1a2c34509b5 0x16621bdc43900f2 0x66c23743978f0e 0x89e11382148337)) (q (w 0x3d21ccc4390f21 0x232c1ea40f5867e 0xf362be85ba8767 0xd6a21bc32906b9) (w 0x123c449435b8652 0x2ac19488a48887 0x11de19485c688cf 0xd12011c0230d35))) (q (q (w 0xb1a1a2c411097a 0x13861a884ab85da 0xf5c1bec37d0fbd 0x119e02e846689db) (w 0xe6a27fc0a9111d 0x13841a2451b81f2 0x138606e8390868b 0x1ada293c3dd0f41)) (q (w 0x1ac2296c6c3089e 0x944364453184de 0x156e13984cc8aaf 0x15a606f80e109d5) (w 0xb8c1fc81cd1035 0x1b1434984510d82 0xfe22b6c2ed0896 0x15b435b4587839a)))) (q (q (q (w 0x162e02e86b68adb 0x1944358812f0581 0x17ac2d1c2a10532 0x75c0f681ef0d66) (w 0x1aca2d3c69308da 0x132414982990a62 0x15542e985a70866 0x123c25a85cb0b86)) (q (w 0x11ba25ac3fd0d26 0x169e20285318b0e 0xdec36584b50a61 0x1b0434985a70d92) (w 0x14b436386b708a2 0xd4c1a584848a63 0x16a61ee82c70b4f 0x16a436084510d6d))) (q (q (w 0x14c6296856d0a62 0x14c4362844b0d6d 0x16be15086508a63 0x1ae43c9890f0d8d) (w 0x11443608369080a 0x15b4163844b0d8a 0x16c6137832e86d3 0x222c35986b10d8e)) (q (w 0xda436482930532 0xe9c1e785910ba6 0x1a4c22886c10616 0x1b1442086cb0696) (w 0x15b416383530896 0x119a1b4c53110c2 0x1acc32886c7025e 0x1b0414982a11116))))) (q (q (q (q (w 0x18342f5869308a2 0x21943ee831d0d72 0x16ce1d3890e88cf 0x1f743ca86bd0d72) (w 0x17c0d782088b77 0xab408b8261031e 0x155428b84f30582 0x4cc3cc826f0b32)) (q (w 0xa6435986510d62 0xe6c06982930542 0x1a4c35f86710d6a 0x1b1c1a5830b0d7a) (w 0x1b2c22886c10b52 0xd4c22586c51082 0x14c4430856d058e 0x170e14986b28413))) (q (q (w 0x14443c584b904a2 0x123c150865102aa 0x1ae430685eb01a6 0x1f7418e839b0d92) (w 0x1b2c104837710ca 0x21842d488410d8e 0x1b1422886c10a62 0xd2c1a986930896)) (q (w 0x1b120aac56d058e 0xd2c1a9844b08ce 0x1af2104c56d058e 0x1aec298820906d2) (w 0xf742d3415582aa 0x14b40aa86b68413 0x1ae4105860c82ab 0x55416488650fba)))) (q (q (q (w 0xda611580d08417 0x16ba233c28909b5 0x14c635e830b043e 0x17ac3288313043d) (w 0x14c423781ef0542 0x50c0c1860d0d72 0xb2420288690d7a 0x1b1422886c102aa)) (q (w 0x87e35b86930896 0xf542cc85550b45 0x1acc2f583130282 0x11bc0eb81ed03de) (w 0x113c36187b70d96 0x1adc349844b0d8a 0x51c14c851a83db 0x1c012801f01a2))) (q (q (w 0x16ec16b86bb000a 0x914128860d0f2a 0x824363848f0972 0x1b0422786c302aa) (w 0xd4410f86c908a2 0x15b4163834b06aa 0x1e642e286b70d26 0xd441a988410d96)) (q (w 0x1b0c22586c5058e 0xc8418586b7089e 0x7e08783cb0ada 0x7b634981ed0b86) (w 0x16ba1aac17d07ed 0x1aca0f6c69303da 0xa841498651003e 0x12d4363401f8d26))))))))) (q (q (q (q (q (q (q (q (w 0x1b2422886c11116 0x1b2c0f6834b043e 0xb1c1a883531082 0x1b0c22586c50ada) (w 0x7e00f86b7089e 0x11a20f6c26f0885 0x10ac21783f10396 0x152c2ba820a896b)) (q (w 0x4bc48e86cb0582 0x7bc0e585eb1002 0x1b0422786c303ae 0x7c35e821f08a2) (w 0xa84328844b0d8a 0xa6435882930d66 0xc2228dc6b70d26 0x17ac2bd805d0ad6))) (q (q (w 0x11b4185831d0416 0xb2415086510a36 0x7c35e869302aa 0xbc435b844b0d8a) (w 0x112c3628693096a 0x113c36184510d82 0x15b442f81550d6e 0x4ac12881ec82ab)) (q (w 0xa6432886b30d62 0x183436382a10526 0xb1c3ee86cb0412 0x7c35e81550872) (w 0x1b14349821f0d92 0x114422586c30d82 0x7e2b686b7089e 0xf7410484ab0371)))) (q (q (q (w 0x84424d848682ab 0x87e0df846c8417 0x11e2128c1390c51 0x79420a44b5840e) (w 0x8a410a451b82e2 0xd92298c48b090a 0x6640c242d985b2 0xaba0c2c3f507f6)) (q (w 0xfe22b6c26d026e 0x21f4433457b85da 0x16be103847a8b47 0x20b22ddc2070479) (w 0x219a1f1c2bb07c6 0xfda168c36505a2 0x112c36845c3880a 0x172605b835c8b8b))) (q (q (w 0x1bbc32a81310bdd 0x196406a86368bab 0x35432145d78da2 0xf422f3c6df0cca) (w 0x10ec21645e98762 0x18b605b888e8c57 0x3c00680090ce9 0x2400685488c9b)) (q (w 0x3c33c466d801e 0x12e2337c009001a 0x1d416b43438686 0x1a1e1ee83f68ce3) (w 0x146a257c853095d 0x12bc2564693887e 0x12be415846e895b 0x1c7a34ac43908d1))))) (q (q (q (q (w 0x125c26c469b90ae 0x1a8624687d08d3f 0xc7a18cc319058d 0x19b2351c2eb08c6) (w 0xf22352c1e903ca 0xd5c48887df108e 0x1aa60d1862a8d4f 0x8961168225090d)) (q (w 0x8b6162882b01e1 0x1ab621c88f71081 0x1a9e26c86a709b9 0x87a357c40508d1) (w 0xd441e4421f887e 0x4fc1cb83d08d7f 0x91412a86090caa 0xe8425284c10286))) (q (q (w 0x2184208819a8f0f 0x66c02584c08337 0x1362025c41110c2 0x1134331419b8872) (w 0x101433084bd1082 0x1e1a3d0c40f10be 0x21a432f846f03ae 0x12c336478790c2)) (q (w 0x193a025c7a10f0e 0xab2352c46f0d4a 0xf542cc8555057a 0x96c26042bd827e) (w 0x136c13382bd0caa 0xb1c304865f0946 0xba4185814310d2 0x12c3d0866d0d4a)))) (q (q (q (w 0x136c11584c0857b 0x1e8402582bd094a 0xaf618d82c68097 0x6da352c3a70cb9) (w 0x10341fb41b785da 0x19b40d1864e881b 0xcfc17a85488f0f 0x16a617185a88f43)) (q (w 0x16c3dcc407058d 0x121c1a7805b893e 0x6940c2866d041e 0x66400280450352) (w 0x16a43c983dd07f6 0x26c0c08548808b 0x82c24284870356 0x6040d541858936))) (q (q (w 0x121c04d82110a92 0x128402d41a5890a 0x6f4213866d034a 0x1e4c1ee83fb0332) (w 0x6aa02dc0450b52 0x4220d5c17f052e 0xe841d386290f8e 0x6f61ca838f01ba)) (q (w 0x18240de85a50b09 0x26432e865b0b8e 0x69c2a487a1067a 0x6ac328864f0302) (w 0x127c464866b0646 0x1234250822f0462 0x5d40c281a50cd2 0x1e4c1fe83dd07f6)))))) (q (q (q (q (q (w 0x241417880450b52 0xfec0cc878700b6 0x1162d4879307ba 0x11421684390ff5) (w 0xa6410a405b87ba 0x5fe327817502fe 0x105c16284b1090e 0x16a43c983fb0332)) (q (w 0x10b402d844502ea 0xd3a0c2c3dd008a 0x61420582c702fe 0x16a41fd8793088a) (w 0x16c1ee8045085a 0x16c10487b880b7 0xd3a02dc5a90f26 0x18ac3dc866d0426))) (q (q (w 0x16a43c983fb0332 0x5fe02d83dd008a 0x61616284990a4d 0x614464840b058d) (w 0x84c242866d087a 0x1e4c1fd81990136 0xf74022842d0b52 0x12c202dc17f00b6)) (q (w 0x11120c2c66d087a 0x102c0c28175093e 0x16c243834f058e 0x664022842d02fe) (w 0xf742d4879307f6 0x120c04d8218808b 0x114333405b8452 0x10dc1e6847c8137)))) (q (q (q (w 0x48414f417f8652 0x178c0a0865e830b 0xee43dd41a58f56 0x136c25482c6834f) (w 0x218443184da8357 0x6942ea41bd85d2 0x82e24e88d2834b 0xf8a0b2c00f02c9)) (q (w 0x13ec031415f82be 0x1c07c420f89ca 0xe841cd4005800a 0x1e4c1ee88ba800f) (w 0x1c8c189860481f3 0x178418986368423 0xfdc03a84168427 0x8a642f83d68433))) (q (q (w 0x10b2117c22f0981 0x3c2b84231888a 0xfea14bc009001a 0x123c39a429f8ce2) (w 0xcdc1cf433d8e62 0xe7e2128468871f 0xf8e21f84ad0171 0x24006800f02cd)) (q (w 0x586007816082cf 0x105e3b8848f0ed9 0x217a213c4ad09b1 0x1a1b2c36505c6) (w 0x1f2419740078646 0xe4435084ca885b 0x10de103823e8723 0x1632222c88d09b5))))) (q (q (q (q (w 0x120e007800d0012 0x58e007800902c5 0x3c00680090cf9 0x13042688468890b) (w 0x6f60de846e8933 0x6f224dc1f90822 0x13020dec293068a 0xd160de84d908ca)) (q (w 0xd120c9c4050325 0x7cc24d829305ce 0xa4c3c641bd837a 0x6f4140828505cf) (w 0xd162dc85108503 0x1262232c4970981 0x6f414081f90822 0x95421f82e6837b))) (q (q (w 0xb9a0fcc1bd04b6 0x9560de825b04aa 0x6f423484bf0171 0x7e412a828503e6) (w 0x2dc0548616837b 0x3c004868283f3 0x2ac35c4255801a 0x4212dc1f90c1a)) (q (w 0xce42d14011801a 0xb9e05b82408503 0xab224cc0d50309 0x68224dc24b0256) (w 0x12a612e825f0076 0x16ba1d5c5830755 0x96c47944bf8652 0x111c39744fb8d72)))) (q (q (q (w 0xb6c21f85278e5a 0x160e1d6855c8ae3 0x16961d783ad0ac5 0x160a17ac2f50861) (w 0x6240bd4431875e 0x12a40b5817a8b07 0x10dc10385bb0036 0x5ea2d4c53d0fc2)) (q (w 0x12343c745af8036 0x1cc419e84b48bab 0x18ae1ee872a896b 0x6c273852302f5) (w 0x68e0d188008c9f 0x137a338c59507a1 0x1014260468381c2 0x1e1e0a187f48d43))) (q (q (w 0x1e3639987f51125 0x12c2206c17d0819 0x113c388435386a6 0x92c0a186168963) (w 0x1e4e225872e8f1f 0x152c24d87dd0c2d 0x5dc2b4859e8f43 0x10dc12f84b50036)) (q (w 0x1f8429e85dd0f5a 0x9bc261867f0dfe 0xcf44198731040e 0x1bac26187330fea) (w 0xcb423e433d8d72 0x149429585a8865b 0x6c057803b09d2 0x8f421b84b584be))))))) (q (q (q (q (q (q (w 0xab42a587e10a7a 0x81c13781330f6a 0x10dc25a825c8b53 0x81c3f0853d047a) (w 0x1bfc2d487270f42 0xfa4398826f0cfe 0x11843cc44b5902e 0xcf43c784b48b53)) (q (w 0x1ae4375881707d2 0x12d63ee8726867b 0x1e3e09586170266 0xd06245834f0681) (w 0xd3e2e988050721 0x126a19ec4b10679 0x185c12d824b1096 0x55439643918d72))) (q (q (w 0xcf43888817089e 0x137a0aac65b0da6 0x67c0ea433d8166 0x97402a81790f43) (w 0x1f8429e81190476 0xaba11dc54b0a1a 0xa840aa47ab83ae 0x1f0e02e871082ab)) (q (w 0x1caa0aac29302a9 0x111c224872d0d0e 0x7a40ce81970e5e 0xa241458680832f) (w 0x1f1e208872e8f8b 0x24423e4c4090d29 0x1f3e21f84dd0f22 0x1cb4395843d0345)))) (q (q (q (w 0x1f3c39784470892 0x1fd4246882e8347 0x230426b84690e66 0x1f4c4928488887b) (w 0x1c9415880e50a96 0x8cc1d083bf048a 0x1a0424f80a109b6 0x65c3e281d703ca)) (q (w 0x5f41ee80748143 0x1e4c03142338e56 0x211a031c06b03de 0x65c3e247938f22) (w 0x151c39947d18e6a 0x1f4426d848d092e 0x1e2c3c28725077e 0xac42a5854f0a1a))) (q (q (w 0x151e0eb824b0e6a 0x1cac1ee87ff0431 0x1cbc22384490e5a 0x1b4c0e681970142) (w 0x196c37581550e6a 0xb1c40d84408143 0x65e26b84870846 0xff41ff83550e55)) (q (w 0x1ccc21e84b70e5e 0x123424b84d108fe 0xe741cd8335032e 0x65e06980e50e4a) (w 0x1cbc34a844d0e59 0x5f40cc872b0892 0x86602a87a08333 0x14f4286811704c2))))) (q (q (q (q (w 0x65c1df872487ff 0x153c3c583ff01ca 0xa2c37582ad0a96 0x65e3c387c50332) (w 0xe6c23f83f7102d 0xffc06980e50e4a 0x1a0425b819907fa 0x123424b849f0e66)) (q (w 0xe841e8443d89b6 0x154c3c58595087a 0x68c156854b0a9e 0x136c1c18910887b) (w 0x65c21e87f5092e 0x222439541978dd6 0x1cb4209844d08de 0xb1a21ec439058e))) (q (q (w 0x111c224872d0466 0x1a040cc843d0e5e 0x136c26e849d093e 0x11fe017807e8883) (w 0x111c22482330e59 0x133c34087910e5e 0xc8c3ea4233893e 0x1c9407282330912)) (q (w 0x11041d083bf1222 0x12d40cb82670346 0x1cd432d86d30142 0x151c32d40a182aa) (w 0xfa440b41978d72 0x13a4292817b0467 0x1ebc12080e1002e 0x81428687e107fe)))) (q (q (q (w 0xe440c381990a96 0x1bfc13387c50936 0x55439a86d30cfe 0x1ae430b824b04b6) (w 0x68e0d18440840b 0x1eec0a687c30be9 0x1e1408c80d30e4a 0x1c9c2a5850d07fe)) (q (w 0x1f14102849b0332 0x1ae436981a304ce 0x96c30b81550e6a 0x185c32d825b032e) (w 0x1e12102c6d302aa 0xf0c39287271102 0x8141c8c3a1077e 0x1bac36980a104b6))) (q (q (w 0x2860aa87350cb6 0x81624684970f19 0x2104220c4b10e59 0x1124315872c8963) (w 0x12c43974547888e 0x9b410284870a8e 0x55439a86390dd6 0x652102c0a10da6)) (q (w 0x17d4449806d0802 0xafc1a48447089a 0x13e404e81a100c6 0x14042d084e70a56) (w 0x6c426f84e909c6 0x8e401b8203046e 0x3f407d80af0166 0x227408b825f04c2)))))) (q (q (q (q (q (w 0x153c286853d0a12 0x1bfc157854b0a9a 0x354136867f0e52 0x196c37586b903ae) (w 0xf4439340638742 0x16542708725076e 0xab42a585530fa6 0x9b424483230f0e)) (q (w 0x722036c3a10dd6 0x66407e86810092 0x15341ff850903a2 0x133c3fa82ad0a96) (w 0x1b424b849f09a6 0xe8406a86eb04da 0x1b61c187f48093 0x12204ec37f0fbd))) (q (q (w 0x1cd4062820500c6 0x28431c865b02aa 0x14340c240498da6 0x152c24d406381aa) (w 0x18e430b826d00c6 0x28402486eb0cb6 0x1cd2024c6b90da6 0x139a031c26709b6)) (q (w 0x63432740a18a46 0x12dc3d6843707d6 0x19fc39487330fea 0x9ac35c8731040e) (w 0x1cb207dc6eb04d2 0x201c340844705b6 0xfb439583f7033a 0x45a0cac3d902f2)))) (q (q (q (w 0x57c0708263006e 0x9240afc0af0166 0x12940ca85bb0486 0x18c246847901f6) (w 0x1f8429e85dd0f16 0x1cd42a5854f0a1a 0x9ac35c8731040e 0x90a031c6eb04d2)) (q (w 0x177423c819502be 0x81c28687e10a7a 0xc542fa415f8e62 0x1c9c0f481e70e5e) (w 0x79416d8526832b 0x6740ca8680833b 0x1234252815f0b1e 0xac43fa824909b6))) (q (q (w 0x75c39a86b900c6 0x1bac134826b04ce 0x7a4356868080c7 0x112c227872f0e5a) (w 0x57e39a8711033a 0x1f14268841108d1 0x16741198176832b 0x11f4059841f09d2)) (q (w 0xe6c02a83230232 0x3840cf872503aa 0x97406980df01ca 0x143429e85dd07fe) (w 0x1cc4103867f0dfe 0x13042d487c6833b 0xab415782450fea 0x6640ce854b0b1e))))) (q (q (q (q (w 0x1bac35c84db0f8a 0xc8c1cd8724833b 0x97c23d80d301ca 0x10f20e4c53d0bba) (w 0x13743e786810332 0x128c2d4872f032a 0xab415787f5094a 0x12340e4854b0b1e)) (q (w 0x1bac0aa8735033a 0x1b4c35c8731040e 0x5dc2da4195896a 0x76c25b859f0b82) (w 0x1ccc3fa82b108be 0x111c375867f0e52 0x11240bb419d8892 0x10f428f872f088e))) (q (q (w 0x1a040c3819909ce 0x11e407d84a50946 0x153c3f085dd0f16 0x81c33f87290a96) (w 0x9a413586b90e62 0x110207dc48d0dd6 0x81c0ce872f0872 0x1bac13486b90e62)) (q (w 0x99c26d848d09ba 0x13742b880fb0286 0x1b4c0ca826709b6 0x5540af81550e6a) (w 0xab207dc0490cb6 0x97c29e854b0f0e 0x1ae43988207030f 0x1bac31c826d01aa)))) (q (q (q (w 0x12432d80fb0da6 0x3540af863881f7 0xabc2a5853d04be 0x57e32d86eb03ae) (w 0x68c07a82890429 0x14f412f80e50e4a 0x1b4c3fa82ad0a96 0x80437581550e6a)) (q (w 0x61a0cac1950286 0x57c0ca863901aa 0x196c37581550da6 0x14a0afc0fb0402) (w 0x5d4084810b028e 0x85c0058097011e 0x71c02941878436 0x23c084810b028e))) (q (q (w 0x16c298800b012e 0x61c26d84dd0902 0x57c133826d0c72 0x55439a86d301f6) (w 0x12439840538dd6 0x1ae43698201040e 0x75c42582aa8093 0x185c125865b04b6)) (q (w 0x8ec24d405b8d72 0x185c35c825b0496 0x126202dc65b00b6 0x472047c0d50b2e) (w 0x1c9443d839b091a 0x14d406980e50b6e 0x1cc4031843709f6 0x196c12d8735032e)))))))) (q (q (q (q (q (q (q (w 0x99c35c86170496 0x1bac02d826d0c72 0x99c0d1873480c7 0x1bac02d826d0c72) (w 0x554024805300c6 0x21fc27d40638da6 0x136c246847b0646 0x13c42db87850e4a)) (q (w 0x1cc421b85390a6a 0x92c02d826700c6 0x1b4c029861704b6 0x1bac0aa87350d72) (w 0x1c9a029c0490cb6 0xefc1e187250f3e 0x20a202dc3a10cb6 0xcc26f406381aa))) (q (q (w 0x227408b80af0166 0x3f40d984e701aa 0x97c2a2850b09e2 0xabc1568249048e) (w 0x1ae433f87290dfe 0x18c06a83a10dd6 0xce32d805b0c72 0xe413187d7118d)) (q (w 0x2bc05984df006e 0xe60728115022e 0x1cbc0a3831b08fd 0x139c0ee81df0bea) (w 0x1bfc08b803900aa 0x75c072867f0e52 0xfc03682b11102 0x24441e187250e4e)))) (q (q (q (w 0x9b41348639077e 0x1bac35c803304d6 0x23a019c3a10cb6 0x96c1c8863904da) (w 0x12402980330c2e 0x55439a86b90da6 0x196c3c7865b0dd6 0xddc0a240338dd6)) (q (w 0x12624688408073 0x14e1eb83790631 0xca02dc49709b5 0x14f442740338542) (w 0x13cc42740638a96 0xa4c019406d8b32 0x23e40d82c68067 0xcf207dc0df0d05))) (q (q (w 0xcc34e40fd815e 0x42e44488508067 0x5bc0bb849108f1 0x127426d411d8b3a) (w 0x55621c846c828b 0x196a0afc31d07ad 0xd44047418784b6 0xe9c072834e832b)) (q (w 0x1a7414e8032832f 0x3943f381968333 0x67618d8850832f 0x68e203831b08dd) (w 0x14a0d9c19d1225 0xa8434e405382a6 0x1c7a0e3c78f0cb6 0x18ba0e4c767089e))))) (q (q (q (q (w 0xe9c3a141df849a 0x131425c41e78eee 0x3a2101c5c1055a 0xd82074c4e50a0e) (w 0xac2102c2b50572 0x22da10ac24903ba 0x203210bc0b70fe6 0x1aba022c80f008a)) (q (w 0x226210dc1c5037e 0x1c72119c2cb061e 0xe1a11dc44f088e 0xaae260835105da) (w 0xafe27a85570c19 0xb2e27a88590c21 0xd6412d80ad0c11 0x1854227861e85b7))) (q (q (w 0x58e00681628633 0x1f2219ec7ed06cd 0x1a94335434983f6 0x3ae39c80ea869f) (w 0x1aea172c2e50de9 0x421acc725016e 0x19f2008c009001e 0x11ba1bbc0ef01da)) (q (w 0x5042f043798812 0x93425d43838276 0xe464308106870f 0x1c820efc1df0c8d) (w 0x15821f6c6b7049a 0xffe0068009001e 0x34004800f0abd 0x81c194847c8803)))) (q (q (q (w 0x1dac1d3873c8823 0xa340e18106883f 0x70e0938632820f 0x10f609381310bc1) (w 0xe120b2c1650681 0x9442f143418696 0x48c31e4251887a 0x4cc0968610870b)) (q (w 0x4cc09f8608887b 0x3c0b38164827f 0x18dc1d88722801f 0x7c40fe840082cb) (w 0x1b9407287448763 0x3400481608883 0x58611a82da801b 0xf8a16dc1f70761))) (q (q (w 0xf9c2d543b182ea 0x3ae38080ea87c7 0xe22223c28b0f9d 0x484321438991b6) (w 0x114438e445f8cca 0x1c5223cc77b0eba 0x1c8a23dc74708a2 0x11442fd447f88a2)) (q (w 0xe1432f448180ba 0x1882128c2510bee 0xe9c39d438588be 0x121e13985cc88bf) (w 0x1d8a24bc44f0e31 0x4c418a447f88fe 0x1dbc2248760862b 0x10f409f86548893)))))) (q (q (q (q (q (w 0x1fc080807a8933 0x40614e802280f7 0x128e04f814701a1 0xbd20e1c1c30ca9) (w 0x1e2c19542f58352 0xcae2cc85930aaa 0xf54230845d0d15 0x4cc314432b8656)) (q (w 0x196209dc1c30276 0xe6a0e1c6e90266 0x4cc33044b1877e 0x4cc2a444b58de2) (w 0xefc32344c18cf2 0x133e26a8792898b 0x134636d84510da1 0x1c6a24bc4970eb5))) (q (q (w 0x125e24b844d08a2 0x122a269c2a10045 0x17ba04bc0970132 0x2661c186330272) (w 0x213a09cc12b0c29 0x2944754383903e 0x5860b081868917 0x39a0c3c3350085)) (q (w 0x10140dc4335891e 0x135643581868373 0x1d92165c2cb0d65 0x178226fc23b0896) (w 0x1812270c12f024a 0x70c38a44e380ba 0x1d2409986f28387 0x197409986ec89eb)))) (q (q (q (w 0x13ee27a866289f3 0x18cc30881210ca9 0x14060f780228243 0x1e02283c12b0c0d) (w 0x1bca284c49b0152 0x1c4a285c6e9089e 0x1cda28fc73d089e 0x1144378452389f2)) (q (w 0x114439d45278dd2 0xa4c01145318e26 0x137e26f871a8a8f 0x112c389423b8476) (w 0x1942c645498e7e 0x65e29f819680cb 0x1dba283c1250a0d 0x72c01145578896))) (q (q (w 0xd4443283c68ac3 0x1c8c227876a878f 0x163622587708ae3 0x1ba432c812f0be5) (w 0x18f4092865e8b2f 0x1d222d0c13b0dde 0x4522d4c715089e 0x7bc0d145ab8fd6)) (q (w 0xf7419983c88b6b 0x173603384c08667 0x1afc1b6c36d0fbd 0x73401145e1878e) (w 0xb8c24b819507f2 0x17841e3891105da 0x1bd22f0c3c706f6 0x178411d45f58f4e))))) (q (q (q (q (w 0x17ec19984788bf7 0xcce1e3836d0bc2 0xdb63a5844b0e29 0x1e541c581b708f1) (w 0xf0c2f083510bf6 0xcca1c5c3c70666 0xe2c1b883c71222 0x1b4422786dc8667)) (q (w 0x182409a86288717 0x1932090c1210a0e 0x8a09ac1f503f6 0x6041fd41fb8532) (w 0x4dc2f143c785aa 0x4cc33445078c52 0x10e435345e18e9e 0x138627085068bf7))) (q (q (w 0x1da2283c69b0e41 0x1e6a303c721089e 0xf4a17ec30505fa 0x145c2c781170602) (w 0xbf41c985890fa6 0x162614986aa85fb 0x584328460d8dee 0x794011416184b6)) (q (w 0x185e3f6836084b7 0x1c4435b862d0cb1 0x18e614880328c57 0x199a327c05d0231) (w 0xa84355465b8542 0x1dfc01346618cce 0x1dfc08b46798f52 0x45a33ec0d50ada)))) (q (q (q (w 0x22c2ac467f81aa 0x70444b408b868e 0x10ec35741c191c2 0x32404181148877) (w 0x4cc3304083814e 0x218404040a78c1a 0xf5e0ca83d68193 0x29e05387dd0e99)) (q (w 0x29c311812b0cb5 0x29e35585890dee 0x12e22acc1290c21 0x185c08d4589891e) (w 0x81c06a82168cb7 0xd6e2be835a8cc3 0x12fa1e6c3cd06c1 0x12c33443838706))) (q (q (w 0x1a0610386de8097 0x8a15fc2bf0595 0x96c3c842cb8f7a 0x1a2e21c82f28d07) (w 0x136a169c43f05a5 0x166c31e469b908e 0x142234ec6ef0dae 0xb841fa45098256)) (q (w 0xfb437442e1917a 0x1a96055835c87db 0x1fa0c2c0d70309 0x18e235cc0690056) (w 0x71e0e386eb051e 0x8ba147c3a707a1 0x7ec019422b8456 0x27604e80528067))))))) (q (q (q (q (q (q (w 0x1f7c1e08407095d 0xf060c88902845f 0x106e266841b0725 0xca42c285790b91) (w 0x18e6092859a8b0b 0x2fe05f80c10abd 0x306371824d0d99 0x1b1c33380a706cd)) (q (w 0x1cfc07286de8d7f 0x10f621e86ee8da7 0x10560b8843f0829 0x121a0c2c3ab0309) (w 0x226c1af43ab8fb2 0x9a375c0ad0db7 0xd7a378c4370fca 0x15d435f8711860e))) (q (q (w 0x199c36380b70a1a 0xc4444b876c8e4b 0xe043a683d50616 0xb0424d81d70c46) (w 0x1d7c392854b0b1e 0x9bc0c1873108a2 0xa4c14e86f70d8e 0x29c26986670d56)) (q (w 0x1bde225871e8703 0x93431181430ee5 0x1e5431147258496 0x1dca311c0a90e62) (w 0x1b1c1c0c24d0702 0x188a393c775053a 0x143408c87298d7e 0x1dd439380270a96)))) (q (q (q (w 0x1b1c2698667014e 0x210202ac055053a 0xeec15687730baa 0x99c39286af05ee) (w 0x17ec1ef8041058e 0x1a5441f842f07fa 0x74c02a84390732 0x1b1c38f80a7039e)) (q (w 0x10e44374041853a 0x101c2c34055858e 0x15421c85ad0732 0x235202ac83f07be) (w 0x10e435783df0d16 0xc9c3a041cf8732 0x98425b80e5091a 0x152c2a7853d0f16))) (q (q (w 0x73c3b9824d055a 0x1a541fe85fb04ce 0x1540cf81cb0732 0x1b1c2698667014e) (w 0x2dc1b04055853a 0x227c1fd87310592 0xbe41cd84290646 0x1d7c3a08645043a)) (q (w 0x114406980e501aa 0x199c29e857504c2 0x73e0cf871f09a6 0x29c2a58381004d) (w 0x6a40e881ce83a7 0x168a0e7c29d0d8e 0x34c3a08731104a 0x238c3d486bf014a))))) (q (q (q (q (w 0x199c053805d0c9e 0x188c120432789a6 0x7bc0ea817905ce 0x73c39383270c02) (w 0xa7436384d30cce 0x1543ba826f0082 0x10638f87e10a1a 0x180402e87290c9d)) (q (w 0x11443af80410b6a 0x1543ba81d30a1a 0x199c053829d0d8e 0x8c38f876d09a6) (w 0x183437086f70392 0x15629581a08083 0x29e12580a91029 0x726125812b09fd))) (q (q (w 0x73e06882ef10bd 0xd9a0e9c1510101 0x10f2177c0b70c2e 0x186c32f83278256) (w 0xd3c32f43618932 0xbae175831e8703 0x227218fc0ad06bd 0x4e432c43ab8756)) (q (w 0x7dc12c82b28273 0x195409185ee8777 0xc9a217c4e10c66 0x5441dd4327818a) (w 0x29e09580a682a3 0x19f20adc15b0441 0xf941e04221824a 0xf0612786ea8777)))) (q (q (q (w 0x1942045c2b90115 0x37431e43e59086 0x1386271866a887b 0x13d206bc0d705f9) (w 0xa6436e44e38526 0x113c28f82fd01ca 0x111c32044f58046 0x138c27a841f0752)) (q (w 0x147c11d802303ca 0x422271c5a9089e 0x3943684107820e 0x1be227ac6590e26) (w 0x30435844ff8bc2 0x1bd4126876e8183 0x71446045878d8a 0x934013405b80b6))) (q (q (w 0x168e1d38722838b 0x204431882790dc9 0x119e24f84668bab 0x1d822d1c5a30e25) (w 0x1dd22f0c72108a2 0x984131826f040e 0x183626983608c03 0x18f437781370bed)) (q (w 0xc4437440998132 0xc3c2d241378dea 0x56a188c3d107aa 0x97c12e803b035e) (w 0x188e14983608c2f 0xf6034802b0079 0xe4a318c37b092d 0x20f43b443938b02)))))) (w 0x2c0c6f30d86 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(2,837756402579759239),(3,120406858768467),(4,98967590600839),(6,98967590600871),(7,8966099522201434030248),(8,810742502202146832),(15,1490998),(17,174),(19,11806479192865622130720),(25,14362787926),(28,1121528813467697312),(30,435807790716356108556700885127),(31,176478126571552),(32,16241868914),(33,128657626194130),(34,16308748318),(36,1139543212648267893),(37,9335137963375833579550),(41,123709823328401),(42,1819512526527094794),(43,37782916796576829731733536),(45,1139547611231649965),(49,11843327642267988451354),(50,70728027169676516144496746),(54,13023919262985399754778),(58,127008761258150),(60,139104396075209),(61,62871116281940435107168392),(65,86448526531346436739768339),(68,8929215044004330766538),(69,2028471242300489109506482273075206),(70,916177787583101432530488442964),(71,16174973104),(75,133605830647955),(76,1008911880117420065),(77,1058472916629209118),(78,139103321661585),(80,10884029392041627942946),(83,2398324453952106733582),(88,8296213655892576140887563882840074),(90,5050916748228279694518374927654944),(92,1139544862318100653),(95,8855405529915917942896),(96,9150449853955188408377),(99,8929278094949205328084),(100,8154253602084701175944),(107,29319845736435318991872029),(115,37783211921949166198521888),(116,1825580289944514897476308764278790),(117,539779337260333621221463228444),(120,9298244509318174605513),(122,1094495670428213395),(124,8966176093294126874824),(125,117570471193471488694116358),(126,117570471175457090184601610),(128,183),(131,5111711971772808855189187672096916),(133,1085497268072161446),(142,549957784193497929607120731413282958934050),(144,864778000343957537),(154,8892168412026620747834),(155,1080969470195408960),(156,711652309243273249),(157,864778000343506977),(159,711652310518341665),(161,2039961),(162,1139544311153205436),(164,777500098112323837167787278395),(168,869298093518168209),(170,1139543212648169648),(173,32040223802813787805122570),(175,1085491220019675281),(176,963870386419859479),(177,98967590625448),(178,1134992874514653262),(179,124806650757288),(183,14905419600110310195234),(187,194620672491619),(189,1324114368224616454),(191,4243192539750297124886),(193,2040023),(194,37782289539703984942719001),(195,1094503367077224661),(201,75264524642109965081100456),(202,16175046832),(203,1032515439619671655611281924127),(204,14362820694),(205,1139544862318485692),(206,1085497268072161425),(208,1342130966025822218),(209,1085494517279621265),(210,1008911880251637793),(211,1013430323420307610),(213,1139531665427103925),(217,76473450484245341574242449),(219,133606435250377),(220,1121528813870399702),(222,139104932995265),(224,1121528813870252205),(225,1008911880251097121),(226,96718677800160054364004384),(227,14362001441),(228,2398324455051618361358),(231,8154289630882257092756),(233,62871263855890825760309384),(237,123616834470152191827386402),(239,9150404801458388541468),(241,277328793864097631546246447120),(243,9298276025712023183453),(246,37783396492972694656450592),(252,963853886832238615),(253,187),(257,1020159311048953521964807815200),(258,188022327369750),(260,133606435250389),(261,1139544312226996437),(262,11289920813158069854226),(263,193138594659002634868287946758),(264,1134986279256858705),(265,702640713217220636),(266,11806208971389213605905),(267,26296202859679909463449626),(268,792729752825061391),(269,1121528813870096557),(270,121510733349021),(271,1139543210836074669),(272,19647221500728248306376718),(273,9335174031210750632136),(274,133605830893749),(275,851282596369686674),(276,123709018407072),(277,136904768463029),(278,9298244509318174744777),(279,9335137995815923720368),(280,9298240006267967209642),(281,3579060206902842753046),(285,1966314),(296,1008893188419747873),(298,1008905284121591904),(301,16174686381),(306,708168201471382084932696539167),(320,1094495120403939478),(327,1585335794821455904),(331,1116991675178483832),(333,8892393620597372199057),(335,1040455773099180166),(340,139104597410001),(341,75264635291046463315312792),(350,132505379938449),(351,1116998272919207993),(352,11806479192865622065184),(353,14794739153262386675778),(357,127558852821175),(359,12027736546106405347334),(360,8523382168583801094294),(361,1139543211641249949),(364,1035946125889290374),(365,869293696008462448),(368,1044962122311319761),(370,76473228997194221915807808),(371,11437373169657520111647),(373,131957033533649),(375,26297162157928485549760526),(377,1139547610761879752),(378,1058470171944280203),(380,986399382491603098),(382,29319845736435318991872026),(392,1010265462141132823406800551968),(394,1585329197751197713),(396,15704719384),(399,1540278906014588953),(402,9335137998015416770772),(403,1008911871862104089),(405,4464621025926280839200),(406,7505328435577908255056601729613842),(407,14020088512500852293692),(409,133605495619799),(410,309521584070553915114385768480),(414,12654858277971051143182),(416,1117015867253219528),(417,4464634536726974890016),(418,3039519),(420,9335137998015349203089),(423,9298140884736309698590),(425,138555110105268),(426,1044962122311000233),(428,8043744286519219970071),(429,1932107468168159302),(432,1008911880251703329),(433,1008927827197239452),(434,121510464995478),(435,10551929453568162258958),(436,57128423418805974448898184),(438,16107962464),(443,986374640459890766),(444,1085494517749383337),(445,16980517099),(446,139104932864221),(448,9298167939323516395550),(449,287236849089221411937397956634),(450,8855148809893817745441),(451,1693419987324641335),(452,74961702814824861019668632),(453,15704997946),(455,8117553797862142460051),(456,7711459685072970612876),(457,1445706064028319770),(459,1589806406348177440),(460,1139543212648112304),(463,8892389116999019921579),(469,37781108803955435071840278),(472,9335169527061702738093),(473,4464634540575601328160),(477,277330306866150144393750085666),(480,36574249186331140179812377),(483,1040455773166362759),(486,1670883296013762582),(491,1085491219214500000),(493,436892596644823057),(495,16242229475),(496,16242262243),(497,277331515939597768003812868140),(498,7084369466306188484638),(502,1116998272918601785),(511,810742502202245148),(512,1080962878159519856),(513,8966203116541158547657),(518,1121523315976298665),(520,111829881506892948957519927),(522,9335169526511208628397),(523,9298249016208954138736),(525,940939006552453628518105317402),(527,9298212975316300472413),(531,9335169527061367193780),(534,13688047119174080364604),(535,864778000343892001),(536,122408351372412926619615298),(539,11437499272096421175318),(541,9187564045425672847533),(542,8264843959346414444571),(544,9298140900131283918875),(545,37783396492972694723559456),(546,139104597278893),(547,1139543208688459933),(548,136355549855864),(553,1819515829223211086),(559,8486484127351483146333),(562,1139547611231748280),(563,1139544311152943261),(570,931024605758256125913531342870),(571,36574286205931623916429337),(572,1966310),(573,15436873824),(575,16913318012),(576,1035907084434268175),(577,1053941280395296874),(578,98967590600782),(579,11585118260681968443421),(581,1040449725516537879),(587,1917158),(588,864778000075071521),(589,11806208974138932191257),(593,55616380669045303061651592),(596,94911671576630870917136428),(597,1908948),(598,9150688575525389566132),(599,1085495068646342832),(600,1139531116342124698),(602,8486367051903113371681),(607,111829918476942290041921591),(608,58034269170230913495998497),(610,9335169515515353694236),(615,9335137990317962666160),(616,15436562490),(617,159),(618,8966171585845403492552),(623,16108044394),(624,9297870661063897899023),(625,8634085152670979055647),(626,14647012050793696149510),(627,14315123789751604543522),(628,14942159955973048975366),(629,15089733908562725388294),(630,1139547610023592096),(631,3449143),(632,3514655),(633,3547451),(634,981886983951990811),(636,8043645194133748531233),(637,8634085138376321482785),(638,3481873),(639,9150593972440189042721),(640,16174686353),(641,3449113),(642,3547417),(643,1135043461780512846),(644,2398346975798534291481),(645,15705047104),(646,3383583),(650,9150593972441799458873),(651,3547423),(652,14499591230488700059682),(653,9150670557827942441133),(654,14499591248083033849922),(655,15705260122),(656,3579082717203525926944),(657,8265123235304366096417),(659,15436611648),(662,15704965174),(664,15436824666),(665,1445688469694529562),(667,1292586425543950368),(669,3547447),(670,3383611),(671,3416379),(675,193),(676,16107913306),(682,3547457),(683,136355548954703),(684,7084234306634415071249),(685,14020088505352482938909),(686,14942313105852063088706),(687,1080944184179867760),(688,1450155),(689,15052993570294320398402),(691,3383631),(692,123615100291544634567647238),(693,3481935),(694,11806208973588706598929),(696,16913350780),(698,3383639),(700,3449175),(701,127007083511974),(702,3514711),(704,792356587177400500631468638240),(705,1324114368828596230),(706,12802558351145194414111),(707,9150666030035837517881),(708,1693422187489157176),(709,819684821075894287),(710,138554572243023),(714,3514721),(715,864777999538044961),(717,11806208973589243494429),(720,1008911880251736097),(721,1135026959375114318),(722,123315045737123898500644930),(723,16309305557),(724,15705309280),(725,16926990787607296603275286),(726,132506990485703),(727,1324114368224616471),(728,114852565094406981989965883),(729,4612203985716957077583),(730,1085494517279613073),(731,3416435),(732,3449203),(733,11437499272096421175334),(735,11585118263981107462170),(737,1121528813870399654),(738,12483174458),(739,4464634531228745654297),(740,1540278906819895327),(742,3894655970672827581642032573849633),(743,11584848044704326213661),(745,3416445),(746,1135009371148263485),(747,837756402579128347),(750,3383667),(752,16644882552),(755,8855274911783164182555),(756,1585335794820972573),(762,8855301932278463569979),(765,1139543212648104124),(768,777502515926371432365142917146),(771,16644915320),(774,123158188458017),(779,6368939089060312379133258705018920),(785,1008902534402867233),(789,529893348768457662137108791310),(790,26296202859679909463449614),(792,16980517094),(796,11806208973589243486237),(799,8486340030308973068315),(806,837768498281513018),(807,10551893412126692392977),(813,26297162157915291007500302),(816,284752505349182113926925770781),(822,810742502202261534),(823,864790096045736000),(824,235851754471456),(826,837749804301860922),(828,309512515282083774287235506190),(831,10551803340134145040398),(832,8855274888140710928435),(833,132506990485677),(835,1094503917638443174),(839,72846488431799445993488416),(841,9335169526511208620205),(842,1139543212648366256),(845,1139544860841803964),(846,792349332072929274772731658272),(847,1139547611231781052),(848,1121530463808970936),(849,130307766091985),(850,1540278906819698713),(851,139104060244156),(852,1085496717980590253),(854,1139543212648267957),(855,1121528814205984944),(860,62870636662092568835793031),(873,8855419042361449373723),(877,34759827362673827502284822),(885,34759827362673827502284825),(888,309519768837001462063827255318),(904,1540278906618298383),(956,16644964472),(958,1736913),(959,2629919),(961,11437373169657520209951),(962,10551947470165694996502),(964,1292568830941724704),(965,3449209),(968,132506990485680),(970,1761433),(971,4464634536726169583648),(972,1585320400517603359),(974,36574286156372784414244886),(977,86441553801713007995387935),(978,708131022280062442320593084447),(981,1441249191900184608),(982,11437526296992653131814),(983,10551974489564368805902),(984,139104596893867),(985,2629947),(986,309514328670813196232205615135),(987,1139543212648366288),(988,132506789404884),(991,1139547611231568050),(992,19647258394216945615552526),(996,9335137998015349260457),(997,2892097),(998,1445708812874547232),(1004,2580767),(1006,1843353),(1007,139103322218696),(1008,3383607),(1009,176479737380920),(1010,2629943),(1012,2810167),(1015,3210048751038095417370),(1016,3088727),(1019,1044962121573015718),(1020,14315123807345938333762),(1021,16107421726),(1022,16107700288),(1024,1094504467595583658),(1025,1139543211977187537),(1026,3416411),(1030,15436333086),(1031,15704768542),(1036,132505111175335),(1037,16174882992),(1038,16108044462),(1042,120410953375944),(1043,3039543),(1045,132506252378321),(1048,9298275992726473170974),(1050,9150639008432972570679),(1052,37782916774041237999468570),(1053,1085497267602194576),(1055,1139543212648317098),(1058,13651108582383788974135),(1059,139103053766856),(1060,136355885498548),(1062,139104060407989),(1063,11585073225236054728730),(1064,1085497268072218825),(1069,1728712),(1070,7084252354570109820987),(1071,1810632),(1072,1810641),(1074,1843415),(1076,2040033),(1077,123709890977992),(1080,120960977641674),(1083,36574286156377732552261664),(1084,1094498968963555482),(1086,118211594494102),(1087,120960977616923),(1088,157786428899360),(1090,132505110650929),(1091,309504657042854804172140847118),(1092,127007620407462),(1093,1099011915513651410),(1095,16926990841650492131688462),(1097,4464634519132641361952),(1099,1121528813870252208),(1100,3579060207452397240342),(1102,10551803340134145040406),(1103,968389931986124938),(1105,16926990841650492131721238),(1107,1585320400450560032),(1109,9298280541963685781712),(1115,10551929453568162258970),(1119,16711950536),(1120,1139547611231781084),(1130,129758144512218),(1131,1139544312227045589),(1136,1121528814205984976),(1145,284744042757759830836367278102),(1150,1139543212648317146),(1155,76171477315286115515269330),(1160,139103053611165),(1166,1139547061408858332),(1168,1085494518957547718),(1169,1085494518957662409),(1173,1058466873409249419)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404126,get4 s2404126 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404126 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2142322c44f0c81 0x191431b4651887e 0x18dc13686e88c8b 0x199e22784828cb3) (w 0x190a33ec1e90f91 0x1ba2345c665024a 0xbfc3cc41398272 0x163c288857906be)) (q (w 0x88436b46bf8a1a 0x1b1e31e865f0dde 0x18e204bc3dd012d 0x512299c26d0a66) (w 0x85c32f4145878a 0xa6436646e18d7a 0x1c7e28b87850def 0x172c1ea845d0975))) (q (q (w 0x1be415f871f0b32 0xb9437d445d8046 0xa3c25d845d0616 0x1c7c2cc85cb07aa) (w 0xf2c19382bf0df2 0xb9630886b30152 0x10dc00b803501d1 0x1ebc08a80830482)) (q (w 0x172c28b85050a76 0x1bec24785e90972 0x1b9c1ea830b0f6e 0x2a41e583270cee) (w 0x14ec21b86f6806b 0xd409b40838152 0x172c1ea84bb07fa 0x1be417280830b32)))) (q (q (q (w 0xf2c19382bf0d66 0x21aa01ac0230c22 0x1f74090408386fe 0x112c37a41378b42) (w 0x17fc097866485cb 0x1f742ac43278dea 0x1f742ef437f8bde 0xdfe1bf812b025e)) (q (w 0xb1a22ec48f097d 0x1e12104c209036e 0x80a25fc0270efe 0x80e2bf85750aaa) (w 0x15e22d846100ad 0x3600681670b85 0x46408a805901f5 0xe8435681e680b3))) (q (q (w 0x10614c804081f7 0x1aaa038c0710195 0x93c12040418082 0x121c3ec867e8197) (w 0x11861cc85fa88b7 0x121e148829d0d2d 0x18ca282c1290c9d 0x112c310455981ba)) (q (w 0x5222f7c6150bd3 0x526020848d0672 0x1fe20adc15b04c1 0x4fa1d1c3a3074a) (w 0x4fe305861b0542 0x17aa0cbc1970081 0x17439043a58b16 0xedc1cd458b8c06))))) (q (q (q (q (w 0x182e3c886a68bd7 0x46a26ac4d50081 0x2dc0728411068a 0xd1617183f88237) (w 0xd1233bc7bf0081 0x21940fc43458816 0xf5a353c7dd0817 0x1c441b346ab83de)) (q (w 0x16642c785170aea 0x174c20d46f7816e 0x4fc308441b900a 0x178c09585de827f) (w 0x4f409786088bbf 0x3942df412f8bbe 0x241c250888a827b 0x81c12386168943))) (q (q (w 0xc0444c45bf831e 0x177e35f8119060e 0x14dc32740ab8156 0x200402045378626) (w 0xce619c80408bc7 0x10224fc49f0081 0xf7402044898912 0xf8623983e087bb)) (q (w 0x10224ec49d0081 0x11cc1ef433f867e 0x185e239884887bf 0x102388c8790081) (w 0x235c020471f9182 0x1c9e48380408e4b 0x102201c4030081 0x11cc063420b8416)))) (q (q (q (w 0x2262398088818f 0x102394c4731239 0x3d402045a78b4e 0x12b623984ac81eb) (w 0x102112c2250081 0x3e402041b7836e 0xec623983b081f3 0x10220bc473082d)) (q (w 0x11cc213469f8d3e 0x11962328040884f 0x102111c2230081 0x11402042818502) (w 0x1cae4458040808b 0x102199c3330081 0x11cc2834187830e 0x3e00780408a0f))) (q (q (w 0x102343c6870081 0x119c020405b80b6 0x11ce239860088cf 0x1020a2c1450081) (w 0x8240204097812e 0x10625080408413 0x1b7a041c08300a5 0x1f8421b44a18bea)) (q (w 0x171436f45f58a96 0x190409386628c03 0x22643880888e63 0x31e021834b018d) (w 0x1182399c2670559 0x174c264473584ce 0x1cee2a587aa8e73 0x191628f83a90c89)))))) (q (q (q (q (q (w 0x16c34f81bf099d 0x211c21f86828e7f 0x13740df84148d07 0x181a3a0c43f0d06) (w 0xff404c85a90766 0x11a418582bd1056 0x12343a085e3043e 0x111414281bf0376)) (q (w 0x82c34184dd05a6 0x26621f873f087e 0x11a214dc31b0535 0x12f422243b3897a) (w 0x13740df84690d06 0x1ca225ec43f0d06 0xec40df843f099e 0x168225ec099097a))) (q (q (w 0x6fc1d844cf89a6 0xd4416382ed08e2 0x185c222843f10c2 0x9f4213444582ea) (w 0x7cc305417582ea 0x134c0d241f3887e 0x8a238c1f3084f 0xf240d986838d26)) (q (w 0x127426e84bd08e2 0x11c6222843f09b2 0xb1c03c8651092d 0x136424e84711056) (w 0x4da222c445087e 0x1114145828509a6 0xe440184ec8517 0x6f42674039823e)))) (q (q (q (w 0x103c14d44458516 0xa6c48882d28537 0x6f42228427087e 0xe614580390516) (w 0x5c435781e50325 0x6f62d689208327 0x7ca145c25b088d 0x16ec32941f3850a)) (q (w 0xff425d428585ce 0xecc154846c8537 0x10fc01181e50a36 0x103e2ac86ec8767) (w 0x17ec26e831706c5 0x64c470821b07c2 0xf4c36b4193887e 0x123426b83a1045e))) (q (q (w 0x154c3c58595096e 0x30436682ad0a9e 0x86e23483fd0dc6 0xf4c18bc43d0e6d) (w 0x154c29e8595109e 0x37403643638a96 0x1a74376863307a6 0x1d0a036c363055a)) (q (w 0x103c0ef824d01ba 0xf4c2cc84f3109e 0x8bc11a806d0a2a 0x87c185821b0742) (w 0x5d41d88267037e 0xecc25e828b0326 0x8d421f803903e6 0x1c8443b86e880db))))) (q (q (q (q (w 0x1b439440dd87da 0x10fc11a83b30326 0x21da036c28b097a 0x65402d4175849a) (w 0x181c0ba850a8327 0x11a41fe81f30072 0x105430581bb0bc6 0x1a7a0ddc06d087e)) (q (w 0x77e430843f043e 0x96c03681bb00b6 0x64e0df81928377 0x11b4156830b0f99) (w 0x1b3436b81930182 0x64e0df827d087e 0x1e2c12f8387081d 0x16642c9860709e6))) (q (q (w 0x7cc1d0819307a6 0x1224100830b0072 0x178c23483fd069a 0x11b41e484150f62) (w 0x135c05c81bf0516 0x6ec24684bd087e 0x1b8210dc23500da 0x86c28a831709a6)) (q (w 0x122410083330066 0x12f40c983c9069a 0x10fc26b83a10516 0x1b40dd848d0172) (w 0xe611a803903e6 0xe421f81df09ad 0xe603681bb091a 0x105202dc37d00b5)))) (q (q (q (w 0x1b401c805b045e 0x20ac236405b84b6 0x1c9402d84dd037e 0xe60368039087e) (w 0x1f7c41588510d05 0x13641ab806d0d3e 0x10fc01c826709ba 0x137426c83570792)) (q (w 0x12f4145803904ce 0x10d42664039887e 0x159428e851904e2 0x63416f801d059e) (w 0x8fc2d7823c80b7 0x2e6209846e80db 0x168412881fd0329 0xb1c280881a831b))) (q (q (w 0x6341e28547034a 0x64e171857a831b 0x10e410581bd058d 0x114436041bb87ba) (w 0x10e403c8222837b 0x6fe24785c680f3 0x189c3bb83c10dc9 0x10b422e41df8d96)) (q (w 0x79e0f3874e83e7 0x8ec0f486670909 0x86e12682ac8417 0x87e2ea885d0df5) (w 0x12ea01fc03f0435 0x1bd2111c35d0fe2 0x1754366422f8266 0xd432a421f843e))))))) (q (q (q (q (q (q (w 0x8f614c86ce806b 0x2272065c0ad0195 0x49405b86390efe 0x94622786fc824b) (w 0x9c610e80ed0211 0x15fc28b889d0479 0x1aaa11ec0b7040a 0x1c213ec31d029a)) (q (w 0xa4c37380a70496 0x144c281856b0612 0x17409485050a22 0x184c205827d0be2) (w 0x1c615b82b50fba 0x9b40ec824702b5 0x1b9c2b682150c72 0x1434149853f0a96))) (q (q (w 0x1b3c06a867f0a1e 0x1c1402e81230532 0xcc41cd40018002 0x1c0437f80d310d6) (w 0x9e40c2823d0a12 0x1ee438786e70c26 0x55408f815702a6 0x7bc2da83d708de)) (q (w 0x18d400085f1063a 0x94438482b900e2 0x1234247872a80e3 0x1ee438781750662) (w 0x11bc0aa870d07fa 0x29e1288709112e 0x184c053836b0579 0xa4c373826d0a12)))) (q (q (q (w 0x1b3c06a81ef024e 0x35a053c6350532 0x49c05387010752 0x42f880710e06) (w 0x8f437f82510c6a 0x1c43818635024e 0x100c2d382c68003 0xa4c37340a787ba)) (q (w 0x9c2df82c081af 0x13cc14986e704de 0x81c23e85bd0aaa 0xae438282bb014e) (w 0x94438482990d9e 0x7340c98320814f 0x10e435788e103de 0x86c0eb87348253))) (q (q (w 0x5d20a9c24d0562 0xff413389110092 0x10e423484610732 0x72c42285e28093) (w 0x54c2a585dd0092 0xa4c37381290e1a 0x1b3c053870f0872 0x1c2415c82bb0532)) (q (w 0x6000807104a2 0x2112053c13301ad 0x35e36782b90576 0xaf40e288970e19) (w 0xa4c388870f0dce 0x1c0406b83dd0376 0x34c14c86cf0f46 0x16dc2f888b703de))))) (q (q (q (q (w 0x15dc02e85550a2e 0x2dc10282ef0afe 0x1c0c05380010dfe 0x1c2415c82b500e2) (w 0x634c86fd04a2 0x432b82a10d31 0x422887068003 0x112c37e40018dfa)) (q (w 0x1ad2000c0010e16 0x634c8001053a 0xe6a038c3a1079d 0x38c08b40a7913e) (w 0x1dfc15640d780be 0x1e2408b40e3822a 0x12e424883ba8253 0x127c39541558976))) (q (q (w 0xbfc18f40418082 0x1fea0abc5110af2 0x1fda0adc3d50dee 0x404362417585da) (w 0x1bd42508508830b 0x161a0ddc6650526 0x22dc31c872f06ea 0x151429e84f10a96)) (q (w 0xa4c37a868b0b9e 0x199406981bb0c42 0x81c076864301e6 0x3ce36280f70dbe) (w 0x48c3a580830bfd 0x190c3328385024e 0x48e14986f481ef 0x25e23c80970475)))) (q (q (q (w 0x25c011829d01e5 0x3ce2698664812f 0x1d2c127812d0685 0xe841b888650ede) (w 0x4b41dc874a824f 0xb1a0e5c66501ee 0x12242468357024e 0x2ec04986650c42)) (q (w 0x25c1cd8281017a 0x1bdc38e40bd867e 0xe6c1d083d101e6 0x2f4397833f012e) (w 0x132a079c74b0d8a 0x174c2448205891a 0x22741d5850f0402 0x3ca10ac273016e))) (q (q (w 0x50c31040f390d2 0x3cc26981cb047b 0x3ce19f80970736 0xb6c20080510191) (w 0x3260a5825304b2 0x8a128c3530911 0x9fc139c2b303d6 0x3240e7809304a2)) (q (w 0x3260a5809f005e 0xd7c25d83ef00b5 0x15d42e9878b0196 0x1bdc24984950a76) (w 0x16642c785910b26 0x72c12783d10686 0x2dc1d087550d12 0x1c7202dc0010cca)))))) (q (q (q (q (q (w 0x3242ff81310a6e 0x8743b8805b0c42 0x25c1cd83a10962 0x2dc3b786df067e) (w 0x2f43a5872f0cca 0x3dc440889c80b7 0xe843a5805b0c86 0x1b7c19f80970736)) (q (w 0x2f43978665016e 0x3dc10a877080b7 0xe841dc85eb0c86 0x1dc2064c6650dbe) (w 0xfc250826f0962 0x1d2c02d86f50266 0xe6c1d086650192 0x1cbc36f833f012e))) (q (q (w 0x3cc269876f017a 0x16e0fd81010d8a 0x4cc39780ab0c41 0x105c3b740ab8e96) (w 0x2a409586f0817b 0x179c0dd40c98496 0x2ee05d83648197 0x1bd42ff805d0391)) (q (w 0x1c740d3814f029a 0x8a079c6c5040e 0x188407985e70376 0x25c08086c50fba) (w 0x199402d81fb0dbe 0x55c18087ae81e7 0x1bd414886c502b6 0x1c7431080ab025a)))) (q (q (q (w 0x2ae3a5872f0cca 0x8741cd8337058d 0x464180815a81ef 0x52e05b86bf0266) (w 0xbfc180833d06bd 0x1c740a58122829f 0x3cc3a5872f0cca 0x1c41cd40f38046)) (q (w 0xd741af832305fe 0x3ce079818480e3 0x8741b880bd024d 0x188436280cb0962) (w 0xe6c16880bb017e 0x3cc19d84790046 0x7ec02d80970016 0x166a005c4d30cca))) (q (q (w 0x82411d405b8bea 0x1b7c36988f2812f 0x2f600084e48177 0x13a2001c0010005) (w 0x427540bf8002 0x2c600080b08197 0x1572079c0010585 0x42b141238002)) (q (w 0x52e0008568824f 0x10c20abc00107c5 0x42d2415b8002 0x3f600080fc830b) (w 0x83a074c00101d1 0x418841bb8002 0x16600080588397 0x14da000c0010745))))) (q (q (q (q (w 0xdfc0d241cf8262 0x85602f80ca841f 0xbe2128c3390735 0x93423a40ef81de) (w 0x5041cb83d484fb 0x175a0a0c06b0422 0x97a108c63f08a2 0x188201dc25d0076)) (q (w 0x4ac3a5828b8fba 0xa4e37a86650266 0x1a2c031c063055d 0x1b7c37a84a10bce) (w 0x92c05480ba856b 0x8d42c3823d0177 0x14f42a582ad054a 0x8f636986df109e))) (q (q (w 0x16541ae800707a1 0x1e2a585530aea 0x3141e582a10c45 0x151c21340c58046) (w 0xca41e642a58796 0xade1ec83dd0822 0x1732117c22f0cc9 0xc1c08d406980d2)) (q (w 0xf741ec80b7056e 0x46c1b580328237 0x31409f81330d9a 0xa7414c82bd003e) (w 0x11a421180ef09f2 0xc6c0d481d507e6 0x1a408f804f00fa 0x112c11781ef0276)))) (q (q (q (w 0xa941e581c30046 0x9bc41c42b789a6 0x194c335834f040e 0x11c06982b70caa) (w 0x1a54219842301de 0xa641ee83f308d2 0x6a414e801f03aa 0x4ec027807d0636)) (q (w 0x8c0f78069023e 0x70c225822f054a 0xfd2023c4d30796 0x11c17a88d50d46) (w 0x47c09d804f00fa 0x112c11781ef00d2 0x134c1e581c30046 0xdac16b4047854a))) (q (q (w 0x1f418d82bd008e 0x4fc08f84c1009e 0x7bc034813b018a 0x8c152844b045e) (w 0x11e26983cb0386 0x8e408882630ca5 0x15d4142830906be 0x170429d84f30ace)) (q (w 0x12ec17880d30b96 0x10ac12282250736 0xd441a5800911aa 0xff4204846301a2) (w 0x71c164802509fe 0xf1c1fd85c307ee 0xc2c01e802b0532 0x47c35c82bd0146)))))))) (q (q (q (q (q (q (q (w 0x67c09d80c5027e 0x7c034818103aa 0x8bc0f78047053a 0x70c01182a50896) (w 0x222004c4d30796 0x81c0604025843a 0x13e4194817f0446 0xa40e380a5004a)) (q (w 0xff41f884ff0f2a 0x10a421284690d5e 0x7c00483d907ba 0x60418d81d5053a) (w 0xa64023802b0d72 0x8c11781ef00d2 0xa9408f81c30896 0x4ec1e580c5027e))) (q (q (w 0x4cc329400989a6 0x4cc37d40258d9a 0x40400f40298cd6 0xf61b584988057) (w 0x1fc0ea839f05c1 0x11e204817d03d2 0x13e4076821d071d 0x1a1c00481c30b66)) (q (w 0x1f2420481c70052 0x4ec162803d02fa 0x70a01ec3cb03d2 0x13e25a83cb08a2) (w 0xa64146403d807a 0xb140b8817304e2 0x1f417b803c80fb 0x28c1bd806700d2)))) (q (q (q (w 0x47c24c81a50276 0x11c027403d8796 0x694016811f007a 0x12641b584990796) (w 0xaf405c82c6807b 0xf2c0f481a5007a 0x11e34086c4807b 0x9bc07282fd0dd1)) (q (w 0x19e05488a2809f 0x1a63b8844b0e45 0x168c23f845108bd 0xe9c2c685a280fb) (w 0x93c033407f8a92 0x1ecc10d40b9840e 0x3f400040c5909e 0x13c42ca80d7114e))) (q (q (w 0x61d386910eb2 0xe841d386ad0dc9 0xa2448881aa81af 0x1bb407286cc81df) (w 0x4ee25a87468223 0xd82012c0250dad 0x134c2a3879510ca 0xa60148750827f)) (q (w 0x20e0908083085d 0x4ea090c0090a15 0x13ea09dc1c308a2 0xe420b8c3cb09a6) (w 0x24604f84a30122 0x8601080650185 0x34405182bd09bd 0x1dc04080910042))))) (q (q (q (q (w 0x7dc016813f0522 0xa0c13f848304b2 0x7ca032c11f02e2 0xe6c244873d083e) (w 0xba4163834b00ef 0x71c113802100f6 0x99c14886c3027e 0xa1c3b5827b0dba)) (q (w 0xa0c13f848303ee 0x25403b402182e2 0x1da41a980210126 0x40c07f80d10286) (w 0x9640168065020a 0xa0c36e876b0906 0x99c13d828704fe 0x1b0c09f81c7023e))) (q (q (w 0x9ca010c1710522 0x47c028848304a6 0xb60b8802102a2 0xacc0f581fd1039) (w 0x1460b88021023e 0x43443080cf03a5 0x120c0f8802d023e 0x840a8805104a6)) (q (w 0xaf411d406582e2 0x19405180cd0102 0x144129848303e2 0x5c40108151023e) (w 0xa543314021805a 0x8430f812d005b 0x4c4016402182e2 0x860b880210bfa)))) (q (q (q (w 0x5c401082950e61 0xb605f80548043 0x6141af82dd07a9 0xd9c00b824280a3) (w 0x5e05b850d0fc2 0x155426d82670435 0xf543cb8599091a 0x12ec185888480ab)) (q (w 0x152c2e083d50b02 0x10dc29c87e10b2a 0xcac3b284b3046a 0x1962a386f30042) (w 0x19603281fb0db9 0x2dc30f87950e59 0x8c15086630152 0xd4377406580ca))) (q (q (w 0x1de185868e806b 0x1bac1038307111d 0x2061ee88fc80f7 0x2461d084670c89) (w 0x464049c30107a9 0xd72051c6bf0dee 0x1e2c277857904fa 0x5ec05f85248187)) (q (w 0x33e15385be819b 0x28c36640d1886e 0x6ea07fc0b70da2 0x38415883d500de) (w 0x153c2c9801901be 0x18ac06186db1146 0x28c33d872107da 0x1be1038033016e)))))) (q (q (q (q (q (w 0x40e37b814f07a9 0x18c2a580170295 0x9bc10381db0582 0x13cc06882c0802f) (w 0x19b2068c5550a76 0x11343b441058d5a 0x31400f410d8ec2 0x9bc1c1412d84de)) (q (w 0xb7400e808a8263 0xd7c2e4824107aa 0xebc07087e10b2a 0x38c2a585530406) (w 0x93413781c5007e 0x19a44438602803b 0xc2c078403f8dc6 0x22e1d0821d07a6))) (q (q (w 0x28c38b867b0039 0x181c296838b016e 0x7a00ec0450a16 0x2840364045816e) (w 0x12b40b981fe8143 0xec4230819b0366 0x21340b340f18872 0x9bc427414f85a6)) (q (w 0x54637c86c90eee 0x102c0b9c36f0331 0x1f7430c417b8f46 0xbf20bec6ed0256) (w 0xbf20bfc74f03ce 0x19c20cfc5a9083e 0x54c326855301ae 0x1b7401180390cfa)))) (q (q (q (w 0xe9c1a140d7889e 0x30406b86e5091e 0x1b5c36686e30d62 0xe407d829681af) (w 0x181c36482fd0cfa 0x18ba07dc0230e9e 0x1ab40a783ff0072 0x10e417e83a10752)) (q (w 0x18f41b980ee829f 0x9b430d81670332 0x31405c80390236 0x23f433e814f0d7a) (w 0x19208dc0e50046 0x46c2d4852d049a 0xe844264065889e 0xbf421c867d0cde))) (q (q (w 0x1acc377850b0072 0x39401180fb00ca 0x282032c10101ae 0x14e415885bb0312) (w 0x9ac13480010aa6 0x81c12680c51146 0xe9c34887590d96 0x312000c0e505fa)) (q (w 0x1d4435e80a184de 0xbf2000c0e50002 0x1bbc37d811b874e 0x394032817f0002) (w 0x61f4810101ae 0xe5418283030cb5 0xa7400f80b70b0a 0x71c012832901ca))))) (q (q (q (q (w 0x8c0878001027e 0x17b4286864e8003 0x21940cc40658a96 0x123c3ee860f08ee) (w 0x1b74358837b0dca 0x404000844f0dc6 0x53e1bd860681af 0x14b405c87dd0c3d)) (q (w 0x53e227814f06f6 0x1ddc06487dd0c49 0x6a637c86c902ff 0x394126812d0d95) (w 0x81c35388a2825b 0x6a4072812d003e 0x2e43ee8610825b 0x53c0d4812d0d66))) (q (q (w 0x408080d701ca 0x83c18e86aa81af 0x43c00080d7023e 0x3fc0cc40018046) (w 0x82436e40d78dae 0x15207fc001089e 0x82c02ac3790616 0x20d41d080910906)) (q (w 0x16a4285852d05fa 0x113c04080fb09c6 0x39400081010046 0x113c0cf409181fe) (w 0x3fc07280910412 0x14340bd40918002 0x9b431c80e30a96 0x51425740fb81ca)))) (q (q (q (w 0x82c284840904ce 0x1f74233861f0906 0xe407d86410786 0x12fa07dc38b01ca) (w 0x20d407d85710d4e 0x824285838b0a5a 0x8c22781010122 0xc741eb40918002)) (q (w 0x47c04081710e92 0x3c1a0804081f7 0x1aa40db80f90812 0x3e09f84fb07ba) (w 0x82418e822d0451 0x83c0f780fb001e 0x43c0008091023e 0x3ba000c023089e))) (q (q (w 0xd640bc863b02ea 0x14f421b85bb0b9e 0x54c0b3854b0fc2 0x81c47e80390cfa) (w 0x1d12007c6bb049a 0x1aec126800f03da 0x3e3a186d5053a 0x106087817d0a45)) (q (w 0x147c020800f0411 0x601180010dda 0x1c8435b81c50e45 0x2442007c6e90da2) (w 0x3c426e81cd0216 0x185a020c4390092 0x248c48884db01de 0x19640cc804107c2))))))) (q (q (q (q (q (q (w 0x81c062821704ce 0x13d439086b707da 0x408786e90da2 0x31435b40418202) (w 0x1c8c011826f053a 0x1ba436884f50e42 0x1060008041021e 0x14cc31c84210725)) (q (w 0x12638d86450c6e 0x119c10580550909 0x1c8438a804900ab 0xccc01c80810046) (w 0x2224237404990ca 0x51416381d7080e 0x152c0bc82670562 0x14342d580e30c6e))) (q (q (w 0x6643d180b7024a 0x40435b83ed0092 0x43c37486d109ea 0x1c52024c0410002) (w 0x1c6c20d85a30fba 0x14242a686150412 0x9bc08086b7001e 0x1ba436884f50e46)) (q (w 0x1240208001021e 0x70a020c0010e26 0x12608781390fba 0x662000c0410002) (w 0x10610b86210f2a 0x1b142c380470176 0x206225800101ca 0x1c84048c3ed0655)))) (q (q (q (w 0x40430080810e3a 0x1524000836d0002 0x2ec14540818002 0x404081010d8a) (w 0x5cc30a40bb8896 0xfb410380b9042e 0x39405d87210d6e 0x20400081010c02)) (q (w 0x1b5a040c0010a92 0x2ee37180c10656 0x204000810f0525 0x43c22581c281e3) (w 0x1c8a07cc0f10102 0x165c04e85070262 0x1714072844b0272 0x152409f81c7021e))) (q (q (w 0x3c407c8101003e 0x43fe80810002 0x20400080968103 0xc341d783d28003) (w 0x229c0a581848103 0xf4c2f285f9022a 0x18402e850d0b2a 0x1f042a585530602)) (q (w 0x23204bc26f0582 0xe841e9408d82ee 0x154c32685950d5a 0x2760a9867d097a) (w 0x1b8c372848f0f2d 0x1b5c36883130182 0x3c404e802281e3 0x1ac436b85ed0626))))) (q (q (q (q (w 0x40400086d10dc6 0x88426286ac813b 0x3c6301858b052e 0x18bc10987cd02a5) (w 0x9b426e83a1077e 0x4207cc43904ce 0xc4c109885101de 0x4633f83d50616)) (q (w 0x9340628113047d 0x2fa077c3a5040e 0x114c35b80fb8166 0x4404280e10cf6) (w 0x165407787c1022e 0x152c2a9850d0fc2 0x10641f480f9055e 0x46078843908aa))) (q (q (w 0x17436383bf0d59 0x4438a85f704aa 0x404087867d03ca 0x10e441d81d7013a) (w 0x132008c0230002 0x1cc04084f70362 0x13f42ca80fd04ba 0x15442a980e10a7a)) (q (w 0xb0401f87c10a96 0x81c189822104de 0x1b24301858b0eee 0x502026c10f0d1a) (w 0x1763658605049a 0x15bc058859d0119 0x3cc093812302d2 0x3841d683e702ae)))) (q (q (q (w 0xcbc2648081114e 0x17742e98595022e 0x152c2a685530a1a 0x174137848f0582) (w 0x284089809680bb 0x13402e83a509c2 0x37c07d404d821e 0x114c29e803b00bb)) (q (w 0x81c05086f104de 0x1adc1f687230a96 0x13433d8721001e 0xee000838d07d2) (w 0x139c27880fd00b1 0x76406782470a8a 0x2cc016404d83ba 0x13437887b500b3))) (q (q (w 0x76401f80e101be 0x180c2c58777040e 0x43c3ab868d0d92 0x474413806c807f) (w 0x3841ed404d8a4a 0x2bc059804d017e 0x9340ec81dd111e 0x1a443ac8605040e)) (q (w 0x110a039c3e90d96 0x9bc0158081849a 0x115401d803f00e6 0x1064080809d0022) (w 0x28408986f08057 0xac1d284e1049a 0x115401d803f021e 0x1064080809d0022)))))) (q (q (q (q (q (w 0x114c070805c8057 0xfb439180a10de2 0xfc015867b0d6e 0x115420c83e90076) (w 0xae008809d0202 0x1d3c3a8851503d9 0x274008802b0077 0x1f2432640118202)) (q (w 0x67442386ad026a 0xac2015c439097a 0xfe371848f0fc6 0xcc433a82bd0d71) (w 0x3a401882d10676 0xe3410f8279028e 0xc606986e50ce6 0x32c02ec18507a5))) (q (q (w 0xc408b805f0602 0x2cc05488a70c1e 0x14442c980a5015e 0x62425b878b0f3a) (w 0x115401181e30322 0x75c33986d900d6 0x110c372827704ea 0x1b94247803f01ae)) (q (w 0x1ac406086d70056 0x40400086d10dc6 0x19f414b40318022 0xc3c1668308807f) (w 0x167405f815b00c2 0xc8c178847d02ee 0x10641d0839b073a 0x159c2ee852100e7)))) (q (q (q (w 0x152c06980e101be 0x9bc10382c100c6 0x6d403984cc810b 0x78c2b585b90ba2) (w 0x91c2a185410a7a 0x81c20c818f019e 0x37c07080d304de 0x1bc40d7805880e7)) (q (w 0x38406f80730f6a 0x16604282070832 0x15cc1d681770659 0x2bc06583d30b3e) (w 0x22dc02f80610602 0x16542dc8117022a 0x5442a2854109e2 0x1d5c20c838d00b2))) (q (q (w 0x1b2410387770d1a 0x52c02e40598e42 0xbe202ec0610602 0x11ca030c92b014e) (w 0x18406981290432 0x6643248175043a 0x1eb43c185cf02f2 0xac42a587e10a7a)) (q (w 0x552030c24d040e 0x1f842ca85c1114e 0x78c0c485bb0a72 0x11541f4826b04d2) (w 0x1d64348824d00d6 0x6bc05f804c80e7 0x10dc12e801b0312 0x152c3f0853d0f5a))))) (q (q (q (q (w 0x38406f80730436 0x934103841907d2 0xb2026c7590d22 0x14fc08b847300be) (w 0x16ec29c853509e2 0x2bc05981e30312 0x314451826b04d2 0x1a443ac8061009a)) (q (w 0x7bc03584550832 0x7b412682070046 0xdec02c801f049a 0x404008806b0062) (w 0xb61f4800108aa 0xb41f681ed0e45 0x1ac22a83e900b2 0x404008803106f6))) (q (q (w 0xc41bd803b0002 0x40405d40118202 0xfe2016c0110dbe 0x1e0c0cc82d50536) (w 0x8c3f0878b0302 0x24ac2a5854f0abe 0x43c15a82b1077e 0x160c3d640318016)) (q (w 0x5dc23e85bd0a76 0x52c05f859f0a4a 0x24ac191855f0026 0x37c2f384b1077e) (w 0x106408780d301c2 0x102005c00b0d12 0x161c018800b0172 0x155c00080470d8a)))) (q (q (q (w 0x44080844b07d2 0xa740484013805a 0x4c38e87210046 0x7b43b840138022) (w 0x40422585570b0e 0xee009802d0022 0x3742a684570e71 0x9bc011829d001e)) (q (w 0xec38e85070e46 0xdb401680110026 0x1bc2008c2090022 0x2dc0614013816e) (w 0x66405b8102805b 0x121c35980350f2a 0x4437486ef021e 0x162c22d40118412))) (q (q (w 0xedc2da86470eee 0x31201ac86b0772 0x1b94365864901aa 0xabc2a685d3065e) (w 0x101c10f84af03ae 0x21ac1da83b9076e 0x1ab401f403b8742 0x8c01a817f097a)) (q (w 0xd637186c9040e 0xb40df851104c9 0xb637287dd0c1e 0xb40a9802b00c9) (w 0x66436886b1016e 0x40443280350076 0x77a015c0010022 0x1bc43168723060e))))))))) (q (q (q (q (q (q (q (w 0x7c15f81f9040e 0x664015837b0fba 0xae080801110ca 0x42016c6f10b19) (w 0x2c018403590ca 0x93410382170896 0xd40cc8601003e 0x40401583e90ef2)) (q (w 0x7842f9400b8002 0x152c0d382b1029a 0x85c31b87e101a6 0x2dc1038661086e) (w 0x2c38e86b707da 0xac01a81990c02 0x2e00080110202 0x7c05b824d0059))) (q (q (w 0xfb40098722805b 0x1804005802d0d6e 0xac3bc80350332 0x1ea005c2090202) (w 0x1acc05b8611057e 0x121c01a81990fba 0x2c37486cd0022 0x16c4014400b8412)) (q (w 0x952008c3a1031a 0x4e35682d30cfa 0x4400985890051 0x1d2c01185d30b82) (w 0x1e0c22585350fc2 0x40400f8515040e 0x13fc01281c70386 0x43c099813f0b42)))) (q (q (q (w 0x83a008c2090016 0x4e08f810f02be 0xc9a014c3b900a5 0x4e2015c5970896) (w 0x4ac01580290bd2 0x43c04183b90026 0x4600880010016 0x17642ba859500e1)) (q (w 0x11ac21984c70ba2 0x48434b80ed03de 0xc6c243801f016e 0x1bec117848f080e) (w 0xe8410e83bf0896 0x71c377810f034a 0x19ba014c6e9027e 0xae35682d30692))) (q (q (w 0x42404a802f06d1 0x27c1cd80f7020e 0x47c015812101da 0xa437781a506c2) (w 0x4437c810f026e 0x1ba417280010016 0xcfc09040298022 0xae1de83bf0e4e)) (q (w 0x401580f50241 0x2c377810f026e 0x1ff2014c0290022 0x4409b83b90026) (w 0xa4000800b021e 0x14b403785a88017 0xcd2009c10f0023 0x14b43038571049a))))) (q (q (q (q (w 0x4c4918847043e 0xe8400583e10716 0x2c11d81010002 0xf8420382ca8027) (w 0xa4008838a8053 0x2c1f0810f1246 0x4009821d0476 0x113c0e140118016)) (q (w 0x43c008801389f6 0x209402140118016 0x1ba014c3e11246 0x4042968029021e) (w 0x411d85a90716 0x43c00980110016 0x46005850b0016 0x10a015c00b0c0d))) (q (q (w 0xe2a016c339077e 0x24c33f402f8016 0x152c2a9850d0b2a 0x113c12686410b36) (w 0x14243ca86148063 0xc408785d70cb2 0x462016c01f005a 0xc602e814b0166)) (q (w 0x45c05980af0429 0x1a140e5803101c6 0x93422788a70ea6 0x16542a5850d04de) (w 0x14ca018c1c50aa6 0x175c0b2855b083a 0x94201ac10f0c6e 0x122c071403b8116)))) (q (q (q (w 0xd401d80d306ee 0x174c2ca80310e36 0x9bc0e2854d0aa6 0xce4126802d0ae2) (w 0xefc02a402d803e 0x26409285df0c6e 0x664296824d016e 0x44080802f005a)) (q (w 0xc601580010016 0x664018801d0ae1 0x4087802f005a 0x40401580110016) (w 0x8ec00585a90046 0x2c08780130016 0x44005850a8023 0xedc116886a8023))) (q (q (w 0x4e00580110002 0x2c0008029018d 0x4e005823b0026 0x23c16381cd0325) (w 0xb1a00ec3b7030e 0xa8c00e822d09aa 0x4c08080110016 0x2c11d810f0002)) (q (w 0x11e2008c6310003 0x4600880138002 0x9bc22880810d81 0xfac3f087ac803b) (w 0x1adc06e854b040e 0x40400e800f0e32 0x11fc2f0848f04de 0x46008800109a2)))))) (q (q (q (q (q (w 0x762a28595051d 0x1872014c37b0219 0x4268402b8fba 0x40088526805b) (w 0x1ddc01484488023 0x9340de83ec8053 0x1554399819a805f 0xf543cb8599091a)) (q (w 0x10e4017868f0616 0x4080849708f6 0x1c9425583248063 0x401884970872) (w 0x401480130022 0x1a009c00108fe 0x1534007400781a6 0x8c137829d032e))) (q (q (w 0x14c407282fd0022 0x130c000807d005a 0x1a9c106400f8026 0x14a429781a102da) (w 0x21c01b80bd0006 0x14f409e826102ba 0x19e425f854b002a 0x11ec14e802f004e)) (q (w 0x106429880e5001e 0x424b85e10046 0xb4009826f0022 0x12241d082048007) (w 0x8fc069820104a2 0x224a007c33901c6 0xb64002821d0292 0x3c052828110fa)))) (q (q (q (w 0x9bc0878339003e 0x174c2a5853d0fc2 0x38a002c0270a9a 0x140cc8045000e) (w 0x11ec14e802f004e 0x4c00185e104de 0x8c0008011005a 0xc8c3528614801f)) (q (w 0xee40a6839b0902 0x34c10881a70fba 0x15d402280e30232 0x142a581990a1a) (w 0x8c14e802f004e 0x4c13780010bc2 0x43c0088003005a 0x42934003801e))) (q (q (w 0x423d40038006 0xaa002c0030266 0x14095804908a2 0x429380030002) (w 0x20640e681fe8003 0x332001c1c1112e 0x37c121818b02b2 0xc52002c207086e)) (q (w 0x140dd85390b2a 0x1d22002c0df01c2 0x744011400f8042 0x4e20680228023) (w 0x8a00ac5b50045 0xd5401140218d72 0xae01e80228053 0x71a011c67d0045))))) (q (q (q (q (w 0x4406402d827e 0x7cc016402f8a8e 0x9bc32e838101ce 0x134c017402d8cd6) (w 0xc603b83d4805f 0x19a01ac05700c5 0x1f6409e40378496 0x50c313403b8f46)) (q (w 0xfe0a1802e807b 0x20fc17985610731 0x50c30a40418872 0x324021c0b70146) (w 0x1040c1847f0066 0x134423d8527101a 0xf7c11a802f0a8e 0x1062a3813b08f2))) (q (q (w 0x4f2022c5470a4d 0x2034298847f003a 0x1344103804508f6 0x11e41ef804111fa) (w 0x10626985470276 0x11615687e50f05 0x185424d80070a11 0x60c01981610bbe)) (q (w 0x1e423f826f007e 0x151c293847b046a 0x104269880d09a2 0x652003c02f08f2) (w 0x1e94133850d0e76 0x10e4019871f0d3e 0x45201fc2350306 0x15342878027046e)))) (q (q (q (w 0x9bc00e819704be 0x14c4072803f08fe 0x149c268880d000e 0x104269854708f6) (w 0x134c09d802f08f2 0x1e01788690a8e 0x151c003800b0ff5 0x20c4016401d89a6)) (q (w 0x1f2c01840278cd2 0xbe0f6866a805b 0x19ac21c802d02a5 0x8d433483e503da) (w 0x412016c65f0caa 0x3da018c039031a 0xc401380ed0346 0x168401585010012))) (q (q (w 0xf9432f802d034a 0x2632a82350cd2 0xe41e180230209 0x12a2013c669005e) (w 0x1494295806d02d6 0x14f43d6801b017e 0x152c06d80d90fc2 0x9b42cd805b018a)) (q (w 0xfa420c80270c52 0x6e103864b0cd2 0x4bc18e80150711 0x6c3ee813f023e) (w 0xf9432986550012 0x1c00582350cd2 0x26269801d0a8e 0x151c00584d30135))))))) (q (q (q (q (q (q (w 0x902004c009000e 0x151c3fe400b8fd2 0x72400c80048037 0x185410386db006e) (w 0x177c30080ab0cf6 0x6c1f480b70286 0x2400381830066 0x22002c7fb046a)) (q (w 0x50c30440198086 0x240c180330032 0x6c002824b046a 0x661ba85ee800b) (w 0xaa2002c00506d9 0x8c3db800d094a 0x1420280390872 0x1626980070012))) (q (q (w 0x76269814306c1 0x21a400280090a8e 0x8414f40058012 0x47c09f81a506c2) (w 0x8e12286da8043 0xd2c3f782ab10fd 0xcc05b80230286 0x8430087fb0306)) (q (w 0xbac16482c7094e 0x58c1fb83fb00ea 0x134c00980110ac2 0x2411a85470462) (w 0x6e2008c007000a 0x1c00480110306 0x3240a185ee8023 0x1a430087fd0ff6)))) (q (q (q (w 0x24002854709a6 0xba428083208043 0x28a011c8e10d5e 0x1b443298025016e) (w 0x962a386cd0dae 0x218400a80030689 0x8c211808910be 0x242a380210306)) (q (w 0x62001c011000e 0x18043fe87fb0192 0xd2008c4d300d2 0x1fc027823d01ca) (w 0xdb403487fd0ff6 0x1430085470a92 0x66001801589a6 0x4cc010c4d30ff5))) (q (q (w 0x151c00c836d0ffa 0xdb409987fa8033 0xca00dc4d30036 0x2411a8183004a) (w 0x44408d402389a6 0x1bbc37d86ed0dd2 0xf2012c5470caa 0x81c3358441006e)) (q (w 0x1400180250046 0xd6405140278012 0x32430c83750066 0x8d432e87370e26) (w 0xb61d380b48057 0xec30d83750065 0xac016865f0192 0x1411a8025004e))))) (q (q (q (q (w 0x2400380190006 0x742698023040e 0x42001c0090a8e 0x462a38009000a) (w 0x1441e984590999 0x5c2bf85990bb6 0x112c38b867b01a2 0x9bc0228247016e)) (q (w 0x56c0e74017840e 0x2140b7823303c6 0x5c34487550e3a 0x2dc02282470492) (w 0x8413782070832 0x8d40088033035a 0x18043fe836d00d2 0x1c002800307d2))) (q (q (w 0x10ea002c0150a8e 0x1c004800504b6 0xc82002c01b0006 0x70421d82e903ea) (w 0xc0038009000a 0x1c104800910d2 0x203a002c23b0007 0x134c00185470002)) (q (w 0x16ec12286a08003 0xfdc0068179094a 0x101401c83e10026 0x260018496800f) (w 0x183c056800b063d 0x14e41ad86188017 0xcc00580070dd6 0x91412b869b0306)))) (q (q (q (w 0x129411586a105c6 0xa40bc82c9001a 0x8d41f083f707ea 0x420280390006) (w 0xc1c54007800a 0xc2a3850a8017 0x19dc0c9885a801b 0x1e0c173820102f2)) (q (w 0xcc2028465048a 0x3aa008c2350306 0xb741d082fb0736 0xf540698323068e) (w 0x22dc2e4835f07a2 0x13c42be85950f46 0x2dc09280110a72 0x130c269804b001a))) (q (q (w 0x16a412284b30072 0x2c11a81830066 0x101400384650006 0x1e00080050012) (w 0x1e00388690001 0x1c0a188690c19 0xc62003c5470002 0xf8406481b906ea)) (q (w 0x15c400280090002 0x151c285880f000e 0x22aa005c0030716 0xe8400581870efa) (w 0xe2c01680b50a3e 0x151c2b8850b0b52 0x2400380050006 0x70a005c4d30002)))))) (q (w 0x2c007844f09a6 0x22fa005c0030a8e 0x24000800b045a 0x7c0018005000e) (w 0x1fb0202 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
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
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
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
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h23 h55 h59 h61 h95 h97 h102 h103 h108 h114
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u44 := (R u108 Z2223 108)
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2404126 := ⟨⟨⟨⟨⟨(R u1 Z14 1),Z1235,Z2668,Z3915⟩,⟨Z405,Z1539,Z2947,Z3996⟩,⟨Z711,(R u55 Z1968 55),Z3412,Z4083⟩,⟨Z962,(R u108 Z2268 108),Z3733,Z962⟩⟩,⟨⟨(R u65 Z125 65),(R u18 Z1293 18),(R u55 Z2716 55),Z3936⟩,⟨Z497,(R u127 (R u95 Z1599 95) 127),Z3001,(R Z4025 u23 23)⟩,⟨Z778,(R (R Z2059 u102 102) u103 103),Z3496,(R Z4112 u103 103)⟩,⟨(R Z1046 u23 23),Z2329,Z3793,(R Z1046 u23 23)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1366 u31 31) u59 59),(R (R Z2802 u102 102) u114 114),Z3956⟩,⟨Z558,(R u34 Z1723 34),(R (R Z3119 u123 123) u128 128),Z4044⟩,⟨Z797,(R Z2112 u97 97),Z3593,Z4130⟩,⟨(R u82 Z1115 82),Z2367,Z3858,(R u82 Z1115 82)⟩⟩,⟨⟨Z318,(R (R Z1471 u31 31) u61 61),(R u55 Z2869 55),Z3975⟩,⟨Z632,(R u98 Z1826 98),Z3318,Z4062⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R Z2196 u47 47) u59 59),Z3639,Z4156⟩,⟨Z1202,(R (R Z2539 u97 97) u114 114),Z3896,Z1202⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1254,Z2680,Z3919⟩,⟨(R u1 Z421 1),Z1545,(R (R Z2961 u123 123) u125 125),Z4009⟩,⟨Z720,(R Z1980 u47 47),Z3452,Z4093⟩,⟨(R u18 Z971 18),(R u108 Z2273 108),Z3741,(R u18 Z971 18)⟩⟩,⟨⟨Z139,(R u82 Z1323 82),Z2745,Z3940⟩,⟨Z518,Z1618,Z3010,(R Z4030 u23 23)⟩,⟨Z782,Z2076,Z3521,Z4116⟩,⟨Z1065,Z2333,Z3813,Z1065⟩⟩,⟨⟨Z247,Z1399,(R u63 (R u55 Z2811 55) 63),Z3960⟩,⟨(R Z588 u44 44),Z1746,(R (R Z3199 u61 61) u64 64),Z4048⟩,⟨Z816,(R u34 Z2137 34),Z3613,Z4136⟩,⟨Z1126,(R Z2377 u102 102),Z3863,Z1126⟩⟩,⟨⟨Z332,Z1501,(R (R Z2907 u119 119) u128 128),Z3979⟩,⟨Z643,(R u108 (R u98 Z1836 98) 108),Z3325,(R Z4067 u103 103)⟩,⟨(R u18 Z886 18),(R u108 Z2252 108),Z3683,Z4160⟩,⟨Z1215,Z2594,(R Z3900 u23 23),Z1215⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1268,Z2691,Z3925⟩,⟨(R u65 Z443 65),(R u127 (R u95 Z1586 95) 127),Z2969,Z4015⟩,⟨Z729,Z2019,Z3463,(R Z4103 u103 103)⟩,⟨(R u18 Z983 18),(R (R Z2299 u47 47) u61 61),Z3759,(R u18 Z983 18)⟩⟩,⟨⟨Z194,(R u82 Z1334 82),(R (R Z2752 u119 119) u125 125),Z3945⟩,⟨Z525,(R (R Z1631 u31 31) u64 64),(R Z3017 u114 114),Z4034⟩,⟨Z786,Z2091,Z3560,Z4121⟩,⟨(R u18 Z1082 18),Z2345,Z3824,(R u18 Z1082 18)⟩⟩,⟨⟨Z287,Z1413,(R u63 (R u55 Z2823 55) 63),Z3964⟩,⟨Z612,Z1780,Z3221,(R Z4053 u103 103)⟩,⟨Z820,(R u108 (R u98 Z2154 98) 108),Z3617,Z4140⟩,⟨(R u95 Z1166 95),(R (R (R Z2458 u44 44) u47 47) u64 64),Z3873,(R u95 Z1166 95)⟩⟩,⟨⟨Z372,Z1509,(R Z2911 u128 128),Z3983⟩,⟨Z654,Z1852,Z3337,Z4073⟩,⟨(R u82 Z906 82),(R u108 Z2257 108),Z3704,Z4164⟩,⟨Z1222,Z2623,Z3904,Z1222⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1286,Z2700,Z3930⟩,⟨(R u65 Z450 65),(R u127 (R u95 Z1594 95) 127),Z2994,(R Z4020 u23 23)⟩,⟨(R (R Z749 u31 31) u47 47),Z2055,Z3488,(R Z4108 u103 103)⟩,⟨(R u82 Z1000 82),(R (R Z2323 u111 111) u125 125),Z3764,(R u82 Z1000 82)⟩⟩,⟨⟨(R u1 Z207 1),Z1355,Z2781,Z3950⟩,⟨Z532,(R u34 (R u1 Z1668 1) 34),(R (R (R Z3094 u44 44) u59 59) u64 64),Z4039⟩,⟨Z792,Z2102,Z3578,Z4125⟩,⟨(R u82 Z1103 82),Z2359,Z3837,(R u82 Z1103 82)⟩⟩,⟨⟨Z305,Z1437,(R u55 Z2862 55),(R Z3969 u103 103)⟩,⟨Z624,(R (R Z1795 u97 97) u103 103),(R (R Z3225 u125 125) u128 128),Z4057⟩,⟨(R u18 (R u1 Z833 1) 18),Z2170,Z3632,Z4151⟩,⟨Z1196,Z2488,Z3878,Z1196⟩⟩,⟨⟨Z401,Z1516,(R (R Z2934 u59 59) u61 61),Z3988⟩,⟨Z665,(R (R (R Z1901 u97 97) u102 102) u103 103),Z3384,Z4077⟩,⟨Z917,(R u108 Z2262 108),Z3719,Z917⟩,⟨Z1226,(R (R Z2645 u119 119) u123 123),Z3910,Z1226⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1236,Z2670,Z3916⟩,⟨(R u1 Z411 1),Z1540,Z2948,Z4000⟩,⟨Z714,(R u55 Z1970 55),Z3434,Z4085⟩,⟨Z963,(R u108 Z2269 108),Z3735,Z963⟩⟩,⟨⟨(R u65 Z128 65),(R u18 Z1299 18),Z2732,Z3937⟩,⟨Z498,(R u95 Z1600 95),Z3003,(R Z4026 u23 23)⟩,⟨Z779,Z2064,Z3498,(R Z4113 u103 103)⟩,⟨Z1053,Z2330,Z3794,Z1053⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1367 u31 31) u59 59),(R (R Z2804 u102 102) u114 114),Z3957⟩,⟨Z564,(R u34 (R Z1729 u2 2) 34),Z3177,Z4045⟩,⟨Z807,(R Z2114 u97 97),Z3594,Z4131⟩,⟨(R u82 Z1119 82),Z2371,Z3859,(R u82 Z1119 82)⟩⟩,⟨⟨(R Z323 u23 23),(R (R Z1473 u31 31) u61 61),Z2897,Z3976⟩,⟨Z633,(R u108 (R u98 Z1827 98) 108),Z3319,Z4063⟩,⟨(R u82 (R u65 Z862 65) 82),(R u108 Z2198 108),Z3641,Z4157⟩,⟨(R Z1205 u23 23),(R u34 (R u18 Z2551 18) 34),Z3897,(R Z1205 u23 23)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1256,Z2681,(R Z3922 u23 23)⟩,⟨(R u1 Z424 1),Z1546,(R (R Z2964 u123 123) u125 125),Z4010⟩,⟨Z722,Z2011,Z3456,Z4095⟩,⟨(R u18 Z972 18),(R u108 Z2275 108),Z3745,(R u18 Z972 18)⟩⟩,⟨⟨Z172,(R u82 Z1325 82),(R (R Z2747 u119 119) u125 125),Z3942⟩,⟨Z519,(R Z1627 u31 31),(R Z3012 u114 114),(R Z4031 u23 23)⟩,⟨Z783,Z2080,Z3524,Z4118⟩,⟨Z1070,Z2339,Z3816,Z1070⟩⟩,⟨⟨Z261,Z1400,(R u63 (R u55 Z2814 55) 63),Z3961⟩,⟨(R Z590 u44 44),Z1751,(R (R Z3200 u61 61) u64 64),Z4049⟩,⟨Z817,(R u108 (R u98 Z2145 98) 108),Z3614,Z4137⟩,⟨(R u95 Z1157 95),Z2435,Z3864,(R u95 Z1157 95)⟩⟩,⟨⟨Z353,Z1502,(R Z2908 u119 119),Z3980⟩,⟨Z648,(R u98 Z1837 98),Z3327,Z4068⟩,⟨(R u18 Z890 18),(R u108 Z2253 108),Z3684,Z4161⟩,⟨Z1216,(R u55 Z2601 55),Z3901,Z1216⟩⟩⟩,⟨⟨⟨Z88,Z1271,Z2692,Z3926⟩,⟨(R u65 Z446 65),(R u127 (R u95 Z1588 95) 127),Z2977,(R Z4017 u23 23)⟩,⟨Z735,Z2020,Z3464,(R Z4104 u103 103)⟩,⟨(R u18 Z985 18),(R (R Z2300 u47 47) u61 61),Z3760,(R u18 Z985 18)⟩⟩,⟨⟨(R u1 Z195 1),Z1337,Z2753,Z3946⟩,⟨Z529,(R Z1658 u128 128),Z3071,Z4035⟩,⟨Z787,Z2093,Z3572,Z4122⟩,⟨(R u18 Z1088 18),Z2354,Z3830,(R u18 Z1088 18)⟩⟩,⟨⟨(R (R Z296 u66 66) u102 102),Z1432,(R u55 (R Z2829 u23 23) 55),Z3965⟩,⟨Z618,Z1782,Z3222,Z4054⟩,⟨Z821,(R u108 (R u98 Z2157 98) 108),Z3618,Z4143⟩,⟨(R u95 Z1169 95),(R (R Z2459 u47 47) u64 64),Z3874,(R u95 Z1169 95)⟩⟩,⟨⟨Z377,Z1510,Z2912,Z3985⟩,⟨Z657,Z1866,Z3339,Z4074⟩,⟨(R u82 Z907 82),(R u108 Z2258 108),Z3706,Z4165⟩,⟨Z1223,Z2624,(R Z3906 u103 103),Z1223⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1287,(R u55 Z2703 55),Z3931⟩,⟨(R u65 Z452 65),(R u127 (R u95 Z1595 95) 127),Z2995,(R (R Z4022 u23 23) u103 103)⟩,⟨(R (R Z750 u31 31) u47 47),Z2056,Z3489,(R Z4109 u103 103)⟩,⟨(R u82 Z1007 82),(R (R Z2325 u111 111) u125 125),Z3765,(R u82 Z1007 82)⟩⟩,⟨⟨(R u1 Z211 1),(R Z1362 u31 31),Z2783,Z3951⟩,⟨Z542,(R u34 (R u1 Z1669 1) 34),(R (R (R Z3096 u44 44) u59 59) u64 64),Z4040⟩,⟨Z793,Z2103,Z3579,Z4127⟩,⟨(R u82 Z1107 82),Z2361,Z3840,(R u82 Z1107 82)⟩⟩,⟨⟨Z307,Z1438,(R u55 Z2863 55),Z3970⟩,⟨Z626,Z1799,(R (R Z3226 u125 125) u128 128),Z4059⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R (R Z2191 u44 44) u47 47) u59 59),Z3633,Z4153⟩,⟨Z1197,Z2511,Z3879,Z1197⟩⟩,⟨⟨Z402,Z1529,(R (R Z2935 u59 59) u61 61),(R Z3993 u103 103)⟩,⟨Z694,(R u34 Z1916 34),Z3385,Z4078⟩,⟨(R Z940 u23 23),(R u108 Z2265 108),Z3721,(R Z940 u23 23)⟩,⟨Z1227,(R (R Z2646 u119 119) u123 123),Z3912,Z1227⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1247,Z2678,Z3917⟩,⟨(R u1 Z417 1),Z1541,(R (R Z2959 u123 123) u125 125),Z4007⟩,⟨Z717,(R u55 Z1974 55),Z3439,Z4087⟩,⟨Z964,(R u108 Z2270 108),Z3737,Z964⟩⟩,⟨⟨(R u65 Z129 65),(R u82 Z1316 82),Z2733,Z3938⟩,⟨Z512,Z1606,Z3004,(R Z4028 u23 23)⟩,⟨Z780,Z2067,Z3505,Z4114⟩,⟨Z1059,Z2331,Z3795,Z1059⟩⟩,⟨⟨(R u65 Z239 65),Z1394,(R (R Z2805 u102 102) u114 114),Z3958⟩,⟨Z565,(R u98 Z1736 98),Z3196,Z4046⟩,⟨Z813,Z2117,Z3595,Z4132⟩,⟨(R u82 Z1120 82),Z2374,Z3860,(R u82 Z1120 82)⟩⟩,⟨⟨Z328,(R u95 Z1484 95),Z2898,Z3977⟩,⟨Z634,(R u98 Z1828 98),Z3321,Z4064⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z2222 u111 111) u123 123),Z3644,Z4158⟩,⟨Z1212,(R u34 (R u18 Z2557 18) 34),Z3898,Z1212⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1259,Z2682,Z3923⟩,⟨(R u1 Z426 1),Z1548,Z2965,Z4013⟩,⟨Z723,Z2013,Z3460,Z4099⟩,⟨(R u18 Z974 18),Z2276,Z3756,(R u18 Z974 18)⟩⟩,⟨⟨Z184,(R u82 Z1329 82),(R (R Z2748 u119 119) u125 125),(R Z3943 u23 23)⟩,⟨Z522,(R (R Z1629 u31 31) u64 64),(R Z3013 u114 114),(R Z4032 u23 23)⟩,⟨Z784,Z2086,Z3546,Z4119⟩,⟨Z1076,Z2341,Z3817,Z1076⟩⟩,⟨⟨(R Z272 u2 2),Z1401,(R u63 (R u55 Z2817 55) 63),Z3962⟩,⟨Z605,Z1753,(R (R Z3201 u61 61) u64 64),Z4050⟩,⟨Z818,(R u98 Z2148 98),Z3615,Z4138⟩,⟨(R u95 Z1160 95),Z2450,Z3866,(R u95 Z1160 95)⟩⟩,⟨⟨Z354,Z1503,(R (R Z2909 u119 119) u128 128),(R Z3981 u23 23)⟩,⟨Z651,(R u108 (R u98 Z1839 98) 108),Z3328,Z4069⟩,⟨(R u18 Z894 18),(R u108 Z2254 108),Z3697,Z4162⟩,⟨Z1217,(R u55 Z2607 55),Z3902,Z1217⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1282,(R Z2697 u114 114),(R Z3928 u103 103)⟩,⟨(R u65 Z447 65),(R u127 (R u95 Z1589 95) 127),Z2978,(R Z4018 u23 23)⟩,⟨(R (R Z747 u31 31) u47 47),Z2031,Z3465,(R Z4105 u103 103)⟩,⟨Z995,(R (R Z2302 u47 47) u61 61),Z3762,Z995⟩⟩,⟨⟨(R u1 Z205 1),Z1341,Z2773,Z3947⟩,⟨Z530,(R u34 (R u1 Z1663 1) 34),(R (R (R Z3092 u44 44) u59 59) u64 64),Z4036⟩,⟨Z789,Z2096,Z3574,Z4123⟩,⟨(R u18 Z1089 18),Z2356,Z3833,(R u18 Z1089 18)⟩⟩,⟨⟨Z300,Z1433,Z2859,Z3966⟩,⟨Z621,Z1792,Z3223,Z4055⟩,⟨Z822,(R u108 (R u98 Z2158 98) 108),Z3619,Z4145⟩,⟨(R Z1178 u119 119),(R (R (R Z2460 u44 44) u47 47) u64 64),Z3875,(R Z1178 u119 119)⟩⟩,⟨⟨Z398,Z1513,Z2922,Z3986⟩,⟨Z660,Z1898,Z3341,Z4075⟩,⟨(R u82 Z910 82),(R u108 Z2259 108),Z3716,Z4166⟩,⟨Z1224,(R (R Z2641 u119 119) u123 123),Z3907,Z1224⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1288,(R u55 Z2704 55),Z3934⟩,⟨(R Z483 u2 2),(R u127 (R u95 Z1597 95) 127),Z2997,(R Z4023 u23 23)⟩,⟨(R Z772 u111 111),Z2057,Z3491,(R Z4110 u103 103)⟩,⟨(R u82 Z1009 82),(R (R Z2326 u111 111) u125 125),Z3773,(R u82 Z1009 82)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z1363 u31 31) u59 59),Z2788,Z3952⟩,⟨Z551,(R u34 Z1719 34),(R u108 Z3111 108),Z4041⟩,⟨Z794,Z2106,Z3589,Z4128⟩,⟨(R u82 Z1109 82),Z2362,Z3841,(R u82 Z1109 82)⟩⟩,⟨⟨Z309,(R (R Z1469 u31 31) u61 61),(R u55 Z2865 55),Z3971⟩,⟨Z628,(R u34 Z1800 34),(R (R Z3227 u125 125) u128 128),Z4060⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R (R Z2193 u44 44) u47 47) u59 59),Z3635,Z4154⟩,⟨Z1199,Z2525,Z3881,Z1199⟩⟩,⟨⟨Z403,Z1535,(R (R Z2938 u59 59) u61 61),(R Z3994 u103 103)⟩,⟨Z695,(R u55 Z1961 55),Z3395,(R Z4079 u103 103)⟩,⟨Z950,(R u108 Z2266 108),Z3722,Z950⟩,⟨Z1228,Z2647,Z3913,Z1228⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1248,Z2679,Z3918⟩,⟨(R u1 Z420 1),Z1542,(R (R Z2960 u123 123) u125 125),Z4008⟩,⟨Z719,(R u55 Z1977 55),Z3445,Z4091⟩,⟨Z970,(R u108 Z2271 108),Z3739,Z970⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1319 82),Z2736,Z3939⟩,⟨Z513,Z1617,Z3007,(R Z4029 u23 23)⟩,⟨Z781,Z2070,Z3510,Z4115⟩,⟨Z1064,Z2332,Z3800,Z1064⟩⟩,⟨⟨Z244,Z1395,(R u63 (R u55 Z2808 55) 63),Z3959⟩,⟨Z571,(R (R (R u98 (R (R Z1745 u66 66) u97 97) 98) u102 102) u114 114),(R (R Z3198 u61 61) u64 64),Z4047⟩,⟨Z814,(R u34 Z2122 34),Z3596,Z4135⟩,⟨(R u82 Z1121 82),(R Z2376 u102 102),Z3861,(R u82 Z1121 82)⟩⟩,⟨⟨Z329,Z1500,(R (R Z2906 u119 119) u128 128),Z3978⟩,⟨Z638,(R u98 Z1829 98),Z3323,Z4065⟩,⟨(R u82 (R u65 Z866 65) 82),(R u108 Z2250 108),Z3680,Z4159⟩,⟨Z1214,(R u34 (R u18 Z2560 18) 34),Z3899,Z1214⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1265,Z2690,Z3924⟩,⟨(R u65 Z440 65),(R u127 (R u95 Z1583 95) 127),Z2966,Z4014⟩,⟨Z724,Z2016,Z3462,Z4101⟩,⟨(R u18 Z981 18),(R (R Z2297 u47 47) u61 61),Z3758,(R u18 Z981 18)⟩⟩,⟨⟨Z185,(R u82 Z1332 82),(R (R Z2750 u119 119) u125 125),Z3944⟩,⟨Z524,(R (R Z1630 u31 31) u64 64),(R Z3015 u114 114),(R Z4033 u23 23)⟩,⟨Z785,Z2089,Z3559,Z4120⟩,⟨(R u18 Z1077 18),Z2343,Z3823,(R u18 Z1077 18)⟩⟩,⟨⟨Z275,Z1404,(R u63 (R u55 Z2820 55) 63),(R Z3963 u23 23)⟩,⟨(R u108 Z611 108),Z1769,Z3220,Z4051⟩,⟨Z819,(R u98 Z2151 98),Z3616,Z4139⟩,⟨(R u95 Z1163 95),(R (R (R Z2456 u44 44) u47 47) u64 64),Z3868,(R u95 Z1163 95)⟩⟩,⟨⟨Z363,Z1504,(R (R Z2910 u119 119) u128 128),(R Z3982 u23 23)⟩,⟨Z653,(R u108 (R u98 Z1840 98) 108),Z3333,Z4070⟩,⟨(R u18 (R Z900 u2 2) 18),(R u108 Z2256 108),Z3703,Z4163⟩,⟨Z1218,(R u55 Z2613 55),Z3903,Z1218⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1283,(R Z2699 u114 114),Z3929⟩,⟨(R u65 Z449 65),(R u127 (R u95 Z1592 95) 127),Z2992,(R Z4019 u23 23)⟩,⟨(R (R Z748 u31 31) u47 47),Z2054,Z3467,(R Z4106 u103 103)⟩,⟨(R u82 Z997 82),Z2307,Z3763,(R u82 Z997 82)⟩⟩,⟨⟨(R u1 Z206 1),Z1344,Z2776,(R Z3949 u103 103)⟩,⟨Z531,(R u34 (R u1 Z1666 1) 34),(R (R Z3093 u59 59) u64 64),(R Z4038 u103 103)⟩,⟨Z791,Z2097,Z3575,Z4124⟩,⟨(R u18 Z1094 18),Z2358,Z3835,(R u18 Z1094 18)⟩⟩,⟨⟨Z304,Z1436,(R u55 Z2860 55),Z3967⟩,⟨Z622,(R (R Z1794 u97 97) u103 103),(R (R Z3224 u125 125) u128 128),Z4056⟩,⟨Z823,(R u98 Z2160 98),Z3620,Z4149⟩,⟨Z1182,(R (R Z2485 u111 111) u128 128),Z3876,Z1182⟩⟩,⟨⟨Z400,Z1515,(R (R Z2933 u59 59) u61 61),Z3987⟩,⟨Z663,(R (R (R Z1900 u97 97) u102 102) u103 103),Z3372,Z4076⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R u108 Z2261 108),Z3718,Z4167⟩,⟨Z1225,(R (R Z2642 u119 119) u123 123),Z3909,Z1225⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u18 Z1290 18),(R u55 Z2713 55),Z3935⟩,⟨Z486,(R u127 (R u95 Z1598 95) 127),Z2998,(R Z4024 u23 23)⟩,⟨Z777,(R (R Z2058 u102 102) u103 103),Z3495,(R Z4111 u103 103)⟩,⟨Z1023,(R Z2327 u125 125),Z3774,Z1023⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1364 u31 31) u59 59),Z2794,Z3955⟩,⟨Z554,(R u34 Z1720 34),Z3112,Z4042⟩,⟨Z796,Z2109,Z3591,Z4129⟩,⟨(R u82 Z1113 82),Z2365,Z3854,(R u82 Z1113 82)⟩⟩,⟨⟨Z315,(R (R Z1470 u31 31) u61 61),(R u55 Z2866 55),Z3972⟩,⟨Z630,(R u34 Z1802 34),Z3317,Z4061⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R (R Z2195 u44 44) u47 47) u59 59),Z3637,Z4155⟩,⟨Z1200,(R (R Z2538 u97 97) u114 114),Z3895,Z1200⟩⟩,⟨⟨Z404,Z1538,Z2946,Z3995⟩,⟨Z705,(R u55 Z1964 55),Z3399,Z4081⟩,⟨Z961,(R u108 Z2267 108),Z3724,Z961⟩,⟨Z1229,Z2652,Z3914,Z1229⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
