import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2505101 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 86871619387416) (lf 90119) (lf 90119)) (lf 100617059377319) (lf 5973352521) (lf 66528037642313)) (node (node (lf 12013707411) (lf 14362632278) (lf 12013707411) (lf 12013707411)) (lf 3154436111) (lf 53331750395921) (lf 1135043461982748884)) (node (node (lf 7969822190145161576584) (lf 126456722931776) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1396146124410372118) (lf 66526963769431) (lf 3178789)) (node (node (lf 35736342749213) (lf 16643981424) (lf 35736342749213) (lf 35736342749213)) (lf 106115557187741) (lf 121510733455517) (lf 3244381))) (node (node (node (lf 2885787659) (lf 138548666662936) (lf 2885787659) (lf 2885787659)) (lf 12416524455) (lf 120410416455883) (lf 1062978719843958954)) (node (node (lf 117108525670547) (lf 102266258800686) (lf 117108525670547) (lf 117108525670547)) (lf 35737416572945) (lf 6107603027) (lf 1121530463204868280)) (node (node (lf 120407194837147) (lf 123159127523406) (lf 120407194837147) (lf 120407194837147)) (lf 66524279136281) (lf 136903762043081) (lf 3326259)) (node (lf 53330676293657) (lf 9298010295745849426076) (lf 53332555800609) (lf 3309933))) (node (node (node (lf 17043571204103) (lf 10469900316) (lf 17043571204103) (lf 17043571204103)) (lf 837765199746654370) (lf 7315496973) (lf 876647)) (node (node (lf 84023517438318590189256710) (lf 12214362166) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 3691421747) (lf 6241853525) (lf 1843393)) (node (node (lf 85837127663781805736280084) (lf 138552827412566) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 136901614297241) (lf 1558296054712582170) (lf 3440961)) (node (lf 123705863938193) (lf 12953460897) (lf 106993846205060452603936802) (lf 3424633))) (node (node (node (lf 792721505079361672) (lf 128653464518686) (lf 792721505079361672) (lf 792721505079361672)) (lf 15906218155) (lf 5302214727) (lf 7852417075)) (node (node (lf 48930482233367) (lf 119859250413626) (lf 48930482233367) (lf 48930482233367)) (lf 3825639445) (lf 48934106587159) (lf 3244303)) (node (node (lf 8117414157133615890572) (lf 15436914790) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 103366643826842) (lf 68725718605909) (lf 3342667)) (node (lf 368681) (lf 47834058006599) (lf 6913024039) (lf 10939924496)))) (node (node (node (node (lf 1543626759) (lf 102264782405656) (lf 1543626759) (lf 1543626759)) (lf 819750800968704162) (lf 14564270279) (lf 136904835915945)) (node (node (lf 14161207443) (lf 1876131) (lf 14161207443) (lf 14161207443)) (lf 11812593834) (lf 101553901283135817486237712) (lf 2039929)) (node (node (lf 50029859676187) (lf 138551351017536) (lf 50029859676187) (lf 50029859676187)) (lf 100617327796375) (lf 66526963769429) (lf 3309861)) (node (lf 53328528793625) (lf 103916399599773) (lf 139103322218709) (lf 3408225))) (node (node (node (lf 5033287691) (lf 95667980976156) (lf 5033287691) (lf 5033287691)) (lf 11879653513) (lf 119860593524939) (lf 68727060930667)) (node (node (lf 1237015) (lf 117659421818926) (lf 1237015) (lf 1237015)) (lf 106114751783085) (lf 120410953392339) (lf 1711436585663037500)) (node (node (lf 102815008776339) (lf 128656685744206) (lf 102815008776339) (lf 102815008776339)) (lf 66524816023593) (lf 136903762026649) (lf 3506487)) (node (lf 106113677910173) (lf 1441187618913452080) (lf 1585320401323098144) (lf 3359091))) (node (node (node (lf 43432789794827) (lf 10940039198) (lf 43432789794827) (lf 43432789794827)) (lf 3288703019) (lf 13758980237) (lf 843823)) (node (node (lf 100615985504407) (lf 123157516910646) (lf 100615985504407) (lf 100615985504407)) (lf 92484965266054652776169490) (lf 7852433429) (lf 3195139)) (node (node (lf 103914386186381) (lf 126458467762266) (lf 103914386186381) (lf 103914386186381)) (lf 136902151184537) (lf 121510733373595) (lf 3547567)) (node (lf 8264866511433774596240) (lf 680003) (lf 860261) (lf 3187075))) (node (node (node (lf 936845490254913672) (lf 11677319203) (lf 936845490254913672) (lf 936845490254913672)) (lf 12684992653) (lf 114912858300615) (lf 203417436438578)) (node (node (lf 84628054252200188107194376) (lf 126456320278586) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 12148170901) (lf 1540278906820018198) (lf 3326231)) (node (node (lf 1288047087694594062) (lf 1876080) (lf 1288047087694594062) (lf 1288047087694594062)) (lf 35738222026805) (lf 68725987057749) (lf 3359063)) (node (lf 1482915) (lf 118211393167559) (lf 128108608643239) (lf 105562780467216)))) (node (node (node (node (lf 4764917767) (lf 117657945423896) (lf 4764917767) (lf 4764917767)) (lf 3288670247) (lf 15638077641) (lf 7181459531)) (node (node (lf 7748434236364146507923) (lf 15704809578) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 35737416622125) (lf 114912858284177) (lf 66527500640313)) (node (node (lf 50029859659795) (lf 15033172035) (lf 50029859659795) (lf 50029859659795)) (lf 100617260679318) (lf 103971162662587912732344344) (lf 3309863)) (node (lf 18143888220177) (lf 106115557073053) (lf 139103322218653) (lf 3539297))) (node (node (node (lf 15944059559947) (lf 10469531676) (lf 15944059559947) (lf 15944059559947)) (lf 15637749897) (lf 5436448843) (lf 110016382146554406048989228)) (node (node (lf 47832447000599) (lf 15369355310) (lf 47832447000599) (lf 47832447000599)) (lf 106114751783057) (lf 119861130461395) (lf 16980353213)) (node (node (lf 837756402579759250) (lf 119861129461846) (lf 837756402579759250) (lf 837756402579759250)) (lf 106115288719541) (lf 9150593986187843240136) (lf 3359035)) (node (lf 123705863954585) (lf 11806208974138999439392) (lf 15101305041) (lf 3506547))) (node (node (node (lf 81605370723237347941498886) (lf 105563719991326) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 4094042157) (lf 15906611405) (lf 7584194609)) (node (node (lf 118208171532435) (lf 128655075131446) (lf 118208171532435) (lf 118208171532435)) (lf 102816619585683) (lf 14295916693) (lf 3350935)) (node (node (lf 103914386137229) (lf 138553095848026) (lf 103914386137229) (lf 103914386137229)) (lf 9150449853405299277976) (lf 120960977617050) (lf 3260741)) (node (lf 319523) (lf 1679561) (lf 1908965) (lf 3416479))) (node (node (node (lf 1812111379) (lf 12482723875) (lf 1812111379) (lf 1812111379)) (lf 1433647) (lf 13893189830) (lf 8121131093)) (node (node (lf 101715094446217) (lf 138550948364346) (lf 101715094446217) (lf 101715094446217)) (lf 12685058197) (lf 972895731106496662) (lf 3391773)) (node (node (lf 87971601793174) (lf 16913309820) (lf 87971601793174) (lf 87971601793174)) (lf 68723570860085) (lf 68725987057693) (lf 3539287)) (node (lf 1482925) (lf 117661570236615) (lf 127558852821158) (lf 123154966773776)))) (node (node (node (node (lf 110511187435657) (lf 126454038577176) (lf 110511187435657) (lf 110511187435657)) (lf 7046832169) (lf 15638012041) (lf 130307900137643)) (node (node (lf 86321931657363) (lf 16644333688) (lf 86321931657363) (lf 86321931657363)) (lf 62125695688721) (lf 1008921229322191048) (lf 1693419987324829752)) (node (node (lf 50031738707987) (lf 16643981379) (lf 50031738707987) (lf 50031738707987)) (lf 35737953558569) (lf 119311441764505) (lf 3309867)) (node (lf 53328528777233) (lf 139100905906333) (lf 9298154428528259072156) (lf 3342691))) (node (node (node (lf 112711552966797) (lf 123155772080156) (lf 112711552966797) (lf 112711552966797)) (lf 102816082665643) (lf 6241787981) (lf 925803)) (node (node (lf 30238650327047) (lf 136351119769646) (lf 30238650327047) (lf 30238650327047)) (lf 797232803100295312) (lf 1744981) (lf 2072801)) (node (node (lf 1286173) (lf 126458199326806) (lf 1286173) (lf 1286173)) (lf 106115288719513) (lf 1794139) (lf 3522875)) (node (lf 88521223381137) (lf 12953559201) (lf 15101272225) (lf 3342709))) (node (node (node (lf 114908697043081) (lf 119857371365406) (lf 114908697043081) (lf 114908697043081)) (lf 7315234829) (lf 5436465227) (lf 62129722695729)) (node (node (lf 963857191877664914) (lf 105565599039546) (lf 963857191877664914) (lf 963857191877664914)) (lf 1482805) (lf 16443482325) (lf 3514795)) (node (node (lf 8117288054694580748428) (lf 15033303136) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 1414163272302936090) (lf 53332555817045) (lf 3211591)) (node (lf 1368227) (lf 1876173) (lf 7047274595) (lf 3383707))) (node (node (node (lf 3422773267) (lf 1335363) (lf 3422773267) (lf 3422773267)) (lf 3288719399) (lf 62128917192783) (lf 68727597867093)) (node (node (lf 6789122479188201341064) (lf 119859653066816) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1499191) (lf 1777753) (lf 3408159)) (node (node (lf 10671571094) (lf 138553901154406) (lf 10671571094) (lf 10671571094)) (lf 68723839311917) (lf 123709890977997) (lf 3391835)) (node (lf 1368103) (lf 5436416071) (lf 1908841) (lf 9664593936))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 10939990040) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 127005338443943) (lf 5436416009) (lf 66528037642281)) (node (node (lf 14161191059) (lf 14630469667) (lf 14161191059) (lf 14161191059)) (lf 97318524510375) (lf 62128917192777) (lf 1135043461982748852)) (node (node (lf 7969822190145161560200) (lf 128655746220096) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 101717107957927) (lf 53332287348761) (lf 3195173)) (node (node (lf 53328528793629) (lf 16912449648) (lf 53328528793629) (lf 53328528793629)) (lf 139101174472891) (lf 139103053766861) (lf 3277149))) (node (node (node (lf 5033271307) (lf 86871887822876) (lf 5033271307) (lf 5033271307)) (lf 11342766217) (lf 129206509478091) (lf 129758144315562)) (node (node (lf 99516339658901) (lf 105564793733166) (lf 99516339658901) (lf 99516339658901)) (lf 62126769446953) (lf 6107619411) (lf 2072701)) (node (node (lf 102814874558611) (lf 13825253454) (lf 102814874558611) (lf 102814874558611)) (lf 35737953542169) (lf 119311441666201) (lf 3359031)) (node (lf 53330676293649) (lf 9298023808193998979228) (lf 53332287299617) (lf 3285391))) (node (node (node (lf 25840603766799) (lf 136349911810076) (lf 25840603766799) (lf 25840603766799)) (lf 1053937981860438178) (lf 14027432139) (lf 876623)) (node (node (lf 87421443301523) (lf 113261912113206) (lf 87421443301523) (lf 87421443301523)) (lf 3959857203) (lf 7852466261) (lf 138555109933248)) (node (node (lf 85837127663781805736280076) (lf 123159932829786) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 106115288703129) (lf 1558295504352788506) (lf 3473729)) (node (lf 123708011454621) (lf 869298094524989600) (lf 126459139874978) (lf 3449251))) (node (node (node (lf 936836693155217544) (lf 10604118046) (lf 936836693155217544) (lf 936836693155217544)) (lf 12685025453) (lf 5302214671) (lf 6644457523)) (node (node (lf 48932092846101) (lf 123157785346106) (lf 48932092846101) (lf 48932092846101)) (lf 7852204085) (lf 1540279456911474758) (lf 3178773)) (node (node (lf 1302559) (lf 15704342629) (lf 1302559) (lf 1302559)) (lf 103366643761306) (lf 68725718605901) (lf 3359055)) (node (lf 10773348927599370633250) (lf 43435608825863) (lf 6912794663) (lf 95667175669776)))) (node (node (node (node (lf 2617368583) (lf 105563317338136) (lf 2617368583) (lf 2617368583)) (lf 1035923583082487970) (lf 15638012103) (lf 1117020815994978472)) (node (node (lf 12013756563) (lf 15435874339) (lf 12013756563) (lf 12013756563)) (lf 11812593830) (lf 123709085573325) (lf 66528306077785)) (node (node (lf 32437539397643) (lf 13825065027) (lf 32437539397643) (lf 32437539397643)) (lf 101167352135846) (lf 66526963769417) (lf 3326245)) (node (lf 35736342749201) (lf 139100906021037) (lf 123709890928797) (lf 3440993))) (node (node (node (lf 2885902347) (lf 100066027552796) (lf 2885902347) (lf 2885902347)) (lf 15637815465) (lf 128656686547147) (lf 68727060930637)) (node (node (lf 17044108140551) (lf 119858445107246) (lf 17044108140551) (lf 17044108140551)) (lf 97318524526737) (lf 118211795902611) (lf 1711436585662906428)) (node (node (lf 120407194820755) (lf 13825343566) (lf 120407194820755) (lf 120407194820755)) (lf 66524816023577) (lf 123709622395033) (lf 3522871)) (node (lf 123705863954589) (lf 1441187618913452064) (lf 1585320401323032608) (lf 3391859))) (node (node (node (lf 25840603750407) (lf 95668115193886) (lf 25840603750407) (lf 25840603750407)) (lf 4094009387) (lf 14832771277) (lf 647215)) (node (node (lf 118208171548823) (lf 12214640694) (lf 118208171548823) (lf 118208171548823)) (lf 102816619602099) (lf 14564368595) (lf 3227907)) (node (node (lf 121506572230797) (lf 128657491050586) (lf 121506572230797) (lf 121506572230797)) (lf 136901614182553) (lf 120410684874907) (lf 3178821)) (node (lf 8265006124671624773776) (lf 811075) (lf 893029) (lf 3219847))) (node (node (node (lf 7674638256168252833928) (lf 11678277678) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 15906349229) (lf 114363102478534) (lf 203416228479026)) (node (node (lf 101715094462613) (lf 128655343566906) (lf 101715094462613) (lf 101715094462613)) (lf 16443154611) (lf 119311441748167) (lf 3490073)) (node (node (lf 1288047087694561294) (lf 16643981413) (lf 1288047087694561294) (lf 1288047087694561294)) (lf 35738222026797) (lf 53332555767837) (lf 3408215)) (node (lf 1417385) (lf 127007486189767) (lf 128108608413863) (lf 113259361976336)))) (node (node (node (node (lf 4765048839) (lf 119856968712216) (lf 4765048839) (lf 4765048839)) (lf 3825541159) (lf 14027399305) (lf 7181459499)) (node (node (lf 1220629) (lf 917539) (lf 1220629) (lf 1220629)) (lf 35737416622121) (lf 123709085573265) (lf 1693419988130267224)) (node (node (lf 32437673615371) (lf 15435874371) (lf 32437673615371) (lf 32437673615371)) (lf 1515577) (lf 103972048106303450790821912) (lf 3326247)) (node (lf 35736342732825) (lf 139101174472877) (lf 139103053717661) (lf 3162467))) (node (node (node (lf 42333143965709) (lf 113260167282716) (lf 42333143965709) (lf 42333143965709)) (lf 1400875) (lf 6241755211) (lf 110016824868412175078228012)) (node (node (lf 30238650327059) (lf 126455514972206) (lf 30238650327059) (lf 30238650327059)) (lf 106114751766673) (lf 117661972979858) (lf 139104664395965)) (node (node (lf 981871590655615122) (lf 123159664394326) (lf 981871590655615122) (lf 981871590655615122)) (lf 101717107974297) (lf 8265118743802991411352) (lf 3391803)) (node (lf 106113677910161) (lf 12953559225) (lf 15101304993) (lf 3539315))) (node (node (node (lf 1187857) (lf 10603749406) (lf 1187857) (lf 1187857)) (lf 3288702989) (lf 14832738445) (lf 7584161873)) (node (node (lf 118209782145171) (lf 12214730806) (lf 118209782145171) (lf 118209782145171)) (lf 837769598330101922) (lf 14832836821) (lf 3416479)) (node (node (lf 121506572181645) (lf 15369764960) (lf 121506572181645) (lf 121506572181645)) (lf 1531963) (lf 120960977551514) (lf 3293509)) (node (lf 352291) (lf 1745097) (lf 1941733) (lf 3441021))) (node (node (node (lf 5570207763) (lf 12483584058) (lf 5570207763) (lf 5570207763)) (lf 26941189349415) (lf 1712209) (lf 8121131061)) (node (node (lf 119307280490633) (lf 12885450816) (lf 119307280490633) (lf 119307280490633)) (lf 16443220149) (lf 118761685926038) (lf 3490077)) (node (node (lf 87971601793174) (lf 128658296356966) (lf 87971601793174) (lf 87971601793174)) (lf 68723570860077) (lf 105180088500219139439820828) (lf 3211609)) (node (lf 1876141) (lf 126457663258823) (lf 1044962122311188646) (lf 15369109520)))) (node (node (node (node (lf 109962438246537) (lf 128653061865496) (lf 109962438246537) (lf 109962438246537)) (lf 7046897705) (lf 1663051) (lf 129207851638955)) (node (node (lf 99516071190675) (lf 16912449571) (lf 99516071190675) (lf 99516071190675)) (lf 35737416605713) (lf 1008921229187940496) (lf 16712016057)) (node (node (lf 50031738707979) (lf 16912449603) (lf 50031738707979) (lf 50031738707979)) (lf 35737953558553) (lf 123709622509769) (lf 3326251)) (node (lf 53330676293661) (lf 9298023808194401697964) (lf 9298167940976408625308) (lf 3359079))) (node (node (node (lf 112161729937549) (lf 15369207836) (lf 112161729937549) (lf 112161729937549)) (lf 129204361732267) (lf 7315529805) (lf 925799)) (node (node (lf 47830836371463) (lf 138550143057966) (lf 47830836371463) (lf 47830836371463)) (lf 864788446778294416) (lf 5973385299) (lf 2072769)) (node (node (lf 51129505521691) (lf 128657222615126) (lf 51129505521691) (lf 51129505521691)) (lf 136902151184567) (lf 51133398278171) (lf 3350935)) (node (lf 106113677893785) (lf 106115288670369) (lf 15101206689) (lf 3252619))) (node (node (node (lf 114910844559501) (lf 123155906297886) (lf 114910844559501) (lf 114910844559501)) (lf 11879686315) (lf 5436465223) (lf 62129722499121)) (node (node (lf 963870386017198226) (lf 12482797626) (lf 963870386017198226) (lf 963870386017198226)) (lf 3825639475) (lf 14832803989) (lf 3547567)) (node (node (lf 8117414157133615939732) (lf 136354475212896) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1414162721943142426) (lf 53332555817037) (lf 3342663)) (node (lf 1400995) (lf 1876181) (lf 57731273482311) (lf 83572547584016))) (node (node (node (lf 5570256915) (lf 13825064995) (lf 5570256915) (lf 5570256915)) (lf 3288719375) (lf 53331750412305) (lf 68727597867061)) (node (node (lf 7969714099905612644488) (lf 123158187999296) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1396146674501828646) (lf 53332287348821) (lf 3440927)) (node (node (lf 1318945) (lf 15704391786) (lf 1318945) (lf 1318945)) (lf 68723839311901) (lf 139103322218715) (lf 3440987)) (node (lf 56628540153895) (lf 5973286983) (lf 66528037642343) (lf 136349106503696))))) (node (node (node (node (node (lf 1335443) (lf 95667712540696) (lf 1335443) (lf 1335443)) (lf 127005875314855) (lf 7047159881) (lf 108807456308923179341512744)) (node (node (lf 10403111059) (lf 14631067738) (lf 10403111059) (lf 10403111059)) (lf 96768768688294) (lf 53331750363153) (lf 1117027413064843444)) (node (node (lf 1269787) (lf 12885819456) (lf 1269787) (lf 1269787)) (lf 101717107957911) (lf 66526426882121) (lf 3227941)) (node (node (lf 18144022437905) (lf 138555109113976) (lf 18144022437905) (lf 18144022437905)) (lf 103916399665309) (lf 121510733389981) (lf 3318163))) (node (node (node (lf 1812062219) (lf 10469269532) (lf 1812062219) (lf 1812062219)) (lf 15637749927) (lf 129207314784459) (lf 129207784521898)) (node (node (lf 117108525703317) (lf 11677491246) (lf 117108525703317) (lf 117108525703317)) (lf 62126769446929) (lf 5839151123) (lf 68727329366109)) (node (node (lf 120407060603027) (lf 15369617486) (lf 120407060603027) (lf 120407060603027)) (lf 66524816023605) (lf 136903762043033) (lf 3408183)) (node (lf 88521357631641) (lf 1581121) (lf 1585320401323098192) (lf 3375473))) (node (node (node (lf 43432789811215) (lf 138548935098396) (lf 43432789811215) (lf 43432789811215)) (lf 1053944578930204834) (lf 14832738507) (lf 876591)) (node (node (lf 100615582834835) (lf 117659958689846) (lf 100615582834835) (lf 100615582834835)) (lf 3959873587) (lf 5973385237) (lf 3162371)) (node (node (lf 103914386186389) (lf 14630559834) (lf 103914386186389) (lf 103914386186389)) (lf 136901614280857) (lf 121510733439179) (lf 3506497)) (node (lf 106113677861009) (lf 581699) (lf 128658163130530) (lf 3506553))) (node (node (node (lf 936845489248239752) (lf 136350046027806) (lf 936845489248239752) (lf 936845489248239752)) (lf 11879686285) (lf 5302181903) (lf 203417436569682)) (node (node (lf 84628054252200188107210772) (lf 12483076154) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 12416622771) (lf 1540279456911474710) (lf 3277077)) (node (node (lf 18144022454295) (lf 15705350250) (lf 18144022454295) (lf 18144022454295)) (lf 102816283967642) (lf 51133398229021) (lf 3244369)) (node (lf 1384611) (lf 56630687899719) (lf 13208337187768711561254) (lf 100065222246416)))) (node (node (node (node (lf 4764852231) (lf 10201096216) (lf 4764852231) (lf 4764852231)) (lf 1035927981128999074) (lf 13490512009) (lf 1925227)) (node (node (lf 14161240211) (lf 15436374118) (lf 14161240211) (lf 14161240211)) (lf 11745444006) (lf 114912858316945) (lf 66528306077753)) (node (node (lf 50031738724379) (lf 14362001475) (lf 50031738724379) (lf 50031738724379)) (lf 101167352135830) (lf 53332287234073) (lf 3162407)) (node (lf 53328528793617) (lf 139100906021021) (lf 139103322218701) (lf 3490145))) (node (node (node (lf 5033385995) (lf 102265050841116) (lf 5033385995) (lf 5033385995)) (lf 12416524425) (lf 128657491853515) (lf 68727060930605)) (node (node (lf 30238650343447) (lf 123156980039726) (lf 30238650343447) (lf 30238650343447)) (lf 106114751783081) (lf 120410819158163) (lf 1711436585126035516)) (node (node (lf 120409073901723) (lf 136353267253326) (lf 120409073901723) (lf 120409073901723)) (lf 94298575369917379513745432) (lf 136904298930329) (lf 3211577)) (node (lf 88521357598865) (lf 1441187618913386528) (lf 1585320401054597152) (lf 3424627))) (node (node (node (lf 43432789794823) (lf 100066161770526) (lf 43432789794823) (lf 43432789794823)) (lf 3020251149) (lf 15906513101) (lf 7584194665)) (node (node (lf 118209782161559) (lf 15369420854) (lf 118209782161559) (lf 118209782161559)) (lf 100617462112403) (lf 14832804051) (lf 3293443)) (node (node (lf 103914654638221) (lf 14630649946) (lf 103914654638221) (lf 103914654638221)) (lf 9150449853405433594024) (lf 120960977617098) (lf 3195205)) (node (lf 8265006124671490523280) (lf 630857) (lf 958565) (lf 3375485))) (node (node (node (lf 1204243) (lf 12214255651) (lf 1204243) (lf 1204243)) (lf 15906218125) (lf 13960339658) (lf 2007157)) (node (node (lf 119307817394327) (lf 12483166266) (lf 119307817394327) (lf 119307817394327)) (lf 12685090997) (lf 119311441649815) (lf 3522841)) (node (node (lf 1288046537603203086) (lf 16644874360) (lf 1288046537603203086) (lf 1288046537603203086)) (lf 35738222026781) (lf 68725987057741) (lf 3424599)) (node (lf 1482921) (lf 127008023060679) (lf 127008828350631) (lf 117657408552976)))) (node (node (node (node (lf 9740205152083120300038) (lf 123155503644696) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 7046766631) (lf 15638143177) (lf 7181262891)) (node (node (lf 10182981059645284720658) (lf 1335408) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 35737416622097) (lf 123709085556881) (lf 1693419988130267192)) (node (node (lf 50029859659787) (lf 15704342595) (lf 50029859659787) (lf 50029859659787)) (lf 35737953558581) (lf 123709622509781) (lf 3408169)) (node (lf 53328528777241) (lf 139101174472861) (lf 139103053652125) (lf 3260771))) (node (node (node (lf 95118293082253) (lf 117658213859356) (lf 95118293082253) (lf 95118293082253)) (lf 32438747504683) (lf 7315497035) (lf 139104127639757)) (node (node (lf 47830836371475) (lf 128654538260526) (lf 47830836371475) (lf 47830836371475)) (lf 106114751733905) (lf 119860996235410) (lf 1139544861982818492)) (node (node (lf 981886983952629915) (lf 14362124374) (lf 981886983952629915) (lf 981886983952629915)) (lf 136901614297269) (lf 9150593986187843141784) (lf 3440955)) (node (lf 123705863954577) (lf 106115557105825) (lf 15101272273) (lf 3277173))) (node (node (node (lf 44533509398537) (lf 113260301500446) (lf 44533509398537) (lf 44533509398537)) (lf 7315267629) (lf 15906480269) (lf 7584161841)) (node (node (lf 118209782210711) (lf 136351656640566) (lf 118209782210711) (lf 118209782210711)) (lf 819754100241744018) (lf 16443449557) (lf 3449251)) (node (node (lf 121508719730829) (lf 126458870415456) (lf 121508719730829) (lf 121508719730829)) (lf 1414163272303001642) (lf 120410617757850) (lf 3342661)) (node (lf 417827) (lf 1876169) (lf 2007269) (lf 3506557))) (node (node (node (lf 1812127763) (lf 12885426211) (lf 1812127763) (lf 1812127763)) (lf 3288719403) (lf 53331750412365) (lf 8389566549)) (node (node (lf 119309428007061) (lf 113262583201856) (lf 119309428007061) (lf 119309428007061)) (lf 16443154581) (lf 118761685827734) (lf 3522845)) (node (node (lf 10738720922) (lf 15435956326) (lf 10738720922) (lf 10738720922)) (lf 68723570860061) (lf 105181121531399715324264476) (lf 3342681)) (node (lf 1876149) (lf 126458200129735) (lf 127558852591782) (lf 126453501706256)))) (node (node (node (node (lf 109962438312073) (lf 10201464856) (lf 109962438312073) (lf 109962438312073)) (lf 89464347826477860678582280) (lf 58829979639883) (lf 129758144512202)) (node (node (lf 117108257235091) (lf 16912769148) (lf 117108257235091) (lf 117108257235091)) (lf 62126769446957) (lf 1728595) (lf 16711884985)) (node (node (lf 87421711769747) (lf 117661569302606) (lf 87421711769747) (lf 87421711769747)) (lf 66524816023607) (lf 136904298930391) (lf 3211569)) (node (lf 35736342700049) (lf 9298023808194401697948) (lf 1843297) (lf 3211625))) (node (node (node (lf 112161730035853) (lf 126454307012636) (lf 112161730035853) (lf 112161730035853)) (lf 129205167038635) (lf 5436448781) (lf 925775)) (node (node (lf 47832447049751) (lf 102266795671606) (lf 47832447049751) (lf 47832447049751)) (lf 1466419) (lf 6241820755) (lf 2040033)) (node (node (lf 51129237069845) (lf 14362214486) (lf 51129237069845) (lf 51129237069845)) (lf 101717107875993) (lf 1558296054712647754) (lf 3375425)) (node (lf 123705863938201) (lf 12953526449) (lf 1013430876934635680) (lf 3375481))) (node (node (node (lf 114910844559497) (lf 15369224222) (lf 114910844559497) (lf 114910844559497)) (lf 12684992683) (lf 44535523106831) (lf 13577312604388730732592)) (node (node (lf 963870386419859607) (lf 113262180548666) (lf 963870386419859607) (lf 963870386419859607)) (lf 7852171315) (lf 9003002018649834406036) (lf 3383707)) (node (node (lf 8117414157133615939724) (lf 138553498501216) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 846779546229620890) (lf 68725987057755) (lf 3162443)) (node (lf 1466531) (lf 125358554317000) (lf 57731273482279) (lf 85771570872336))) (node (node (node (lf 10134659219) (lf 13825761358) (lf 10134659219) (lf 10134659219)) (lf 3154468903) (lf 62127843434513) (lf 112434676557187076642734132)) (node (node (lf 7969822190145161576596) (lf 12885729344) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1396146674501828630) (lf 66526426882133) (lf 3490079)) (node (node (lf 18144022470681) (lf 136355146301546) (lf 18144022470681) (lf 18144022470681)) (lf 106115557187765) (lf 123709890977949) (lf 3490139)) (node (lf 30239724199943) (lf 7047028807) (lf 66527500755017) (lf 138548129792016))))) (node (node (node (node (node (lf 1327250) (lf 100065759117336) (lf 1327250) (lf 1327250)) (lf 127005875364007) (lf 14027399367) (lf 136904835915977)) (node (node (lf 12013723795) (lf 15033720928) (lf 12013723795) (lf 12013723795)) (lf 96768768688294) (lf 62128917192721) (lf 1135041811574325428)) (node (node (lf 32437673631771) (lf 136352327729216) (lf 32437673631771) (lf 32437673631771)) (lf 101717107859607) (lf 66526426882073) (lf 3260709)) (node (lf 35736342749209) (lf 139100906021045) (lf 139103053766813) (lf 3375457))) (node (node (node (lf 2885804043) (lf 10940022812) (lf 2885804043) (lf 2885804043)) (lf 12416589993) (lf 129207314800843) (lf 1941613)) (node (node (lf 954862087519248530) (lf 113261375242286) (lf 954862087519248530) (lf 954862087519248530)) (lf 91882494582086001678942224) (lf 102157552558725185994768402) (lf 1711436585663037532)) (node (node (lf 120409073885339) (lf 126457662455886) (lf 120409073885339) (lf 120409073885339)) (lf 35737953443865) (lf 123709622493337) (lf 3424567)) (node (lf 88521357631633) (lf 35738222010417) (lf 12986944727638820388896) (lf 3457393))) (node (node (node (lf 25840603750411) (lf 10603487262) (lf 25840603750411) (lf 25840603750411)) (lf 1417261) (lf 15906480331) (lf 843855)) (node (node (lf 118207768879251) (lf 119858981978166) (lf 118207768879251) (lf 118207768879251)) (lf 3959840787) (lf 6241820693) (lf 3187075)) (node (node (lf 121506572230805) (lf 15369715802) (lf 121506572230805) (lf 121506572230805)) (lf 106115288604825) (lf 121510733439131) (lf 3522881)) (node (lf 123705863905425) (lf 614467) (lf 827491) (lf 3539321))) (node (node (node (lf 936845490254913676) (lf 138549069316126) (lf 936845490254913676) (lf 936845490254913676)) (lf 15906250925) (lf 12322785372643846045710) (lf 203417436569650)) (node (node (lf 84628054252200188107210760) (lf 15369453626) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 12685058227) (lf 1540279456911376406) (lf 3293461)) (node (node (lf 1288047087694594070) (lf 917605) (lf 1288047087694594070) (lf 1288047087694594070)) (lf 1548349) (lf 68725718605853) (lf 3342675)) (node (lf 1417379) (lf 98531217785703672605851654) (lf 128108608643271) (lf 102264245534736)))) (node (node (node (node (lf 2617434119) (lf 113259898847256) (lf 2617434119) (lf 2617434119)) (lf 1384489) (lf 14564335817) (lf 7315742763)) (node (node (lf 14161436819) (lf 15704342563) (lf 14161436819) (lf 14161436819)) (lf 1450033) (lf 123709085573321) (lf 66528305946681)) (node (node (lf 32437673615379) (lf 14630469699) (lf 32437673615379) (lf 32437673615379)) (lf 101167352037526) (lf 66526963769369) (lf 3211559)) (node (lf 53330676293663) (lf 106115557138589) (lf 123709890863261) (lf 3514795))) (node (node (node (lf 5033517067) (lf 105563585773596) (lf 5033517067) (lf 5033517067)) (lf 15637881001) (lf 1679437) (lf 68726792233005)) (node (node (lf 47830836387863) (lf 11677769774) (lf 47830836387863) (lf 47830836387863)) (lf 97318524493969) (lf 120410953375891) (lf 16980484285)) (node (node (lf 120409073868947) (lf 138552290541646) (lf 120409073868947) (lf 120409073868947)) (lf 94300641436780481642561560) (lf 136903761928345) (lf 3277113)) (node (lf 106113677910169) (lf 1441187618644951072) (lf 15101305049) (lf 3473779))) (node (node (node (lf 43433863667727) (lf 102265185058846) (lf 43433863667727) (lf 43433863667727)) (lf 7315234859) (lf 14027432077) (lf 7584194641)) (node (node (lf 100615985488019) (lf 126456051843126) (lf 100615985488019) (lf 100615985488019)) (lf 102816485367955) (lf 16443416787) (lf 3326211)) (node (node (lf 121508719763613) (lf 136354072559706) (lf 121508719763613) (lf 121508719763613)) (lf 9150418326558640242840) (lf 990912328639266970) (lf 3227973)) (node (lf 1335331) (lf 11953940565911115726914) (lf 1876195) (lf 3391869))) (node (node (node (lf 1543675923) (lf 12215148598) (lf 1543675923) (lf 1543675923)) (lf 8707709976289488486540) (lf 13960339654) (lf 8389599349)) (node (node (lf 101715094462601) (lf 136351925076026) (lf 101715094462601) (lf 101715094462601)) (lf 12416622741) (lf 118761685926086) (lf 3375389)) (node (node (lf 87971601793174) (lf 16912449637) (lf 87971601793174) (lf 87971601793174)) (lf 68723839311931) (lf 53332555702301) (lf 3490135)) (node (lf 1876137) (lf 127008023109831) (lf 127558852821190) (lf 119856431841296)))) (node (node (node (node (lf 92919001391241) (lf 15369175064) (lf 92919001391241) (lf 92919001391241)) (lf 3825606697) (lf 14564270217) (lf 130307900334283)) (node (node (lf 10182981059645553156114) (lf 16643981347) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 62126769446959) (lf 123709085524113) (lf 1693419988130136120)) (node (node (lf 50031738740763) (lf 917571) (lf 50031738740763) (lf 50031738740763)) (lf 66524279136309) (lf 136903762043093) (lf 3244331)) (node (lf 35736342732817) (lf 139100905971869) (lf 9298167940976811344076) (lf 3309923))) (node (node (node (lf 112710479126669) (lf 119857237147676) (lf 112710479126669) (lf 112710479126669)) (lf 90068884478223274941366282) (lf 5167996941) (lf 1135037413527748780)) (node (node (lf 47832446984211) (lf 11677859886) (lf 47832446984211) (lf 47832446984211)) (lf 864788446912544936) (lf 119861130453138) (lf 2072825)) (node (node (lf 981886983952621714) (lf 15369683030) (lf 981886983952621714) (lf 981886983952621714)) (lf 106115288719529) (lf 9150593986187708924056) (lf 3506491)) (node (lf 123708011454623) (lf 12953559217) (lf 123709622460577) (lf 3309941))) (node (node (node (lf 97316510998665) (lf 117658348077086) (lf 97316510998665) (lf 97316510998665)) (lf 7315365933) (lf 1695823) (lf 7583965233)) (node (node (lf 819742003801809042) (lf 138550679928886) (lf 819742003801809042) (lf 819742003801809042)) (lf 837768498751226002) (lf 14564368533) (lf 3482023)) (node (node (lf 6936696433977169445004) (lf 128657893703776) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 1414163272303001626) (lf 1810525) (lf 3162439)) (node (lf 811043) (lf 1745101) (lf 1892455) (lf 3539325))) (node (node (node (lf 5570224147) (lf 12886237248) (lf 5570224147) (lf 5570224147)) (lf 26941189316623) (lf 53331750412361) (lf 8389566517)) (node (node (lf 119309428007049) (lf 117660629778496) (lf 119309428007049) (lf 119309428007049)) (lf 9002857885867424759956) (lf 118211594469526) (lf 3359007)) (node (node (lf 10738720918) (lf 136354877866086) (lf 10738720918) (lf 10738720918)) (lf 68723839311925) (lf 123709890978005) (lf 3359067)) (node (lf 1026919682631073954) (lf 1646665) (lf 127008761233574) (lf 128652524994576)))) (node (node (node (node (lf 1006739467) (lf 136349643374616) (lf 1006739467) (lf 1006739467)) (lf 11879653543) (lf 99740291179273090748661770) (lf 129758144512170)) (node (node (lf 99516339626131) (lf 100067235512366) (lf 99516339626131) (lf 99516339626131)) (lf 62125695672337) (lf 5839167571) (lf 136904835801273)) (node (node (lf 102815008792731) (lf 119860592590926) (lf 102815008792731) (lf 102815008792731)) (lf 66524279136297) (lf 123709622509721) (lf 3277107)) (node (lf 53328528744465) (lf 9298023808194401632412) (lf 53332555800657) (lf 3244397))) (node (node (node (lf 17043571204107) (lf 128653330300956) (lf 17043571204107) (lf 17043571204107)) (lf 129205167055019) (lf 7315628109) (lf 925743)) (node (node (lf 47832446984199) (lf 105565330604086) (lf 47832446984199) (lf 47832446984199)) (lf 32439284441139) (lf 7852433491) (lf 2040001)) (node (node (lf 51131384569877) (lf 136353804124246) (lf 51131384569877) (lf 51131384569877)) (lf 136901614297257) (lf 1558296054712647706) (lf 3408193)) (node (lf 106113677893777) (lf 12953526433) (lf 1859683) (lf 3408249))) (node (node (node (lf 114910844690577) (lf 126454441230366) (lf 114910844690577) (lf 114910844690577)) (lf 11611234445) (lf 5436465167) (lf 7852548147)) (node (node (lf 1253401) (lf 117660227125306) (lf 1253401) (lf 1253401)) (lf 4094107701) (lf 1761367) (lf 3211529)) (node (node (lf 8117414155484147122316) (lf 15435874405) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 103366643826858) (lf 53332555816989) (lf 3260747)) (node (lf 1859747) (lf 1630279) (lf 6913024071) (lf 86871082516496))) (node (node (node (lf 10403094675) (lf 14362001443) (lf 10403094675) (lf 10403094675)) (lf 3154468879) (lf 62128917192781) (lf 139104664330421)) (node (node (lf 7969822186296669536392) (lf 15369502784) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1396146674501730326) (lf 53332287348809) (lf 3522847)) (node (node (lf 18144022470673) (lf 138554169589866) (lf 18144022470673) (lf 18144022470673)) (lf 106115557187757) (lf 139103053766869) (lf 3539291)) (node (lf 88859811084653856798556166) (lf 4899528713) (lf 66527500754985) (lf 85772107743256))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x228a319c5cb0c65 0x1fa24c3c299054a 0x261e4c387e3052e 0x249e31d863d124d) (w 0x11b24c4c40f07b9 0x22ca4c5c471080e 0x22da4c6c9750c7e 0x26344c7c63b0c92)) (q (w 0x1e6e3ec879a931b 0x1cf44c8c7d90ded 0x20624cac1671327 0x1f6439e49978a1e) (w 0x2564287881c9333 0x45c0b3499b9302 0x267e246846c933b 0xebc3a3c6db0e8d))) (q (q (w 0x25dc4cb89549343 0xebc36c8744932f 0x1f0c3e049a38dfa 0x238a4d3c741134b) (w 0x103c29b49a9822e 0x26b629183dc9357 0x1f044d7c7c30f15 0x1a5c4d8c5ad0f83)) (q (w 0x26d60c785ac9367 0x23a24dbc5fb0d25 0x1e1a4dcc949022e 0x1f643de49bb9322) (w 0x26fe3ec8730937b 0x121c3fa49c18f0e 0x121c3ef49c392ea 0x269c1d749c590c6)))) (q (q (q (w 0x26f439149c78d2e 0x2726213854c937b 0x182a4e5c3130619 0x110c4c449cd844a) (w 0xf724e8c46f139f 0x1a5a4e9c48d0922 0x1b6c37f49d58f82 0x275e11f828c8dff)) (q (w 0x21024ecc297075d 0x16b24edc94d0abe 0x11c24eec3af0cae 0xdb442049df87be) (w 0x5dc042817493c3 0x212c11f884e93c7 0x279e054830c93cb 0x27a6243819f0b59))) (q (q (w 0x27ae31c864112e9 0x5a24f6c12b0aa1 0x27c60c789ef822e 0xc2a4e8c9d108e1) (w 0x62c3f849f3845e 0x124c23749f5831e 0x27e60da817693ef 0xbea4fdc0d502f1)) (q (w 0xdbc1d449fd863a 0x19ec1b886a893ff 0x101c20784f49403 0x624056816a9407) (w 0x281e4df873c940b 0x63c1b783ab06aa 0x282e0db81769413 0x20dc4198427107d))))) (q (q (q (q (w 0x273e26589ce941b 0x5aa507c2070be1 0x1e22508c3ad1326 0xd82509c7cf0fa2) (w 0x32c0b94a15871a 0x28660658176942f 0x1f3250dc881000d 0x1e3c3c64a1d8dba)) (q (w 0x16ac510c745143f 0x1b5636a87269447 0x287437b472785fe 0x28964dd85aa8def) (w 0x289e3e787d10e7d 0x48c0034a29875a 0x28b63ec87769457 0x1b6439b4a2f8f0e))) (q (q (w 0x28ce3e887329463 0x28c43be4a358df2 0x221644280069463 0x257251bca2d0f99) (w 0x288c1d64a398b0e 0x28f644e80069477 0x1a43bc877000d 0x21cc0034887910e)) (q (w 0x1c1a51fc11d10e7 0x2540f186e50f46 0xf3c36887548e0f 0x123c1ee4a418e16) (w 0x29161f7846a9487 0xf72521c5791485 0x26b22c6c58d0b12 0x122c1ee49ad8a32)))) (q (q (q (w 0x22264448006948f 0x1f643914a4987ba 0x29364d386969497 0xbfc527ca4b0e79) (w 0x294e36c872894a3 0x1bec52ac7c30ed9 0x1da252cc4e714af 0x29763de8a5b8fb2)) (q (w 0x1a52fc6d50df5 0xc7449f486f90de 0xc42530c8f7118a 0x160c1ee4a63840e) (w 0x299e162830094cb 0x2324462850111a9 0x29ae52d878694d3 0x1bf2536c7d10f9d))) (q (q (w 0x1cc41ab4a6f8db2 0x1da2398c73d0dba 0xc744ad47699332 0x1c0a4ccc8c911f6) (w 0x29c60f1872d0f96 0x1b6636c878d0b55 0x7da3c6c6b911ad 0xf3a440c9371102)) (q (w 0x22740fb4a738e96 0x18f442a489d92e2 0x18f447a4a7590c6 0x1c2a53cc90514ef) (w 0x1d54368c1e30da2 0x19a2385c3cf05c2 0x29ee3b586d30f56 0x261253ec0890aa1)))))) (q (q (q (q (q (w 0x30c0b94a7f8d72 0xd82541c1291503 0xe0c1b14a858706 0x2a2651083ac950f) (w 0xc42545c4af09e5 0x2212546c1d903ba 0x1c92547c12d0252 0xc041ab8a919466)) (q (w 0x2a5616283569527 0x1d8a54bc12b02e5 0x1f443bc47638fb2 0x14fc54dc76b1533) (w 0x2a7e251853e953b 0x2a86431863910c1 0x2522551c2070519 0xdb44224aa58946))) (q (q (w 0xdb441e4aa786de 0xdec45d4aa991d2 0xdec4bf4aab9052 0x268c0b54aad907e) (w 0x2ac64358006955f 0x29a546ca8d000d 0x51e03f84db028e 0x29a43ec87d000d)) (q (w 0x4244a14ab385d2 0x12ac2794ab59072 0x82a55cc519156f 0x18ec4bd420b83b2) (w 0xb441864abb8c82 0x126a55fc0c5157b 0x11bc238840f0886 0x1b5e36b87a69583)))) (q (q (q (w 0x1e9e4bd8645116d 0x1e9c31f86391169 0x22a428088b88f4f 0x22b432289569587) (w 0x25742b38942958b 0x9ac3114ac79072 0x113431b4ac984ba 0x19bc34b4acb8ba6)) (q (w 0x7ac0f8834e959b 0x2b363de8acc869f 0x1cd43d6c7c30f59 0x2b3e221842c8f87) (w 0x1cf4568c7d90f51 0x2b560d2817295a7 0x7c41a64ad78196 0x11142154ad983d6))) (q (q (w 0x1aaa56dc5510aaa 0x1b4c3e78add8cde 0x1aac51383aa8da7 0x1c9256fc37b0f9f) (w 0x2b8e3d58ae18fa2 0x1a3d4ca1d0f51 0x11cc2374a1d81a2 0xb94176836095cb)) (q (w 0x1efe53687be95cf 0x1b12398c7310755 0xc3808ae98f92 0x143c34b4aeb83c6) (w 0x2bbe337886495db 0x6a3d5c7d10f55 0x2bbc4334af1882e 0x1b1c362800295df))))) (q (q (q (q (w 0x1b1e20383f48d8b 0xc02579c66f0cd1 0x221a57ac3551522 0x26f434c4af78256) (w 0x1b1c2364af985fe 0x96c12246c788e2 0x2bf616282fc95f7 0x1c8e39e86dd0e46)) (q (w 0x2bfe18d831d103d 0x228a580ca0706b1 0x1ce2581c89f063a 0xc8457646db8db6) (w 0xbfc05481788e73 0x77c2e785c295db 0x2c164df87cc8b87 0xa32583c42708e1))) (q (q (w 0xa22584c1f90466 0x2a4417d4b0b847e 0x2c3e18e8850961b 0x2992588c2c50cd5) (w 0x2c4e2a68a658afe 0x13c64d680c709e1 0xa2258ac12f0aa1 0x2c6612e8b1784c6)) (q (w 0x1d7258dc21f0511 0x6dc0b9475d8f92 0x2c7e337892e963b 0x1552521c5771485) (w 0x17e42f94b21884e 0x22dc14a87f88be7 0x2c9613882971647 0x241a591c9871645)))) (q (q (q (w 0x14541ee4b278642 0x2ca627b84f307d2 0x13dc279840907e5 0x146c1f484f487e7) (w 0x82c110830c9657 0x2cb61f784708417 0x1532597c57907b9 0xdd44174b318af2)) (q (w 0x2cd626983dc9667 0x154259bc40909e5 0x7c415d4b39888a 0x273e4e784f49677) (w 0x2cf628a851b07b9 0xf72570cae10ef1 0x15dc5974b3f899a 0x1ccc3e8876a9683))) (q (q (w 0x2d0e28386968e67 0x16cc0ba4b458cde 0x2d2626684b4968f 0xc42247c48f148d) (w 0x200c003420b8416 0x291e3e686ac9007 0x2ba43a546dd8dba 0x1a3a5c3cf0006)) (q (w 0x21450541e583ca 0x29040f14ae982ea 0x2d2e39183ae9483 0x2d3644f831b1009) (w 0x16b2544ca890b51 0x10942a94b4f890e 0x109c23545838b06 0x2cde59b84f696a3))))))) (q (q (q (q (q (q (w 0x15525a9c9bb0b51 0x2bc0b34b399672 0x2d5e2f685c296ab 0x1be25acc2cd0619) (w 0x2b8417e4b5b8fa2 0x2b8625182c50a7e 0x15325aec51d09e5 0x297c0b54b5f8856)) (q (w 0xdec1d54b6185fa 0x293652683aa96c7 0x1dda5b2c12d06c1 0x231236ec53d0dba) (w 0x103400e4b678946 0x139c53585ac96d3 0x22fc1b788d696d7 0x1de25b6c6bf0d6e))) (q (q (w 0x15044ce8b5b96b6 0x18442a14b6f822e 0x1f443d887790cca 0x2dc637e86f90f1e) (w 0x14ae295852707b9 0x107620e81090a81 0xbae17582f306bd 0x5a45b9c9bb0b59)) (q (w 0x59a5bac04508f6 0x26c434c4b77820e 0x256a2fdc5fb0a1e 0x278a4d8c95d0d6e) (w 0x12a42144b79834e 0xfbc27b4b7b87ba 0x2dfe2ae854096fb 0x16a258dcb1b0519)))) (q (q (q (w 0x9025c0c53f145e 0x187431282611456 0x19bc42086650b7e 0x1af44c189810ace) (w 0x106c44a89590d72 0x150c29f87a70c7e 0x1e3c3e887b10ef2 0x28ae08286fd0df2)) (q (w 0x1df4332878f0f61 0x106c3cb85430b82 0x19bc366846d0f0a 0x260c4c080030926) (w 0x224c48b89670ff2 0x19244ac86b90d7a 0x414251863f0c8a 0x10c023804b016a))) (q (q (w 0x28ac082816902ce 0x2b2c2364a2b8946 0x106c30e862504c2 0x1de433285430b7e) (w 0x1e3c3e888b50f62 0x41437e86f916e2 0xebc32a86948dfb 0x19a415e830d0626)) (q (w 0x1e3c39e87bd0f62 0x1dde3bb877d0fb2 0x3ec07e822d0035 0x16d424985bb014a) (w 0x11b44c58829091e 0x150c29f841b0ace 0x2a405e889f0eee 0x1bf45aa8167100a))))) (q (q (q (q (w 0x22dc45d88b90cde 0x22c445686b90d7a 0x1bf608284a31456 0x107c367873b0ec1) (w 0x18d430e47778006 0x5da3ecc4230ef3 0x10844cf48b5835a 0xddc33b86a89457)) (q (w 0x2e0e08f817496e3 0x5ba5c2c12102e9 0x294c3b7416f835a 0x2e1e52f82fc94a7) (w 0x1db63b689af0b51 0x26be2728a5702d5 0x59a5c4cb7302cd 0x2e2e05e8a5994b2))) (q (q (w 0x20125c6c4770b59 0xe344144b8f8312 0x2e462ae855f1176 0x20123aac755079d) (w 0x3344024b9381fa 0x2e5e51386ac972b 0x2d8a3b7c78f0edd 0x1caa5ccc7910e8e)) (q (w 0x11cc235472b8e92 0xdd41ab4b9b87be 0x16ac4dd8168973b 0x28be51785aa973f) (w 0x59a5d0c18f1095 0x29542724ba3817a 0x2241864ba58f16 0x2ea610285f0974f)))) (q (q (q (w 0x17ba3a7c74f079d 0x27342fb4bab87e2 0x2e3c42549cd8bde 0x21ac0038a1d018e) (w 0x2cc62128b30971f 0xf3a5d6c1170a81 0x1aec45147538ea6 0x2ec62128b12975f)) (q (w 0x5da5d9c7c10d25 0x5ec0c7884b143a 0x1e3c3be486b90d6 0x287605e82fc8efb) (w 0x18725cccb990b51 0xcac5ca4bb58852 0xeaa5cac8a31606 0x15dc4e44bb7934e))) (q (q (w 0x2eee1c083609773 0x16b25dec61b08e1 0xfbc2774bbf88e6 0x2f0e58286aa9783) (w 0x5a25e2c32b1499 0x88c00e4bc7808a 0x2ace0408ab29793 0x82216bc1dd05ad)) (q (w 0x1754340420983b2 0x1a162ea86848d03 0x1712343c5d50d0d 0x77416a45c583be) (w 0x9060ed824085ab 0x90a122c1db0489 0x764106424383b6 0x1a0e2ea8682841b)))))) (q (q (q (q (q (w 0x182a169c1dd05a5 0x174c31b460b8ba2 0x2c8e1d28b228c6f 0x8da57dc1db15f5) (w 0x1724302423783a6 0x107e1e3841e8c0b 0xb2233ec5cd0cf9 0x172c31842c983aa)) (q (w 0x129e1e484a68c63 0xf9a0ffc1d103fd 0x75c2e043e7878a 0x2ae60638ab88b83) (w 0x26723bbc3c70eed 0x1b340014bcb830a 0x1b3e36780028d9b 0xa364c6c90005))) (q (q (w 0x1c040f140038d96 0x1c0638181e28d97 0x78a381c70503c5 0x1c5410e41e38e12) (w 0x1c163a683ce843b 0x1bc21e7c751079d 0x1e3c37546f18fa2 0x1bce3c786f28dd7)) (q (w 0x1bd2376c7490dd9 0x1f243c946f58e92 0x1c563e487568e13 0x1b22386c7c90e19) (w 0x1f2c38046c98f96 0x1c163e587048e03 0x1c0a001c7bb0005 0x1eec3a747038f76)))) (q (q (q (w 0x1d363d187948e93 0xf3a3a7c7a30ebd 0x1e1437343cf8f46 0x1b363c286cc8dcf) (w 0x1ba23a8c7850ea5 0x1cec38946e98e76 0x1c6e39d871a8e27 0x1b3a390c73b0e41)) (q (w 0x76400346cf8e76 0x7a60f4800683b3 0x1a0efc1df000d 0x76c00341cf839e) (w 0x7760ee800683b7 0x1a0f3c1e7000d 0x2124003473b90f2 0x1d5e44680068ea7))) (q (q (w 0x1a3afc895000d 0x22640034785904e 0x1e4e44880068f1f 0x7da003c7e1000d) (w 0xf2c2e04005800a 0x173c2e241f78b8e 0x17160c68b748b83 0x13f628284fd0ea1)) (q (w 0xf7c235479589c6 0x1eee0868b9c8f47 0x2d8a3e4c36d0755 0xcac1d747cb8656) (w 0x17f42ff8a408fa3 0xd8412e82428fc3 0x1d1c1d6424386ca 0x21265ad8168904f))))) (q (q (q (q (w 0x21e634b8a5d09c9 0x2e8a446c11f02b5 0x2d436748918212 0x1b4244ac16b0176) (w 0x28dc2a0489986f2 0xdd42b3810d0d5a 0x2e7606781de96eb 0x11ba20ec5670839)) (q (w 0x1b3c3cc4bcd87de 0xebc4d38698979f 0x2f460028ab0934f 0x2f4e2fc81f90be9) (w 0x2d525eac1050a85 0xa3c4134bd78212 0x272e15e89ca97b3 0x22825edc0d31561))) (q (q (w 0x20a45eec36f024e 0x15425efcb630756 0x2f862728105093a 0x14fa5f1c0c901f9) (w 0x2a6c2724be5946e 0x141c0578be78a7e 0x18f44534be98946 0x2fb6326869497d7)) (q (w 0x5cc1ef80a909d1 0x4242df884b139a 0x128c29f8665020a 0x2f045f54bef9162) (w 0x28b45688bef1152 0x2aac35587cd14b6 0x155c36085b31146 0x22ec45c866f1052)))) (q (q (q (w 0x162c26684d3116e 0xf742c485771156 0x21e22c4c98d1162 0x1af42c445b38162) (w 0x4345f286aa8b13 0x2b445f7487986ea 0x2f963e68a5b145a 0x1aac3dd86610a7d)) (q (w 0x13943b483ae97d7 0x212c283832b015e 0x6ac4c388a3100a 0x5ec0e081c3037a) (w 0x2fbe31e88b68ed3 0xf7c3ca4bf1914e 0x16fc0fb89cd0f2e 0x20140848be88f2b))) (q (q (w 0x2fce0da81c71096 0x159c1bd8be50d55 0x22ca5f2c8b90cde 0x228c45b8be50c76) (w 0x11c41ef84e89167 0x56a5faca5b17cb 0xcac1b38805014a 0x18725fbc3af075a)) (q (w 0x1a9c20d85bf0c4e 0x2b44536853d0cca 0x2fe639e873f145a 0x1bf60c586fd17ed) (w 0x2fdc1b7811f1141 0x2f8c5814bf7875a 0x2e0c45089ff0626 0x2fdc0ce8805014a)))))))) (q (q (q (q (q (q (q (w 0x228c2ce86fd1096 0x124c3f186b91176 0x263237ec6c10b7a 0x158c332863b0f2a) (w 0x1cf45fc8a5b15a2 0x261c45988290dfa 0x22bc2de8bf10926 0x162445883dd114a)) (q (w 0x1b04251860d116e 0x22e435c88bb0cde 0x2fe44c383ac8dfb 0x20a4555856717e6) (w 0x19bc37e817b0ed2 0x1b0435c88a31176 0x1bf645b88b90946 0x159c1bd8a290d55))) (q (q (w 0x59c42547698cde 0x22ce0cb87688f2b 0x1894514c2610c6d 0x11a42e18be38c3a) (w 0x2e4a5f9c4ef1782 0x228c1898b950656 0x2284446884a9727 0xea44ff818b06ce)) (q (w 0xfbc4e6488d875e 0x2b44332898d0b7e 0x13445c9888d0e7a 0x22cc4148bf3093a) (w 0x2fc424987e3130e 0x162445883dd0b7a 0x228c37e88a9116e 0x1ae445d866f0d82)))) (q (q (q (w 0x1f2c402488d9172 0x261c3eb81c70e8e 0x159c1bd87690d56 0x1da60bd866f1146) (w 0x16ec5f88bcd1319 0x1e9c37e88a9111a 0x1bf605884e48b77 0x212a3e5c2bd13cd)) (q (w 0x139405480af02ee 0x19bc34b87bd14b6 0x1ae445188bb0656 0x201427c88b90d82) (w 0x145445484a30a4e 0x223645883dd0b76 0x22322d9c3210b65 0x1e822ddc5bb0b72))) (q (q (w 0x1812446c6310ea2 0x7da302c7010f3a 0x177c332479d979e 0x279e21385528bbf) (w 0x2ac25c9c9c90f4d 0x109c3d34bcf895a 0x2fc45e78b9297e7 0x22ac2c488b107ba)) (q (w 0x21455845898b76 0x16ee25484f30aa2 0x154a5e7c54b08d9 0x2e4e5c98bcf17e6) (w 0x1dda5f8c1b11431 0x159c43c4bf7886a 0x18b43158a4090f3 0x2fee53686a897f3))))) (q (q (q (q (w 0x2faa5f1c42717c5 0x16225f5c567021a 0x159c29f45898d7a 0x1f444024bfd8212) (w 0x70c0de88a3130e 0x1dea3e8c1c102f6 0x15843a84bff8f5a 0x22c45e84c018f2e)) (q (w 0x300e0cd8a8897a3 0xc4c15e830d1605 0x301e22d85a4980b 0x30262fc81f90be1) (w 0xf72605c0cb09e5 0x19aa2c9c5930b2a 0xeaa606c61d0b7e 0x22425a4c0f8342))) (q (q (w 0x18c2608c4f509de 0xfb42f7479f8f3e 0x1aec43588a29827 0x305e1f685f4982b) (w 0x7da60cc19b175d 0x284c2d44c1b8f2e 0x28842d44c1d8d56 0x2ac2610c3ab183f)) (q (w 0x1c440ff4c23957e 0x17dc20585f0984b 0x2e965d285a8984f 0xb52601c36d1805) (w 0x30a61b2836305ce 0x2ac2615ca2502cd 0x2640484c2d818e 0x154c04684b2985f)))) (q (q (q (w 0x15e42128b311863 0x22c1864b3187ae 0x30d632c86949867 0x30de52d849d09c5) (w 0x30e61bf823d06c5 0x304261dc5bf0cc9 0x154a61ec3d307da 0xc4c1d5442b8856)) (q (w 0x16142c083dc987f 0x18942288a288b03 0x1c5c11b4a298c3a 0x69c0ba4c418e06) (w 0x1ab2622c1211887 0xdd4509c5ab1426 0x8242f84c478ae2 0xc3c17282d69893))) (q (q (w 0x2f745554c4b8622 0x145c1ee4bdd875a 0x181c2f74c4d8a42 0x304e3038c12989f) (w 0x3146297852907b9 0x2626269844b1311 0xf72618cc310a99 0xdbc1d54c538c6a)) (q (w 0x315e092855098ab 0x1de262cc36f0759 0x1c3c0ff4779884a 0xd8c04582d498b7) (w 0x261c62c4c5d86be 0xb441884c5f9146 0x318e179868698c3 0x1622632c0170201)))))) (q (q (q (q (q (w 0x1872633c3d307ae 0x3543ca4c698b86 0x17a418747958152 0x8141658bd098d7) (w 0x8f45ed830f061a 0x2f6e34f8c6a97a3 0x1532635c0ad02cd 0xf72636c451088e)) (q (w 0x106c3d14c6f8896 0x2fae1ba8bea8f47 0x4344258c431051 0x14f2638c105022e) (w 0x296c51684e30f46 0x28a41eb8c308f47 0x109c2364c7397c6 0x27242658c3098eb))) (q (q (w 0x17ba63cc98918ef 0x132c4e44c7b87de 0x31fe2108c3098fb 0xebc4508bd11699) (w 0x11344c38c5f0c46 0x108c3a3846b091a 0x26343d3879107de 0x3134292886b0b52)) (q (w 0x13e45f788a71162 0xf72435c8a3116e 0x14bc2948b4d8846 0x16a40d0880508da) (w 0x13e445887a30f0e 0x1d6c1e683e697a3 0x1d603a86cf0eee 0x14f429f8011005a)))) (q (q (q (w 0x28b41e6c4e509c6 0x11cc2d2878714b6 0x18e431d87a717a2 0x229443588a90946) (w 0x13e45f788a710d2 0x26323adc8a3116e 0x22c46268421165a 0x11b2435cbef114e)) (q (w 0x21ac3d3842718f2 0x1a7445d875b1156 0x229c45886b70d7e 0x2ada3adc8ad17de) (w 0x984120486b81a2 0xa9c380871c97a3 0x14f45c78a2e854f 0x127427a84710836))) (q (q (w 0x11cc4568bc107de 0x2e3e3ae841e8e3b 0xb7433e4c5f94e6 0x1e5c0fb86650cd6) (w 0xb761e787510f6a 0x138c272801100e9 0x133c4e44075805a 0x140c37e44cf89b2)) (q (w 0x1ed61eb8c7e8dfb 0x2634455871d1799 0x1c763ad8bef114e 0x227a63cc46d114d) (w 0x1b4445083191846 0x1d541d78c5906f2 0x195c40286dd16e2 0x13fc281864f08fe))))) (q (q (q (q (w 0x229445785a90b56 0x1e243bf874710d2 0x14f451687cd1532 0x2de45584b718946) (w 0x20a442587e31847 0x32060cd818f0346 0x108c1ee84b916e2 0x181c34d8c790836)) (q (w 0x228c5f788a71162 0x22dc35b88bb0d7e 0xebc18986a08973 0x1a9c32b866d16e3) (w 0x31e65f78c789907 0x1f342d5864f1905 0x2a6451687470f12 0x106c29e8c810efe))) (q (q (w 0x228c45b84b918f2 0x128c35b88bb0d7e 0x18dc60644b98f4e 0xd8c1b0823d057a) (w 0x1ab41b3836f1142 0x13ec62f842f0c56 0x41403a802d09fe 0x2b44536853d0a7e)) (q (w 0x1e1c3c48a5b145a 0x22944578c810b56 0x128c45d88b710d2 0x16aa016c60d0bae) (w 0x14f454c87891902 0x11cc251802d0836 0x228c5f784b90f4e 0x22a44c686b70d7e)))) (q (q (q (w 0x1d6c45688ab0e3a 0x1d62138b2c805b 0x2fbc453898d0f4e 0x18ae2138c728973) (w 0x1c765f78c75114d 0x1ab25eecbdd1175 0x2f7c5ee8651074e 0x261c5b84bdd9176)) (q (w 0xf7433684910c0e 0x1274266844b0cca 0x29b45ee85550aa6 0x1e1c3c4874715a2) (w 0x1c7423985ab0f22 0x18ac2df85c31902 0xb425c87a7084e 0x1adc35f88b71146))) (q (q (w 0x22b45f788a71162 0x16042a9402d8eb6 0x2fbc5e688a68973 0x138c00883e68e3b) (w 0x1934353401189ca 0xf323adc66f0d26 0xfa460843cd8946 0x175c6344b7187a6)) (q (w 0x134c63e4bdd8836 0x30361f5846a97bf 0x1e2c53689a50eb5 0x2012608c5a50f12) (w 0x13e428784f5185a 0x1a6432a83ae985b 0x12745be8b9518d3 0x1aec60a853d1146))))))) (q (q (q (q (q (q (w 0x22ec3a38a2d134a 0x30443c887870f16 0x2cb420d8c2d0b4a 0x229c1f7871d08e6) (w 0xb445c88ad17de 0x1d44c688b71156 0x229a5cacbef114e 0x263260acbef00ea)) (q (w 0x32044514b95972a 0x22dc3ad88bb0d76 0x1e1c3de87cd0b52 0x2fbc45384a30f46) (w 0x27245e7855298e7 0x109c63c4bcf884e 0x2fbc4538c731156 0x277c2714c739152))) (q (q (w 0x277e21389c9093a 0x22ec4ef898b14c9 0x22ac21388b11822 0x1e1c52d8a2d079a) (w 0x18342eb84730b4a 0x2fbc45388a510d2 0x26344548c73116e 0x22e44568b951586)) (q (w 0x274048402d805a 0x2e5620a89cc90d3 0x1e9a3e0c7c10b51 0xa8c368402d805a) (w 0x31e61d78c73853a 0x194c35387bf0d25 0x30463378c110c9e 0x5aa63ec66105f9)))) (q (q (q (w 0x128c3d14c81817a 0xf345ee853c8f47 0x28b452d860d0946 0x320e20d846c97bb) (w 0x2cd25d0cba11145 0x17e42fa4c85888a 0x2f4e5e98698990f 0x11aa644c423133d)) (q (w 0x26843c84c8b8846 0xc845e982fe9343 0x267442580d5113e 0x2f4e1f78b7d0152) (w 0x2cfa646c0bd1339 0x28b41e64b3f888a 0xf362d4878714b6 0x2f762d48bdd0f0d))) (q (q (w 0x16b2647c2bd0cd5 0xf7c5724c918a02 0x154c0468ab09927 0x229c3d389c9084e) (w 0x1574455855717de 0x325645d88ad005a 0x16b43c38a5b13bd 0x155c5e78473115a)) (q (w 0x277e5f788a7005a 0x315a64bc4ad0aa1 0x1a0c26e4c99893a 0x2df426584b49937) (w 0x1ad45c888a0993b 0x132c26a861717a6 0x22c420789d1139a 0x1e4439586ff0aae))))) (q (q (q (q (w 0x11c445c878b134a 0x26b440248a187de 0x11c421188b11142 0x2245e048a187de) (w 0x22845c8c3ef09ea 0xb4558871d0d6e 0x22ac5f788a71152 0x2f3238ec8ad192a)) (q (w 0x22a438e85ad08e6 0x1e9c4568bef114e 0x2340428b7c8e3b 0x1c7638e898c9143) (w 0xfbc35b8c2d1171 0x2fbc453898d115a 0x1c7664a88a90e3a 0x1f8a558cb950bdd))) (q (q (w 0xc7403c82c918e2 0x150c3358b4f064a 0x2a643d5878b13ba 0x1dc43b58a550e8e) (w 0x1c2438a81f70022 0x22bc3aa8a730e42 0x1c862518bef114a 0x19ac34c80a91809)) (q (w 0x296c56889a509ca 0x16b42df87870f16 0xfdc2418601139a 0x22c435d88a30e42) (w 0x175c30685590ab6 0x1adc45c841b116e 0x128c5f788a708d6 0xb464a88ab0e3a)))) (q (q (q (w 0x2ecc2d649dd915a 0x2ece35b8c94972b 0x4653987150021 0x2c0c2df8c8f0619) (w 0x1a6418986bb139a 0x22e400883f70c02 0x269427280a91766 0x1e1c3c58a5b15a2)) (q (w 0x22c44ee84730b5a 0x156c64a88a5115e 0x128c456802d0ab2 0x175c5f788ab0e3a) (w 0x1c844514011916e 0xb74236841b0d76 0x1e2c2d684730906 0x138c3b58a550f56))) (q (q (w 0x2294457801107be 0xb42ac855b0d46 0x22ac38e84a3115a 0x32545f788a70c1a) (w 0x1ec2008c8b70bae 0x444c642dd8ede 0x2ecc56140118f4e 0x22b438e84df0022)) (q (w 0x4143ca82088023 0x11c238ac55116fa 0x12a438ec3dd0842 0x1c561f788b10e2a) (w 0x16b427c85bb0e39 0x104438a89910f0e 0x17dc5e6822508e6 0xfbc60a85c118f6)))))) (q (q (q (q (q (w 0xb42ab88ad1162 0x16ee5f788a70022 0x22b44ef86b71585 0x16ec4548c950022) (w 0x16ee1f58c4e8023 0x464c680110f4d 0x139238ac44d07b9 0x308c425471d8946)) (q (w 0x20a435d88a3031e 0x325401688ab0abe 0x2eba016c8ad0022 0xb4390c7e30346) (w 0xb64568011192a 0x2e823cac4a309c5 0x306441486bb188a 0x22b40088c95005a))) (q (q (w 0x325400888ad0e42 0xb621187a68023 0x27dc23684090b12 0x2fbc4538c67091e) (w 0x2932390c0111162 0x1c842de48ad8cde 0x7044588c67091e 0x1c860088bef114e)) (q (w 0x229c4fb83eb1319 0x163c2c4801117de 0x5ca390c0110e42 0x2a6c27449dd819e) (w 0x293625189df8a7a 0x123c59e802d1489 0x22c45f788a718ce 0x108c2e04ac38022)))) (q (q (q (w 0x27361e889cd08d6 0x1d6c0fb86011801 0x1ef433286390d26 0x1dac52d87ab14da) (w 0x10bc4e683df0f2a 0x1d6e25185d70cde 0x20140ce832b138d 0x2b0c454875b0a56)) (q (w 0x229445784f9131a 0x2fbc4538c67091e 0x22dc36088a31162 0x4435e88b90cde) (w 0x319c247846e915f 0x22c45f788a70022 0x163c2c4898d07d6 0x319c24788af0b7a))) (q (q (w 0x1f8c4588bef114e 0x4436088a31646 0x1c8645d87211156 0x26342838bcd1151) (w 0x319c247866f0d2e 0xcac4588bef114e 0x1b0445186bd1172 0x20143a089a50022)) (q (w 0x22ec39081bd0fa2 0x4435e88b9116e 0x1c842be8b928e43 0x229c0088c67091e) (w 0xd62390c8b117de 0x1e8c45447d19462 0x319c24784f91586 0x26344588bef114e))))) (q (q (q (q (w 0x30ec51447a38022 0x166445484450946 0x26343d185bd179a 0x1aac3d387cd15a2) (w 0x123c45585670ed2 0x22c45f788a718ce 0x228c55588b71052 0x22e433787210d82)) (q (w 0x1c8645d80110d7a 0x16243b4c3eb0b85 0x109c2bc846b1452 0x123c39087a7179e) (w 0x2fbc453801118ce 0xaf418545899162 0x4435c85888e43 0x1076424841c8023))) (q (q (w 0x1e222c4c2c51525 0x3072369c5a90da6 0x5da3d1c5710332 0x112401d47e38192) (w 0x2126086853e900b 0x1ab2453c08903b1 0x22be2d588ab8c9e 0x230c458c63d11a5)) (q (w 0x22e65bc886e916f 0x22ee1b383631179 0xa3c14b8289113d 0x273631c88d2938f) (w 0x18ec4694aab91a2 0x15741e64ac3919e 0x227c31f88d29607 0x235c2ae8a889727)))) (q (q (q (w 0x16b25b6c6b716da 0x1c1a5d0c32b1342 0x38c26282e100e6 0x50429f821704a6) (w 0x28b41d583ad0286 0x1e443c387470dea 0x302c5b340e386da 0x13e4516853f093a)) (q (w 0x10f4262870a8e0f 0x50c0a0821704a6 0x1cf437783ab075a 0x21b4460810d0e0e) (w 0x2132129c4011196 0x63c3f2882b1172 0x21ba262c1a30336 0x316445d46ef823a))) (q (q (w 0x147c27a4707875a 0xa6614c88d28e17 0x155c2ae8553118d 0x22ee39e8c589173) (w 0x2a225b3c5711731 0x1e8a5ccc37b0ae2 0xd8445e4baf8cde 0x23525d9c36706de)) (q (w 0x32c4034bcf8656 0x2fbe11f836497a7 0x300646a86b711ad 0x30162ae8a2318b1) (w 0x30564158121118d 0x227a60cc1db0511 0x143c5e94c1d8c7e 0x2f4e2ce88d514d2))))))))) (q (q (q (q (q (q (q (q (w 0x21ba611c63d1185 0xac41454c2d810a 0x159c3c688c89877 0x1afc45f4c458abe) (w 0x319e1ba86ac989f 0x31c61ac82330511 0x234c14b8c8f913e 0xdb414781050db6)) (q (w 0x22fc0d3882b117a 0x1f9461681770366 0x143c2b88c00992b 0x1ab2600c5ad0b56) (w 0x234c46b865b0ae2 0xdb44fc88c90d6e 0x22fc0d3882b117a 0x1f9461681770366))) (q (q (w 0x21ba32dcc950fae 0x2c2c44f4c9f8256 0x143c46a4ca1852e 0x1e4460085a90cb6) (w 0x31144378129192a 0x23240bd8c9f118e 0x20ac0d6880713f2 0x1f946168177034e)) (q (w 0x140c27988c48cb7 0x22f46228c0309f2 0x4ac094808d118e 0x6cc45f89f91192) (w 0x69c41581ad100e 0x196c3f28c2d02ee 0x1b6c647465b90de 0x300c3c8828f0532)))) (q (q (q (w 0x16aa14cc36d0b52 0xdb414c825301c6 0x73446388bd188a 0x47409581291056) (w 0x14c08288cb10da 0x21bc1d2859d0cb6 0x94c4f1886e84a7 0x15c42ae8c1484a7)) (q (w 0x18043018bf88533 0x23145348bdc9803 0x262c596849b089a 0x18ec46188cf08da) (w 0x230431c88d10c7a 0x1afc2ce805310da 0x327c46385410836 0x16ac3c38a2d020a))) (q (q (w 0xa6432d88d3090e 0x94c45f86bb11ae 0xa665cb8c5884a7 0x235437788b31055) (w 0xa9435c88d70d7a 0x1b0445f865b11a6 0x327c46382531192 0x22ce36088c884a7)) (q (w 0x20ac0cb8199117e 0x94e32d82530dde 0xd8445e8375175d 0x1aec46b83b9010e) (w 0x20ac0d987e511aa 0x23245e981750352 0x1afc12981790d82 0x11bc611465b90de))))) (q (q (q (q (w 0x2d144624b9791a6 0xcac1d88741134a 0x6c440386bd11aa 0x6d43f288d3054a) (w 0x1ae446b837b02f6 0x6ac415865b117e 0x21ba1d8c25302ea 0x94c0bc83b101a2)) (q (w 0x15744f688c68763 0x2241d888c90aae 0x20aa5a2c25302f2 0x277c3f2855f034e) (w 0x234c5b584a3090e 0xf7c0ba817b0152 0x109c463841b08de 0x344462850308da))) (q (q (w 0x30c40383b11192 0x5e44e688d110de 0x94c5d949cd84a6 0x234a4efc65b117e) (w 0x23444ef86ad0c52 0x128c23888c7084e 0x29b45b584e507be 0x1e1c3c488c514b6)) (q (w 0x16b404380d1168a 0x5ec0bc80a910de 0xec4464825302ea 0x2312314c9cd08e6) (w 0x30c06888070a06 0x94c0bc862910de 0x231a314c3b11192 0x170425189df884e)))) (q (q (q (w 0x17e446784710bde 0x139434c85fb07be 0x296c4d2832b16d6 0x1e1c3c58807118a) (w 0x21bc2d680c301a2 0x1adc46a8bd311a6 0x2734239862911ae 0x5d40bd81790152)) (q (w 0x232432d88bf04a6 0x2352129c8b70762 0xcac61043b18cde 0x44c36745fb8a1e) (w 0xddc1d54629821e 0xb8c355465b864a 0x2d161bb83ab139b 0x2ebe14882930d95))) (q (q (w 0x2ece1b78b0118b1 0x22e62ae89df1171 0x1cfc1b38a6d1155 0x22ae262870706c6) (w 0x5ac44a80ab0a25 0x22ac11f889f0096 0x1c143aa86c50ee6 0x44425d88bd14e6)) (q (w 0x150429e8115022e 0x21b44608a6f0efa 0x1314129884d1196 0x1a8c2ce86c30d12) (w 0x12ee23f8483074a 0x22f444ac23f1839 0x12ec3a28c590e0e 0x22541b144bb898a)))))) (q (q (q (q (q (w 0x2db41b388bd1157 0x167436184c51512 0x1c1a4efc3a50d46 0x1e4445e8747112a) (w 0x277c25d85ab180a 0x22e446984bb898a 0x1c1e21388c70836 0x29b41b1836715b9)) (q (w 0x26b427948b98f12 0x2ec05588c5100e 0x1b14025816b0152 0x22e411f889f175e) (w 0x23044668707168a 0x1d1c21188cb10da 0x1e2453687910dfe 0x12740888115020a))) (q (q (w 0x2dfc08b88bd0a7a 0x231c3c38a2d0836 0x2ae129884d084e 0x22fc1c088ab11a5) (w 0x45c41588bd0156 0x21345bf81050212 0x109c463841b04a6 0x234a055c787145a)) (q (w 0x271c1d64707912a 0x1d1c383836306ce 0x1aec45f88d30f22 0x1c1c08285408e0f) (w 0x2eb445e80ab11ae 0x109c4638787145a 0x2ae129884d0836 0x41425d828f1941)))) (q (q (q (w 0x234c45f88d716fe 0x2ac46a86bf0d6e 0x1e1c5168bad117a 0x231c20d8253109a) (w 0x45436640ab884e 0x162c1ee44bb8222 0xc8c1d547078b1e 0xa4c0f1489586d2)) (q (w 0xb9c1b242938522 0x1443748ab86c6 0x19bc33248b9919a 0x277e46689d0938f) (w 0x22c4461840907a6 0x2f4e2af8b8096db 0x17125eec10506b1 0x8fc1b14c15822e))) (q (q (w 0x5641c4803a983b 0x41441588bd02b6 0x1bfc5aa8bd71796 0x2bc25184e50ee2) (w 0x149c4628807030a 0x122c3f284d70a2a 0x13e42db8493091e 0x230c4668b971312)) (q (w 0x16de129884d1162 0x277e45889df1185 0x23540c48529100d 0x15742d28c110156) (w 0xd9c5ec40ab89f2 0x26d435a82890f22 0x22fc30b861b098a 0x235c35b86bb1562))))) (q (q (q (q (w 0x18fc467889f0156 0x135423888d30c76 0x13e42db88c913be 0x23345cb898908e6) (w 0x94c42688b11186 0x23345ef89d08157 0x231a294c8b11186 0x2ae55585290156)) (q (w 0x1e52294c5ed0519 0xa322dbc78714b6 0x189230bcb1b041a 0x94c42645298a52) (w 0x16925cbc18d13bf 0x128c54e4bcb8aba 0x29ac4da4a9d8f2a 0x26740c7857494d7))) (q (q (w 0x1ddc3a780bb0f06 0xd64219802f083e 0x22fc08b8a9d0a86 0x4e41c68395117a) (w 0x1b6c37f84a310da 0x1e543b58a990ee2 0x2f522bac36711ae 0x135c236815b0836)) (q (w 0x11cc29885350372 0x16b435b85750fca 0x156446b882b169e 0xf342ab855d188a) (w 0x183422b886d1182 0x21bc0368253109a 0x1e1c3b58a990946 0x2db42ce879514b6)))) (q (q (q (w 0x233c1f788c509f2 0x2ac1ef88d30c76 0x14d62ae8c1089af 0x1afc35d88d511ae) (w 0x234c26b84c5117e 0xa943f244d789f2 0x13141bd8a89133e 0x234c46b88bf1056)) (q (w 0x1adc35f85570b0a 0x167427c85311862 0x231c5ef83dd084e 0x13164668b6d09ae) (w 0x170c4e48bb11451 0x2ac26283ef09d6 0x231c5ef83dd084e 0x13164668b6d09ae))) (q (q (w 0x1ef4403832b0d2d 0x1e543ad8a5b0a56 0x13e446588c1119a 0x1b0445f85b507be) (w 0x18ec46783ef118a 0x235c33780ab11a6 0x232435e88d50d72 0x109c63b44d7898a)) (q (w 0x233c1f784d7118e 0x23242d788d30c76 0x1aa2055c0ab098a 0x134c59744c58c1e) (w 0xa2c57d828c89af 0x154c046854c89d7 0x2ae0558aaa8a63 0x22b22a6c5b71795))))))) (q (q (q (q (q (q (w 0x2ac45b457586de 0x16de0d581748157 0x2a6c271474f823e 0x111c214475b8a86) (w 0x23223c1c6250c3e 0x2da24cfc84d0312 0x2a7603180670452 0x2bee1c8838f1171)) (q (w 0x2cbe0ae807f02c1 0x1a9a5b6c2250419 0x80c1434bb18d16 0xdfc1be88b89797) (w 0xd8c045835e97ab 0x56c134803a97af 0x296c38e4bd982b2 0x169e2d38bdf8f0e))) (q (q (w 0x30861a183471171 0x208a622c3eb07b9 0x29942a84c778332 0xf742698550991f) (w 0x327e1628666992b 0x13d2650c66d0d41 0x2be2651c4ef114e 0x17bc2fb85f903f2)) (q (w 0x2c0658083ac95f3 0xeba652c2e70745 0x21c0ee4a5194a2 0x154c2668c6e994f) (w 0x32a62038c6f8aaa 0x11ba655c3410619 0x11ba567c471159e 0xfbc56049cf939e)))) (q (q (q (w 0x2a5e0688a969583 0x3252656c4af07e5 0xa3c1444c959672 0x32c6103830e995f) (w 0x32ce0ed81d90519 0x822528c31b14a1 0x32d62f785f7044a 0xbea575c5ff15d5)) (q (w 0x6844094cb7858a 0xdb40cb83ac9973 0x2c3658683569977 0x2f463128bd10c39) (w 0x17d265ec0d102e5 0x3444014cbf882a 0x330e1f785f69983 0x32a62388ca908d9))) (q (q (w 0x1892662c3ef1969 0xb143344cc7884e 0x106c31386229993 0x3336225849a9997) (w 0x173c2e88c7b12c1 0x2cb44e78b7c999f 0xfbc2fa49cf87de 0x105420584f48beb)) (q (w 0x1cf452582fa8817 0x1ace3598c6299a3 0x2bca631c66f0d29 0xfb464a4cd3857a) (w 0x12bc64ac4f709e6 0x335e2e187d899ab 0x134e25584d309e5 0x4ac66cc08902f1))))) (q (q (q (q (w 0x320e2398c8299b7 0xc3c66ecca70615 0x1efe3df86a899bf 0x338615f837106a9) (w 0x1892671c3eb197d 0x1392672c61f088e 0x6343f44ce7817a 0x2102674c8fb10a2)) (q (w 0x33ae4768863020e 0x2d82676c5710b51 0x4b41b24cef817a 0x33ce0958a8099e3) (w 0x2e0267aca1f0f61 0x144394cf78a02 0x33e616a835c90e7 0xa2267dc0051831))) (q (q (w 0x217467d8cfd8472 0x151e2a38b4899ff 0x2d2642e80050ea5 0x1a5236cc55d0db1) (w 0x1443b47bf8f7e 0x1ea456e4d0191fe 0x5e2682c6671a07 0x34260618d078252)) (q (w 0x128c43cc66f10f1 0x1f063e086969a17 0xfc2686c12910ed 0x22c4ee43f1984e) (w 0xbb41af4d0f8622 0x89c11082869a23 0x33de2518cf69a27 0x13aa68ac38b18b9)))) (q (q (q (w 0xd8a68bc28d0476 0x344268cc2391632 0x121c4954d1185ca 0x157c4224d1b88f6) (w 0x4a44434d1d8aba 0x6c40bb4d1f91c6 0x348e08e8cbc9a43 0x32f2692c6c111c5)) (q (w 0x3545464cbd8252 0x34a62ae8b809a4f 0x1a7e5c8869f18f5 0x2542695c4ab07b9) (w 0x347668e88370ae2 0x33e2696c66f0ff9 0x1c7267cc35d010e 0x113c01e476d8eda))) (q (q (w 0x1e0a697c06100d2 0x8fc3124783847e 0xf542e88baa9a63 0xf4c2cc4d338b9e) (w 0x34745634d3587a2 0x15540478360958f 0x296c5664d37825e 0x34e635d88d6959b)) (q (w 0x34ee24a849707b9 0x3ea69ec4790b55 0x35060e28d3f8032 0x182a6a1c1270aa1) (w 0x157442c4d45882a 0x18ec5be885e9a8f 0x17c26a4c86314ea 0x141c2d946098c12)))))) (q (q (q (q (q (w 0x352e34d830e8b67 0xe7a6a6c49308d9 0x20521cec39d03e2 0x256a1cfc5010a0e) (w 0x353e1cf881f0a06 0x3546499850f1021 0x343a6a9c50f1001 0x128c2a14d0f819e)) (q (w 0x353c6a8893e9aab 0x203c281891c9a9f 0x1ea63d486a89aaf 0x35664ab85031035) (w 0xc3c185808705ad 0x3576209801a9ab7 0x357e1c8838f1691 0x128c38e82dd0cd5))) (q (q (w 0x8ac112828a85bb 0x358e0688cb29ac3 0x2af2635c17d18d5 0x341c0ec4abd819e) (w 0x359e09481d89acb 0x2b1a6b4cca706c1 0x1d826b5c5570aa2 0x103400d47618e36)) (q (w 0x1f7c0d1885a9adb 0x8fc17549f593ea 0xacc15a88b885d7 0x35c605181029adf) (w 0x35ce1b6819b1475 0x21ba26bc51b09ad 0xf5c2994d758186 0x1364359453387a2)))) (q (q (q (w 0x151e04685468d67 0x33a2610c3391841 0xe7c6a849f593ea 0x35460648d7499d3) (w 0x317a6bac00503b9 0x66c5cc4c5f878e 0x2fe62e58bf89733 0x1f82600c5c91801)) (q (w 0x14845b847e18b92 0x17ee0d085fa9aef 0x372071c10d01c5 0x1426bcc1b3038a) (w 0x10b2001c0030dc2 0x60c42240518a92 0x239c43946e192ba 0x2b36566879490e7))) (q (q (w 0x32a26bdc5570aa1 0x17ac5b64d7d884e 0x1864130824496db 0xcdc1988cfa8c33) (w 0x10a622184289aff 0x20d44998c471281 0x360e11d85c09b03 0x1d6a6c2c11d13b9)) (q (w 0x361e23683df0836 0x182a6c4c195105d 0x35fa305c5f1184e 0xcb26c5c5cf1b06) (w 0x216a196c7010e5a 0x30cc4ee472d8d82 0x28dc56e4d8d819e 0x364601486cc9b1f))))) (q (q (q (q (w 0x187a6c9c2051ab5 0x76466f4d958482 0x36660678cb29b2f 0x11f63f8847d1241) (w 0xc2a6cdc4a30eb5 0xdd456e4d9d859a 0x187c67286369b3f 0x368e0028cb29b43)) (q (w 0x1e3a6d2c2a9055a 0x17da6d3c96d000a 0x33c61943f187e2 0x30ce6cb8d9902f2) (w 0x36a64a1871d1265 0x25026d5c5c10c15 0x1b044ac4dad8cde 0x36c604281329b5f))) (q (q (w 0x28de5fe8a370d55 0x36ce1bf837d19f5 0xc326dac08506c1 0x128c3324db7819a) (w 0x36ee2c78b3c9b73 0x25c26bfc5cf1afd 0x28f26dec96d0cde 0x36f4002878f0cde)) (q (w 0x173c00281de9b7b 0x35d61658d749b7f 0x260a6e0c00503b1 0x4cc1b14dc38cde) (w 0x13543404dc597ae 0xe04091835c9b8f 0x13dc2048b3486bb 0x141c38e4dc989e6)))) (q (q (q (w 0x37366888c5c9b97 0x37122f9c3df0be5 0x99c30f4dcf8a92 0x8ac3054dd19b42) (w 0x3756069830c9ba7 0x35d26ebc2070615 0x3766186830f040a 0x279442f8bcb1095)) (q (w 0x218c550863b0c7e 0xab45e5484b876e 0x2d241a9884a9bb7 0x376a425c37f06fa) (w 0x1ea43334ddd847e 0x34446898dbe8f53 0x37861c383609bbf 0x200a6f1c0cf1005))) (q (q (w 0x1e4a6f2c817000a 0x2f5a6f3c965000a 0x140ed4de98472 0x2494002887c9bd7) (w 0x45c08388369bdb 0xe0e1c1835e9bdf 0x37c60fc8233050d 0x169e05885030b4d)) (q (w 0x37ce05e80ad1021 0x1a6fac005110d 0x1f6a6fbc7850332 0x208a6fcc199032a) (w 0x1fc26fdc10d022e 0x16926fec1850312 0x254c6fa4dff8a1e 0x258400287569beb)))))))) (q (q (q (q (q (q (q (w 0x1ae435e86809c03 0x381605e82fe9c07 0xeb2703c10718d5 0x61c1d54e09852e) (w 0xac11b4e0b8636 0x18da706c35506ae 0x31c0ed445588aa 0x38463b78da89c1f)) (q (w 0xa5614a8043155d 0x1aaa664c4a31991 0x29b41ab86690a76 0x383229dca330f56) (w 0x194414e86a9160a 0x2412709c36f0c72 0xada4c3cb25130e 0x8a415b4b25844e))) (q (q (w 0x217a70ac06700c6 0xa1a70bc819030e 0x28da70cc35f0606 0x13ca51bc37b0ace) (w 0x365a70dc08f010e 0x1f442a04abd957a 0x25e04b80e88fa3 0x3a6136826700cd)) (q (w 0x24cc49f8d4f1741 0x10c0b44ba19022 0x1e843184e1d822e 0x387e6c68d968c63) (w 0x1d42710cdad0d29 0xcac6074e238ad2 0x38962138930981f 0x1aac313855d0c3a)))) (q (q (q (w 0x2262713c66f0d52 0x3744144489986ee 0xdbc46f8e29847e 0x278c50d4e2b8d46) (w 0x38b60bd818f10ae 0x20d2717c63b1279 0x388449f4e319706 0x15a43aa4e218d76)) (q (w 0xca434a4e338ada 0xb0c326862d0da2 0x29b429d89a50d52 0x19bc1b7873f0e82) (w 0x356c0f6860a8587 0x27fc1898a61040e 0x24d431589310586 0xe9449c85bf10fe))) (q (q (w 0x7dc3cc893b0d46 0x237c35e893f1c5e 0xb0e49e863d123a 0x91c29dc2331b41) (w 0x22a271ace0d06aa 0x24f41618e378c7e 0x38e67148e368587 0x24ec35185bf0586)) (q (w 0x157449842c3927a 0x16fc32f862b0d56 0x18fc48e8e350d46 0x1a8c2df893d0c7a) (w 0x7dc3cc871b1276 0x142c5c6465f9c5e 0x388e2b68e22971b 0x1cfc4df8a6d0cbd))))) (q (q (q (q (w 0x197e1b789330e7a 0x38ee454863f1279 0x24cc32f8e2d18b1 0x38a2161c8df0586) (w 0xb0c49d86a30b7e 0x38c442b42c39c76 0x38c60bd818f0336 0x19bc1928c351401)) (q (w 0x1af449e893f18e6 0x1e6443f89350cbe 0x29b41618e2f03ee 0x197e3a089a50e7e) (w 0x24f471482971151 0x16fc32f8c3591be 0x197e161893b0d46 0xeac17182db1c25))) (q (q (w 0x24f414b8c731c5a 0x21fc49a86bd1266 0x231216dc36f0e36 0x33842f882bd13e6) (w 0x220436d82031c6a 0x1a54119823b0f8e 0x16fc31386590c3e 0x1c6c49d86a31272)) (q (w 0x22a471781f70f32 0x2312171c2d9127a 0x1b6c5078e35057e 0x28043df87d70bf2) (w 0x31cc337832505c6 0x16fc43f8935127a 0x1c6c49d86a31272 0x197c16d893f06de)))) (q (q (q (w 0x38bc0fb87990586 0xa5c49e42db9152 0x16fc61a82c305b6 0xb0e161893b0d46) (w 0xb0c16dc6391279 0xb8e103828a8587 0x374a070c0e10a21 0x14461718a0f040e)) (q (w 0x48c32fc2cf06c1 0x24e42df851093e7 0x1d4261ac6b71c5e 0x16ac284850b087e) (w 0x7fa6e9c64f0b5a 0x32dc0078e0d03c2 0x26fc5258afd058a 0x2984462827103c3))) (q (q (w 0x250435b83a5186a 0x1e6438d87130586 0xebc39e8e2f03ee 0x1adc1d28c3514c2) (w 0x250435c89331c5a 0x7e465b4e0d8586 0x1b44107860b1c27 0x292c706836b06d2)) (q (w 0x21fc49a83af0e7a 0x24cc71689390b7e 0x30d453088c50d72 0xb0c4a086b7074a) (w 0x83e71781f70f32 0xbf4706c00f03fd 0xeac39e8a4b13fa 0xa8c6398369057e)))))) (q (q (q (q (q (w 0x7dc3cc8713041e 0x24f4717887f126a 0x24cc7168271127e 0x30d453088c50d72) (w 0xb0c4a086b7074a 0x38dc46f893d0c72 0x7e44eb420f927a 0x292c15e89fd057f)) (q (w 0xebc357873d06be 0x8fc4628a610c3e 0x38bc49c85bf0a22 0x38c435b893f074a) (w 0xb0c4a086b91266 0x24ec107893d1c6e 0xa5c58588a88587 0x24f449d82c3051e))) (q (q (w 0x83e49e8639041e 0xb0e2f88d610c15 0x32dc4624c358d7e 0x16fc61a81f9040e) (w 0x22a45258e2f1272 0x83c47b893d0c7e 0x38bc61a89389c77 0xb1471a4c358b7e)) (q (w 0xc7c18b86d106e6 0x38ec61a8207118a 0x7dc45487990e36 0x26fc31c863f1276) (w 0x24e42df887f126a 0x1afc49f893d1c5e 0x83c47b86bb1282 0x2ec65d885a49c6b)))) (q (q (q (w 0x1804329864d1c46 0x18e40fb879718c6 0x17e470985f098c7 0x24d44868c629c77) (w 0x24f436089331c5e 0x1aec4a086bf127e 0x1ef43c3820f11ee 0x22a2631ce350f9a)) (q (w 0x30d649e863f186a 0x388c34684830cb9 0xdcc31686ad0d52 0xc7c18b86d08d1b) (w 0x30d410388a89c7b 0x24f471789390c7e 0x1e643468e3d118a 0x24d448681f70f2e))) (q (q (w 0x1b044998e2f10fe 0x24fc49e86bb1282 0x1e9410788f70d7e 0x18e46318e350f9a) (w 0x38e449d468d927a 0x23dc49e86bb0b7e 0xb6c34688df041e 0x1a3635f8e2085b7)) (q (w 0x15746448be31261 0x94414f8add0fda 0x280434682170da2 0x237c71a87bd0f9a) (w 0x22a448e87991c52 0x18fc31e893b03ee 0x24d431c86510caa 0x24cc71785bf10fe))))) (q (q (q (q (w 0x24f435d89410d82 0x83c47b86bf127e 0x1a6c66e420f85b6 0x24e450782071a96) (w 0x18e449d429f8c76 0x1a3631d893885b7 0x389214fc29f0a22 0x189c327861d180a)) (q (w 0x24c23d2c63d123a 0x1e94356855d0c56 0x250446f863d123a 0x38ac1d6873f14da) (w 0x38b435b89411c52 0x1e9616d86bd1266 0x2fe430f823319c1 0x180430186270982))) (q (q (w 0x1a5435486ab0d2e 0x26fc53689a51b5a 0xea439e873f0e82 0x24347148e2b11be) (w 0x1e9449f88c510fe 0x782500c2db0d46 0x19b42ab86b506ce 0x1a542d587110e32)) (q (w 0x18ec326864f1ba6 0x8fc46f87198c4e 0x24d448686270c3e 0x1d044d2873d04e2) (w 0x38b41d78745143e 0x24ec4a086b91266 0x1c4c38d81e0986b 0x11fc24185090eaa)))) (q (q (q (w 0x24d4486865d0d32 0x1c4e49c8a4b1c76 0x215c498841b1759 0x286c5bc8c7508da) (w 0x11cc243859f0fda 0x18f448e865d0d32 0x1c4c1b688351c76 0x1cf45168a4b04e2)) (q (w 0x1d0c36b8741134a 0x24e449d8e2d075e 0x2f5c50d47138c76 0x8fc30f86af0e37) (w 0x1ae4499871311be 0x18e44a08c351276 0x1e9449f8a611402 0xa7e47b829f118a))) (q (q (w 0x2a02357c12713cd 0xa7c71b4713823a 0x272424e8664853f 0x16ac49885570d4a) (w 0x2474107864f180a 0x31643a28a1f0c7a 0x215c05481668d4b 0x14c408281211896)) (q (w 0x24c441a84270aa6 0x1ab42ab855d0ae2 0x316439f8a6d0d4a 0x2b444c888df06de) (w 0x81c716863d123a 0x1aa23d2c63b1272 0x279e53689a517da 0x28061d4873f0e82))))))) (q (q (q (q (q (q (w 0x199c15e830b0626 0x24cc35e893f1b5a 0x83c4a0836f0f4a 0x18ec49c820715a2) (w 0xcf46df47a591be 0xd5415e830b0666 0x2a06123836b049e 0x16ac3d0843f0c65)) (q (w 0x32c2319c64f1ba6 0xebc18987a199ba 0x18cc3c88747175b 0x24343278ba11502) (w 0x24fc4eb88df126a 0x24e410389331c5a 0xc42319c93b0c76 0x199c15e81df018a))) (q (q (w 0x19745d085ad0d16 0x38b449f8207041e 0x287c3a186d71266 0x186c2364a818e8a) (w 0x2eb25d0c4731546 0x38b43198ba11502 0x1a8c35c86b71266 0x247410389d70f4a)) (q (w 0x26fc31d863d1272 0x3002319c93b15a2 0x2b743548695097a 0x1cfc3a08a6d134a) (w 0x18cc45447a58752 0x15744e489308c67 0x1cfc53686ad0aae 0x24cc71686a518b2)))) (q (q (q (w 0x12746d6893f0d7a 0xdbc162866b0cce 0x250431e891d041e 0x24c435788348d4b) (w 0x1abe2ab855d0ae2 0xd9c540cbd703bd 0x1e443a38ba1875a 0x2d5c3578ae50b56)) (q (w 0x247447b8e2d13ae 0x1abe11f829f0c7a 0xaf41af83671401 0x24fc5308dad0cce) (w 0x8fc35789330d7a 0x83c4a086a511be 0x1a964628ad111ee 0x1a2e2d6868b0cb9))) (q (q (w 0xa34357c23306b5 0x1b3c28780c10226 0x194c3aa86990dd2 0x19c4345847f0906) (w 0x199c0fc800f00ee 0x2bf465b87190cd6 0x21fc49a890d058a 0x2b444df8a4b041e)) (q (w 0x24fc35c89331152 0xe1c440400f8d6e 0x27f415e835f0716 0x8fc4eb81f90406) (w 0x1b5c50f800f11be 0x1d043a18745134a 0x24fc5308e2d075e 0x1a9435c86b71266))))) (q (q (q (q (w 0x24ec525863b1272 0xa7c31988c51152 0x36b464f400f91ee 0xd7c1b387a48183) (w 0x199433382bd0582 0x83c43f890d1b5a 0x18fc00742c19282 0x18ce30685c0801f)) (q (w 0x1e82007c29f001e 0x24e44548671840e 0x2984345c63b0c7e 0x27fc18986bd0d4b) (w 0x2504007873d11ee 0x1ba471689328dd3 0x3c39e88f718b2 0x38c45d046e99282))) (q (q (w 0x1c6631f88a9047e 0xbf23a1c20713ad 0xaf43ba84c101c2 0x1cac1af86d10d4e) (w 0xde4301864d0c02 0x1a5c3d9836706ee 0xb041d483af0d2a 0x36b43a188c514c2)) (q (w 0x1c6449986bd127e 0x18fc49c88a9047e 0x23dc43f89350c76 0x1f343de873d053e) (w 0x1ba446f8941001e 0xc4c35240e19276 0x1cf447b8e2d075e 0x1adc35c8933001e)))) (q (q (q (w 0x3e14f863301c2 0x106c2ae81170fa1 0x24cc5f1861d1262 0x38635b89410d7a) (w 0x38414fc5ed1779 0xdbc6c08b7910ae 0x8ec46f8a1b0c6e 0xa2c1448233047e)) (q (w 0x18f449c891d1912 0xa3c328863b0cae 0x1adc4a082a50fda 0x22a435e89331c5a) (w 0x24ec47b800f052e 0xdbc6d687be81c3 0x237c49f88f71282 0x78439e42c1847e))) (q (q (w 0x1ae44998e2d0756 0x142408b84a683c3 0x1eac4da835b0cd6 0x1ca43928a1f1466) (w 0x2de442b8cb7058a 0x83c0f0836d106a 0xb0435c893300da 0x1b2c3b387170e1a)) (q (w 0x220416c8c730e06 0x23145308a1b11be 0x80c119823f0476 0xa2c14481f9040e) (w 0x18ec32b86551272 0xa3c43f89350ca2 0xa5c45482a3053a 0x23dc00782a50fda)))))) (q (q (q (q (w 0x3e070893f1276 0x356a070cc8917c5 0x18e400741e19b3a 0x389c1b383c2801f) (w 0x204449d891d038a 0x1ce431c863d0626 0x1cac3de87cd196e 0x36b406087b315a2)) (q (w 0x24fc3608933041e 0x3c35d89410d7e 0x3c35f8511118a 0xb6a160c28b03f2) (w 0x1aec16088df1c52 0x278c42b4377801e 0x16aa253c17b031a 0x1b6449846018aba))) (q (q (w 0x83c060862b0f62 0x247450d84a71282 0x24fc35d86038c7a 0x121c35f8511118a) (w 0x18ec49c83770fda 0x237c00786c11266 0x1aec31c893b1c52 0x374416d4377801e)) (q (w 0xddc156860b0506 0x1aec35f863b1272 0xa7c1444377801e 0x18f448e429f9876) (w 0x18ce0078377053e 0x142c3488bf90cb9 0x129c2d585ad0ad2 0x32dc18f831703be)))) (q (q (q (w 0x1ec439586d7143e 0x231406087b30f5e 0x243414581f9040e 0x1aec4a0820f10fe) (w 0x2c2c46f86bf127e 0x1fb43608933090e 0xb6c1bb800f0c66 0x18ce67a86668ad3)) (q (w 0x24c432ec4270a61 0x287c2d585570aba 0x231425380c10f62 0x121c107868b03be) (w 0x18f448e89411266 0x1afc49f86bb0d82 0x3c15887ed077a 0x237c11f871a8d17))) (w 0xddc00783b70d16 0xddc2e182db0ad2 0x6ef 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1582191371073917348503010435743750),(2,1026919682631073939),(3,9799073808),(7,117660629999702),(8,1425454),(22,113813212455086),(40,1053963822531436699),(58,1058472920723677391),(75,381162111102365694651421762979758390525960),(85,14564114486),(96,916151799293568578047799943223),(112,9298217483321558556817),(113,58654213782778251633642296189116481565),(116,1067467472507240593),(163,121508115734677),(183,716157013416132753),(231,1196067),(236,1368210),(237,1400978),(238,1466514),(239,1859730),(240,837770698042949779),(241,14905419600110310195234),(242,1384594),(243,1417362),(244,1482898),(251,194620672491619),(255,10847144907794660253702),(260,100067236446375),(261,1035928531555958934),(262,126456052383911),(263,14362107990),(270,125732122414916735919767560),(283,10994736874783114616842),(288,102266259734699),(289,1053945129088696474),(290,128655344107691),(297,12215115830),(329,122105197422654854925770786),(330,19647110815760756311769105),(332,309517654212968340240143351840),(335,581901642305965634739114467473),(339,2271877479334687806636249575604240),(351,129205167054887),(352,4685796232025318251322333027024955),(353,1117019716348928166),(356,11289668611578937106450),(361,102266796671155),(362,100067639189650),(363,102266662445202),(365,128657222672470),(366,3615971714397513334806),(369,127005875372207),(373,1103511113872875695),(406,2028399433919380983149711151349784),(423,1116994424628682904),(430,7121285483450149871763),(443,963866535108722736),(449,1139516821147631786),(462,1135012671898730652),(463,1008889887535603799),(472,1116992771535577142),(486,144296673199045706213600313230392679481376),(487,14794739153262386675778),(499,12027736546106405347334),(504,1040455773099507878),(505,1035946125889749142),(517,128107534688406),(526,2535566147130843000300927109513230),(527,12175328513094859710474),(532,119860794867915),(533,8634067138824441004186),(554,138554371309709),(574,8265069165717538734161),(583,1026944424327389391),(595,7895868546024997134353),(604,8412701696994047139994),(605,122407096840658888262115334),(610,14020088509751536091179),(615,1103511116020621519),(617,995413729444282515),(619,8412728729038447386839),(629,128655344132262),(632,68916704763853643288092819),(638,122408203798455938494070850),(648,1117019716348993711),(660,8671010157221442347178),(661,1026944424662892697),(664,120960977551507),(665,1008925627905581208),(666,4612231016111217008728),(669,1135036313881641003),(675,14832787611),(678,37782510941183411804045382),(698,37783396371375504717447200),(704,1026942225773822109),(705,1139539913039519898),(708,2213875031462281166870),(710,1139536065151606984),(713,1139536064882999453),(723,240188176272914188368324329497),(729,4464634531228745654297),(731,123705729720474),(733,1121523315976560841),(736,1917155),(737,1884387),(738,3579064710499651502097),(751,1666395640714379335),(761,1040455769877454919),(762,1044962121573064870),(765,4464548965583463874585),(768,12987070831177367158816),(769,2810213797994795814183856182009797228372615185),(770,2271889873848535090615370251567138),(772,1121523315976249510),(773,1117019716348870822),(779,126456052441258),(780,130305752514731),(788,123615100291544634567647238),(789,9298217483321558614223),(792,14905473674646081077292),(793,194071587733554),(795,138554371571884),(813,11806479223652350337056),(814,1058466873409659027),(815,846779546430816403),(824,127005942538415),(830,13724936103172250435636),(832,138555110105300),(833,138555110105268),(834,136355885252788),(835,138554908508340),(838,126458199416918),(847,75264155684704447117074579),(855,1414224295198343194),(857,16443482301),(866,14351864145614343323654),(867,126458200187082),(868,14499438098204019736582),(869,14315123789751604543522),(870,14942159955973048975366),(871,15089733908562725388294),(872,15089887040847405711394),(873,37783396411922746716946464),(874,3449143),(877,3547451),(878,37782916774058281973399612),(880,9298167905236373741599),(883,3318037),(885,3514649),(886,3547417),(887,819742553893199926),(888,3416349),(889,3514653),(890,3547421),(891,3121439),(894,12618009843415447429145),(895,3547423),(896,14499591230488700059682),(897,14647165183078376472610),(898,14499591248083033849922),(899,1026944424931295389),(900,3187043),(901,1013428126947156118),(902,3186983),(905,720663362091032723),(906,1067478470241165512),(910,1540281106246066198),(912,101167352037427),(913,1445687919737495574),(915,1896046233139855382),(917,3547447),(918,106113476067358),(920,19647258443769736931311642),(921,2810171),(924,13872496542762679066649),(925,1196099),(929,1058472918575931567),(931,3547457),(932,14647165200672710262850),(933,2028448957264014187361744988487686),(934,3285347),(935,123707608785053),(936,14942313105852063088706),(937,10604396574),(938,15052993570294320398402),(939,15436234854),(941,27506309415048039130251290),(942,3187019),(943,1196144),(944,2711851),(945,3383631),(948,124808462934215),(950,29319845736440270485192726),(951,3514711),(955,262466865186225991416331452422),(956,1139539913509396685),(958,3514715),(961,8670987648019868377263),(962,10470178844),(966,123707272953910),(967,16644194424),(969,15704670314),(970,1540281106246066246),(973,3383655),(974,262474119589653374185372729350),(975,14610325769466728251436),(977,37783211944479808718872593),(979,1917102),(980,4612208495364367941682),(981,3416435),(982,3449203),(986,990912328907743437),(989,11585118278274758623261),(992,36574286124867380446691360),(993,3039547),(996,11806208973589243494429),(997,101167351095319),(999,37783211921949166198521888),(1000,27808651491857247890653210),(1004,1139539913509298381),(1008,2454431560583041301546289728946210),(1009,100616052662425),(1025,10201743384),(1026,111611974123661),(1043,1950094376806252576),(1060,12765561280206010277917),(1061,869298644481982494),(1076,64383048328715367900954771),(1077,972895731307503763),(1079,12215009334),(1081,837768498281513018),(1083,12886097984),(1084,4612231004015582208029),(1086,13825622094),(1088,963869287847886934),(1090,14630928474),(1091,15033581664),(1092,1876114),(1094,2271899778577775247328590166507564),(1096,86441553801710807428620317),(1098,11806208973589042167833),(1100,123617277192009961460531234),(1102,1135006073687965820),(1104,1040449725315375251),(1107,14161338519),(1109,102816485294234),(1110,37783396371375504784556064),(1111,940940819941210074808477777952),(1112,12214460470),(1113,106115086680118),(1114,87421443293329),(1115,13825916982),(1116,819754099772031030),(1117,15200680102428179562528),(1171,15436726385),(1219,864786795630829615),(1220,125359158403281),(1221,13893189833),(1222,1884334),(1223,1425511),(1224,3383583),(1225,2629919),(1226,1445673074652561430),(1227,9150621011629736509529),(1228,9150593972441799458873),(1229,1117015863091658841),(1230,10551947470165694996502),(1231,8264961087019103297561),(1232,1589806406348177440),(1233,1292568830941724704),(1234,3449209),(1235,36573843362462369216593952),(1236,8264979067335235330075),(1237,9150593986187708997784),(1238,1026940026482163865),(1239,26599578134303431016497166),(1240,123153624793184),(1241,36574286124865180886564896),(1242,12986944725439260139551),(1243,13872496542763753201752),(1244,8486484160886587252763),(1245,2892063),(1246,3088695),(1247,3383611),(1248,2892091),(1249,1035907085978312785),(1250,711647912471961630),(1251,1666400589724794962),(1252,1058466873409683663),(1253,100615380738099),(1254,14020088496554242416693),(1255,1040456872678252694),(1256,1026940026280861894),(1257,1026937277300465809),(1258,1589837196700614712),(1259,129205167055014),(1260,11806425149669892284448),(1261,981870488190722141),(1262,824246703410593939),(1263,12214255646),(1264,702623118883528763),(1265,10738720915),(1266,8670739917045080899614),(1267,1042471548207216034318083653688),(1268,12987016787981636935697),(1269,1884267),(1270,990912328638914707),(1271,10551947470165694996494),(1272,86441775180659589822799886),(1273,846779546430840979),(1274,1008911880251637793),(1275,123708951281809),(1276,123705729663121),(1277,118209782210714),(1278,11437526296992653131814),(1279,11806479192865622130736),(1281,118211527385238),(1282,10551974489564368805902),(1283,2629947),(1284,309514328670813196232205615135),(1285,123708011438230),(1286,7490080713748104462364),(1287,1044962122311065775),(1288,19647258394216945615552526),(1289,37782916796576829731733536),(1290,1139513522008596634),(1291,968361891486449817),(1292,118208238706841),(1293,14362493014),(1294,11437373169657520209951),(1295,3514721),(1296,2892097),(1297,1445708812874547232),(1298,1292586425543950368),(1299,3121473),(1300,1135036313882042570),(1301,120410416455825),(1302,3383643),(1303,1562802403186180128),(1304,2842939),(1305,3416379),(1306,2580767),(1307,37783211917454912755327005),(1308,8265136760946588352608),(1309,29319845686888028388589600),(1310,16912629884),(1311,837756952402681914),(1312,2028448957264014187371642338213922),(1313,8412728729038447321295),(1314,1040449725382910154),(1315,1855551773201891388),(1316,116561924391058),(1317,3383607),(1318,3394610784962370650134),(1319,2629943),(1320,19647073926779507122053142),(1321,2810167),(1322,3449175),(1323,2810143),(1324,26599578080260235488083990),(1325,3383639),(1326,3088727),(1327,2547999),(1329,1040432131183337622),(1330,1139536064883155144),(1331,1396148323769171990),(1332,9150593984536427307062),(1333,12654903332112488210463),(1334,3416445),(1335,3514655),(1336,11548112178695171801122),(1337,14315123807345938333762),(1338,13825720350),(1339,113262583488576),(1340,13825998912),(1341,188574029463602),(1342,990912324880752787),(1343,136354542354552),(1344,124807187751082),(1345,842261101920067731),(1346,1139516821147631770),(1347,1139516821147566234),(1348,29319845722916825407553568),(1349,986407080079573139),(1350,12282151058),(1351,102815008776282),(1352,2580791),(1353,18136064257745605194104854),(1354,1414163272303042586),(1355,986406526632845459),(1356,3416411),(1357,2842967),(1358,7674741838960152158348),(1359,1558296054712688666),(1360,15704768542),(1361,127005875364010),(1362,1035947767908458579),(1363,1134992872366907451),(1364,8486340029205837258813),(1365,15704965174),(1366,9298212941231439749181),(1367,19647110820264355939139598),(1368,9150625517433354133702),(1369,116560246309013),(1370,8265123215508995563547),(1371,972895731307430035),(1372,118211795427475),(1373,1917031),(1374,102816686727327),(1375,842274297670213779),(1376,8523404687681785553040),(1377,15436529718),(1378,128657894260832),(1379,1135030266030686301),(1380,129206173802669),(1381,138554371612844),(1382,37783396384898949862441016),(1383,128657491878086),(1384,3383667),(1385,3039553),(1386,716158662750707862),(1387,968361341596418201),(1388,1116998273120780461),(1389,1053962723422486682),(1390,1711436585998450748),(1391,37783211921949165929889821),(1392,227808473500905415388657041430),(1393,3039543),(1394,13893156945),(1395,102816753819802),(1396,1013416029769162899),(1397,164714113796514690470278985388312387207174),(1398,11437697482706827796518),(1399,1135043456143368222),(1400,119308287082633),(1401,1666400589724663858),(1402,18136064257745605462638614),(1403,1008926723725811808),(1404,571996609764109550677930729494),(1405,7121294492848293650486),(1406,1396148323836420118),(1407,1116976274834137143),(1408,19647258443765338347929626),(1409,170158797800459349313404441221222451396640),(1410,3121467),(1411,129207314800838),(1412,11744403495),(1413,129205167063215),(1414,18136064262251954405949466),(1415,7084261359569871495198),(1416,1666385743700254775),(1417,9335079442422691348680),(1418,990912328639144083),(1419,103915594293418),(1420,12685009069),(1421,11745444009),(1422,1013416029702013078),(1423,1135020363916157006),(1424,1058466323049865370),(1425,95667175825457),(1426,864792845160399020),(1427,9150449786876590481433),(1428,68917073721256414755258518),(1429,1013428127551529110),(1430,127008023109834),(1431,8117414157133615882380),(1432,1058469622188785869),(1433,7084252354570109820987),(1434,1026942225639637192),(1435,118211594494102),(1436,120410617782426),(1437,864790646137094288),(1438,1026944424662982860),(1439,1026942225236975816),(1440,1026944424931451080),(1441,13872496542762007986201),(1442,114859759342597481028821024),(1443,123709890486426),(1444,810742502202261534),(1445,19647221536770240740065302),(1446,8670996651920655474888),(1447,12987016787981636993041),(1448,1058466322915647686),(1449,1292586425544015904),(1450,10551929440923711389721),(1451,15235342503),(1452,828762948898046099),(1453,2842911),(1454,1121520016703504534),(1455,8634067138824709456076),(1456,16926990841650492131688462),(1457,11806479192865420607517),(1458,986391685037965471),(1459,37782510927659966457446429),(1460,109412682498185),(1461,29319698144468883111936022),(1462,128106460790951),(1463,27808651491856696322809878),(1464,981903480452669641),(1465,1292586425275514912),(1466,4612172457219889520669),(1467,10551803340134145040406),(1468,87421711704209),(1469,68916704768358342830153928),(1470,1040449725517127830),(1471,12765709902292852490266),(1472,29319845736440270149648410),(1473,102815075917981),(1474,120407261962397),(1475,1292563883072307222),(1476,29319698112917294823981078),(1477,26599578080272879938953242),(1478,12987052816778052313120),(1479,14352044313792586801162),(1480,1040450275608486035),(1481,12215238710),(1482,36574286156395326617550880),(1483,819708462119526417),(1484,4612122915974116933661),(1485,113813010128967),(1486,124806851977367),(1487,29319845686869884500393998),(1489,10551929453568162258970),(1490,29319845722928921511723030),(1491,950360688727310483),(1492,1044962122311065769),(1493,8560329705974331457736),(1495,117269494144196338226946082),(1496,7708187196958688130282974519984208),(1497,37781330205425513064038426),(1498,8707921672962785788108),(1499,1697892797673570336),(1500,8670983144970466771151),(1501,869297544366366874),(1503,1585381974309797920),(1504,1040450275608510671),(1505,1418702609883824188),(1506,36574286084320138514137113),(1507,10551893412126692425745),(1508,109962371203209),(1509,1040428282691272873),(1510,127008023118031),(1511,9150404751430072582169),(1512,1058470170803519662),(1513,29319808829438021958082586),(1514,7121294495598012334134),(1515,103366643761299),(1516,66498447071048940483936400),(1517,75264229494205337832972438),(1518,1414215499172503594),(1519,1589820702147141654),(1520,103371275130779929384542230),(1521,9298217483321558556876),(1522,12618505302596712546326),(1523,27808651554922487624187926),(1524,36573400654127492019470361),(1525,114860719424487787185266717),(1527,1058448728716075162),(1528,123709487833241),(1529,120410416439470),(1530,15237942961063468875798),(1531,269902967976462551764787347462),(1533,1878069771875745852),(1534,12765709898993713274909),(1535,3039579),(1537,29319845722916825340444701),(1538,309514329630138468605683433504),(1539,12986944727638820380743),(1540,127008760471591),(1541,972895731106177177),(1542,1040445877025063113),(1543,11806461196059701379097),(1544,4612231016111217016920),(1545,1121523315976626377),(1546,29319808829436374502596625),(1547,1044962121573015718),(1548,11812593810),(1549,222108463186019),(1550,1058449279075868826),(1551,1445708812874612768),(1552,869296444452053046),(1553,113261912399926),(1554,14905428604010761609222),(1555,127008761258150),(1556,842273197286178962),(1557,29319845686869884500394006),(1558,100065961238582),(1559,63475173277808086433841299),(1560,990912328907784394),(1561,101167352111263),(1563,1860102650487038022),(1564,1058452027854921882),(1565,106114617491601),(1566,1040451375187288265),(1567,1441253589946695712),(1568,2150183021712667094620374800023562),(1569,87421711761553),(1570,8523422699330979070151),(1571,37782916796570231252451357),(1572,8560329705972183711912),(1573,837770147146154130),(1574,1121521666105204940),(1575,136901411995702),(1576,1121521666105114777),(1577,9335119983616638746824),(1578,11806479192865622130720),(1579,990912328638898323),(1580,11806479192865622065184),(1581,14462706746241732370438),(1582,846779546498138282),(1583,262473514573395310948597170186),(1584,842273746773524627),(1586,65288783422205408773849233),(1587,14020088505352482938909),(1588,931027628072796158036596424736),(1589,10551785325185745502233),(1590,130306826453197),(1591,8412701700842472407194),(1592,11585348008035310067738),(1593,123616834470152191827386402),(1594,129207314809039),(1595,5829873742162616893457),(1596,8296297843674519892463142905856032),(1597,1044962122311327951),(1598,11437508292489815449622),(1599,8117553798412569796813),(1600,10551929453568162258958),(1601,13892198475),(1602,1026942225639629000),(1603,127006881923177),(1604,129206509478033),(1605,1058460275534569670),(1606,86441553801713007995387935),(1607,9335079442422691332250),(1608,12987052816778589241376),(1609,13892198471),(1610,69823878784448976383066262),(1611,990912328840200339),(1612,990912325082046547),(1613,623996741318188052621787824276),(1614,69823509840560302735933586),(1616,1121523865061097589),(1617,118761685827751),(1618,9298023808193931870364),(1619,1466519),(1620,1026941125456904346),(1621,1121496924475826326),(1622,8486488680436113522835),(1623,11745443889),(1624,1040432681274695830),(1625,1433746),(1626,1040455772025569454),(1627,1396148323836420134),(1628,8043465016613079097377),(1629,11806208973588706598929),(1630,968376734960574611),(1631,1040450824424702118),(1632,968361341260849176),(1633,1040455773166624934),(1634,8523413693780991590574),(1635,1058470171944542378),(1636,13651113082135461191735),(1637,129204025663563),(1638,1008927826593251472),(1639,125908511481958),(1640,1445686270402904102),(1641,1666430276807368786),(1642,69823878784448972624937107),(1643,1139539913777733837),(1644,116009148301459),(1645,120410684514451),(1647,12349530278),(1649,1040450824827379878),(1650,129207784546474),(1651,12617969311018801094687),(1652,1008923974476701785),(1653,837756402579406875),(1654,12987070831177165439005),(1655,26296202859679909463449614),(1656,986391134678106271),(1657,986376289995923603),(1659,36573585126074031523758106),(1660,56826413423925238221193367),(1661,8412526042313250930856),(1662,102816149790893),(1663,56523923687580202316316702),(1664,864790096045736000),(1665,1670904189352116284),(1666,37783396497494438440304690),(1667,102815008735379),(1668,102815008759955),(1669,4612231004015917752349),(1670,864793943463911488),(1671,824250002012627091),(1672,102816753819818),(1673,101716571013289),(1674,9334894774494990540970),(1675,102266326851750),(1676,102816082665626),(1677,113256207884305),(1678,1135026963334570077),(1679,1008893738108059706),(1680,123705729687702),(1681,968361891486474387),(1682,106115355115578),(1683,118209782210706),(1684,37782510941183411468107802),(1685,8412683687543608770707),(1686,1134986279055695888),(1687,6494028621053070286984),(1688,1058470170803527855),(1689,127008962691278),(1690,1135028616763613340),(1691,986399381686542483),(1692,106115086909494),(1693,1026944424327389329),(1694,12987016787981905813536),(1695,65289410570967669760229521),(1696,65289410719586457463455889),(1697,990912328639144093),(1698,136355079987368),(1699,8043492053604476100638),(1700,968389379210002462),(1702,123708951314577),(1703,1117015867252736089),(1704,87421443301430),(1705,5829855740962542395422),(1706,1558295504688332826),(1707,7896134288640320413774),(1708,8634085116382599127127),(1709,837770698043064486),(1710,114910240571529),(1711,7121294485151041167390),(1712,15637799081),(1713,118209245339799),(1714,102815545680022),(1715,102815545680027),(1716,103366643630231),(1717,9298167934925336166493),(1718,109412682432649),(1719,7121262966551994310710),(1720,65288783476248604570755208),(1721,29319845686888028321480733),(1722,8412557571359201657000),(1723,1121516168412782793),(1724,7896075758342134489233),(1725,120410617364573),(1726,1058471271456170138),(1727,68613661539609205741576364),(1728,5111721881941108017167564483813408),(1729,124806315221163),(1730,824246703410618515),(1731,515045625596097268704669745178),(1732,7084252339176946802713),(1733,68613661539609205741576363),(1734,828762947488833683),(1735,1562817798295224380),(1736,122406506544848528683950086),(1737,8523233532751855911081),(1738,8707921672960638042284),(1739,12349530258),(1740,100617059295383),(1741,3357703786016069435418),(1743,14020088512499308519453),(1744,1135036313881641130),(1745,1026919682832433320),(1746,1026926829993599151),(1747,1116991675178483832),(1748,103371422700298189270614038),(1749,1117021365951856806),(1750,1135024761962668118),(1751,12952928352),(1752,981871590655615127),(1753,68915893012529460567990440),(1754,846779546229465235),(1755,968375087236792473),(1756,1666395640378908759),(1757,8412728729038313152669),(1758,9298276004824792498293),(1759,124806650757288),(1760,1026919682631073959),(1761,138546586230896),(1762,8043627195683057156252),(1763,138555110105305),(1764,8412710711340798935190),(1765,12618117932005862875158),(1766,846779546699481258),(1767,547230857286301562250231775387),(1768,1135036313881682090),(1770,968375087236792467),(1771,1040432681274720431),(1772,69823878640316744065187990),(1773,1040437628540108969),(1774,8671010152272834715817),(1775,8375664084311025746090),(1776,1139513522210095258),(1777,824246153184993304),(1778,810742502202212376),(1779,1053941280395296874),(1780,846779546028318867),(1781,1026919682631098536),(1782,927840490828922958),(1783,981870484633411611),(1784,96768767647783),(1785,963853886832238615),(1786,1008905284121591904),(1787,702641815883096097),(1788,684626314707345437),(1789,711654509138894875),(1790,1008885483583037465),(1791,12987052816778924785689),(1792,1035926881885814886),(1793,16443515092),(1794,11437373169657520111647),(1795,10551803352778528759833),(1796,11806425149670160719904),(1797,11806208974138932191257),(1798,10847144907794660253719),(1799,118208976855191),(1800,129665559276916373820473366),(1801,1396207697665654839),(1802,62871226953405925453602956),(1803,8486213926217247629345),(1804,56826413437437686773571754),(1805,118761685672083),(1806,86441553675605619815735313),(1807,101167351988383),(1809,122408351372412926619615298),(1812,1135036313881764015),(1817,123315045737123898500644930),(1819,117659422040150),(1822,123617129618052973334986786)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2505101,get4 s2505101 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2505101 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23143f684870c05 0x1b0449985110582 0x2c2c46f86bf127e 0x3c35d8377051e) (w 0xf0c1898cb68583 0x1ea40dd872b06ce 0x3041628d4f0f66 0x129c4628d81172a)) (q (w 0x1fb40ef81f9040e 0x18f448e829f0516 0x83c32886570caa 0x237c4a086c11266) (w 0x24fc6d6828f1616 0x3c16086bb0d7e 0x38dc34682db06ee 0x3065fd873e801f))) (q (q (w 0x1c82107c47308d9 0x24f214fc2070626 0x186c2aa400f801e 0xb6e08986c48583) (w 0x1e7a1bbc2030c11 0x4140bc44a78e06 0x180e0fc83008ad3 0x2bd2304ce2303c5)) (q (w 0xa24145823303f2 0xf5c2bc8c7e8d17 0x180624386008af3 0x1a460fc80a91525) (w 0x1c1a352c0b90d89 0x10043a546d78032 0x7c264806f0012 0x16a42d586ab087a)))) (q (q (q (w 0x50c0a0816902ce 0x1bcc5378a1f0f9a 0x15c41ab8737137e 0x30aa00fc375020e) (w 0x2122200c1170aba 0x12fc33e443d8abe 0x132638686ca897f 0x2a5233ec79903ed)) (q (w 0x26fc54a46d9820a 0x333423646e98e7a 0x43c16d47039316 0x1a9605986a485b7) (w 0x7da38bc3750f45 0x12fc33547198e12 0x1ee40fb84bf8cce 0x1b2c36887090e37))) (q (q (w 0x1c6e3cc871a8e43 0x144e38287730a25 0x99e12d82670c45 0x2a8a3b3c0a91339) (w 0x1f2c1ab47738466 0x1cf44c889bf133a 0x286a3bac117075a 0x8bc5d4479f818a)) (q (w 0x1e8e00c80fe8f43 0xc2a3d2c2011ab5 0x35c23d4c2e705da 0x104c07d47af8666) (w 0x15745a98e1c8f73 0x1f2e33788448f7f 0x27ac3f6cabb12e5 0x21fe18e882a9023))))) (q (q (q (q (w 0x22a64c2855d129d 0xe8a462c4a30cd1 0x28061b0836504ba 0xa4c3a8843b0d59) (w 0x19bc3e74293862a 0xf141e484e88877 0x2bd6145801094c3 0x9de14781f904ee)) (q (w 0x2e8a5cac2a1075d 0x1aaa5c3c0bd170e 0x11dc5b54ba18aba 0x25321f0c3e109fe) (w 0x18e44954ba98c72 0x30444314bad8c86 0x106620c801a977b 0x346c3f584790ff1))) (q (q (w 0x2eac323896097db 0x173c1ea85d1124a 0x2fe604082d49757 0xa225fdc55d0ed9) (w 0x30d611c8c018556 0x2f3e57f8bcf100d 0x2c9e57f8b271015 0x318e057804f02d5)) (q (w 0x31fe15782010515 0x2246448855f16a5 0x327e00b834b01fd 0x1872666c0050265) (w 0x37d25a6cc53169a 0xf9a629c38b070e 0x18fc4314cdd8eb2 0x321e1ef8c8699c3)))) (q (q (q (w 0x24aa67aca571901 0x1f9268dc64b0c7e 0x1fba6a5c7fb063a 0x219a6c0c7fd0aba) (w 0xdec4c14d479a8e 0x4244a64d9d9082 0x15ac3aa4dad9082 0xd6a2b5c6cf0ade)) (q (w 0xeb22b7c30104fa 0x28cc39e835904ea 0x2eca13ac6f91322 0x9d44f7827b04fe) (w 0x1a4a6e9c36f022e 0x231a70ec5cd0b92 0x3812498c931017a 0x38860c783af149e))) (q (q (w 0x1c9e37d82790e4d 0x3672712c03502b9 0x1a4ecc3ab13b2 0x15744c14e27800a) (w 0x38b601b81589c57 0x56a1ccc3991c49 0xe5c0ad4e2589b2 0x49443e4e2f8146)) (q (w 0x319619e8c649c63 0x38d60cd81a30fb9 0x38de18e85010d31 0x38e61c483851691) (w 0x24b243fc87f1085 0x369a71dc8c3063a 0x1e1271fc8b9063a 0x143af4e41800a)))))) (q (q (q (q (q (w 0xb14251866a9c87 0x2902723c5bf1c8b 0x29064498967122e 0x39264df87cd15b9) (w 0x392e4bf855d1295 0x39361cd826902b1 0x1b32586c2c51619 0xcba08cc1190236)) (q (w 0x60c4174a7194e2 0x39462af882e9c9f 0x20b2729c25b1bd5 0x6343ee4e558306) (w 0x1b844334e578306 0x395c63b87de8dc3 0x36842e98dea98ef 0x39660c18b769caf))) (q (q (w 0x20e272dc5d31b29 0x1b542b74e5d82fe 0x15be37c86fb1466 0x1d7a448c1831121) (w 0x6343df4e5f8c7e 0x20740d089048f7f 0x63c0c4880a9cc3 0x63c0d088009cc7)) (q (w 0x221600288849ccb 0x399e0c481830ffd 0x399c40081951045 0x390e4b48e429ccf) (w 0x2dce631847916e5 0x318e407850f1259 0x23ba442c9471109 0x1fcc7134e698a1e)))) (q (q (q (w 0x1ffc0cf87dc9c4f 0x6547204df99bf2 0x39a44044e6b9bca 0x260c2b888409cd3) (w 0x208428189409cdb 0x39be1598e429283 0x39c60c6819f1001 0x39c43ef81890fb5)) (q (w 0x20740ca88409ce3 0x37940ca883a9ce7 0x2d4c4ce4e6b9cd6 0x3641864b538aba) (w 0x39de35f8da69ceb 0x6fc73cc2b30785 0x11cc63a87a69cf7 0x2d5273ecd1b04e2))) (q (q (w 0x1e4437f80af17c2 0x33842d6878714b6 0x33825f0c5571cfa 0x1e9a5f0cbe10312) (w 0x9c427383df160e 0x2bc2d4878714b6 0x39f66708d1b17c2 0x62435f8bbd10c9)) (q (w 0x260a5decbe11cfa 0x2dce0c4892f16e6 0x2ef45f0c63f1305 0xe441c78884977b) (w 0x23745a9891e9cfb 0x157431f894c96a7 0x192c5a94e7f977a 0x140c0c48bbd16e6))))) (q (q (q (q (w 0x39fc1e64b53815e 0x260c4a689171126 0x115c2818bbd0312 0x18fc322864916a6) (w 0x1c7452b899c96a7 0x2d4e35d8b5296e7 0x37641be8db51ce9 0x2ef62e78dbf1aea)) (q (w 0x2ef41bf8d3703bd 0x83c5c44bbd884e 0xcc46df8c39020a 0x109c31585c3177a) (w 0x37c1388d1b0f4e 0x2bc28184df0312 0x244c5814b5396a6 0x2c0e4a489791116))) (q (q (w 0x2ef64c18bfb1299 0x6245a98c398c7e 0x2d4e35d80af0a06 0x34de0f68d930b85) (w 0x9c468d862b0f4d 0x2d4c19b8d3709be 0x2bc28181891872 0x21c06c4d378d76)) (q (w 0x170c1028dd90616 0x1e9c0f781eb0c56 0x30e419b84df01be 0x140c0c482711a36) (w 0x1aec69b8b53015e 0x30e61c88e7a96a7 0x34de478811712a1 0x77a73acab109e9)))) (q (q (q (w 0x1a3449e4e7b81a6 0xfbc6678e748d1b 0x2ac44538bc09ceb 0x182c2eb83ef199e) (w 0x3c0698e5e914f 0x45c6944bc196a6 0x132c4d58b51129a 0x2df41f7849d09ea)) (q (w 0x346c4c188ed1336 0x62406f859d0c7e 0x2f0435f8b53001e 0x34a62eb8e749783) (w 0x26341388bc10f4d 0x7b46c94bc184e2 0xb440ec830e9b27 0x17442f74e75861a))) (q (q (w 0x3c73d88a69cff 0x37141ae84b49d03 0x11ac5a883030c36 0x14dc4d583b319c6) (w 0x13d42e084cb1cea 0x3c1f78d2916fa 0x167435f8d1b1d02 0xc0e5e08b5301be)) (q (w 0x26321aec63b12c1 0x792181c2710606 0x7bc0f58dd901a6 0x9c44c649ab866e) (w 0x2d4c00789ab19c7 0x13d2181cbc10606 0x18fc4c049ab87de 0x14da5e0c6bf16a7))))))) (q (q (q (q (q (q (w 0x14de27984f70812 0xc0a740c1bf02b5 0x217a181cce10d76 0x18ec4314e838c76) (w 0x37941c78e669d0b 0x259c00f88409d0f 0x260c47689171126 0x3a2e31f881c9d13)) (q (w 0xe446df8e571b29 0x109c4a64e57871e 0xae43fc82670f7e 0x16c63a47bf84e2) (w 0x155c2ae8161129a 0xdcc10d832c9d1b 0x269456e86930d2e 0x16a43c4878b14da))) (q (q (w 0x39bc16c80a31d1a 0x259c4c08dc30f7e 0x346c4c188ed1126 0x364c72b83c30c7e) (w 0x1afc74581bb04e2 0x86e17c83a50606 0x365c196c0c516b1 0x63431f87f91cde)) (q (w 0x6ec72b83c30436 0xc0c7458d9304e2 0x15c41ba86d28437 0x260442081830f7f) (w 0x86c31f898311da 0x86e13887a70d7e 0x2d4a5acc3031d15 0xb5a746c00f0a02)))) (q (q (q (w 0x36dc07e8e1b0146 0x14045e04e8f819a 0x13e40dd8e8f001e 0x6c17480fe9783) (w 0x13d470d83ed05ae 0x140400780cd1b6e 0x86c5ac84f916a6 0x2aca07fc6bf1b26)) (q (w 0x36dc27980fd09a2 0x3fc0e28e8d019a 0x13e45ac8bc10d7e 0x9c43d340ff8436) (w 0xae412d8dd08437 0x338a15cce570786 0x109c5e840ff81fe 0x257c00f883c85af))) (q (q (w 0x23a44bc888b1226 0x3fe07f8ce09567 0xc0c07f83391d15 0x267441b40ff8d76) (w 0x8ac2f8430396ee 0x2afc72f4205840a 0x3fe5ac833901fe 0x39025acc1db0c49)) (q (w 0x6ec1e14bc19076 0xdfc73c4bd18702 0x390631f88409b6f 0x395e40e85031279) (w 0x39e63ee84871081 0x3a2e239846f17d9 0x237a6accd591275 0x20d2746c8090a06))))) (q (q (q (q (w 0x3682747c7ff0a06 0x6a415c81eb0482 0x6a46c287a703be 0x1fe215cc0ff04e2) (w 0x23b44208dc30e2e 0x1c5e5a9863f1306 0x386c5464e918d7e 0x13e46a780d5061a)) (q (w 0x3fc35f859d1d22 0x3540bb42b98572 0x6cc6c68e5e9d23 0x1f8a15cc2b901fe) (w 0xae607f82b9035e 0x18403384130039 0x36361df82b88827 0x353c38b8d851cbd))) (q (q (w 0xce407f859d1d22 0xae66c682b90676 0xae40d980cf02ed 0x14215cce5f01fe) (w 0x9b422a4051888a 0x1156138898684db 0x378a38bc0cb1981 0xe144f949878192)) (q (w 0x33060d2871293e7 0x36d26c6c2b51cdd 0x172c4464db5810e 0x129e2e584a6911b) (w 0x7a14ac18b0529 0x373c1b1401f8306 0x378e0d78a189b9f 0x2d9a574c1b715d1)))) (q (q (q (w 0xb446cb4b678336 0x39be15c83b906c2 0x10aa749c0cf03b5 0x2b6c25984cd07ae) (w 0x39bc0948d968857 0x12ce1df80ff0572 0x260449e8dc31685 0x128c0074e6f903a)) (q (w 0x37e63f18df89d2b 0x2a3c3c78cf71435 0x5d467bc1050252 0x16745638cf69d2f) (w 0xae407f84b302ea 0x3a66096817499ef 0x2e0c6fc86bf19ed 0x3fc15c84b31d32))) (q (q (w 0x26944db875699ef 0x14fc4c3877b1bb2 0x140433784a3032a 0x286c51e87851112) (w 0x4a4547878f0ebe 0x2b1c74b8175020a 0x33dc6db86bf0b3a 0xae407f8b831d32)) (q (w 0xc141b048898966 0x26de08f838102e6 0x5d4735812903cd 0xcdc2ce8ac71d2e) (w 0x222419c833b0662 0x3fc25982b91d32 0x12cc15c80ff136e 0x12cc0bb42b99112)))))) (q (q (q (q (q (w 0x3fe07f82b901aa 0xae63f7855f0fb9 0x3fa130c2611bd5 0x4345e940ff8d76) (w 0xcee12783548673 0x1e5434985db0cc9 0x1f4c52d8ad1134a 0x2112259c4a30f9a)) (q (w 0x159c41645db821a 0x18fc6d7488991c2 0x218c0be8840936f 0xdfc1be8da69437) (w 0x2e0e1c78df4951f 0x243207fc0ff136d 0x9ac6d049b794c2 0x20f4086894894c3))) (q (q (w 0x33de16881dc97a7 0x2c0a6dbc2070c15 0x23b26ecc63d0c76 0x37644c188411b3e) (w 0x2b1c2d4878914da 0x20740578bbc9bf3 0x37e40d48dd910c6 0x2ef63468d4f02f6)) (q (w 0x39ae4ac863b12a9 0x237e46f850111c5 0x1a326fccdf90d19 0x20e2346cdf90a02) (w 0x24cc4a188e31a16 0x24aa346c68d12ba 0x24ce49389750c8e 0x170c3068bbd0c56)))) (q (q (q (w 0xdfc11f8da0977b 0x25fc32089789a17 0x3a5e31d8e429bf3 0x31dc3f88e5d10b5) (w 0x3a662ae85a89cbb 0x3a6e475864111d1 0x20e250dca1b1039 0x7b43d24e9d82fa)) (q (w 0x34a411288a68f4b 0xd5a112cc7b1986 0x34a61ba88a7820e 0x1e926cfc5671b3d) (w 0x3a0c4314e9f866e 0x23b431d88e89d07 0x369c2808df49d43 0x262c24d4ea39102))) (q (q (w 0x24f428089589d4b 0x237c4774ea79302 0x37ec6f7885891bf 0x3aae1688dd49d53) (w 0x256207fc0ff0021 0x6345a74ead8c7e 0x3ac61df8d969d5f 0x2afc1868db501b1)) (q (w 0xefc55e8eb105a2 0x37441e140d98772 0x3644088d0b047e 0x36635d80ff0b86) (w 0x20421dfc2391bd5 0x36455ec3bd1616 0x18e44b240d981fe 0x365a758c9691a17))))) (q (q (q (q (w 0x3fc55e80d91d56 0x81c67b830a81b3 0x35fc11c8e18957b 0x144455e83bd0766) (w 0x356a06cc0ff01b2 0x364184808703d2 0xa0c6d08810957b 0x3fc154830f19ef)) (q (w 0x2af655e85c30d76 0xaa455e8cf70615 0x2af62e186bb01fe 0x5ec5de81bb0d19) (w 0x260431d89768d1b 0x24cc315868d177b 0x1aec360881113d6 0x9b430f468d8b86))) (q (q (w 0x134c002815f0476 0x57e0e4853707b6 0x726559863b1d11 0xb346a4815f0376) (w 0x329c04780810116 0x1a344088c331b2e 0xf0c0bd86c10d76 0x3fc06c8e9f157a)) (q (w 0x3a0a0afc2bd0b86 0x57c0df81b30392 0x2af41e1817b057a 0x365a0afc0d90d76) (w 0x2af41e1868d1baa 0x20620afc15f01b2 0x12cc5d041bf8c76 0x2c0c4c18dc3129a)))) (q (q (q (w 0x24cc31584571bb2 0xd9c280881113d6 0x57c35d8bbd0b86 0x3a5c70041c9801e) (w 0x37541738b1904db 0x72414582011b2e 0x72607f815f076e 0x9b2259c63912f9)) (q (w 0x2102269ce87065a 0xe4429bc83d0c76 0x6240c18d9709a6 0x57c1dc8e1f1d06) (w 0x3fc06c8e9f0392 0x57e31d895881b3 0x36606c86c11cd5 0x36606c867101fd))) (q (q (w 0x36820e4c63d1301 0x18ec4cd44d383b6 0x8ec136468d932e 0xcc407f88110512) (w 0x9b606c8337077a 0x2ace144825f0825 0x81c6db8d8b050d 0xcdc1de80ff04da)) (q (w 0x399442840d981b2 0x67c3f440ff9cc6 0x1a40a6806484db 0xcde0d389dc829b) (w 0x82e16880d30415 0x2af606c859d0d85 0x1d7c581c63b0ead 0x35260bd87e299ef)))))))) (q (q (q (q (q (q (q (w 0x14c26bfc0cd1519 0x312a6c5c4271452 0x1db26ecc311011e 0x48c43b4e198abe) (w 0x34344288183105e 0xd8416881da9a1b 0x3343cf4e1f86c6 0x4a408f87848f3f)) (q (w 0x12742ab8ba49d0f 0x202a5d2c5550aa6 0x6e407c4e8984da 0xe5c0024e978132) (w 0x642c9839902b6 0x3a1ccc099002e 0x3a7e27c850109e6 0x3a7a727ce4f10a1))) (q (q (w 0x4744ed4eb3893a 0x225463c4eb58256 0x2644241873d0eaa 0x200a241c1671712) (w 0x6e40ab4c799afe 0x8fc16883649aff 0x156c2ac84829d6f 0x109c4a4811716de)) (q (w 0x217c19586c70836 0x2a406280cf1032 0x244c44589331022 0x2efa241c63b12be) (w 0xf7c516846f0f0e 0x1b1c20d875b0a86 0x252408b8aa5177f 0x35f475cc63b1266)))) (q (q (q (w 0x3c241817910be 0x18ec4b089011266 0x120e4088eb71d42 0x1e2c3a389a518d1) (w 0x194c4d34c698f22 0x269e63485ad0cae 0x170c70d87d91359 0xc4c195830d1032)) (q (w 0x204424180d3134e 0x18ec4b089011266 0x170c5b88b4c8907 0x3342798ab9095e) (w 0x13e4280868d001e 0x18ec67b89610906 0x167406c88111266 0xd42241c98d157a))) (q (q (w 0x365c0f281e901be 0x394447c468d98f2 0x14045528b80969b 0x269a552c9491272) (w 0x3aac279831309f2 0x252441e855f154a 0x4bc091863b1202 0x33dc0468085020a)) (q (w 0x217a634c48301b2 0x157c41e811d1d72 0x3a7c0828949154a 0x120c67b808d010a) (w 0x31a431d893911d2 0x24cc21386c691d3 0x269a474c8e91022 0x24044748dd50626))))) (q (q (q (q (w 0x2140468e9f0c76 0x120c06c8cf70116 0x66c0c788228907 0x63c42a48e99c9e) (w 0x161c2a8493991ea 0x24040c7885e954b 0x31e66ec8e9e98d3 0x3e26eac63b18d1)) (q (w 0x20f2578c0fd15e2 0x24043ab819b1b0a 0x364241817b0c76 0x39460c787529c9f) (w 0x3ae64748d0d0246 0x3752728ce5110ed 0x120e24180d91c9e 0x1d7c727c0cf02f1))) (q (q (w 0x1b6c6384ebb8906 0xdb4638c28f0f22 0x23b44208c030b52 0x4a408e8eb51d3e) (w 0x24143af8085011a 0x263406c8ebb020a 0xdac3f04c038906 0x3ad600c80628fc3)) (q (w 0x1d7c4c68eb71021 0xdb42fd4eb78906 0x2baa75dc84113b6 0x150434c80090052) (w 0x28b44d289f1133a 0x1e2c1b583690dfe 0x16a42fd87910f0e 0x17922fdc32b022e)))) (q (q (q (w 0xf7c1ad85430cc6 0x11b423782330836 0xa3c13b84730512 0x1e6c50f83af0b5a) (w 0x1f143a386db145a 0x179634c87c70f7a 0x1e4433986ed012d 0x5424485ad1366)) (q (w 0x1b7c37286cf007e 0x1c141e787550eca 0x17942ff85fd0e92 0x45c4f8899d0012) (w 0x17ec2ac855b0656 0x303c44a87e0802b 0x26444d2873d0d32 0x156c2ac80150df6))) (q (q (w 0xcac75d81390bf6 0x224c06c8905103a 0x191c0368967122e 0x2e6a00ac8ed129a) (w 0x150c27185ad0836 0x264454c8a550f0e 0x25e4f786f90df6 0x24cc49e84a3177d)) (q (w 0x2dc41ee4489822e 0x335c2f2cab9135a 0x26344a680150912 0x300c431897512d2) (w 0x2044499848311da 0x25a46be8015957a 0x3adc40889330ebe 0x12bc2f244898906)))))) (q (q (q (q (q (w 0x1e7c2e18e9f0fb2 0x1224280899b1d4e 0x16743af88111266 0x12262418969157a) (w 0x179627c84f31d4d 0x2f5c7558367187d 0x1e4411f893d0e8e 0x2e042d488110946)) (q (w 0x48c097894d13b6 0x2342f28015020a 0x12243af859d010a 0x120c4c680d9120a) (w 0x109c4c58b12802b 0x23400a88111266 0x120c4b48abd0ebe 0x352443140158912))) (q (q (w 0x241400a8e61031e 0x565de80d90906 0x19aa241c1290f1d 0x3a0eac1d503ae) (w 0xca45ca41d78a02 0x17960478ba68913 0x1f6a2fdc1b901f9 0x34022fec1a30342)) (q (w 0x66c74345ff831e 0x66c3c246639a1a 0x153e210854e8dbf 0x38d441781990fd1) (w 0x21740c788fe8dcb 0x1e6e320897c8ecb 0x1cdc1d589cb06ad 0x6ac0bb479f8e8a)))) (q (q (q (w 0x1f660c3880e8f8b 0xa2c1468227077d 0x173c0f98e5a877f 0x2cac6958b288fc3) (w 0x272e0958c96912b 0x111e1eb84471861 0x365c18880c906a1 0x7a40f281d903ba)) (q (w 0x2af60698cac93e3 0x330a558ce7f1561 0xfbc5c88ca303be 0x1e863d08d9295d7) (w 0x2a525b8cad30cc9 0x1d1c4ff4b818f86 0x2a543e1866a9723 0x2e562118b3c8f87))) (q (q (w 0x20da4dec9bd15f9 0x65c3ed4ba79bf6 0x300e06588b4977f 0x1f7261fc54702e5) (w 0x1ffa651c193033a 0x79c2694bbf977e 0x7640f2860a89a7 0x10ee1bd843a995b)) (q (w 0xf2269c1df09a5 0x18c0348cd784ca 0x34ae094875e9a1b 0x282e57480db1415) (w 0x29a574c96907b9 0x29e07d810105de 0x1e726a4c44d0c39 0x328c5df479d8796))))) (q (q (q (q (w 0x2c9e59388be977f 0x25ea2edc5db12a1 0x38d65d68ca38c7a 0x396e0c581810fb9) (w 0x2d6c73fc1170a7d 0x37f442d4eb7933a 0x24826fece71102a 0x63c48149399272)) (q (w 0x63c47c4e7192ae 0x39c44304ebb90b2 0x21640c088369ce3 0x202c0be88509d7b) (w 0x61c3ff4ebf905e 0x32e665c88f89d83 0x3b0e48181a11035 0x265257cc32115f1))) (q (q (w 0x165a705ce0b015a 0x1fc22cbc3d107a6 0x17f62fe8815033a 0x3b1647a86431205) (w 0x3b1e4a58643123d 0x2f1a764cebb1285 0x24a2765c47b144a 0x2412766cbad1c6a)) (q (w 0xa943fa4ecf86de 0x3b060c08ec09da3 0x3b4e48f84791299 0x23d442a818b0fd5) (w 0x7bc2e88c489dab 0x3b0c4ab4ed78b9e 0x20e40c0885a9d87 0x255a76cc8e911f6)))) (q (q (q (w 0x3ea76dc9210c86 0x23ea76ec099018e 0x2412744c5fd1d12 0x2f3c1d749e193c2) (w 0x3b8623c8e609dbf 0x3b0440081931045 0x6044844ebf9d7e 0x2ff442a4ee3908a)) (q (w 0x36b420e4ee59066 0x2b5a20ec97b10c6 0x48c0ef4ad7823e 0x208c0cb87de9dcf) (w 0x32be65783ae9dd3 0x3bae420819b12b1 0x3bb64ad818f10c9 0x3bbe464818f1099))) (q (q (w 0x24b272dce5b1dd1 0x190c4be4b1f963e 0x190c4bf4ee9925a 0x2c143dd4ef1925e) (w 0x36ec61e4b059b3e 0x39241ab4d9f8e0e 0x118c22c8b9e9c93 0x5a422f85aa973f)) (q (w 0x1dfc51686ff0f0e 0x76a5cfcb9f0a82 0x1cc2779c31101a6 0x32c41888313057a) (w 0xa240084731840e 0x295e52b84e89deb 0x14fa77bca311091 0x3b9277cc6f91532))))))) (q (q (q (q (q (q (w 0x2474497891f0946 0x3b96022816a923b 0x291277dc23f1b89 0x31345754efd8842) (w 0x367e2be8d9e9dff 0xa3c780c2e30021 0xfc2704c3ad1c12 0x360e15582871b06)) (q (w 0x41c65d899302d1 0x2ade0698ab69e07 0x1e92782c10702d1 0x1ec3a54f07844e) (w 0x1c43a5407b897a 0x12bc5be4071898e 0x3ec4c4806a897b 0x1d2e0aa806a898f))) (q (q (w 0x188a784c05b02c1 0x3cc035444d889a 0x16f4295803702b2 0x3c360d781729e17) (w 0x187c787cb5708dd 0x2d42788c23f051a 0x23e2789c40f0812 0x22456d4f158e3a)) (q (w 0x29745a14f17825e 0x185a52ecdcb0cde 0x2a6429e4b43847e 0x34443b4dcb8ed6) (w 0x3c6e0838b869e33 0x139a78ec2c5170d 0x9a40354f1f94a6 0x2e046644f2184c6)))) (q (q (q (w 0x2d6e5ad85429703 0x3c8e1a583451bd5 0x2c8e14782891645 0x42792c2c511d9) (w 0x2c445f4f27851a 0x93c1ac4f299016 0x2f3c593425784ae 0x3cae162835a964f)) (q (w 0x14fa796c9d70021 0x29344704f2f97fe 0x3cce51a83589e63 0x272e1ee8a651395) (w 0x3cd6056818714a1 0x32ba705c1871c15 0x38ec47a4caf847e 0x107c3b082369c77))) (q (q (w 0x92c0178433046f 0xd6c1ab8e7f0a86 0x1ecc3d886db0efa 0x30023b0c1170cd6) (w 0x61c5aa4c018476 0x3cde657801096ab 0xd8a79cc58f1c59 0xaa414443638702)) (q (w 0x10846224f3b8472 0x31164e9846d08de 0x3cf61ee83eb16a1 0x150279fc4870b55) (w 0x37742e14f418abe 0x86610c86049e87 0x33ea302c74d0e3d 0x332238fc389070a))))) (q (q (q (q (w 0x2f46738afd0d1e 0x1eb452a877f0e56 0x1d523a6c4a30ef6 0x2fba7a2c4fb09fe) (w 0x2f7c2d64f47994e 0x4347a04bdf8a06 0x113e22781589e83 0x29ca215cf170855)) (q (w 0x32127a4c481090a 0x3d2e236846f0812 0x25627a6c1810f91 0x81c35b86b9002a) (w 0x390c176830c9e9f 0x3d4610089691aea 0x9742e1861f1021 0x3d461038f5104d6))) (q (q (w 0x22c3af4f539c3e 0x48c3af4f559ea6 0x8e47aa835e9eaf 0x370c56f4f519ea2) (w 0x286c48289811eab 0xc4c1998331066a 0x159c73a88411306 0x390c3af812f129a)) (q (w 0x3d3c4c182011ea2 0x3d4c7ab88411a56 0x390a73ac30f1437 0xbb41438d1304c6) (w 0x36635f80d89e9f 0xb2c7a8c969077d 0x390a165ca1b1cea 0xc4219ec333067a)))) (q (q (q (w 0x1d7a165ca1b0596 0x3d4250dc2cb019e 0x204273ac2cb060e 0x36ae143823f1b56) (w 0x139c34c8c871021 0x1d0452d89a513ae 0x36ac14783af0e7a 0x2604054893d0a0e)) (q (w 0x3bcc40e8863030e 0xc1c189828d1b32 0x7b419e82cb060a 0xcc673a8331120a) (w 0xcc419a833f1c85 0x321e4ca83aa8663 0xcc411c8f4f06bd 0xc161658307060a))) (q (q (w 0x26541d643078616 0xa3c1be89050302 0x25a458c82891b46 0x2104082886306ce) (w 0xd9418382011eae 0x80616580a91436 0x804183c3090519 0xc1c1af42018596)) (q (w 0x2042100c2cb0402 0xa2c1858d75040a 0xc142e0823912d2 0x2042165c201047e) (w 0x80411f82cb040e 0xb2e069875e8403 0xc1678586d700d1 0x23b4183c36f0fa1)))))) (q (q (q (q (q (w 0x32cc30b89f30466 0x641f5894d0f5e 0x16f42ab87070afa 0x390c0518f390a56) (w 0x260c18282af0556 0x353435c846f0836 0x1fe440e88410926 0x5ec0c581870302)) (q (w 0x2b9c476430592d2 0x644a68d71022e 0x14ac2de87070afa 0xc1442080a31e72) (w 0x218c4828e430302 0x2522182c1750926 0x2a452683098c76 0xfac1f480fb001e))) (q (q (w 0x155c383857d0032 0x28c79c852b0b7a 0xf7c6a6841b1b46 0x18a198c49308de) (w 0x1b5e2228019007a 0x1f4607e82e50121 0x1f440778ca705ed 0x10b40f48f11073a)) (q (w 0x1f4675e88f8873b 0xf41cec39d00c5 0xf7426c84db1b46 0x1b5c31b8b41167e) (w 0x353435c84451e96 0x252618283310926 0x26563ca84a31b95 0x4ec50dc639107d)))) (q (q (q (w 0x1f444ca84a30eb6 0x14ac0078a2b0846 0x25242de84f90a3e 0x106c0ba83050662) (w 0x124c23783df1a9a 0x25fc2b3883e8277 0x14ac68880fc860b 0x3a198cc89047e)) (q (w 0x16f427c851f1b36 0x333403f833100a2 0x4cc3e881351b62 0x11bc1ef8d4d0836) (w 0x368a4a4c493020a 0x28ae0bb80c303d2 0x1084666c52b0b79 0x24c442c45498a92))) (q (q (w 0x23626bac79509ce 0x38146cdc8ef063a 0x1b6c55080ab152a 0x7e46ba87710e56) (w 0xe140f4832d09d6 0x18c0b080f706ce 0x14ac0078423006e 0xf7c27c85af0a3e)) (q (w 0x35342a4810508de 0x36ae05184930d7a 0x52e0a58eb50e0d 0x25246d18dab0b7a) (w 0x124c09d8a2b0a92 0x1fc198413b9a9a 0x52c09981351b62 0x35342de80511b46))))) (q (q (q (q (w 0x2e2c550414b8926 0x7a419680ab0663 0x18c00780f71b46 0x147c29584230892) (w 0x3534082814b09f2 0x4ec249846f07be 0x252c084883e8297 0xcc45508dad0c72)) (q (w 0x7a41968f390156 0x3c07b80f31b46 0x14ac211844900c6 0xf7c6a684f90a3e) (w 0x52c09d849308de 0x136426d839c8663 0x1b5c2cc803d167e 0x293447c439d888a))) (q (q (w 0x1ebc5a58ac28a93 0x2b9c0548f310a92 0x35c407d800f0626 0x28c00c83eb07d2) (w 0x368c31b839d0e0e 0xcc42de8557088a 0x353420d86b90296 0x4ec249846f07be)) (q (w 0xac414782af0556 0x15f436b8b408277 0x124c210852b0b7a 0x52c515813a8297) (w 0x4ee6a682af0556 0x2d1a0a5c6c1056d 0x14ac2de8103028e 0x89c11480630892)))) (q (q (q (w 0x4ec249814b03da 0x51c4f181e6828f 0x4ec016852a828f 0x23b40c08dd2805b) (w 0x260c4828841129a 0x98c6e7863f10c6 0x1c1c66b8e1504b6 0x1b0400885bd088a)) (q (w 0x40c1328b248297 0x34d400c809900c6 0x1b040a3813b0296 0x16f4222842d09a6) (w 0x2fcc35c8493005a 0x210a016cd4d0276 0x23b209dc9070302 0x23ea0a3c94d022e))) (q (q (w 0x2fbc008414b9cc6 0x29b4262835484c7 0x198427242b79466 0x1bec4d28a550d2e) (w 0x141c0568b8718d6 0xe7651a8d288663 0x2bf2216c2c51c0e 0x166627384c594a6)) (q (w 0x315236bc5070162 0x2f7a3d7cafd149e 0x238447188090162 0x28ae23284e69293) (w 0x262a592c1b91a7d 0x2b45574b4b884e 0x87c4eb4bf38636 0x2cd210fc23f0512))))))))) (q (q (q (q (q (q (q (q (w 0x105e07c80fd082e 0x5da59ac12302ad 0x36d40bc4c6b82f6 0x34fe02f8f0899af) (w 0x35c6147829715e9 0x36ae05e8a571901 0x253253dca7b09c9 0x62440c441d883a)) (q (w 0x52a6d8c85f12aa 0x205442d814b830e 0x289c5d04dcb81fe 0x112401e4dcf875a) (w 0x385678a88f69c0f 0x2562226c4430899 0x18fc0084e639cae 0x24146ce83ac9ceb))) (q (q (w 0x3c266a3885a9d6b 0x25623b2c76512a5 0x4223ecbed08fa 0xfbc0074f0b9a36) (w 0x3c5611f861e9e23 0x355a798c76d1299 0xf726abce6308f2 0x3d3e24b8493124a)) (q (w 0x2104431804f0839 0x37aa20ec92b1306 0x139a7a8c22115ce 0x23c27a9c5030162) (w 0x110c2374f5997f6 0x6dc431444388e2 0x21044ac88ed16ee 0xe745bb4f5b82f6)))) (q (q (q (w 0x2dde0d98176873b 0x2e8673f86611741 0x28cc54c8a6d06ae 0x15744f781170df2) (w 0x1f663ec88549ebb 0x16a268ac1f11a29 0x12a45af4f5f8a02 0x9825afcd3b0926)) (q (w 0x2a9476c42618ba6 0xad41a383c29ec3 0x21440bf87e89ec7 0x38d20bfce5b105e) (w 0x37c0a54e3588ae 0x3d3e24a8f4e8297 0xcb27b1c1c51ec5 0x47419b432d8666))) (q (q (w 0x3ce60e08f38866f 0xb2223c451088d 0x61c5f9402d838e 0x3b2e0c68eca97e7) (w 0x3c0a620c1d31881 0x172410c4f038302 0x172619086d68433 0x35d203dc3c900f5)) (q (w 0x7ac55946d789be 0xa4e1d3829283d7 0x7aa559c6890029 0xc6c5b341eb8556) (w 0x2b560908ad496cf 0x36fa6bac5010f81 0x40a1c5c38b070e 0x2c3c42641cb8396))))) (q (q (q (q (w 0x28865108f5e961f 0x27f27b2c6b912a5 0x9dc7024f67949e 0x3dae147828a9ed3) (w 0x11b27b6c3210f81 0x1b4a38ac98b0e2a 0x1b4e2b8850f032a 0x21227b7c10d1071)) (q (w 0x128c5794f718946 0x3dd642c88651ee7 0x3a767338e9d1029 0x3afa7bbc109173d) (w 0x56a7bcc17b02b6 0x6c0e54e4d9c9a 0x3dee61a80108397 0x213c4338c0510a1))) (q (q (w 0x8ec1444f7d90b2 0x3bb677689069eff 0x22f27c0cb0f10c9 0xc744c04d9b9b36) (w 0x31527c1c8d3120a 0xa943ef4f85863a 0x3df47c3c85110c6 0x3e260638e969efb)) (q (w 0x24ba7c5c9ad1db9 0x13c4954f8d8aba 0x31c0484f8f90c6 0x20b41bd88f09f23) (w 0x4dc0ad4f93954e 0x3e367c6891e9f2b 0x317a14cc36f0531 0x9843124f978862)))) (q (q (q (w 0x361443b42618c3a 0x3e6e09588769f33 0x3e7648186391209 0x21da7cfcf9b1642) (w 0xd6a7cfcf9f19b6 0x128c16285431462 0x3e8e4f188769f43 0x294e1808a5309d1)) (q (w 0x20bc4fa817b1f31 0x3e6647d87e90332 0x11bc20d83df1329 0xaf4531499588da) (w 0x241431d89009f4b 0x3ea635d89829f4f 0x260c7d5c63b12f1 0x3ebe0468cf69f5b))) (q (q (w 0x3b60bc80ed02e9 0x3b862d48ee10b49 0x20e447d81970fe1 0x11e447a46e58dca) (w 0x14942794fb1920a 0x16b423b8e329f67 0x9543654fb58b52 0xeac10b86ad168a)) (q (w 0x9246204fb7875a 0x3ee61ab83550056 0x3eee15582af1691 0x2a827dec84b1ec5) (w 0x399a7dfcfbb1616 0x3f0642d8dcb0702 0x1b0475f83851f7d 0x48c3a94fc19f82)))))) (q (q (q (q (q (w 0x3f047e1caa1183a 0x3afc733872c9f83 0xd0c67f472d9f82 0xdfc5a44cff8786) (w 0xac47de8cff06fa 0x3ef661a8b4899ff 0x35347e0ce0700cd 0x3ef40f88a750926)) (q (w 0x5ec3968cff1db2 0x353461a8fc09f7b 0x7b47df4fc18926 0x3ef40168a749f7f) (w 0x1cb467f885d1db2 0x3f0a396cfbf02f6 0x33fe3968fbf1c72 0x2d8a71cc0991669))) (q (q (w 0xcac42888231d7e 0xb227dec8511002 0x1e430881f70c0a 0x21e429f853d0cca) (w 0x219442c84a31eea 0x3344d58a7480f3 0x175c192807910ae 0x1f345688a2d05f2)) (q (w 0x21441bd886515ba 0x195443142c981b2 0x215a302c6950752 0xc9416480790a3e) (w 0x2b444d28fbd0c0a 0x1f343e98747145a 0x175c5778add0fae 0x364428837b05f2)))) (q (q (q (w 0x1af443288671046 0x1c1c2c68b410aae 0x28c454a407990ba 0xc961628b048593) (w 0x396c31f872d0021 0x3e041928adf109e 0x1b044328aef10a2 0x21642ab88630d7a)) (q (w 0x208c2c688671682 0x1e4426885d0e0e 0x18ec76840799d06 0x19561a183c28c0b) (w 0x1cb6476863911d5 0x40608082ef01f5 0x20b256fc181075d 0x1632582c1091bf6))) (q (q (w 0x23822c6c5911076 0x59a582cdef160a 0xdb447a4def9df2 0x28cc7954dfb9066) (w 0x22fc0c587e49da3 0x23e40c587ee9df3 0x137404484b69e57 0x210225bc0a501f6)) (q (w 0x3a6226ec8630302 0x3644174f7589f2 0x3ef6190832b1056 0x24b23ecc7d911e9) (w 0x116c4da4fbf8392 0x1e1c37d8a5509ce 0x2a6c42449b59322 0x1ffa7e1c4a30e3a))))) (q (q (q (q (w 0x66c4054fbd9f7a 0x20e27e2c7ff102a 0x2e1c42d4fc78326 0xafc46c4fc99192) (w 0x1cac4ce82ff057f 0x194c34c4fcb8dfe 0x3f2c3c887c70b5a 0x4448388bf164e)) (q (w 0x241c28789050c7e 0x22fc056859d0296 0x2bf415f4fcb9016 0xafe056872b05fe) (w 0x16b42398c751f61 0x3f2c47c82bf0f22 0x2c9c45f89070a1e 0xafe405859d0296))) (q (q (w 0x1f1c34c86531209 0x100c0384fb18a1e 0x39417f800b008e 0x1cac502816701ce) (w 0x10e47d886ff0dda 0x23cc47e85ad0b52 0x16740a5850f10ea 0xa0417f4071815a)) (q (w 0x1e4437f872b140a 0x2b415f801100e2 0x2c9c45f89071016 0x52e5e1835880e3) (w 0x4215fc63f1209 0x47443b44038c96 0x8c420c4bc382e6 0x1fe40c588628463)))) (q (q (q (w 0x3be44264419920a 0x128c3a68e7e9df3 0x3f2e3378cc89f63 0x3f36256858118ad) (w 0x21da038c07110a1 0x45c2a14fcf81b2 0x3f4e32280109fa3 0x3f5640d86411031)) (q (w 0x25527ebc4cb01f5 0x24d27ecc9570c82 0x17342e389451b72 0x36e628084e2926b) (w 0x1fbc3fd8f730ff9 0x3cae79588589ee7 0x10e3fc804310c5 0x16e02f805b02ad))) (q (q (w 0x218c0a38b551039 0x31544c9899c96ab 0x3f5e2688fd69327 0x2c825e2cce91789) (w 0x20ea674c089010a 0x3f6e47f885d0302 0x12541ee8ab91519 0x3b64066817f092e)) (q (w 0x2a3606c8fdb1d7e 0x28a44088bcd1d99 0x12d4047831116ae 0x13cc59f84cd0e16) (w 0x3f6c2de80cd1682 0x3afc28f8a8d0d72 0x2cfe06c8ed902f6 0x34d41f68abd014d))))))) (q (q (q (q (q (q (w 0x133459f83e9081a 0x147c2de84f30d72 0x5ec54680cd0e16 0x29e06c8ebf1db2) (w 0x5ec1e880191a19 0x133606c817f1d7e 0x36476c89f702fd 0x2bcc5828f2e951b)) (q (w 0x187a55ec2bd05a2 0x19c07487a704be 0x2af41888b5714c6 0x3b8c016800f0946) (w 0x1af409d85570d72 0x142de8b410fa2 0x5fc6328ed9065a 0x3647ed8ebf02f6))) (q (q (w 0x29c2668a8d07ea 0x24455f813481d3 0x128c07980f7157a 0x12c409d87d100d6) (w 0x149c2968b4108a6 0x5ec07484cd0a56 0x31424980a7001e 0x3b6435c8ee3005a)) (q (w 0x3640bf8ebf1fb6 0x334c18641358aae 0x2b343b583130f56 0x1ed43e884a30f2a) (w 0x3141ef800f01b2 0x4ec4fb80d91d7e 0x4d427c852b0a5a 0x31435c8ee301d2)))) (q (q (q (w 0x124c0538fdb1d7e 0x29e06c817f1db2 0x3f3c074c1810f09 0x3a443b40a7814e) (w 0x20b47e08e7481d3 0x2d4209ac8331f62 0x3af45a0862b0ed2 0x4ec31c883f026a)) (q (w 0x155c26f817b0d7a 0x396c35c802d0926 0x29c4158ec11076 0x20cc41183a51db2) (w 0x35342248066826b 0x20cc01684930a56 0x124c09a85bd1076 0xe9472d8ec11db2))) (q (q (w 0x4d6419882302f6 0x2f45e0832d1055 0x22d404e8823193e 0x140474780a91086) (w 0x20d44ca8a4d09f2 0xf7c1f583ef07ba 0x1e1441b8ac70836 0x300463a846d08de)) (q (w 0x20cc41f883d1912 0x18f431c863b0022 0x27641c883b0c7e 0x3e4c008828f19f9) (w 0xfd61d589d9075e 0x18ec00882071079 0x210418584cd8c7e 0x329c266830e8617))))) (q (q (q (q (w 0x261a185c8410616 0x26fc1aa430f8342 0x14c431e8a0c8a4f 0x14e442087698aae) (w 0x1cfc536836f115e 0x18e462c8745143e 0x210442286bf105e 0x1ed635b86bd1072)) (q (w 0x1e143da8b051529 0x20ac62c873d137e 0x21141b783530616 0x58c35f882f0d6e) (w 0x26fc3288a468f6b 0x1af45638b05152a 0xd4c185882b1082 0x20bc35b884506de))) (q (q (w 0x1a2a4c3c1630d7e 0x20bc35b884506de 0xc2c41582c50d7e 0x3c2928a8a8d17) (w 0x2a405680bd0ffe 0xa3c185882b0d16 0x20bc42082970022 0x1ed43c289870d7e)) (q (w 0x1ed60828aec8d17 0x1cf452589bf06b2 0x6b43ff831b0756 0x7e4119878513c6) (w 0x443ee828b0512 0x21041478297054a 0x21141b7830b1056 0x208c35f882f0d6e)))) (q (q (q (w 0x1ed45d942978d16 0xa2c14481f90466 0x1cf4525830b1056 0x20bc35b884518b2) (w 0x17c04e47b58d7e 0x6b43ff831b0f6a 0x1adc42086bd13c6 0xc2c41586bf105e)) (q (w 0x3cfc3b488368f6b 0x1ed43ee86390c02 0x1af441c863f0022 0x31643a28a1f1082) (w 0x1afc41786b7108a 0x1a2c41182970f0a 0x1a2e4f18784852f 0xa5c3b4c17b1db2))) (q (q (w 0x3f1214bc6bf0d7a 0x1ed60bd81a11506 0xd9c1d58d6b183d 0x3a3c0bc8db50112) (w 0x20e43da8e870d6e 0xc2c41587ff0636 0x1f7635f86bd105e 0x1f744c3c0d102f1)) (q (w 0xa5c4168d091d0e 0x2fbc6528c1c8fbb 0x1afc68c8a1b132b 0x44523c6b71082) (w 0xa5c41688410c7e 0x275c2f68da0949b 0x20cc30b8c3508de 0x1adc23984791cf2)))))) (q (q (q (q (q (w 0x8fc42086bd1072 0x20f45be800e88f3 0x18f431d80bd1066 0x286a545c82b1856) (w 0x18fc0088a8b08f2 0xc2c42086bd1072 0x4bc042808d158e 0x208c76c8a4d020a)) (q (w 0x1afc35b86bd0fba 0xa5e3c28297105a 0xc2e41f86391081 0x34f42d5820f1065) (w 0x1adc1fa8745143e 0x20bc42086bd1072 0x83e14b83130d7e 0x1af41078c350dc9))) (q (q (w 0x8841df420f8d7e 0xefe14b883b1782 0xefc688823f1435 0x39d414b8841041e) (w 0x287c457420f9082 0xefe39f874514da 0x210435e88390756 0x3e4c14b8313108a)) (q (w 0x1adc10786bf105e 0x83e35f86bd0ed2 0x155c68e85310f09 0x1adc35e8839041e) (w 0x2b1c5178b7e841f 0x20e43c2812f106e 0x106c35b88450d7a 0x1af404e43f5841e)))) (q (q (q (w 0x11cc73c86b71082 0x291c35e883907ea 0x1e1204ec8411cea 0x1af441c8ed90f6a) (w 0x5e21fac6bf105e 0x2b9c35b8a01010e 0xa5c1fa809d020a 0x1e1223cc7850d7e)) (q (w 0x2b9c35b8a0105a2 0xa5c1fa809d020a 0x386c16a47b58d7e 0x1cf45258a1d001e) (w 0x280415e869d0626 0x2740828ae70d6e 0x208c35f829707ea 0x2763da882b08f2))) (q (q (w 0xa3c0088b0b1435 0xfd404e83af13b2 0x1afc41786b71082 0x22ba04ec2970626) (w 0x18f431c8a0d0aba 0x1cfc3a28a6d143e 0x210435e88390756 0x83c14b8313108a)) (q (w 0x1adc35f882f1f26 0x1afc35e8769013a 0x83e0f68b3a813b 0x182a14bc6431065) (w 0x320216ac5f1045e 0x1bfc39583af1ed2 0x14c456343f58e8e 0x2bac41944798aae))))) (q (q (q (q (w 0x1a7631d863d107a 0x1ed600787699082 0x13e404e88430a02 0x1d041b389e68fbb) (w 0x8fc6578bd70e7e 0x13845688af293b3 0xb14270c7af0e7a 0x20fc4ec882d18aa)) (q (w 0x21fc31f88290c72 0x21043e5882f1056 0x1ae43b48835108a 0x13e43ee88390d82) (w 0x2e9a4f3c09d1086 0x22c3988b2102f2 0xc444168f931bb2 0x20f4419882918c2))) (q (q (w 0x18f431f84cd107e 0x279c06286390c76 0x141c3ff8841105e 0x1b0435c8769106a) (w 0x210c27c87dd1072 0x4d2188c785013a 0x5ec420863d0d16 0xc4627c87b50622)) (q (w 0x20e4280869d001d 0xc4441786c11082 0xc4627c809d1086 0x20c5008ae701f9) (w 0x26c50044cd811a 0x1aa204dc4cd0122 0x1e1232cc3a90cb2 0x1da60bc869d819e)))) (q (q (q (w 0x1da40458a630a6d 0x22b234ec69d0f0a 0x20a23b4c8451f26 0x1a7634e87b59c82) (w 0x2102345c17b0d15 0x210c41c868b134e 0x27434e887f0622 0x27647c9468b905e)) (q (w 0x1e144f1817b115a 0x1f2c4208639107e 0x20a434586b9108a 0x210c34e887f1c82) (w 0x1a2e4178311013a 0x269c41c86b90ed1 0x1a76188809d1086 0x18e441f89d90f09))) (q (q (w 0x20e435c88450f96 0xc4404e8843134e 0x1a7641788410d3a 0x1e140628cb10a6d) (w 0x1a741898fbd10fe 0x1ed4417809d1086 0x4d478889f68d3b 0x210429b863d1066)) (q (w 0x1a2c34e8ed902fe 0x11e43c24537905e 0x20cc41f8ac7084e 0x210431e86391822) (w 0x27442186c11072 0x14dc35d88450622 0x2ee42478f3c8623 0x18ac2df8665093a)))))))) (q (q (q (q (q (q (q (w 0xc4c57045378af2 0x1a2e530861e8af3 0x1a7632886571425 0x26723b4c44307b9) (w 0x358c0bb47b5815a 0x333c3b447cb834e 0xe44002476987de 0xcac52e47dd871e)) (q (w 0x20a60d58d848fff 0x348a41ac77d0a79 0x1afc4be49d98352 0x2602506c50f13cf) (w 0x10416d4a138c72 0x33b250dc16b02ce 0x49c5dd4a2f8a02 0x15602a80e6948f))) (q (q (w 0x3c12073c32105fd 0x8da526cd29146a 0x150412680210066 0x28cc54c814306b2) (w 0xb9453140218de2 0x8de1038c608067 0x11ba126c2071565 0x16b252ec28b16da)) (q (w 0x29543c384e71926 0x322a530c6fb1322 0xb041f84a8b8916 0x2241038ef31642) (w 0x298c5518877010a 0x3de44ce42c181b2 0x1dc45f486ff0aae 0x214447c8e15022e)))) (q (q (q (w 0xb0447b880b0a0e 0x37ac19a87a9120e 0x31403e828b044e 0x3bcc43b8e93010a) (w 0x81c47f8aa30476 0x2a406c874311b2 0x1d82160cdd714c6 0x394c55148f78946)) (q (w 0x3c1c16088ff059a 0x77406c88a30e86 0xb8c06c88a30582 0x3647ce80d91146) (w 0x1d0e31f8fa70583 0x203c451c63d1039 0x108c52281be951b 0x2af64078817167a))) (q (q (w 0x1474566c5c10449 0x207228ec80f1faa 0x203c247851d157a 0x14764518515102e) (w 0x18f440c8aeb101d 0x147640e851d0c76 0x5d40bb80851005 0x2b8608e81da957b)) (q (w 0x29ca183c55d060d 0x200a576c5590ab6 0xdc54e4b059a46 0x399259dc48d0886) (w 0x2af60bd8815157a 0xb1465b827306a9 0x206403a880e84e7 0x18e431d863d1036))))) (q (q (q (q (w 0x3440bb4075903a 0x5ec7338803167f 0x2db638e88129007 0x21943fd818d12b5) (w 0x207405888d2974f 0x204c283894e9767 0x2ee627384e90946 0xae65a782b90b51)) (q (w 0x2d3e40a80b11b51 0x25645d989db1e61 0x2fa6056851c979b 0x37ca60fc57b0aa1) (w 0x180c1464be997d2 0x3774547835f057a 0x25f2301c0d911aa 0x1b543018a139426))) (q (q (w 0x8fc50946038df6 0x1e6c4bb46038c06 0x2a3e31d89808f37 0x4ec0c186c112b5) (w 0xe1c67d413b9086 0xa3c4c28ac91796 0x35541d68bfd0836 0x25b45eb83670946)) (q (w 0x2a6439e89071426 0x2e8c37c89910c06 0x298c49f88d5017a 0x4ec54789771142) (w 0x4bc4328843129e 0x21404581290246 0x2c5c6d34603820a 0x2c6c3018bd71156)))) (q (q (q (w 0x3a7c2d446038f1e 0x24fe6e382f68f1f 0x19c144825f1c0d 0x5fc6a68493005a) (w 0x4447a817b1fb6 0x3b6475f863f0c7a 0x28ac640425f920a 0x1e443c386ff14b6)) (q (w 0x2a46584977817a 0x2a3e55e880a9457 0xaac15785ff1f75 0x1fd40c589008bff) (w 0x219c4ff884e9203 0x2d544824ac990a2 0x23742168832962f 0x2154497880f1186))) (q (q (w 0x1f7c0c387da90ab 0x6740c588008fb7 0x8f462e47db8fb6 0x45c1b78356847b) (w 0xb1418a8fb88fbf 0x117c5b54b55842e 0x11964da816b08ca 0x3b92057c0af0a06)) (q (w 0xd6a23dc47b144a 0x354c4324a259522 0x2dae6a587e89523 0x23b25ebc2490759) (w 0x14bc3d14c3593c2 0x2ba41ae83dc8a5f 0x204449982610846 0x9b60d0826c84c3)))))) (q (q (q (q (q (w 0x38a21aec63d12b1 0x4a40ee81df0706 0x3d0c6df4383847e 0x8fc1c188ab1e76) (w 0x8fc1c18a871c52 0x3b32543c8110f47 0x1e8c2e08a87044a 0x2c0c69547a38d7e)) (q (w 0x1adc3054a878252 0x47c3d183a3150e 0x7640f281e903be 0x7741af812903ce) (w 0x30a208fc12903b6 0x77617c811f03b6 0x774068811f02f1 0x10ee18e843a83bb))) (q (q (w 0x21ba3d1c4f90d41 0x47c0ee89871a4e 0x7760958cd4823f 0x23fe47f89cf14f1) (w 0x23fa4c3cef70f75 0x14747e248ff9e32 0x2a1c0c98784950f 0x1a543c0cb01a2)) (q (w 0x2a1c38b819d0f96 0x1f2e0bd817701a2 0x2a1e5448c710b51 0x2ba64a18501129d) (w 0x157c19c80e30b55 0x225c4ad89071086 0x252a2afc8ef12d6 0x4dc0ae4b039752)))) (q (q (q (w 0x68455e4137965e 0x2ea66808df5157b 0x23b4632c63d11b9 0x20fc0c1886098e3) (w 0x329635d88be9927 0x334e0db81b1164d 0xa2a627c18f189d 0x2322157c203055e)) (q (w 0x35440b84b97972e 0x1ae47778ca482e3 0x60c4264ca584a6 0x20ac36082531192) (w 0x22fc0c089de99ab 0x40a66ac82b19aa 0xac45c94cfd8156 0x343604c886e9727))) (q (q (w 0x33f60bd8cfd19aa 0x22da693cd511ddd 0x3ce42954d3593a6 0x354468680fa9a97) (w 0x343666a80ab02f6 0x54c6a8cd3b0b79 0x363c29f4153814a 0x22f4251836f022e)) (q (w 0x21bc0638db5001e 0x155c0aa857d118e 0x329446b8d3b0b7a 0x235401a8c21117e) (w 0x233466a815301f6 0x124c6114d5382f6 0x234c6a9858b0b7a 0x34344268eef0d7a))))) (q (q (q (q (w 0x5ec01a8c21117e 0x308e0558cfd19aa 0xbb445c822700c1 0x1af42c58ad902c2) (w 0xe946938cd502f6 0x162e67e80eb1846 0x5ec1a18d6f00c1 0x18c69d8d269173)) (q (w 0x233445c88bf0b16 0x162e6118cfd02f6 0x18c69d81771ddd 0x3ec0528c23119a) (w 0x3354055817b0b16 0x35bc69a806a9173 0x40405288b9117e 0x2ac611858b01f6))) (q (q (w 0x1ae66a817b119a 0xd322c5c0ab0b79 0x30b407e48b985da 0x2b660bd80670b6a) (w 0x22e456c805d0b15 0x5ec35e8017028a 0x1b0403580190e0e 0x354202ec8cd19aa)) (q (w 0x6438380a501e6 0xdc02c8ccc81e7 0x56202cc0190e0e 0x3cc02c816100ba) (w 0x33540bd88cd0e0e 0x5d202ec06b0032 0x2bec45f8eef0dde 0x1ac00b8cd502f6)))) (q (q (q (w 0x1bbc0b840f380ba 0xf0a0a2ccd502f6 0x3bbc45f80ef1726 0x3cc0bd805d028a) (w 0x27542d240ef80d6 0x19c279847314d2 0x3f41898c210566 0x235c05585470762)) (q (w 0x235477788bf194a 0x23240a2884d189e 0x55c077855700ba 0x5c60bd80f319aa) (w 0xdc01a8c21082d 0x33540bd88cd02e2 0x1740a28eef117e 0x35bc1e140ef81de))) (q (q (w 0x33540bd80a301e2 0x15c61083c282e3 0x5c40778161006a 0x3cc0a28eef117e) (w 0x33540bd806b00ba 0x1f943608b9680bb 0x94c77c406b80ba 0x3ea02ec05d00d6)) (q (w 0x1ae01b852b02a6 0x94c45f81871099 0x267c02e88070d82 0x3be02e880704a6) (w 0xb1c6aa80091b21 0x22f44f78117133a 0x16fc0fb8e290f2e 0x231c46284a30cca))))))) (q (q (q (q (q (w 0xec45758537001e 0x2b4435c86bd11ae 0x23044368991145a 0x94c42680ef119a) (w 0x22dc56185d70156 0x18fc44f86391556 0x194435440f391a6 0x54e1b78c59028b)) (q (w 0x2640de8ca701f9 0x30a41898b2717de 0x8fc6578e291dce 0x22fc1d88153117a) (w 0x1ae436086bd11ae 0x227c55580ab01de 0x1f3439e88d30c7e 0x2b8c57e40f381e6))) (q (q (w 0x163435a41539992 0x20b40cd88e282e3 0x1ba43e442c791b2 0x14de7b789428763) (w 0x1a522a3c10d129d 0x210a2c5c31d176e 0x184425f45478a8e 0x1b9c3ae87b7083e)) (q (w 0xc7418d80950dc6 0x8c17080730942 0x21242a087c9086e 0x1eb439e81430282) (w 0x1cd44df86f30efa 0x4341b683570e6e 0x18bc3564023858a 0x1c14380837300e7)))) (q (q (q (w 0xff400983e70eb2 0x383417d4095842a 0xd1c002421585fa 0x3b62170c4170686) (w 0x63400342fb8d76 0x102465f441f910e 0x12fe35d8a8e8813 0x36a438e89e90fdd)) (q (w 0x36a22c6c76f143e 0x26c2317ce150342 0x12fc35185030a0e 0x2482371c591001e) (w 0x41462146e786ba 0x128c2fe86ef8a7e 0x2a646e5894311f6 0x128c37745fd8ed6))) (q (q (w 0x2a642fe826d1972 0x12fc371862f0ed6 0x372c2ab8587001e 0x5da136c5910d76) (w 0x372c0bd826d0152 0x21da136c5910d76 0x5ec6e584bf9a46 0x221a2fec26d0b22)) (q (w 0x348c443462f81a2 0x17f40d0817b0dc7 0x9b435d8dcb151e 0x6847e3426d8b22) (w 0x16446c488fa8b23 0x9b435c8591951e 0x399c42d426d8d76 0x1bbe2518be68bfb))))) (q (q (q (q (w 0x1c1641b81831285 0x3d8217dc6b905f5 0x494437475d983e 0x201e6b08da28f6f) (w 0xd840ad82e917f1 0x12c626584b085d3 0x762424c2e705a5 0x19bc2d9486f9506)) (q (w 0x22e60588afc913f 0x29543c38c070f29 0x15323bdc77b145a 0x1dec29e845908c2) (w 0x3304659454d8946 0x32dc5718e44933f 0x27566818fca9363 0x21da2a6c55d0a99))) (q (q (w 0x68c43b46df8dbe 0x14fa4f4c007110e 0x21023bdc4a30ef6 0x10f256cc8ed0672) (w 0x234c61a8afb8592 0x1e0a5c9c8ed1082 0x16a45a74b9783be 0x2f225a7c76f143e)) (q (w 0x104c697803d07a2 0x1bf2209c28b03d6 0x22a44ad46fd8946 0x2ede4eb85c09153) (w 0x2f2610386b70a22 0x4435b8bb70585 0x390c4d38da6976f 0xe1c629817b1a02)))) (q (q (q (w 0x335c0ba8d4f164e 0x1adc35c81291a12 0x2edc10181d90d76 0x335a5dbc0111792) (w 0x16a43734bc98252 0x21f25f3c745143e 0x2fe609487930c86 0x227a603c31d0755)) (q (w 0x23e440589090946 0x2ee43b88747180e 0x398a44fcacf07be 0x296c2738d590c72) (w 0x3672610c3ad0e7a 0x2ab66108aad0c72 0x2ab47cf8ac70a91 0x310c02f846d0836))) (q (q (w 0x5ec14782bb036a 0x34244f181790152 0x32cc11583df0252 0x170414585f10bee) (w 0xeac1b38b648457 0x292c3b7873d1772 0x5ec59382ff0e52 0x5d41678d090152)) (q (w 0x120c6d381db02f2 0x120e46a8603120e 0x11a414180650399 0x2d945a3814f007a) (w 0x27b459c855519e2 0x80c6848b6913c6 0xf609481790112 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1582191371073917348503010435743750),(2,1026919682631073939),(3,9799073808),(7,1753174),(8,1425454),(10,136354878382177),(15,2535548817783202240660741470543901),(16,4649849668905177246855952763819621033412083729),(17,2515246599325976023614768076292125),(22,8412728721339046895761),(25,8523229028602338467990),(30,2576034192181520780812693205929493390433706131),(33,711647913478316047),(40,128657693171867),(42,5679292590952196048860084468629521),(44,564568665895151981096003018889),(45,63173310847859545213141137),(46,100065826226209),(53,4624946511013085029141205778276488),(56,614089290961820442122248790080),(57,14020088496555383291949),(58,120410952892440),(60,1013431425616298014),(61,2028471242300489109506482273075206),(74,284361177711570094190534982157241524557111771856691234),(75,281769918545903117529011477497937288970254),(77,343040518906877851178566094303334310789267),(78,16711385116),(83,7637776292119451017247),(85,14564114486),(87,29319661214943689786515481),(96,1445724207648178236),(108,1581239),(112,9298217483321558556817),(113,58654213782778251633642296189116481565),(115,11437526291493953937430),(116,864776900160266271),(118,119307683184793),(119,12214255649),(121,123707273224246),(127,864778000075071521),(128,7969808679346279465096),(140,122407096840672632358789126),(143,118210050777247),(154,391236204690501154117192523804),(155,544759510679549847462653173900),(157,1116978477548183583),(162,14020088509751938744369),(163,981886980864598043),(165,37783211921946417352228890),(166,7674696811760307019912),(169,35062206468091268137672726),(175,15033229408),(183,716157013416132753),(184,76473561164706486102229020),(191,864778000343892001),(223,126454038667288),(228,16643981391),(229,304928893974004401313958241800725153874064),(231,1196067),(234,24830951459),(235,117655865139289),(236,1368210),(237,1400978),(238,69823878784448972960481427),(239,1859730),(240,837770698042949779),(241,14905419600110310195234),(242,1384594),(243,1417362),(244,1482898),(245,788225053284302993),(251,194620672491619),(255,10847144907794660253702),(256,102816619552880),(258,1040455771018895529),(260,100067236446375),(261,8486470650642897944723),(262,126456052383911),(263,105565264421008),(266,767611684168065468537604784168),(268,277330306866150144393750085666),(269,1916975),(270,125732122414916735919767560),(271,129205167055017),(274,1117019716349255887),(277,2810212437696095840745141111913847342096441431),(280,15637545097),(283,8523238035801190350995),(286,8670816494189987397805),(288,102266259734699),(289,1053945129088696474),(290,128655344107691),(294,824254950284402785),(297,12215115830),(299,1414190210337841178),(303,864778000343236641),(304,8486520203983835267240),(305,1058448728715903022),(307,129206173704365),(310,139103053217825),(313,777520038636113978410867761199),(314,86742825904327641916506138),(315,3288653839),(329,284361177655804617240852458975203837999482091549876258),(330,2398328957001978265617),(331,113260167520284),(332,37782916774043986778521632),(335,1040432130981044275),(339,2271877479334687806636249575604240),(343,127005338443921),(347,126035128903319903525101618),(348,871575679870109442291643645984),(351,12885426223),(352,127005874454574),(353,1117019716348928166),(355,8265006138415385100321),(356,1562782060006268954),(357,118209782145136),(361,102266796671155),(362,1117019716349010086),(363,8670987648569691291822),(365,117570471193471488694116358),(366,3615971714397513334806),(368,37887480797530382442554372996218388627),(369,127005875372207),(372,66497856896849516015362202),(373,1103511113872875695),(381,139098825392161),(385,86446239585456102966550550),(386,9298212941231439978587),(387,309514329630111447007919161370),(388,126458467852378),(389,15704752156),(391,6752224486338085789729),(392,1277980),(402,4612231004014038671389),(406,100617461899411),(408,2454386980535678538050598802243609),(411,824246153520504977),(412,29319808829438023770046493),(413,11585046203638290464813),(414,833266547921461360),(423,1116994424628682904),(430,15033172047),(433,869297543829495962),(443,1121523315976298665),(449,8670839012187654316187),(453,1139535512979595432),(460,5132014178744612506526785484234889),(462,37781108803955435071840278),(463,1008889887535603799),(472,160950341171361687690084065306),(479,97020909219052509039394848),(486,144296673199045706213600313230392679481376),(487,14794739153262386675778),(496,3579060206902842753046),(499,12027736546106405347334),(504,1040455773099507878),(505,1035946125889749142),(506,130869429999517199419834399),(512,309514329630138465305336471574),(513,1425487),(516,127008157278374),(517,128107534688406),(521,53199193180162190828830865),(523,564567458592767445992035500180),(524,864777999538323489),(526,5111746641952664444013529019047968),(527,1008886590543765535),(532,119860794867915),(533,70730241085243674009485463),(534,4611951761044053139481),(541,37783396389389902958297117),(542,12765583798204147130397),(545,13893214406),(547,130306826485965),(550,129206643695786),(551,66498631741153310279942292),(554,105562780344367),(562,240186967199484584104573526038),(572,9298167930527289598045),(573,29319845682366284872990737),(574,123159127916625),(577,22655583767124975343166355070707396738467500703782),(580,11806461178465904492561),(583,1026944424327389391),(595,277331515939561726010775109666),(600,119861331804371),(601,136355146301553),(603,40545916541359884509910191805071302792),(604,8412701696994047139994),(605,122407096840658888262115334),(606,8523382168583599734931),(607,7932964730795164147776),(610,1544767111539646486),(611,37887480728195765903539943364824760456),(612,10884029392041627942946),(614,343040519292256015769087881096148284522643),(615,1103511116020621519),(617,16913358994),(619,8412728729038447386839),(622,711654510548230177),(624,436943330768311068062866956005191537016864),(629,128655344132262),(632,68916704763853643288092819),(638,122408203798455938494070850),(648,1117019716348993711),(649,2434136767347830231678982132613144),(654,123709487775768),(659,1860019635412680746),(660,8671010157221442347178),(661,1026944424662892697),(663,75263048690874751508447377),(664,120960977551507),(665,1008925627905581208),(666,4612231016111217008728),(667,8265123215508995792923),(669,1135036313881641003),(675,9150566931048664883227),(678,4612122917624928198735),(679,8117553796213210980506),(687,41210611604508805926315721856813498400),(692,10671538203),(693,16617317571321613030285861654378921990),(695,86742604520875811462660118),(698,37783396371375504717447200),(700,458065623187141105205698052118),(704,1026942225773822109),(705,1139539913039519898),(708,2213875031462281166870),(709,36574286156377732552253472),(710,71284395073523871631588048679280517142),(712,1008911880117485601),(713,1139536064882999453),(715,1135030266232520905),(716,26599578080275080573018134),(723,240188176272914188368324329497),(729,4464634531228745654297),(731,123705729720474),(733,1121523315976560841),(736,1917155),(737,1884387),(738,3579064710499651502097),(740,4464503917492159569945),(749,9298140883638609731611),(751,1666395640714379335),(754,116010826260627),(761,1040455769877454919),(762,1044962121573064870),(765,65288783368158364753363089),(766,8264852999535111446558),(767,475423383278404302773246763041),(768,106390084321065885076029457),(769,9150517408498885935224),(770,1035907086716248113),(772,20771215915288153484462606280588328994),(773,1117019716348870822),(779,126456052441258),(780,130305752514731),(788,123615100291544634567647238),(789,9298217483321558614223),(791,1008924524702523488),(792,14905473674646081077292),(793,194071587733554),(795,138554371571884),(810,7121289988699447361689),(812,7708107968795989421022639869624376),(813,11806479223652350337056),(814,1058466873409659027),(815,846779546430816403),(817,7084391984856363180065),(824,127005942538415),(830,224307486441571),(832,138555110105300),(833,138555110105268),(834,136355885252788),(835,138554908508340),(837,1135036313881780394),(838,1117010917974270098),(840,50478224155869445255217178),(846,37783101264017565484982304),(847,75264155684704447117074579),(850,117570471175457090184601610),(855,1414224295198343194),(857,16443482301),(866,14351864145614343323654),(867,126458200187082),(868,14499438098204019736582),(869,14315123789751604543522),(870,14942159955973048975366),(871,15089733908562725388294),(872,15089887040847405711394),(873,4612231007312640450585),(874,3449143),(875,103371201177208931308200006),(876,1414215499172503607),(877,3547451),(878,37782916774058281973399612),(879,864776900160790561),(880,9298167906338033598497),(881,8265109706913365598304),(882,1008911880117420065),(883,15034073184),(884,1445688469694636058),(885,3514649),(886,3547417),(887,3394610785512998518806),(888,3416349),(889,3514653),(890,3547421),(891,3121439),(894,12618009845614806229017),(895,3547423),(896,14499591230488700059682),(897,1008927826459050128),(898,8265123215508592926751),(899,1026944424931295389),(900,3187043),(901,1013428126947156118),(902,3186983),(905,720663362091032723),(906,1067478470241149130),(907,118208171532312),(908,213862125977699),(909,1010270902270517678032560750642),(910,1540281106246066198),(911,68915745429563624255717533),(912,503638508511075218679651362702857299361826),(913,1445687919737495574),(915,10588683330128273858582),(917,3547447),(918,15704997946),(920,4685689757393953241241532473016346),(921,2810171),(924,13872496542762679066649),(925,1196099),(929,105565398114368),(931,3547457),(932,14647165200672710262850),(933,547232368480420023590592848008),(934,104878779373510317423648799),(935,123707608785053),(936,14942313105852063088706),(937,10604396574),(938,15052993570294320398402),(939,15436234854),(941,27506309415048039130251290),(942,76472638710391065552306209),(943,1196144),(944,2150178081740865013046400839434271),(945,3383631),(946,1031447472856350753),(947,10552217703737335218207),(948,8523364152535823220838),(950,29319845736440270485192726),(951,3514711),(953,127005875363883),(954,3732416480631746550397719739105311),(955,262466865186225991416331452422),(956,1139539913509396685),(957,29319845736440270485577754),(958,3514715),(961,8670987648019868377263),(962,10470178844),(966,123707272953910),(967,106393220434204796455190560),(969,15704670314),(970,1540281106246066246),(973,136355147202680),(974,32040297801453765893636102),(975,1059731987518848873676346228762),(976,1040455771220271273),(977,1121530463204606041),(978,837770698043023529),(979,1917102),(980,103916131229862),(981,3416435),(982,3449203),(983,37781330205429911982964758),(986,86441553675610017862246425),(987,986388384489627702),(988,65289705903524282327285908),(989,11585118278274758623261),(991,37783396411920545747304477),(992,36574286124867380446691360),(993,29621708116834920073412634),(994,123705729720470),(996,11806208973589243494429),(997,7932964739041500602401),(999,37783211921949166198521888),(1000,8043645194137707954209),(1004,7600923336368410181665),(1005,711652313672458273),(1006,8412584596254762442899),(1007,94905288935630121780789279),(1008,129207985717422),(1009,100616052662425),(1014,15705358442),(1023,37783396384898398629863446),(1025,7932802596806370533400),(1026,111611974123661),(1027,1049464069583921324),(1032,1917158),(1043,1950094376806252576),(1044,1013410532143898771),(1050,1932094823784398922),(1060,103916332564659),(1061,869298644481982494),(1066,623984046342550349375679430734),(1076,64383048328715367900954771),(1077,972895731307503763),(1079,842264950277922969),(1081,837768498281513018),(1083,12886097984),(1084,4612231004015582208029),(1086,13825622094),(1087,9150404801458388541468),(1088,963869287847886934),(1090,981883686357368922),(1091,15033581664),(1092,8043618171438351753274),(1094,277331515939597768003812868140),(1096,29319808829440772280672285),(1098,68917073721254765286047891),(1100,123617277192009961460531234),(1102,1135006073687965820),(1103,23021416398906859858795330178229540305480615985174),(1104,1040449725315375251),(1105,10201194520),(1107,11584825526706189361181),(1108,9298276029017134923869),(1109,102816485294234),(1110,37783396371375504784556064),(1111,940940819941210074808477777952),(1112,12214460470),(1113,106115086680118),(1114,87421443293329),(1115,13825916982),(1116,11437373171306854801433),(1117,15200680102428179562528),(1122,1666395639909113906),(1135,9150593984536695742522),(1140,864778000343506977),(1147,2150178081741049480487137934950431),(1151,1040449724308774976),(1152,8486367044206531452959),(1166,856730677555863171586124382286),(1171,15436726385),(1176,8043744286519219970071),(1177,1884366),(1178,203424282624101),(1180,8265069192108837552161),(1183,623996741207381471445099364500),(1184,9298122867041077305433),(1188,4543799549295761414899856572866592),(1211,106690950599804599530684447),(1219,37782326473739374294351901),(1220,125359158403281),(1221,13893189833),(1222,1884334),(1223,1425511),(1224,3383583),(1225,309512515282083774287235506198),(1226,623992811276126011666770133146),(1227,9150621011629736509529),(1228,9150593972441799458873),(1229,1117015863091658841),(1230,10551947470165694996502),(1231,96217939026073),(1232,1589806406348177440),(1233,1292568830941724704),(1234,3449209),(1235,36574175444400737622622240),(1236,8264979067335235330075),(1237,1040450275608486038),(1238,1026940026482163865),(1239,26599578134303431016497166),(1240,29622040279825436851494950),(1241,36574286124865180886564896),(1242,710606902247952746125117874198),(1243,188030850195478),(1244,8486484160886587252763),(1245,2892063),(1246,1697889498870243350),(1247,3383611),(1248,2892091),(1249,1035907085978312785),(1250,711647912471961630),(1251,1666400589724794962),(1252,1058466873409683663),(1253,76472970792323388858949779),(1254,14020088496554242416693),(1255,1040456872678252694),(1256,1026940026280861894),(1257,1026937277300465809),(1258,309521583221999196218746953783),(1259,129205167055014),(1260,968380033428332691),(1261,981870488190722141),(1262,824246703410593939),(1263,12214255646),(1264,864776897878794299),(1265,10738720915),(1266,8670739917045080899614),(1267,128655813443690),(1268,1008911879446331425),(1269,1884267),(1271,10551947470165694996494),(1272,1116998272986374290),(1273,102816485187731),(1274,1008911880251637793),(1275,123708951281809),(1276,123705729663121),(1277,118209782210714),(1278,11437526296992653131814),(1279,11806479192865622130736),(1280,76169411027718040785748122),(1281,118211527385238),(1282,10551974489564368805902),(1283,2629947),(1284,309514328670813196232205615135),(1285,8301998709604642709656),(1286,8633945479504779223065),(1287,1044962122311065775),(1288,19647258394216945615552526),(1289,16644915320),(1290,1139513522008596634),(1291,968361891486449817),(1292,118208238706841),(1293,7890565457472423925014783756255249),(1294,11437373169657520209951),(1295,3514721),(1296,11843354684208932642848),(1297,1445708812874547232),(1298,1400651923061030938),(1299,3121473),(1300,1135036313882042570),(1301,1040432681274695703),(1302,3383643),(1303,106390084357094681826557981),(1304,2842939),(1305,3416379),(1306,2580767),(1307,37783211917454912755327005),(1308,8265136760946588352608),(1309,29319845686888028388589600),(1310,16912629884),(1311,837756952402681914),(1312,33853022344527157685223464),(1313,8412728729038447321295),(1314,1040449725382910154),(1315,986394433817034909),(1316,116561924391058),(1317,3383607),(1318,37781108803955435071840270),(1319,2629943),(1320,19647073926779507122053142),(1321,26297162157928486757777430),(1322,3449175),(1323,1292580927314640918),(1324,26599578080260235488083990),(1325,3383639),(1326,8597119600882812846255),(1327,2547999),(1328,86748064946293707244830742),(1329,1040432131183337622),(1330,1139536064883155144),(1331,1396148323769171990),(1332,9150593984536427307062),(1333,12654903332112488210463),(1334,3416445),(1335,3514655),(1336,2434136759790973803798492227059736),(1337,14315123807345938333762),(1338,13825720350),(1339,113262583488576),(1340,13825998912),(1341,4280040989702083723286),(1342,990912324880752787),(1343,136354542354552),(1344,124807187751082),(1345,842261101920067731),(1346,1139516821147631770),(1347,3549661868815204458824508392079386),(1348,29319845722916825407553568),(1349,1058469621383405766),(1350,13825671192),(1351,1008911879848075288),(1352,9150296712870456139806),(1353,18136064257745605194104854),(1354,1414163272303042586),(1355,986406526632845459),(1356,3416411),(1357,2842967),(1358,7674741838960152158348),(1359,1558296054712688666),(1360,15704768542),(1361,127005875364010),(1362,1139531116342124698),(1363,1134992872366907451),(1364,8486340029205837258813),(1365,15704965174),(1367,19647110820264355939139598),(1368,1117019716349272262),(1369,126456119107681),(1370,8265123215508995563547),(1371,972895731307700371),(1372,118211795427475),(1373,1917031),(1374,1008889885924794401),(1375,842274297670213779),(1376,8523404687681785553040),(1377,15436529718),(1378,128657894260832),(1379,1135030266030686301),(1380,792357794553666578273781809182),(1381,138554371612844),(1382,1117021365952241871),(1383,128657491878086),(1384,3383667),(1385,3039553),(1386,986375740105891990),(1387,968376734893449369),(1388,460560846853634004508767567904),(1389,1053962723422486682),(1390,1711436585998450748),(1391,11806208971939439173661),(1392,94018915770523),(1393,3039543),(1394,13893156945),(1395,102816753819802),(1396,9150593986729276547159),(1397,127008090284239),(1398,117269494288334069109948482),(1399,1135043456143368222),(1400,55616786528941771532173456),(1401,1666400589724663858),(1402,11812519982),(1403,1008926723725811808),(1404,571996609764109550677863374870),(1405,240187873709296282649447604250),(1406,1396148323836420118),(1407,1116976274834137143),(1408,19647258443765338347929626),(1409,15705260122),(1410,7932820615057198219288),(1411,129207314800838),(1412,11744403495),(1413,129205167063215),(1414,2213875032013177929754),(1415,7084369466306188484638),(1416,1666385743700254775),(1417,9335079442422691348680),(1418,990912328639144083),(1419,708167596012793995239099334743),(1420,12685009069),(1421,11745444009),(1422,1013416029702013078),(1423,1135043459364593742),(1424,1058466323049865370),(1425,93468152569905),(1426,65289410557456870878118033),(1427,1116998272919207993),(1428,68917073721256414755258518),(1429,1013428127551529110),(1430,127008023109834),(1431,8117414157133615882380),(1432,1058469622188785869),(1433,7084252354570109820987),(1434,56826413324833400558870668),(1435,118211594494102),(1436,120410617782426),(1437,7637875372410832879761),(1438,1026944424662982860),(1439,118208238706835),(1440,1026944424931451080),(1441,1058472368820109487),(1442,114859759342597481028821024),(1443,123709890486426),(1444,810742502202261534),(1445,129207314800841),(1446,8043645193034236928064),(1447,71284395073523871926641378266458808352),(1448,1058466322915647686),(1449,16643981359),(1450,52174349017583590204059190791487496238),(1451,15235342503),(1452,129207784521874),(1453,1292583126337929242),(1454,1121520016703504534),(1455,4746648415922599919730864003055761),(1456,16926990841650492131688462),(1457,11806479192865420607517),(1458,986391685037965471),(1459,37782510927659966390312985),(1461,9150449851753615007760),(1462,103371201042062459512487958),(1463,27808651491856696322809878),(1464,176479401689170),(1465,27506309415035391927640086),(1466,4612172457219889520669),(1467,106113543618705),(1468,87421711704209),(1469,68916704768358342830153928),(1470,1040449725517127830),(1471,12765709902292852490266),(1472,35062206468091818094813210),(1473,67706967192906584519057504),(1474,120407261962397),(1475,26296202859679909463449626),(1476,29319698112917294823981078),(1477,26599578080272879938953242),(1478,12987052816778052313120),(1479,14352044313792586801162),(1480,15975443353523980795952),(1481,3894683212607615563933250237382682),(1482,71032804631086303169601739),(1483,8670951612624504479890),(1484,4612122915974116933661),(1485,113813010128967),(1486,124806851977367),(1487,29319845736435318991872026),(1488,63145347823020697107979014712485896223),(1489,10551929453568162258970),(1490,542278793642921171429886263318),(1491,9150593953747551846433),(1492,67706930258886040453578785),(1493,15369683150),(1494,1687659),(1495,117269494144196338226946082),(1496,7708187196958688130282974519984208),(1497,819738702582046743),(1498,8707921672962785788108),(1499,76473081450260485251522606),(1501,869297544366366874),(1502,16644882552),(1503,702645114417717281),(1504,810742502202245148),(1505,7084270387666558828608),(1506,4543789635498434097596882393235481),(1507,10551893412126692425745),(1508,103366643671187),(1509,1040428282691272873),(1510,4543799548086983461989387053228064),(1511,1116992773347090489),(1512,7121285486749087408281),(1513,8486484144393913065499),(1514,7121294495598012334134),(1515,11806208974138261200928),(1516,66498447071048940483936400),(1517,75264229494205337832972438),(1518,1414215499172503594),(1519,29319808824933322819051542),(1520,16912449583),(1521,9298217483321558556876),(1522,12618505302596712546326),(1523,11843818614893935525920),(1524,1013393482733314071),(1525,114860719424487787185266717),(1526,113259362132049),(1527,1058448728716075162),(1528,123709487833241),(1529,2398324453952106733582),(1530,15237942961063468875798),(1531,269902967976462551764787347462),(1532,1053955575053017243),(1533,37782510941183411803652118),(1534,12765709898993713274909),(1535,3039579),(1536,129204361732241),(1537,118208171548817),(1538,309514329630138468605683433504),(1539,11806461178467179749408),(1540,127008760471591),(1541,972895731106177177),(1542,1040445877025063113),(1543,11806461196059701379097),(1544,4612231016111217016920),(1545,1121523315976626377),(1546,29319808829436374502596625),(1547,1044962121573015718),(1548,11812593810),(1549,222108463186019),(1550,1058449279075868826),(1551,1139534415481421978),(1552,318541518162692394696279579037572241031190),(1554,14905428604010761609222),(1555,127008761258150),(1557,29319845686869884500394006),(1559,63475173277808086433841299),(1560,990912328907784394),(1561,101167352111263),(1562,864793393506418749),(1563,1860102650487038022),(1564,869295894763380881),(1565,106114617491601),(1566,1040451375187288265),(1567,995411526864330902),(1568,262473513392659557448776220682),(1569,87421711761553),(1570,8523422703179605336209),(1571,37782916796570231252451357),(1572,8560329705972183711912),(1573,837770147146154130),(1574,1121521666105204940),(1576,1121521666105114777),(1578,11806479192865622130720),(1579,990912328638898323),(1580,11806479192865622065184),(1581,14462706746241732370438),(1582,846779546498138282),(1583,262473514573395310948597170186),(1584,842273746773524627),(1585,9150512885652569923662),(1586,113262180835386),(1587,14020088505352482938909),(1588,8486367051903113371681),(1589,10671538209),(1590,130306826453197),(1591,8412701700842472407194),(1592,13825949754),(1593,123616834470152191827386402),(1594,129207314809039),(1595,711654512695975969),(1596,56221802868091243956281433),(1597,1044962122311327951),(1598,11437508292489815449622),(1599,100617059377297),(1600,10551929453568162258958),(1601,13892198475),(1602,1026942225639629000),(1603,19647258430245742634549270),(1604,129206509478033),(1605,1058460275534569670),(1606,86441553801713007995387935),(1607,9335079442422691332250),(1608,12987052816778589241376),(1609,8633787881006215995425),(1610,69823878784448976383066262),(1611,990912328840200339),(1612,990912325082046547),(1613,623996741318188052621787824276),(1614,69823509840560302735933586),(1615,75263602025642968384438417),(1616,1121523865061097589),(1617,15704342607),(1619,1466519),(1620,1026941125456904346),(1621,1121496924475826326),(1622,136354945843346),(1623,96722736381154319414001696),(1624,1040432681274695830),(1625,1433746),(1626,1040455772025569454),(1627,1396148323836420134),(1629,11806208973588706598929),(1630,968376734960574611),(1632,87421711753363),(1633,1040455773166624934),(1634,8523413693780991590574),(1635,1058470171944542378),(1636,13651113082135461191735),(1637,129204025663563),(1639,125908511481958),(1640,1445686270402904102),(1641,9150598470542459920441),(1643,846779544954421395),(1644,116009148301459),(1645,120410684514451),(1646,14462706763836066160646),(1647,12349530278),(1648,10603585566),(1649,1884207),(1650,129207784546474),(1651,12617969311018801094687),(1652,1058466322848080019),(1653,837756402579406875),(1654,12987070831177165439005),(1655,26296202859679909463449614),(1657,986376289995923603),(1658,12654858277971051143182),(1659,1884306),(1660,56826413423925238221193367),(1661,8412526042313250930856),(1663,6899870500373311791134),(1664,864790096045736000),(1666,37783396497494438440304690),(1667,102815008735379),(1668,102815008759955),(1669,15705350257),(1671,824250002012627091),(1672,102816753819818),(1673,101716571013289),(1674,1139513522277163178),(1675,102266326851750),(1676,102816082665626),(1677,1687599),(1678,1135026963334570077),(1679,1008893738108059706),(1680,123705729687702),(1681,968361891486474387),(1682,106115355115578),(1684,11585118260681968443421),(1685,102815008776304),(1686,1134986279055695888),(1688,1058470170803527855),(1689,127008962691278),(1691,9298140900131283918875),(1692,106115086909494),(1693,1026944424327389329),(1694,12987016787981905813536),(1695,66498631664601462463430801),(1696,65289410719586457463455889),(1697,990912328639144093),(1698,136355079987368),(1699,9298140884736309698590),(1700,1058470171273437386),(1701,564568667998080806049184645265),(1702,123708951314577),(1703,1117015867252736089),(1706,1558295504688332826),(1707,67707742032707874103959633),(1709,837770698043064486),(1710,114910240571529),(1711,7121294485151041167390),(1714,102815545680022),(1715,102815545680027),(1716,103366643630231),(1717,9298167934925336166493),(1718,109412682432649),(1720,91267048939569),(1721,29319845686888028321480733),(1722,36574286124867380379582496),(1723,1121516168412782793),(1724,7896075758342134489233),(1725,120410617364573),(1726,1058471271456170138),(1727,56825306493165181198278796),(1728,9298140877039728304144),(1729,69823362217046124644319377),(1730,824246703410618515),(1731,515045625596097268704669745178),(1733,9298217483321558556819),(1734,869293696008462448),(1737,1040433780853498025),(1738,8707921672960638042284),(1739,12349530258),(1740,100617059295383),(1741,9150449853955188408377),(1742,1134992875521056829),(1743,8523422706478744264861),(1744,1135036313881641130),(1745,1026919682832433320),(1746,1026926829993599151),(1747,1116991675178483832),(1749,26297162157928485549760526),(1750,981870488190181403),(1751,12952928352),(1752,8486511167094544711713),(1753,68915893012529460567990440),(1754,103366643605651),(1755,9150625516330956480680),(1756,12618117935304398225478),(1757,8412728729038313152669),(1758,9298276004824792498293),(1759,124806650757288),(1760,1026919682631073959),(1761,138546586230896),(1762,8043627195683057156252),(1764,8412710711340798935190),(1765,1008911880251703329),(1766,846779546699481258),(1767,309520072249192106574746091552),(1768,1135036313881682090),(1769,37782289463144991374442527),(1770,8486367051903851569185),(1771,1040432681274720431),(1772,950361788238839958),(1773,1040437628540108969),(1774,8671010152272834715817),(1775,8375664084311025746090),(1776,1139513522210095258),(1777,118210453299353),(1778,810742502202212376),(1779,1053941280395296874),(1780,846779546028318867),(1781,1026919682631098536),(1782,927840490828922958),(1783,27808651527870649867649046),(1784,96768767647783),(1786,1008905284121591904),(1787,702641815883096097),(1788,138554170458236),(1789,7600923335263932358715),(1790,1008893188151312417),(1791,12987052816778924785689),(1792,1035926881885814886),(1793,16443515092),(1794,11437373169657520111647),(1796,96722588789153246367678496),(1797,2398346975798534291481),(1799,118208976855191),(1800,129665559276916373820473366),(1801,1396207697665654839),(1803,8486213926217247629345),(1804,29319808829440770737152022),(1805,118761685672083),(1806,206716307021912),(1807,103366643867802),(1808,240186664156269352916145717279),(1809,122408351372412926619615298),(1810,74054565611136138632970388),(1811,810742502202146832),(1812,1135036313881764015),(1813,1134968685258842203),(1814,66498483964537087903039633),(1815,76472675473257231524511897),(1816,986401578629161038),(1817,123315045737123898500644930),(1818,1917007),(1819,113643491624268673533354039),(1820,56826413324833400894414988),(1821,9150512907648506642489),(1822,123617129618052973334986786),(1823,74960116241692341310070841),(1825,98967590600816),(1826,13651032017342168522807),(1827,13651612981694099316791),(1828,37783396389387154447810586),(1829,9298212975316300472413),(1830,5111711971772808855189187672096916),(1831,100615985512595),(1832,864777999672418337),(1833,1026919682966642856),(1834,6862891410292029530143),(1835,963853890657984601),(1836,10551974491763392094230),(1837,711654512695713825),(1838,1008893188419747873),(1839,1196079),(1840,864774698855833633),(1841,1008923974476628057),(1843,711654513232846881),(1844,9150422813660022513722),(1845,15436873824),(1846,1134992875521319005),(1847,113648325319798657569914936),(1848,8634085138376321482785),(1849,702645112270495777),(1850,1425521),(1851,869293695673106552),(1853,124808999657623),(1854,8043649714780571410522),(1855,12765561280206010277919),(1856,66498041368780108440174737),(1857,15436333086),(1858,10604044318),(1860,1008911879848984609),(1861,108861315620945),(1862,7896044216647773003834),(1863,7895909108658951888924),(1864,118209782218911),(1865,100616790859927),(1866,14362042451),(1867,55616380669045303061651592),(1868,12987070831177367224352),(1869,128658297012282),(1870,8264852999535111446559),(1871,945838393240854617),(1872,15436562490),(1873,74961665921321318558793817),(1874,8265082711157144895632),(1875,1117015867252408409),(1876,981871590654828571),(1877,968376736571383955),(1878,15033172015),(1879,12987016787981636984849),(1880,1917157),(1881,675606471069343827),(1882,96723363592960381469196320),(1883,27808651527885493341773846),(1884,7084391984306607366177),(1885,8043645194133748531233),(1887,864778000343957537),(1889,8634085138375918829601),(1890,128656686448704),(1891,128657491869786),(1892,8265123235304366096417),(1893,3579082724898160984081),(1894,1917134),(1895,864759855448563771),(1896,1878033483897847834),(1897,981897974974726225),(1898,7600923336367873310753),(1899,127008962429102),(1900,1008911880251736097),(1901,128657894522976),(1902,65289927079803932852248712),(1903,96723215973969593341706272),(1904,106392556360412147690963023),(1905,9298023790048297885727),(1907,124807120396443),(1908,136355147006072),(1909,1008892085954682913),(1910,9150593972440189042721),(1912,138554170261628),(1914,11812552750),(1917,71032435529555147406688412),(1918,8523382168583667310797),(1919,9187519005580034957516),(1920,127005875372078),(1921,19647221500728248306376718),(1922,10551803340134145040398),(1923,837770147884556457),(1924,9298167939323516395550),(1925,1687726),(1926,869282149592932502),(1927,124808530092199),(1929,1058466323519627465),(1930,1062978719843836079),(1931,8634062628076712550547),(1932,968379483672469568),(1933,215419400557778545337688121373),(1934,26296313544650700127199258),(1935,1400667868462891030),(1936,7674696810111240904840),(1937,9187505471138766872729),(1938,102262098026547),(1939,11409866798),(1940,7084369463005371957271),(1941,8043645194136902647841),(1942,129205166981166),(1945,1292566082363932698),(1946,2398324453952576544793),(1947,96722736381093845670412320),(1948,8301958157414907936913),(1949,106115422871725),(1951,12987016787981905428497),(1952,12765583798203610259485),(1954,123314123386405015691821122),(1955,1058448728514576535),(1956,117269494288329120636485649),(1957,1026942225639669967),(1958,11806208973589243486237),(1959,1013426478417846350),(1960,68915671633577930871070874),(1961,12618009843414642122777),(1962,5111476741704180820285379183902749),(1963,102814874558576),(1964,5111627763134643937737742280294422),(1965,708160040004947883829362425878),(1966,309514329630048393312789061646),(1967,12987052816778924843040),(1969,869298093518168209),(1970,16980418656),(1971,11843354666614263267366),(1973,11745411121),(1974,299616551934913580619228512281),(1976,12765561280206345822237),(1977,916151800548384049512738865168),(1978,12987485177736650776608),(1979,29319845736435318991872029),(1981,102815948218414),(1982,41875103907943642026640147687741325342),(1983,129204428857517),(1984,9150449851754554531870),(1985,1116998272918880313),(1986,96718677800160054364004384),(1987,864777999537807390),(1988,64986551913254707258335368),(1989,564565645203929936007949082760),(1990,9298140911124588765262),(1991,927828392173494287),(1992,64987511238522682488291475),(1993,1135009371148263485),(1994,4462669911486872350414054800654482),(1995,262473514573408822846990909450),(1996,8265006136765312401441),(1997,986393882181984320),(1998,15705047104),(1999,986402130733817920),(2000,27506272463000450896314394),(2001,105563854987328),(2002,1040432130981806131),(2003,15436611648),(2004,12953026672),(2005,138553901154417),(2006,16913318012),(2007,15436767387),(2008,36573400654127493898756127),(2009,1121514518809354390),(2010,8276094665860160089353458796740640),(2011,64475265903537215234865257122017591328),(2012,52174349017582079009859655311515041832),(2015,16644685944),(2017,27808651554922486080708630),(2020,4543710409148386094868209466605594),(2021,111830250545357214578073655),(2022,8412701703041361092755),(2024,12765556771658043711519),(2025,1425515),(2027,7859263322892843270280),(2028,128658297323616)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2505101 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2c0c31c8e1912ad 0xbcc35084f9179a 0x1af4500809d15ce 0x1fcc1528e4280cb) (w 0x1940d383850e3e 0x5ec1b386bd1842 0x4a410182831792 0x329c01e83651f3a)) (q (w 0x34244f181790152 0x32cc2f583df0252 0x80c0fc83df0906 0x1a744ab403d8456) (w 0x2562032c63912fe 0x398c4c1881d16ce 0x18e4528881a829f 0x274054814f00ca))) (q (q (w 0x94c2ab83670d86 0x15dc7e6817902f6 0x3e7c66d8b1516ca 0x4a468489e3059e) (w 0x10441ee8cb3159e 0x11bc22185d1100e 0x8ac0fc803d0bde 0x4a4455403d8b82)) (q (w 0x87c6e88cb31b7e 0xf601e823f1616 0x2a8c749823703b5 0x53e2e082c2813b) (w 0x227c39e8c071f3d 0x335c17f83671496 0x2c9c0a781f904a6 0x278c0bd86891a12)))) (q (q (q (w 0x4a40bc8f470152 0x32cc04e800f007a 0x4a41dc8cd6807b 0xf601e8cb313c6) (w 0x5d41c18bf902e9 0x2765db803d0782 0xa2c6b28bc901b5 0x6bc437414f81b2)) (q (w 0x53e145814f0457 0x347444285a71bc9 0x2f540bd81b317da 0x5d476d838106fa) (w 0x36c0948f17029e 0x3594101822b1416 0xf406c800f0516 0x2765db809d1616))) (q (q (w 0xf0a06dc6391bcd 0xa5a0a7c0d91b9a 0x8ae77883050ace 0x2652141cb0b1d99) (w 0xa5e76289d71ace 0x3b1a182c1291965 0x29b456e822b0856 0x3ba477883ad0e7e)) (q (w 0xa0c147829717de 0x5e41b3838505ce 0xf4182817502f6 0x368c5e288168457) (w 0xa0e6808dbd1b4e 0x694141821f1d99 0x5ec11583a30e9e 0xf41b3830502ea))))) (q (q (q (q (w 0x275c5e481d88457 0xa0c01e8ecc8507 0x2765db809d0456 0x87c6e083051155) (w 0x34cc766823f13ae 0x8ae0088bb7007a 0xabc1448ae10825 0x47465942838562)) (q (w 0x3e4c5998908852f 0xe0e2b38a9e860b 0x3d921dcc64312c9 0x288460343c18b3a) (w 0xdb40b889708823 0x17541ea836706de 0x283c4b041718ba6 0x173c31f863b0022))) (q (q (w 0x3802209c9690ba2 0x120e507842b8c76 0x16222a4c63b12d1 0x3c544738171022e) (w 0x2f44a385d30b9e 0x7bc0fa81f31102 0x169e31c89688b13 0x340463d85891d61)) (q (w 0x23340f981f503de 0x17442f881f90826 0x45c58645898b9e 0x173c78a88e702e2) (w 0x38fa2eac9470ba6 0x7cc0f781f50d7a 0x25842c48ed68bef 0x16262098bab0a92)))) (q (q (q (w 0x3b5c49285d50771 0x16242a48961199e 0x7d40f78d010bee 0xee620988cd03e6) (w 0x173c2a485f112c1 0xee40fc85898ba2 0x175628f8c0a8773 0x7cc0fa87cb1a01)) (q (w 0x17442a489611892 0x21740f784130b9e 0x5c4586471f8772 0x2740ba88e7020a) (w 0x34042fb817b0e3e 0x233435e81f303ea 0x16240fc83b910ba 0x15244b08c4904e2))) (q (q (w 0x7bc20985cf0ba2 0x32dc5278c068e3f 0x2740b8c8e702e2 0x7d468085f7119a) (w 0x217435e896d03e6 0x9c42c481f90772 0x17442a489611892 0x1c7c0f784130b9e)) (q (w 0x27408f8170813b 0x25840fc8c490e3e 0xee442e85490b12 0x23342fb86bd12da) (w 0x34042e885cf0826 0x2760f981f503de 0x25920b8c57d1a85 0x18f431c892517c6)))))) (q (q (q (q (q (w 0xee61ec85cf12d2 0x120a04ec09d0782 0x7cc0f785cf03ea 0x269a1e0c9690ba2) (w 0x2492209c31d0a02 0x18ec66784838c7a 0x25b22a4c93712d2 0x7bc68084130d6e)) (q (w 0x2744a981f303ea 0x267c41d458992d2 0x16240cd87651752 0x7bc68083c1119a) (w 0x2744a981f303ea 0xf064b48e750a92 0x7d40f7842b12d1 0xa5c0bc442b83e6))) (q (q (w 0x2a405e883b10ba 0x22042518a53130e 0x251c492855d199e 0x233416283b90c7a) (w 0x7e41ef87e1141e 0x17442e785f10bde 0x239c4b4809d12a6 0x7cc0f783c1113a)) (q (w 0x342c21585d703ea 0x3c54685409d92d2 0x2744b485d30b9e 0x1aec04ec9691cea) (w 0xee635f809c852f 0xf6c1ea8c7b04c1 0x7d40f785cf0ba2 0xf047518c108783)))) (q (q (q (w 0x173c5f189470aba 0x25a444e859d07b2 0x25940f781f503e6 0xa5c1dc896d0b4e) (w 0x2720f7c9690906 0x2760f789530d82 0x420f7ce51110d 0x1af44c041f399c2)) (q (w 0x267408b8b5a83eb 0xee66598010852f 0xf0624981c70b79 0x23621eac18f1209) (w 0x3972182c3051f26 0xc244a643d997b2 0xf660bd83d88613 0xf6e3f88d810b55))) (q (q (w 0x1d4a215ca6b09c9 0x6244094483883e 0x1ae4269454990b2 0x169e0448cb28b13) (w 0x1d7c2e7c6390f25 0x174e78382ba8ba3 0x169c00880891cbd 0x17de4c787568b4f)) (q (w 0x274276851913a1 0x169e2d384ee89db 0x1c7e1eb84251861 0x24544478e4b0799) (w 0x2741ee474f9296 0x1d9604e89d087bb 0x2ca23e5c09d1359 0x27453247e1813a))))) (q (q (q (q (w 0x13c604e84f08fe7 0x2cf2247c09d091d 0x2745bd4807813a 0x14ae04e852a902f) (w 0x3132002c09d0009 0x2744c4483b813a 0x160604e858090bb 0x164a437c09d18a1)) (q (w 0x2744e74593813a 0x227e04e8c6e9103 0x2c4a466c09d1951 0x27464748e7813a) (w 0x24de04e8c94924b 0x290a4a3c09d1a75 0x2746424953813a 0x259604e8cfa92c3))) (q (q (w 0x36ca4b4c09d1b49 0x2746e4496d813a 0x262604e8dea92e3 0x225225cc09d0971) (w 0x2745ca4895813a 0x26b604e8b40932b 0x1c1a4e7c09d1b75 0x2747914707813a)) (q (w 0x131e04e84c693a3 0x272a4ebc09d1b45 0x2747a549cb813a 0xb604e802c93db) (w 0x105a500c09d1ca5 0x2744e94417813a 0x282e04e8b5e93a7 0x3d42510c09d1b81)))) (q (q (q (w 0x27438a4a43813a 0x294604e8c448e2b 0x1f72532c09d1af9 0x2747e647dd813a) (w 0x2ab604e8d9e94d7 0x772589c09d1dfd 0x2741cc41dd813a 0x2ca604e8d4a8733)) (q (w 0x1aa02cc09d00b1 0x2747c5406b813a 0xb8604e82e09667 0x39a04ec09d09ad) (w 0x18e44ac40e78162 0x196434a44d792ae 0x214459ec7bd0cb3 0x30741b18ad106ce))) (q (q (w 0x38a42df8ee70cca 0x2a8433786a3047e 0x1d04431863f0022 0xdbc0a243638fa6) (w 0x1d0435188511592 0x1b040a2c84f0fa6 0x218c33784a306c6 0x33fc28f87da86c7)) (q (w 0x21440a28caf15d6 0x208c1b188570d82 0x1a8c29c85671e12 0x217c5508a750cde) (w 0x218c31f80110c76 0x14c43a941458e82 0x155c0a28859084e 0xea0a2caa114ea))))))) (q (q (q (q (q (q (w 0xf0c0ad84530562 0x4141b3809902ae 0x8ec1ad83550ea6 0xea1b1c1bb0466) (w 0x28c0ab815b08a6 0xac41548b491abe 0x357a29cc1bb055a 0x32ca3e9c3c31796)) (q (w 0x2b260518af1010a 0xac415485391692 0x1f4e0dd87d3055a 0x14a62138529160d) (w 0x2d064288f870759 0x26da5adccff1cb5 0x271a5afc90d017a 0x56a4e3c3c90796))) (q (q (w 0x31625b2c581024a 0x2d9e1b78c5516aa 0x2c461e483cb1621 0x2da61e483c71fa1) (w 0x227c31281050d5d 0x18fc45246af884e 0xf146dc489f922e 0x1adc7144b7b8792)) (q (w 0x245c31d8912972b 0x2c463d88b109753 0x24345af8a9b1aa9 0x4bc4508853121e) (w 0x18f448583c70252 0x19ac15e8bef020a 0xf241e587b11752 0x236c48b8639122a)))) (q (q (q (w 0x2a6e39d889f1622 0x4140958543121d 0x26dc42980a902f2 0x1dbc1e483c716be) (w 0x1ed2588ca9b0efa 0x244446d88530312 0x3d1c068880d121e 0x22042768b07132a)) (q (w 0x2a6c537889f165a 0x2c4445083ef15d6 0x2a2c40347b59752 0x2a2e2218b12932b) (w 0xfbc3da85c11562 0x2ea439d8b1115d6 0x1ed431e890a8f6b 0x16dc41847b5922e))) (q (q (w 0x150c4298105021a 0x16de1e483c716d2 0x245a2d2c5570b49 0x18f448b48318c7e) (w 0x298a558c90b1537 0x1ed4460889f1b32 0x2d7e31d89169623 0x2c465af8b111225)) (q (w 0x20341a08cb1113d 0x2dec05485031232 0xf1448689b709c6 0xf163da88c10792) (w 0x1ed446080d51101 0x236a06ac3c51562 0x4b45a58c750d5e 0x5e40828543121e))))) (q (q (q (q (w 0x245448588a51b32 0x170c32086470c92 0x1dbc3be80d51226 0x19ac3d987b10db6) (w 0xf2c1e38b11057a 0x24443da88c10792 0x4b61b688a681ab 0xf1e21288170aa1)) (q (w 0x1abe575885d1489 0x39ec34c83131961 0x2bac2fa84f90bf2 0x2f6a406c2071986) (w 0x17d440689191cf6 0x2a6c4858cc315d6 0x2b443b787bd078a 0xf2c15e866b0f62))) (q (q (w 0x229410389110792 0x1ed44608ba91062 0x1d1c7b583ae8793 0xf14069873a8797) (w 0x375c18983cb0ee2 0x214c0c783c914c6 0x244406c88f301aa 0x22943da88c1040e)) (q (w 0x1d92069cba91062 0x3561f78aeb0a2a 0x1ec43be85b701a5 0x2a47d243c5938e) (w 0x2c841e2890e8793 0x8dc047808b11b6 0x26dc054873b14c6 0x24544858913101a)))) (q (q (q (w 0x18f431d876f0f7a 0x271c3d88ad10c72 0x1ae448b89191236 0x34c3da88c10d7a) (w 0x4540b440d3913e 0xe1432f40498092 0xcde19b8876846f 0x8621e2c9a302d1)) (q (w 0x86634c86970ce6 0x2f8c2138d4918e9 0x16de4a385bc8a2b 0x257232fc6c11211) (w 0x197a39dc9090d82 0x197e0c4895d030e 0x1d962a985310261 0x87c68c88ab13ad))) (q (q (w 0x1adc7c147b5847e 0x20c62558868902f 0x18ec4908b7d12a9 0x3a42429c9590c7a) (w 0x3ccc0b3485d834e 0x1fa40c2885090d3 0x3df23edc7db1016 0x45c434489f938a)) (q (w 0x68c4d08f3e90d3 0x304411281d6914b 0x229e2e088111d9a 0x1056575841518f5) (w 0x1f2232fc65f10cd 0x3e1447648c18326 0x260c48288d31302 0x23ce054888091b7)))))) (q (q (q (q (q (w 0x381417f890b801e 0x9ec1d7873d1496 0x11544d042ff8502 0x256423989d30b5a) (w 0x147c3e585191916 0x3c4d583ef09f2 0x2a405680bd103a 0x2aba486c8d3074a)) (q (w 0xbfc486816b0e4e 0x3e0c46982710f4e 0x1e9217fcce3074a 0x7c41e433f867e) (w 0x25e44af888b10be 0x16b2393c0d312aa 0x116c7a947a58a06 0x29d2486c6fb14aa))) (q (q (w 0x59a487c5ad12ee 0x2562488c2fd14be 0x244e2ab857b1ebe 0x892205c40b182d) (w 0x3f248acaeb0a4a 0x147c0de8edd045a 0xe2411e422d8132 0x5a437b86ac847b)) (q (w 0x260c43184dd1b3a 0x245e22084a68def 0x1bdc48cc143168a 0x29b43788d9d1126) (w 0x260c5b182170df2 0x264439e8eb51082 0x9541d2886302d2 0x264439e8eb50dee)))) (q (q (q (w 0x1bde43183a502d2 0xa412c86cd0c61 0x1ab403b8009086a 0x59c5fe85410286) (w 0x264451686f114da 0x34c2b3873d0e7e 0x150403b8bf684b3 0x246203bc56717fa)) (q (w 0x1dfc51686f50f9a 0x1dda03bc56700ee 0x5042a0806f086e 0x1f3437a8a2d0286) (w 0x159c03b86ad0fae 0x2d1448b86ac80df 0x1be43788a6d0286 0x12c023806f02ce))) (q (q (w 0x2c2c0088291009e 0x2d8c75a8217051e 0x36742b386f704b2 0x18341d288931306) (w 0x13e4a6884110c6 0x42037c6b912b1 0x12f4408407794c6 0x30d470541419d9a)) (q (w 0x10b47d44217920a 0x23b44208863042e 0x260c00f8dae842f 0x218c4b388930d76) (w 0x49447682c51082 0xa46069812b025e 0x3d3449e8fb31f05 0x26fc537873d1746))))) (q (q (q (q (w 0x241426e812d0e6e 0x41410b881d0522 0x4ac431808d010a 0x23b416281251082) (w 0x24f2148c8d3025e 0x9fc580442d9746 0x41413a8f0504f6 0x30d442088ed10c6)) (q (w 0x4ac48284dd025e 0x187213ac011024a 0x109c4e4857f0e2a 0x170c40889331b16) (w 0x298c1484435811a 0xa4621a808b010a 0xb1405e856f1745 0x36425e88d3127a))) (q (q (w 0xa4400882751a36 0x4ac4318085020a 0x9d621a812f11da 0x13740c18daf1209) (w 0x9d4148c84110c6 0x90a13ac12b024a 0x6243e044358402 0x2744c089590642)) (q (w 0x2762ab84f90a42 0x26044ac899b0f81 0x6242be8958886f 0x3d222b7c8630522) (w 0x252318c0d31436 0x39c27386990bc6 0x1cac52d8a6d134a 0x1e2c4bb86790cf6)))) (q (q (q (w 0x35d43c887870f12 0x224c2b783211ebe 0x218c05e855712ce 0x2a9461a409581a6) (w 0x234c48288db0822 0x26047af87910e8e 0x24f4057881c8823 0x345a057c959031e)) (q (w 0x24ca2b7c933040e 0x15bc721833d1b26 0x10422b7cf0b059a 0x178e2a885570d6e) (w 0x1e4415086db1f71 0x39b42d58d730c86 0x30d44ac847d0bc6 0x259c78681b1120a))) (q (q (w 0x1fe4138892b11da 0x3b2a2f1c84102f6 0x307c2a889590aae 0x33ac0228a4d1306) (w 0x23b442085e310c6 0x178e0bd87f91256 0x11ec14d82a10c11 0x1141b78a1107c2)) (q (w 0x260c4828959017a 0x2a940dd81bd10c6 0x2bc40bd85e3034a 0x9d44b388930ff2) (w 0x34c469892b11da 0x6e41ce88408bc7 0xa441ce460982f6 0x645b286799082)))))))) (q (q (q (q (q (q (q (w 0x20415e860901f2 0x1042304c863194e 0x25642ab8417038a 0x2ce42a8852f0522) (w 0x260c4928aa50d72 0x22d443180bd0c12 0x20415e82750bc6 0x234c476808f194e)) (q (w 0xb9416c81ed1092 0x24f42b78f0b05a6 0x14be35f8980838b 0x37fc7378c1f12b1) (w 0x1ca45258a1f0f7a 0xc842e482fd08b6 0x15442ab86bf1302 0x207449e892b11da))) (q (q (w 0x25647318ee08adf 0x155c46088410afa 0x292c2a88a1f0e7a 0x241418d82fd0e52) (w 0x9d44698bb30ade 0x24ac476808f057a 0x15be0e2881d127a 0x260c7318be718a9)) (q (w 0xaac35b86bd1d12 0x344c1438e4306a2 0xfc418985570c36 0x32c410385550aa2) (w 0x24144958e351266 0x23c653827501b2 0x15bc16681c511da 0x24dc1f941c59e16)))) (q (q (q (w 0x178e0478ca70adf 0x329c13a856f0389 0x25c42a841c5811e 0x23c13a8ca71672) (w 0x182659088108adf 0xb5233dc275011e 0x32c450782070d36 0x1a6e59087a705ab)) (q (w 0x1bc655286bb1869 0x25440e81bb082d 0x16ec4ac8ea71302 0x25649e85810afa) (w 0x104220bc67910c5 0x16ec4ac8905031e 0x105c2c0857d012a 0x15442ab8b3911da))) (q (q (w 0x1a6c4698863017a 0x3e0c6434095927a 0x1bc43ae8ceb120a 0x260c55286b70d76) (w 0x5e443180bd012a 0x1a6c46982d305ca 0x329c04082bd0cf6 0x9d40e28b210b82)) (q (w 0x2062b7893d011e 0x25613a8b210f4d 0x204415682030515 0xb4e5e58810838b) (w 0x25479d81c51c85 0x9d45908081059e 0xfd43c841c5811e 0x26047c1893d1226))))) (q (q (q (q (w 0x24943ae86b7166e 0xb96431890511a6 0x3a9c208c3e909e1 0x16044ac84370f82) (w 0x2ce421d884102e2 0x1a2458a855704ea 0x5c44ac4437863a 0x5c64318291031e)) (q (w 0x10de4c18dc3086d 0x10dc4c083771021 0x234c58a8e4305ca 0xb4459085c1059e) (w 0x329c13a817902e2 0x23c04081c5120a 0x1e9c13a80811a32 0x71613a808f1642))) (q (q (w 0x71456d87b51e15 0xb9613a808f0102 0x10de71a864b04c5 0xa440c78a471209) (w 0x19044bd456f90c6 0x19e64ba85c31b16 0x11ba33dc2751199 0xf7c2dd8ea7091e)) (q (w 0x12b467384e907ba 0x108449e80bd093a 0x1bc64a9846e8d37 0x25642b78ae50b55) (w 0x15be2ab8a1f0de2 0x2c35586610601 0x1cfc0018a4b14da 0xaec1d680530e7a)))) (q (q (q (w 0x944828a5d051e 0x2e8c64086bf0d42 0x260c148837713a2 0x26b44b08ea71cc6) (w 0x13a427389250b02 0x15bc1ef83eb08d2 0x19ec34d8b150aae 0xd9c1158863017a)) (q (w 0xd941b085c10472 0x224c036827117de 0x234c22b893d04ea 0x34c172876f14de) (w 0x136417282430cc3 0x109c210827507ba 0x1bc475344d9962a 0x139c26c85bb07d6))) (q (q (w 0x234c43180bd0ede 0x2c5421385c1127a 0xf7c0e2856e89b3 0x32d226ccb1509b2) (w 0x16ec7538e030cc2 0x339c27483dd07be 0x170426c849d095a 0x2f43b78421084e)) (q (w 0x19ec49e88d310c6 0x5e43598d6889b3 0x136466c8b150cc2 0x71412144d984ea) (w 0x9d433d842709b2 0x13662a288cc8487 0xb4421a454584ea 0x15be13a8608886b)))))) (q (q (q (q (q (w 0x254304c20709d5 0x9d459084350ade 0x19742a28b20812b 0x20422a2c2750f4e) (w 0x20422b7ca6514a2 0x170404482d585aa 0x16b2330c27514ca 0x1e1c4ac83d91d4e)) (q (w 0x11bc52d8473091e 0x29442dd83eb0d36 0x1984469864112ea 0x12b4257842107ba) (w 0x2240bc88630106 0x29942e0897b09b2 0x9d426c855304ea 0x123e6e1898087b3))) (q (q (w 0xbda1ecc3d90a89 0x24141da89690776 0x199c147866d075a 0xd5411986130512) (w 0xf7c74543b582f6 0x35e47ad8f530f4a 0x2a40bd82f9186a 0x3b3c4c143bb927a)) (q (w 0xed41dd8aa50352 0x287c51987ab0e7a 0x1c945258a6f0ede 0x20740fc83010e52) (w 0x1f4061808709d6 0x5d40bc80a901a2 0x9d41ec8b2112f6 0x21e47682c50a8a)))) (q (q (q (w 0xed618081f909d5 0xf6459087350daa 0x23b4162854504ea 0x1c941da43bb8152) (w 0x151413a83d91642 0xed605488ed058a 0x1ab226cc6bd12b1 0x24141b7860f1af6)) (q (w 0x2c844bd8aa51306 0xd541da8a6d11da 0x24141b782c50776 0x9d41ec8aa51306) (w 0x61c3d743b591da 0x198618d83bb815a 0xed40488099103a 0x21c43188ed120a))) (q (q (w 0xf6455289830102 0x398c07243b584ea 0x1fe473781850d7a 0x5042b786eb0f7a) (w 0x2c8457e87291496 0x2840498aa511da 0x24404c881d015a 0x218c13a83d90102)) (q (w 0xc842974093810e 0x26440e80930143 0x2041ec82750122 0x28440e4093876a) (w 0x91416940a1876a 0x5063ee8391076e 0xf0c13282b11009 0x6ec2aa814102ae))))) (q (q (q (q (w 0x151459083130142 0x1f41da827507b2 0x370c34b40a18126 0x1b0435f89811d4e) (w 0x9d41ec8aa5018e 0x16042a7883a8283 0x37420a8aeb044a 0x292c40887bd0282)) (q (w 0x24c05480a115fa 0xf6459085c1076a 0x21c17c88ed04ea 0x28667582168127) (w 0x24f405e839d1f51 0x2c842e08811122a 0x37642088ed058a 0x1cdc48a8a6f0859))) (q (q (w 0x374482812d1022 0xa4467580a1103a 0x21c43180931082 0xf6459085c1058a) (w 0x234a043c8ed04ea 0x21e1ec8087012a 0x5c448282e5148d 0xf640bd89e30522)) (q (w 0x7145234093810e 0x1b042cd4095810e 0xf6458a80951672 0x21c13a81c5150a) (w 0x2074369852e81bb 0x1f5456e89808283 0x19044ba824306ee 0x2c8421a85c112f6)))) (q (q (q (w 0xd9c1ec8b150aae 0xdf47218a851306 0x3cec13a81c506c2 0x31c0a04171810e) (w 0x136c4ac809102e2 0xd9c4c180dd0aee 0x21040e28361150a 0x9d41ec8b15012a)) (q (w 0x20ec1124095810e 0x20443a2824315d6 0x2c8421a85c10756 0xf6413a80871672) (w 0x37604a89050126 0x72a0a0c0c712e1 0x1ab412a82a700a6 0x1d143ea84db1d6a))) (q (q (w 0xf4121858107ba 0x50433c85bb06ee 0x1af4358886f1306 0xc6418a831b103a) (w 0x97406e83131f06 0x224c1b0836506ce 0x155c59c85c112ce 0x2c8421a88d3162a)) (q (w 0x21c138827507b2 0x71404a89050126 0x9d41ec8b210f4e 0x24ac13a8436807b) (w 0x1da029c2e5007a 0x39ba043c9331a36 0xf2c3e38c1f0d7a 0x61c1038dd70626))))))) (q (q (q (q (q (q (w 0x24e06c8905103a 0x24a04ac03d1265 0x4404a8a630112 0xf449582750c96) (w 0x24ca049c2e510c6 0x314172803d14c6 0x1ae02c806a812b 0xf404980951e15)) (q (w 0x1ac40285528127 0x15f40ad815904d2 0x260a04ac099037a 0x5c620b80dd8d72) (w 0x5c42be8a7d0129 0x25602988ed04ea 0x24147c183bb1305 0x234c36086bd0d72))) (q (q (w 0xb1405e8095103a 0x14c476809311a6 0x2812049c93d10c6 0x234c487890d08be) (w 0x398c0c4890501b2 0x218c495881d015e 0x320204ac959127a 0xc5413b8fb9146a)) (q (w 0x31541b78c590426 0x2be4b386b71306 0x154438f84ad07b9 0x28d409641718b02) (w 0x328433341859cb2 0x1cf43d78ad10626 0x181c35b80af1306 0x63c0c2884102e2)))) (q (q (q (w 0xfc42df86bf120a 0x256413a84f91d4e 0x2f402988ed058a 0x3b345d68933127a) (w 0x2be0fc803d1a36 0x63c0b5845f121d 0x139a0e2c0bd136a 0x72e22d845f19ea)) (q (w 0x390a10bc0bd121e 0x40a121c3470686 0x5c40dd80190812 0x8ec12182910132) (w 0x6343fc82b1050e 0x2bc0e28905042e 0x218c495827503f2 0x24c04a8959127a))) (q (q (w 0x346c0088ecd1266 0x16942a840af807a 0x1394273849d08b6 0x260c0c78b66838b) (w 0x3a9c35f86b7120a 0x287c519873d038a 0x1ca43928a4b0ede 0x2eb468d80af0602)) (q (w 0x9d44b382c5017a 0x24f443188ed1256 0xf4029809312b2 0x234c0628086815f) (w 0xf40498095015e 0x123c04e409385ca 0x16041f684ef0a42 0x207446980a1154a))))) (q (q (q (q (w 0x2ce449b81410596 0x24c25789330aa2 0x218c029803d04ea 0x2ecc0ee893c8127) (w 0xf449980930152 0x8640d5899a813b 0x272c1d5825107ee 0x1adc2c189811dbe)) (q (w 0x224c0bd87af1306 0x24ac3238ecd04ea 0x21043de8093007a 0x2bf4525873d1182) (w 0x234c18d80df013a 0x9d40ba805311da 0x1c8c3e440a18126 0x16ac4e08b54815f))) (q (q (w 0x3e0c35b8e6d1ae6 0x2104469890512ce 0x42c27f856a8283 0x287c54a85ad0b56) (w 0x1cf43a280bf137e 0x11f40a087c9015e 0x210461a893d12b2 0x2b540ee817b0362)) (q (w 0x20740618cf302de 0x224c03688d30142 0x14c476827512ce 0xf468d8bad1266) (w 0x28606989050126 0x14c0678081010d 0x24f2040c093007a 0x7744ac8e63038a)))) (q (q (q (w 0x1dbc4958275163a 0x27457e8729143e 0x2074190805311da 0x24cc05086bf1302) (w 0x2044698093007a 0x39bc13689128217 0x2240688551127a 0x292c50f87bd0216)) (q (w 0x2741908afd0e52 0x14c4768275103a 0x28435f898111a6 0x3c32029c0930102) (w 0x20405080530186 0x5e204ec2750126 0x287c3cf40a18186 0x276c0cd8e9f0b52))) (q (q (w 0x30d4482884111da 0x2562085c98101b2 0x22c655810b1a42 0x4140468d2b023a) (w 0x42e061809d0142 0x159c4ed806f1305 0x474420809d129a 0x261c06e406f8142)) (q (w 0x506162894d0946 0x2340a085d51279 0x210404e8d2b11da 0x42c46980a1023a) (w 0x128c4c3414180de 0x2744a682c502df 0x2ddc3fc41c591da 0x21047758199120a)))))) (q (q (q (q (q (w 0xc94289421992b2 0x128424284810046 0x224c07185ab1726 0x274476894d12ce) (w 0x34c48288d31082 0x38e543898c8047 0x38c01188b50ff1 0x37c6f18905186a)) (q (w 0x1bc69588ed020a 0x50410c845712b2 0x28445080c3023a 0x2c8a011c10b127a) (w 0x1adc75340e38466 0x7144c184a315b2 0x253410c802309be 0x210404e8d2b0186))) (q (q (w 0x42c46980a1023a 0x8e0a0895900de 0x13e4753834901f9 0x4144a684df0ef6) (w 0x26020e2c92b12b2 0x14944c181990f7e 0x13cc35d87f909f2 0x6bc0e2893d116a)) (q (w 0x23b4046807f0186 0x474420809d1a56 0x5044ac806f0142 0x11642d5407f8046) (w 0x1cdc3be8a1f1e82 0x241461a8eeb152a 0x2564011892b00fe 0x42c469806f0282)))) (q (q (q (w 0x34ac08e88ed1082 0x2744a680a1020a 0x67c62187f88047 0x1541d7406f903a) (w 0x1dc418d87470dda 0x6a438e8bdf120a 0x393c0ba80a911a6 0x207404e894d02f2)) (q (w 0x395c3fc811d0046 0x8c08e806f127a 0x16ca02ac11d1886 0x1af435c89811b86) (w 0x6ac4ee806f91a6 0x128c02a8959023a 0x207449e809d129a 0x6d44f140558046))) (q (q (w 0x2b640548d0680ff 0x398c4ed8e730eda 0x128c011807f12b2 0x15404e894d127a) (w 0x3640e689dc80ff 0x398c56c8bcd0252 0x253449e84a312b2 0x20743fc8191013a)) (q (w 0x1ba050c8410046 0x393c037410b8946 0x24f42518023103a 0x1fc050809d129a) (w 0xbe4085406f80aa 0xeb407183588217 0x372071c7470db6 0x30d4071877f0706))))) (q (q (q (q (w 0x42c46980d9120a 0x1bc0828d2b11da 0x1fc3fc81910142 0x253449e80551082) (w 0x156011881d013a 0x11b444084231021 0x1fe44a806f8916 0x322441d40a181a2)) (q (w 0x204400a84f3039a 0x5e4440808d023a 0x8c050895902ee 0x28602a80d901a2) (w 0x284043808b13f5 0xec2050c05501a2 0x210461a831b021a 0x5ec0db81ab120a))) (q (q (w 0x288c62a40e391da 0x4740bc41418aba 0x15406888c11082 0x207405088d30636) (w 0x30d454a41b78046 0x26fc0bc8105023a 0x34448281b70e7a 0x284469835300aa)) (q (w 0x287c7ba84f2836f 0x261c3dd849d0e6e 0x21044ed86bb1306 0x38c4ac81b713b2) (w 0x2744a68353058a 0x1540688023103a 0x8e0bd80a111a6 0x15602a80d11a0d)))) (q (q (q (w 0x154476802313c5 0x15635b89828047 0x19a050c10b1299 0x124c016806900b2) (w 0x51c1b78e0a81c7 0x2aec0ff41b791da 0x2f1c03f892a838b 0x225203fc02310c6)) (q (w 0x24cc0e080e31676 0x1e7c537807f0ff2 0x36448282cb0e62 0x2740118863028e) (w 0x14143ca407f91da 0x29cc65583e51302 0xa472686c50116 0xcb42ab85610ac6))) (q (q (w 0x355405d8099037a 0x267458b89ef153e 0x1e7c537876f0efa 0x1a8c4b3889300da) (w 0x374c008873112ea 0x25340118863028e 0x2414476836f013a 0x1fc49e80d301b2)) (q (w 0x8c4318dd30022 0x23b41b7809d129a 0x3102014c0d9120a 0xc9c191873d17ae) (w 0x20744c8802f0c2a 0x59c4348c87052e 0x128c01480a9018a 0x444b3807f127a))))))))) (q (q (q (q (q (q (q (q (w 0x218c0a3836f1ba6 0x36448288ed0046 0x2602014c09d129a 0x31440e86bd0ffe) (w 0x364482894d0152 0x290c1b2407f813a 0x387c630830d0712 0x1fc05dc2d10246)) (q (w 0xb2c05d407f8052 0x374014807f127a 0xf0407b8f208053 0xe6c18680870926) (w 0x564597808b1eae 0x31403586b90132 0x61c40e832d02f6 0xa420c890510c6))) (q (q (w 0x2c9203fc02301b2 0x106403f87070b5e 0x61c40e80c50132 0x241401188630052) (w 0x1eac664402981b2 0x1dac6e188ed00ff 0x2ca467389811eae 0x8c43184f90a5a)) (q (w 0x1ae404c802911a6 0x21e04e894d0946 0x251a05dc5b10e95 0x89c05d85bd096e) (w 0xe2472180170206 0x1ac59a40bb837a 0x1ae0de80991b6a 0x2ec72180c70459)))) (q (q (q (w 0x8dc341806b0712 0x1ae404c809d0246 0x2ae42db406b8d7a 0x2e04724893d0aae) (w 0x23b40a3836f058a 0x218c04e894d00d6 0x260c01488d30046 0x6f435e89811b86)) (q (w 0x1ae36089050d72 0x1ac28f80871279 0xfc308877680d7 0x5b46aa8041008a) (w 0x224c47681471c8a 0x1a5a043c0bd129a 0x56c6e183811f06 0x1ef404381230d72))) (q (q (w 0x296c37f8a990f56 0x128c67387710ed6 0x24f44c0842f0b1e 0x13e428f852d0a56) (w 0x218c04e894d00da 0x26401488d30046 0x21e03587f9037a 0x2ee2c7844f0b79)) (q (w 0xd9c6f4803b1669 0x370c14a87cf0022 0x26044828f830832 0x8c43186bd0d82) (w 0x1ae44c187f90052 0x21c05d8bd90aae 0x6f4091806b0132 0x218c01488d3017a))))) (q (q (q (q (w 0x1ebc4c1403b8046 0x1ae44828f830832 0xec47686c10d7a 0x234c0118863017a) (w 0x1c2a01dc06b0052 0x3b74116801b081a 0x24f40b6c0c70177 0x6f403580870076)) (q (w 0x3b3457588108077 0xba2035ce1b17de 0x13e44e788ad06ce 0x42e085893c810f) (w 0xa4469809d0141 0x346a050c03b103a 0x61c035801105fe 0x48c043802310c6))) (q (q (w 0x26040c38983036e 0x1af44828f830d72 0x218c050893d0d82 0xa4469809d0046) (w 0x1aa043c03b103a 0x16e44c181b70246 0xa54008809d0d72 0x70c482881d0636)) (q (w 0xa4469803b17d2 0x218c04381c10ff2 0xb14488406b8046 0x2864768147010f) (w 0xec40e806b0215 0x2744a6802911a6 0xee6e181f48053 0x3e0c4c084dd1ea9)))) (q (q (q (w 0x159c36086bd120a 0x21044a686b91306 0x8c17c809d0052 0x42e26684f280d7) (w 0x170420e869f0449 0x13c75580110416 0x2744318dad0402 0x8c06c890509ba)) (q (w 0x6de6e988ec809f 0x17040db82d50021 0x260c26e8863129a 0x11b20dbc0d9120a) (w 0x225424581b70846 0x13c165809d0046 0x6de014806b11a6 0x1cc418985e507e5))) (q (q (w 0x3e3c12c801118aa 0x218c6d688930dee 0x24146ce802309ba 0x25344c1856701b2) (w 0x190c1658841013a 0x13c47681b71256 0x13e03588d30052 0x24f4251803b146d)) (q (w 0x21044a68983009e 0x364482809d10c6 0x8c014806b11a6 0x2f464340298d72) (w 0xee48288d31f06 0x13ca027c18f1ba5 0x34c27e41b7818e 0x70606986cc837b)))))) (q (q (q (q (q (w 0x1d220e1c0d30d9d 0x34c1e741f581a6 0x82e06987508403 0x1d5210cc0d314e5) (w 0x34c362423781a6 0x91606986c88487 0xf32128c0d30975 0x34c314425581a6)) (q (w 0x996069888c84b3 0x38ca134c0d31c45 0x34c00f426d81a6 0x9d606986a4803f) (w 0xa4a148c0d305b5 0x34c08c429381a6 0xa560698f448233 0x3ed2001c0d30005))) (q (q (w 0x34c57642cb81a6 0xb4606c874281a7 0xb4e2fe81631d39 0x29a16ac59d1579) (w 0x198c75c40a782c6 0xb960c6847a85b7 0x3dda191c0d9066d 0x7c411e43278306)) (q (w 0xcde06c89f0847b 0x2d3a0bec17d0661 0x3274575433189be 0xec616889048737) (w 0x2e8a1dac0d90ba5 0x2aaa1ddc0bd14ae 0x25fa1e5caa1017a 0x19745ac43cd8d76)))) (q (q (q (w 0x1ff21e7c53103be 0x3b8c0c587070b6e 0x208428f86c11212 0xf44433817b0cbe) (w 0x1f7459743d987ae 0x5ec0308a3d002e 0x624410818f1212 0x25740c687fd006e)) (q (w 0x260a1f2c6e110ce 0x112c1f243f18c7a 0x1ff401b817b00ce 0x1b84433895d031a) (w 0xfce1f8892e87cb 0x28c07e89ed02c1 0xacc44e838f0686 0xf94484817b056a))) (q (q (w 0x63c01b83d713a6 0x1ff40c488210dc2 0x219c1ec895d031a 0x20c51e42b387e6) (w 0xf7455c8a3c87b3 0xf6627983d9164a 0x1b0415987cb0dc2 0xf941ec8ee287cb)) (q (w 0x197c41087cb10ce 0x63439d42b38566 0x219c15987fd0316 0xc7463e86968567) (w 0x25fc31c898287b3 0xfde6e8828687cb 0xae1aa802b06ad 0x282204c6e90759))))) (q (q (q (q (w 0x242a20ac31b015a 0x23b416280a1170e 0x9c6204417828e 0x23b41b78054883b) (w 0x1561d282f91f06 0x13cc1ee84ab0ebd 0x2a42928d771912 0x29bc5d18167001e)) (q (w 0x23b402a8a950e6e 0x3e0c20a881d028e 0x25d455d83a505f2 0x204448a8ecc80ab) (w 0x3c20a881d0b82 0x23b41628147170e 0xc1c5ae8852885b 0x70c2a1871b093a))) (q (q (w 0xb14323804908c6 0x2cc05481690012 0x220402a400982ce 0xa6c3fc80091256) (w 0x1df44a688930492 0x3c60387350f5a 0x3e0c0b380a91746 0xeac18a83a505f2)) (q (w 0x1cdc53789bf0e7a 0x51c4768409152a 0x15601f82748013 0xc5400486cb054e) (w 0x59c1d5827b0632 0x26fc537873d02d2 0x259c54a84090e6e 0x260a388ed1126)))) (q (q (q (w 0x260c1d282f9102d 0x23b4306800906de 0xdcc12b86ac8537 0x24b4190880e860f) (w 0x10d621383ce885f 0x168c2d0864d1761 0x29b43de86970d2a 0x1ca43928a4b143e)) (q (w 0xc4c3378437996e 0x7e4404838f0786 0x278c1458b0b05a6 0x207406c80ef102a) (w 0x2a3c0bd86bb1042 0x28fa225c81f1832 0x1cac0a2815b196e 0x30443e389a50aae))) (q (q (w 0x143c33787390622 0x1ff41418c42889f 0x7a2141c84510ce 0x113c3fd886516f2) (w 0x7e410682830622 0xc4c35d80d903da 0xecc58582ef0686 0x32ca141c63f0022)) (q (w 0x113e0bd82ef93c6 0x1afc550828310c5 0x7ac4b28d5f0786 0x7ae15880df0406) (w 0x30ec0f58e851b61 0x37f416980d901de 0x16740bd844f1b96 0x6240cf819501be))))))) (q (q (q (q (q (q (w 0x7ae35d8e2a833f 0x18fc141c0230ebd 0x7cc22cc011089f 0x20740cfc189033e) (w 0x33043af41f38c7e 0xbbc008863f03e6 0x18f43af41f382f6 0x18f43f5446390fa)) (q (w 0x7cc53a818d0ff2 0x1fe40c6886288f7 0x21471286808903 0x2bc4653841f05ee) (w 0x5ec1c780a30686 0x34b421b42f79bfa 0xa1c18981f90ffa 0x3cec11d83c30fce))) (q (q (w 0x36407783910552 0x2e9c35d86390fee 0x18fc008818d0d7e 0x16740f9817b0902) (w 0xd0c1a38e26850f 0xbde17b8e26886f 0x1aac2df8d8b1b01 0x26fc3d687cd0cce)) (q (w 0x34b416283550e6a 0x8cc3f3841f06ce 0xab45e58ddd0786 0x1ff4143843705ee) (w 0x1fd435f86bb174e 0x3bc0bd818d0fee 0x11ec2ce8dfd01b2 0x18fc00886390c76)))) (q (q (q (w 0x3c22143c1f30902 0x199c35585bf1b16 0x1cd44df87ad0f9a 0x1d4c1b382c506c6) (w 0x2f2c1a383c313ca 0x1afc5778aa1055a 0xbde00886bb10ce 0x96c4c48ac90a71)) (q (w 0x96e6af87d30786 0x13e42808aeb10ad 0x8ec2948d471822 0xbdc12d83431692) (w 0x1afc35d886510ce 0x441438aa110be 0x11ec240863f0c76 0x16740bd81f31bfa))) (q (q (w 0x37da0f9c0d901de 0x7cc63b817b13c6 0x5ec389800683e7 0x67c54786e513ea) (w 0x2f0a12dc59d03e6 0xa1e37289f502f6 0x68c14380c310ed 0x7cc54789f504b6)) (q (w 0x22d212dc19f0b3a 0x267c22c42878186 0xabc0f489d685ef 0x18fc00889e31802) (w 0x5ec7d182f71dd6 0x96c2ce819f151e 0xbde1ea8862855f 0xbda1b1c2af1ca1))))) (q (q (q (q (w 0x107e49c83d58c7a 0x10de46c818f109d 0x140407e83451dd9 0x11ee2ce817b09f2) (w 0x1206433818f1211 0x23a42ff83971a7d 0xc4c0a9800e890b 0x3ec08180a91c1e)) (q (w 0x19fc75d8989002e 0x5ec33684d5099e 0x54e47480ff014a 0x54c4b28c7f00b9) (w 0x2c2c21b80ff0cfe 0x375202ec2891802 0xd6a0a9c28b0406 0x11ec16287950e66))) (q (q (w 0x2cb40428ebb001e 0xf7c10681db079e 0x1ad4082861908e2 0x54c4c483971c5e) (w 0x1adc776824d01de 0xa2c17b823300ba 0x16740bd8c010512 0x2c2c21b80ff014a)) (q (w 0xf4c2ce849911d2 0x21bc081405d87ae 0x28c454f40ff8696 0x2a4180415386b2) (w 0x370c0cf89b2841b 0x260440e89590642 0xdf4540424d91a6 0x8fc6ee8f3b1b7e)))) (q (q (q (w 0x3044433434b9c52 0x11e4188817d10b6 0x77c029812b024a 0xc8406f862b084e) (w 0xc421acc10509be 0x2540be863d1c62 0x137c19080df14ea 0xd64231812b020a)) (q (w 0x23b422d85c882fb 0x1a2406f892b049a 0x23744de8696849b 0x1a24126863d163e) (w 0x5f453280b10642 0x1aec06c86c10696 0x39c604869882fb 0x1dc452d872b0f7a))) (q (q (w 0x170457c83df09ce 0x39e19080b102fa 0x3c57c83ef1d99 0x7620bec5c101ce) (w 0x2a47668cc3097a 0x39c00785c102fa 0x5f606881dc81cf 0x18f424741dd88c6)) (q (w 0x3c94469424d963e 0xd662ee86668697 0xdbc08b8b9f11e9 0x247c31e894c87a7) (w 0x11e6056891088b7 0x116c2ae83f11f19 0x11e6190847888f7 0xd6a019c0331961)))))) (q (q (q (q (q (w 0x11e2245c9fd1612 0x281c6034479858a 0x9d4069448f952a 0x287c0248b8d04eb) (w 0x157444d896f14de 0x27f46f8835a8093 0x32da24cc7290e6e 0x236225bc233144a)) (q (w 0x27d225dc8f9022e 0x221a25ec2ab0552 0x395442744cd818e 0x3641a78c38899f) (w 0xb142ae8e48869f 0xe544048821022e 0x207226ac3670702 0x2a340cf85f5037e))) (q (q (w 0xd3c6f28221045e 0x16746fe8e670d7e 0x379415a83c3033e 0x13546fe834f02f6) (w 0x399c40086bf103e 0x67c2ce80751026 0x39d203ac0d901de 0x206a0dfc3c30562)) (q (w 0x4415886390896 0x1d435f8dfd0c7e 0x67c40e819f0b3a 0x200c0bd8b0480eb) (w 0x5da03ac075033e 0x347c0ba42218c5e 0x3ab4008422f86a6 0xd4e35d83a0869f)))) (q (q (q (w 0x1d4110c17b0441 0x135619283108897 0xa22225c6c10895 0x2c4c59682250c36) (w 0x18ec49089551676 0x135c15889590c7a 0x5ec3608dfd05a6 0x1d41a7844b00ea)) (q (w 0xf0c61c8b8280eb 0x24842fa8954869f 0x1d2225c64b0c92 0x3e240f240758d82) (w 0x137e03a8017068e 0x1a401b8a031491 0x29407880eb00c2 0x227227ec3c31f2a))) (q (q (w 0x13f2287c38f0722 0x227427ec035165e 0x1aec28783c30686 0x144e0bd807509be) (w 0xf0c1a184fd1109 0xe4427e45219cfa 0x15741a783431bea 0x1d436085130a42)) (q (w 0xd3e2ab84df02f6 0x28841428e5f0021 0x49403a83431312 0xd3c26f812503ce) (w 0x1a227ec17b0786 0x3ac1ee84f5080e 0xdc05280f501e2 0xf0c27e815d1d02))))) (q (q (q (q (w 0x1a62ab817b00ea 0x183c326824f094d 0x1a4c3548317063e 0x1ef43e683550d2e) (w 0x2bcc3d98ad10db6 0x1afc1628da71b7a 0x17c470040eb893a 0x1a4c33385f90bb2)) (q (w 0x1eb435f8da71b7a 0x41454a8735134a 0x73c2d080eb0aa2 0x28846fa856d058a) (w 0x1f742878dbf10e6 0xd9c1ca838f0722 0x3bc2ab834f00d2 0x1a626f86c101b2))) (q (q (w 0x184c00883f70f25 0xc041aa866704fa 0x59439586db15a2 0x2b7472487d70f9a) (w 0xb1435f8da71b7a 0x36fc43989891442 0xe446af87dd0a1e 0x3bc1b38395071e)) (q (w 0x3ae03484df01b2 0x1e4c16b864b1bd9 0x25940088dbf0c8a 0x3ac1e1834309be) (w 0x3c60f3807502f6 0x2645b285231a81 0x1d407580f1018e 0x3dc27940eb82f6)))) (q (q (q (w 0x4dc6bf84c7011a 0x31c04c8005006a 0x390c4b28e7481e3 0xf0c1a180f103ce) (w 0x3ac26f817b00ea 0xb147248e7681e3 0x39f42878873022e 0xe541c783911abe)) (q (w 0x1a407580f106ce 0x1a626f80d901de 0x53a075c989029d 0xd471c838103b6) (w 0x2f441c0834301d6 0x137c0bd807500d2 0x1654045893e80d3 0x14943e58b2f02ae))) (q (q (w 0x31c7c480fd00ae 0x15e1a181e90146 0x15c075c63f1b19 0xac4008817b00ea) (w 0xe3c075405780d2 0x1a4158801100ae 0x2d240c18df480af 0x30044ab40699782)) (q (w 0x256431f86390022 0x3d8c034818301d7 0xc44360807500ae 0x300400840f180ae) (w 0x218c550863f01eb 0x1d47b1806901e2 0x3412078c6c100ae 0x218207bc86515de)))))))) (q (q (q (q (q (w 0x3dc31c85bf0c3e 0x15c416286bf10c6 0x97413586e1099e 0x364077839306fe) (w 0x1b0442d80f106ce 0xd4a0a7c0571046 0x53c07880571096 0x25546ee8e74829f)) (q (w 0x256431c89570c76 0x1aec1d083110306 0x15c078814f00d2 0x60c18840698d82) (w 0x1a4075814f00ae 0x60c42040698d82 0x382075c95910c6 0x3dc53a88590b7e))) (q (q (w 0x218443282c509aa 0x213c1ba85710c72 0x3ac06c80ef10b6 0x1aec37086bf0622) (w 0x7a2070c0570d82 0x255c2ab89210cba 0x18e472489430c7a 0x41c1ba82c509aa)) (q (w 0x3840c188e312b6 0xc4435f86bb0dc2 0x3ac03480d901de 0x6fa070c6c100ae) (w 0x384075817b06fa 0x15c03a80690686 0x13b457540578d82 0x31c0f440699102)))) (q (q (q (w 0x28c1a181ed15e2 0x15c72e807502f6 0x88c14540e18d82 0x5ec57880f9055a) (w 0x1d4063848281e3 0x1d207bc6c100ae 0x3c607b805701e2 0x23401c87cb09e5)) (q (w 0x56c0b08483000a 0x3dc07883470766 0x15c72e807502f6 0xf0a0a7c0e10d82) (w 0x5761a380f90452 0xe45998d6d09e1 0x120c046815d000a 0x5ec0ad816101ee))) (q (q (w 0x1b0402b8e5d00ea 0x96c225403981c2 0x443ee822302bb 0x397401c8231029e) (w 0x15c24186c100ae 0xecc07c414f8d82 0x5ec01c80f7029e 0x103427a403980ea)) (q (w 0x160429180f701f6 0x15c72e807502f6 0x165a0a7c0390d82 0x57400841658d76) (w 0x6c1a3822301e2 0x15c03a823102ca 0x6e0a780390d82 0x3ec29189610e05))))) (q (q (q (q (w 0x15c07b801b0072 0x3c60bd80750d82 0x2594137823b1d99 0x8240ae40e181c2) (w 0xd1c07880e10022 0x1f2c22980d908a2 0x3e41d9803901f6 0x15c0bd80f70036)) (q (w 0xd1c6a280750d82 0x6c07d80f90692 0xef403a80f702f6 0x5ec07b801b01f2) (w 0xfb41ee401b80ea 0x1ff40c688668073 0x26424140e192ba 0x1b0402b8e5d0036))) (q (q (w 0x5ec50c401b80ea 0x2bca00dc0750036 0x20ba02bc53f17fe 0x1d65df87e90322) (w 0x2552078c4eb0021 0x10dc47140f798d2 0xa341138a0081f3 0xd7449c414f8516)) (q (w 0x6c49c83d50036 0x4943ae82b282bb 0x3b646e580c7095e 0x12044ae41658036) (w 0x6c0b281ee831b 0x160400c8b3282cb 0xb9c72641918b0a 0x12bc7c8819102b6)))) (q (q (w 0x372c0bd81ef0132 0x1a8c00d89f51db2 0x64409281ee8323 0x59600d8ed902ca) (w 0x16f424a84d31415 0x1c28e851f0d72 0x21dc3a9818b030e 0x5942be801b02f6)) (w 0x64407487528323 0xe98036 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,193132550029904561722414415878),(2,98967590600851),(3,9799073808),(4,4422025841144512265602971390443551),(7,1753174),(8,1425454),(10,136354878382177),(13,14429986849),(15,309515236545769524621889232925),(16,4649849668905177246855952763819621033412083729),(17,10671513712),(20,15100698736),(21,1414163272303001611),(22,1013423727491358865),(25,1040432131384664214),(28,1040449725651321031),(29,5030513005690957106148773049131034),(30,120410415980656),(33,711647913478316047),(36,583966414772609378673503750622413647503383),(39,37782510941170765541007391),(40,128657693171867),(41,120406724993136),(42,117570065252510226595323919),(43,37783396389404198421544986),(44,68007981018575742002372745),(45,63173310847859545213141137),(46,2821364169597120064407659598948586374780690465),(50,623992510224929416717212721184),(52,127008023109785),(53,123704924045367),(55,1013428127551561878),(56,614089290961820442122248790080),(57,14020088496555383291949),(58,7084252369418885275673),(59,1040432131183132718),(60,1013431425616298014),(61,2028471242300489109506482273075206),(63,15385107025064159043639),(64,120408805367920),(67,17833722122367609568706582),(73,120407127646320),(74,8265105228602438516848),(75,281769918545903117529011477497937288970254),(77,343040518906877851178566094303334310789267),(78,14698045552),(80,539798076311360784441431810070),(83,932345738648887327),(85,14564114486),(87,19647221536770239666298902),(93,4564077015904263599206057362219152),(96,1445724207648178236),(105,14315123814493904920648),(106,127008694264015),(108,1581239),(109,1053941280395296881),(110,15100510320),(112,9298167906337228292129),(113,8301967166263631487121),(115,4746655841748450580200520547754009),(116,8080642280469854044193),(117,1008893188419485729),(118,119307683184793),(119,12214255649),(120,128655344058414),(121,123707273224246),(122,129204227285038),(123,8486511185786645037089),(124,8265006138415519318049),(127,75263159303789047847223432),(128,7969808679346279465096),(133,343040519373385654183694562791937289666707),(140,14942272559708702466054),(143,118210050777247),(150,11584848044704326213661),(154,391236204690501154117192523804),(155,544759510679549847462653173900),(157,1116978477548183583),(160,309514329630138468605683499040),(162,126943040793679835678834718),(163,981886980864598043),(165,37783211921946417352228890),(166,7674696811760307019912),(167,101716906598566),(169,27808651550404043046469658),(174,1008924527856697377),(175,15033229408),(178,8265127751550256791585),(182,557138307605500927637458149520),(183,37782326473742123073421341),(184,71032472540144030755012755),(190,1040451924875534483),(191,864778000343892001),(194,29318849468124207614500886),(198,9298167925029865488417),(207,6509830169),(219,972895731106128019),(222,14942407690241203429452),(224,1823976541990764550),(225,1841990940500246534),(226,10847739382945473159174),(228,16643981391),(229,217903744039531901117022855190),(234,24830951459),(235,117655865139289),(236,1368210),(237,1400978),(238,1040451924875919519),(239,1859730),(240,837770698042949779),(241,14905419600110310195234),(242,1384594),(243,1417362),(244,1482898),(245,869256307243982939),(247,1008911880251654177),(249,106112536551457),(250,1787984033285242952),(251,194620672491619),(255,10847144907794660253702),(256,1805998431794724936),(258,1040455771018895529),(261,1824012830304206920),(262,1396198901304148006),(263,105565264421008),(266,767611684168065468537604784168),(267,4178567596724356431968334237663263),(268,1747451636638908488),(269,1916975),(270,125732122414916735919767560),(271,129205167055017),(272,1008924524702072865),(274,1117019716349255887),(277,8523359635189951356974),(278,68010010214469245141696659),(279,1008909131606909024),(283,1837523629186318408),(286,1058448728984494237),(288,102266259734699),(289,1751918947952836614),(290,1769933346462318598),(294,138555109785717),(296,14942272545964605792262),(297,12215115830),(298,17614339990117884059277381986131656736),(299,1414190210337841178),(300,15089702383366206349318),(301,9664471073),(303,864778000343236641),(304,8486520203983835267240),(305,1058448728715903022),(306,33853944816845430664527916),(307,129206173704365),(308,14942425704640249831496),(310,15053106169082507141192),(313,777520038636113978410867761199),(314,16617317571327355649384538369299767306),(315,3288653839),(321,1302640),(323,87421443268753),(328,14351832620417824284678),(329,34712057819312087065533747433459632737751801389090),(330,15052993577442018517068),(331,27506087995559712257204246),(332,37782916774043986778521632),(333,4766906054934453950945543185498143),(335,1040432130981044275),(339,2271877479334687806636249575604240),(343,8671010151721199214625),(347,126035128903319903525101618),(348,871575679870109442291643645984),(351,12885426223),(352,127005874454574),(353,1117019716348928166),(355,8265006138415385100321),(356,1562782060006268954),(357,1010265462141132823407404638240),(360,12281847872),(361,1008893188419813409),(362,83569393803297),(363,8670987648569691291822),(365,864793943195000865),(366,3615971714397513334806),(368,4482917660280064795871778228568211),(369,127005875372207),(370,3579082724898160951313),(372,66497856896849516015362202),(373,1103511113872875695),(375,11745362079),(379,864777997390716961),(381,139098825392161),(383,614080828111832955135581224991),(385,86446239585456102966550550),(386,1135012671697158205),(387,114859537981668596111482906),(388,15436824666),(389,15704752156),(391,6752224486338085789729),(392,1277980),(401,824246153520488512),(402,4612231004014038671389),(403,3579082731498452017181),(406,100617461899411),(408,8701708382996231855811773403160608),(411,136351724069010),(412,29319808829438023770046493),(413,11585046203638290464813),(414,833266547921461360),(415,1121498574078992553),(421,102266796113971),(428,13651113089833116254247),(430,15033172047),(433,8671010151720326799393),(443,1121523315976298665),(449,12765709898994048802842),(453,1139535512979595432),(460,626446022704158281875865084041),(461,8523377664983972364434),(462,37781108803955435071840278),(463,1008889887535603799),(472,12886401088),(474,6863013051470286520464),(476,1196078),(477,26297162157928485549760538),(479,97020909219052509039394848),(480,8302025743848468324497),(482,19647110820264355939172366),(483,581898317464849825275187888282),(484,1040432130980995095),(485,1053942378966736919),(486,128655813476458),(487,1058466873409659082),(489,34231515423619814515075923824446013471),(492,931024605758134528724196319254),(493,871585958248666644077842006032),(494,14228750536),(496,3579060206902842753046),(498,16913350780),(499,12027736546106405347334),(504,16912449615),(505,16913121404),(506,130869429999517199419834399),(512,309514329630138465305336471574),(513,1425487),(516,19647258443769187041280026),(517,1040449724912812182),(520,64987511369154562693996691),(521,36574175444400187866800160),(522,539798076311401316838078144537),(523,4685776422869438152018099091800095),(524,864777999538323489),(526,262473513392659557448776220687),(527,8265069192108837707809),(532,119860794867915),(533,240186967199498103152007438358),(534,4746623645330802280521046178398239),(535,9150512885651294593079),(538,129207382008015),(541,37783396389389902958297117),(542,12765583798204147130397),(545,13893214406),(547,130306826485965),(550,129206643695786),(551,1302575),(554,105562780344367),(556,1425567),(557,14631419994),(561,1687698),(562,240186967199484584104573526038),(572,36572183006858804033962009),(573,1135026966690013277),(574,123159127916625),(578,344402313333372839851149252068897962336289),(580,11806461178465904492561),(581,6369444191265950461862153529212954),(583,36572404390320531703070746),(588,8681307118151712408278467210526746),(600,119861331804371),(601,136355146301553),(603,51683755756557914004045850),(604,986399382491603098),(605,8043645209524696244251),(606,8264938578374802260001),(607,7932964730795164147776),(610,1544767111539646486),(611,4482848325663525781442146834940040),(612,10884029392041627942946),(614,1008924524299870304),(617,16913358994),(618,5755947167477362286647),(619,15705309280),(620,16711024736),(622,711654510548230177),(624,436943330768311068062866956005191537016864),(648,1117019716348993711),(650,1135036313882026191),(654,123709487775768),(659,1860019635412680746),(661,123709622419609),(664,120960977551507),(665,1008925627905581208),(666,4612231016111217008728),(667,8265123215508995792923),(669,1135036313881641003),(675,9150566931048664883227),(676,8043492068447883051041),(678,4612122917624928198735),(687,41210611604508805926315721856813498400),(692,10671538203),(698,37783396371375504717447200),(700,458065623187141105205698052118),(704,121510733349021),(708,15772426386),(709,36574286156377732552253472),(710,71284395073523871631588048679280517142),(712,1008911880117485601),(713,139103053611165),(716,26599578080275080573018134),(723,118761685827735),(733,1121523315976560841),(736,1917155),(737,1884387),(738,3579064710499651502097),(743,15704670321),(744,1917074),(746,1013428127752511641),(749,9298140883638609731611),(751,1666395640714379335),(753,8080642291466379673747),(761,1040455769877454919),(762,1044962121573064870),(763,15436464274),(765,65288783368158364753363089),(767,475423383278404302773246763041),(768,106390084321065885076029457),(769,9150517408498885935224),(770,1035907086716248113),(772,1053969318881452207),(773,1117019716348870822),(779,126456052441258),(789,9298217483321558614223),(792,389299645075102643614248539636182877913105),(793,194071587733554),(795,138554371571884),(810,7121289988699447361689),(812,63145956778113885530151118148204986424),(813,11806479223652350337056),(814,1058466873409659027),(816,4611978784842451247129),(824,127005942538415),(830,224307486441571),(834,136355885252788),(835,138554908508340),(837,1135036313881780394),(838,1117010917974270098),(840,50478224155869445255217178),(846,37783101264017565484982304),(855,1040453024387555530),(867,126458200187082),(869,14315123789751604543522),(872,15089887040847405711394),(874,3449143),(875,103371201177208931308200006),(876,1414215499172503607),(877,3547451),(878,37782916774058281973399612),(879,864776900160790561),(880,9298167906338033598497),(881,8265109706913365598304),(882,1008911880117420065),(883,15034073184),(885,3514649),(887,3394610785512998518806),(889,3514653),(894,12618009845614806229017),(895,3547423),(896,14499591230488700059682),(897,1008927826459050128),(898,8265123215508592926751),(899,123709890822301),(900,3187043),(902,3186983),(905,720663362091032723),(906,130306356666570),(907,118208171532312),(908,213862125977699),(910,1540281106246066198),(912,503638508511075218679651362702857299361826),(915,623991301299312499258460430386),(917,3547447),(918,15704997946),(920,4685689757393953241241532473016346),(931,3547457),(934,104878779373510317423648799),(935,41875428490846001913567402169733857312),(937,10604396574),(939,15436234854),(941,27506309415048039130251290),(943,1196144),(944,2150178081740865013046400839434271),(945,3383631),(946,8117553791813754798236),(947,10552217703737335218207),(948,8523364152535823220838),(950,29319845736440270485192726),(951,3514711),(953,127005875363883),(954,3732416480631746550397719739105311),(955,262466865186225991416331452422),(956,1139539913509396685),(958,3514715),(961,8670987648019868377263),(962,10470178844),(966,123707272953910),(967,106393220434204796455190560),(969,15704670314),(970,1540281106246066246),(973,136355147202680),(974,32040297801453765893636102),(976,1040455771220271273),(977,1121530463204606041),(979,1917102),(980,103916131229862),(981,3416435),(982,3449203),(983,37781330205429911982964758),(987,986388384489627702),(988,65289705903524282327285908),(989,11585118278274758623261),(991,37783396411920545747304477),(993,29621708116834920073412634),(994,123705729720470),(997,119311441690777),(999,37783211921949166198521888),(1000,8043645194137707954209),(1004,7600923336368410181665),(1005,864778000075456545),(1007,94905288935630121780789279),(1008,8302003222551797006486),(1009,100616052662425),(1014,15705358442),(1017,139103053766856),(1027,123709622509772),(1030,113647550407924927855714425),(1032,1917158),(1043,1950094376806252576),(1044,1013410532143898771),(1048,64987621918987124745617555),(1050,1932094823784398922),(1053,136903762043084),(1065,1008924528125067360),(1066,623984046342550349375679430734),(1070,968374535870193809),(1077,972895731307503763),(1079,136903761952921),(1083,12886097984),(1084,4612231004015582208029),(1086,13825622094),(1087,9150404801458388541468),(1088,127008023109782),(1090,981883686357368922),(1091,15033581664),(1092,8043618171438351753274),(1096,29319808829440772280672285),(1098,8302003220902327795859),(1100,123617277192009961460531234),(1103,5111707020012651614580096152895518),(1104,1040449725315375251),(1105,10201194520),(1106,34155733486830477442940945),(1107,74962034455349986360827996),(1108,9298276029017134923869),(1109,102816485294234),(1111,940940819941210074808477777952),(1112,12214460470),(1113,106115086680118),(1115,13825916982),(1116,11437373171306854801433),(1117,15200680102428179562528),(1122,1666395639909113906),(1126,120410416431258),(1133,792357796619728951528634843168),(1135,9150593984536695742522),(1139,1139531116342493384),(1145,127008023109655),(1147,2150178081741049480487137934950431),(1151,1040449724308774976),(1152,8486367044206531452959),(1157,127007485247511),(1160,16926990841650492131721238),(1162,1040455773166624921),(1166,856730677555863171586124382286),(1171,15436726385),(1176,8043744286519219970071),(1177,1884366),(1178,203424282624101),(1180,8265069192108837552161),(1184,9298122867041077305433),(1187,123709286916241),(1188,4543799549295761414899856572866592),(1193,1013431426891784399),(1202,810744701695393960),(1206,7121294495597609738408),(1211,106690950599804599530684447),(1219,37782326473739374294351901),(1220,98967590625448),(1221,13893189833),(1222,1884334),(1223,1425511),(1224,3383583),(1225,309512515282083774287235506198),(1226,8670983143871089336518),(1227,9150621011629736509529),(1228,9150593972441799458873),(1229,1117015863091658841),(1230,10551947470165694996502),(1231,96217939026073),(1234,3449209),(1235,36574175444400737622622240),(1236,8264979067335235330075),(1238,123709890977992),(1239,26599578134303431016497166),(1240,29622040279825436851494950),(1241,36574286124865180886564896),(1244,8486484160886587252763),(1245,2892063),(1247,3383611),(1248,2892091),(1249,1035907085978312785),(1254,14020088496554242416693),(1257,116562259992721),(1258,309521583221999196218746953783),(1259,98967791960232),(1260,968380033428332691),(1261,981870488190722141),(1263,12214255646),(1264,864776897878794299),(1265,10738720915),(1267,128655813443690),(1268,1008911879446331425),(1269,1884267),(1270,121510599196879),(1271,10551947470165694996494),(1273,102816485187731),(1274,1008911880251637793),(1275,123708951281809),(1276,123705729663121),(1278,11437526296992653131814),(1279,11806479192865622130736),(1280,98967926169768),(1283,2629947),(1284,309514328670813196232205615135),(1286,8633945479504779223065),(1289,16644915320),(1290,1139513522008596634),(1291,968361891486449817),(1292,118208238706841),(1294,11437373169657520209951),(1295,3514721),(1296,98967590600871),(1299,3121473),(1300,1135036313882042570),(1301,1040432681274695703),(1302,3383643),(1303,106390084357094681826557981),(1304,2842939),(1305,3416379),(1306,2580767),(1308,8265136760946588352608),(1309,29319845686888028388589600),(1311,837756952402681914),(1312,33853022344527157685223464),(1317,3383607),(1319,2629943),(1320,1040451924674601105),(1321,26297162157928486757777430),(1322,3449175),(1324,26599578080260235488083990),(1325,3383639),(1328,86748064946293707244830742),(1329,1040432131183337622),(1330,129207314800794),(1331,1396148323769171990),(1332,9150593984536427307062),(1333,986405429805555859),(1334,3416445),(1335,3514655),(1336,2434136759790973803798492227059736),(1338,13825720350),(1339,113262583488576),(1340,13825998912),(1341,4280040989702083723286),(1343,136354542354552),(1345,842261101920067731),(1348,29319845722916825407553568),(1349,1121523315238363334),(1350,13825671192),(1351,1008911879848075288),(1352,9150296712870456139806),(1353,18136064257745605194104854),(1354,1414163272303042586),(1355,986406526632845459),(1356,3416411),(1358,7674741838960152158348),(1359,1558296054712688666),(1360,15704768542),(1361,127005875364010),(1363,1134992872366907451),(1364,8486340029205837258813),(1365,15704965174),(1366,1040455223813529757),(1369,126456119107681),(1370,8265123215508995563547),(1371,972895731307700371),(1372,118211795427475),(1373,1917031),(1375,842274297670213779),(1376,8523404687681785553040),(1377,15436529718),(1378,128657894260832),(1379,1135030266030686301),(1381,138554371612844),(1382,1117021365952241871),(1383,128657491878086),(1384,3383667),(1385,3039553),(1386,986375740105891990),(1387,968376734893449369),(1388,460560846853634004508767567904),(1390,1711436585998450748),(1391,11806208971939439173661),(1392,94018915770523),(1393,3039543),(1394,13893156945),(1395,102816753819802),(1396,9150593986729276547159),(1397,127008090284239),(1399,1135043456143368222),(1402,11812519982),(1403,1008926723725811808),(1405,240187873709296282649447604250),(1406,1396148323836420118),(1407,1116976274834137143),(1408,19647258443765338347929626),(1409,15705260122),(1411,129207314800838),(1413,129205167063215),(1414,2213875032013177929754),(1415,7084369466306188484638),(1417,1121523315238363340),(1420,12685009069),(1421,11745444009),(1423,1135043459364593742),(1424,1058466323049865370),(1426,65289410557456870878118033),(1427,1116998272919207993),(1429,1013428127551529110),(1430,127008023109834),(1431,8117414157133615882380),(1432,1058469622188785869),(1433,64987289796530653948436616),(1437,7637875372410832879761),(1438,68462949890891963628448042178331508792),(1439,118208238706835),(1440,96721149830542548432846878),(1441,1058472368820109487),(1443,123709890486426),(1445,129207314800841),(1446,8043645193034236928064),(1448,1058466322915647686),(1449,16643981359),(1450,52174349017583590204059190791487496238),(1451,15235342503),(1453,56523739139064219654430750),(1456,16926990841650492131688462),(1461,9150449851753615007760),(1462,103371201042062459512487958),(1463,27808651491856696322809878),(1464,176479401689170),(1465,27506309415035391927640086),(1466,4612172457219889520669),(1467,106113543618705),(1468,87421711704209),(1470,1040449725517127830),(1471,12765709902292852490266),(1472,35062206468091818094813210),(1474,120407261962397),(1475,26296202859679909463449626),(1476,29319698112917294823981078),(1477,26599578080272879938953242),(1478,12987052816778052313120),(1479,14352044313792586801162),(1480,15975443353523980795952),(1482,1121525514999652527),(1483,8670951612624504479890),(1484,4612122915974116933661),(1485,113813010128967),(1486,124806851977367),(1487,29319845736435318991872026),(1488,63145347823020697107979014712485896223),(1489,10551929453568162258970),(1490,542278793642921171429886263318),(1491,9150593953747551846433),(1494,1687659),(1495,117269494144196338226946082),(1498,8707921672962785788108),(1501,869297544366366874),(1502,16644882552),(1503,702645114417717281),(1511,1116992773347090489),(1513,8486484144393913065499),(1518,1414215499172503594),(1519,29319808824933322819051542),(1520,16912449583),(1522,12618505302596712546326),(1524,1013393482733314071),(1525,114860719424487787185266717),(1528,123709487833241),(1529,2398324453952106733582),(1530,15237942961063468875798),(1531,269902967976462551764787347462),(1533,37782510941183411803652118),(1535,3039579),(1536,129204361732241),(1537,118208171548817),(1538,309514329630138468605683433504),(1539,11806461178467179749408),(1541,972895731106177177),(1542,1040445877025063113),(1543,11806461196059701379097),(1544,4612231016111217016920),(1545,1121523315976626377),(1546,29319808829436374502596625),(1549,222108463186019),(1554,14905428604010761609222),(1555,127008761258150),(1557,29319845686869884500394006),(1559,63475173277808086433841299),(1561,101167352111263),(1562,864793393506418749),(1563,1860102650487038022),(1565,106114617491601),(1566,1040451375187288265),(1567,995411526864330902),(1568,262473513392659557448776220682),(1569,87421711761553),(1571,37782916796570231252451357),(1573,837770147146154130),(1578,11806479192865622130720),(1579,990912328638898323),(1580,11806479192865622065184),(1581,14462706746241732370438),(1582,846779546498138282),(1583,262473514573395310948597170186),(1585,9150512885652569923662),(1586,113262180835386),(1587,14020088505352482938909),(1589,10671538209),(1590,130306826453197),(1592,13825949754),(1593,123616834470152191827386402),(1594,129207314809039),(1595,711654512695975969),(1596,56221802868091243956281433),(1599,100617059377297),(1600,10551929453568162258958),(1601,13892198475),(1603,19647258430245742634549270),(1604,129206509478033),(1605,1058460275534569670),(1606,86441553801713007995387935),(1608,12987052816778589241376),(1609,8633787881006215995425),(1611,990912328840200339),(1612,990912325082046547),(1613,623996741318188052621787824276),(1615,75263602025642968384438417),(1617,15704342607),(1622,136354945843346),(1624,1040432681274695830),(1625,1433746),(1627,1396148323836420134),(1629,11806208973588706598929),(1630,968376734960574611),(1632,87421711753363),(1634,8523413693780991590574),(1635,1058470171944542378),(1636,13651113082135461191735),(1637,129204025663563),(1640,1445686270402904102),(1641,9150598470542459920441),(1646,14462706763836066160646),(1647,12349530278),(1648,10603585566),(1649,1884207),(1650,129207784546474),(1651,12617969311018801094687),(1652,1058466322848080019),(1654,12987070831177165439005),(1655,26296202859679909463449614),(1657,986376289995923603),(1659,1884306),(1660,56826413423925238221193367),(1663,6899870500373311791134),(1671,824250002012627091),(1672,102816753819818),(1673,101716571013289),(1674,1139513522277163178),(1676,102816082665626),(1677,1687599),(1678,1135026963334570077),(1681,968361891486474387),(1682,106115355115578),(1684,11585118260681968443421),(1688,1058470170803527855),(1691,9298140900131283918875),(1692,106115086909494),(1694,12987016787981905813536),(1698,136355079987368),(1699,9298140884736309698590),(1702,123708951314577),(1703,1117015867252736089),(1706,1558295504688332826),(1707,67707742032707874103959633),(1709,837770698043064486),(1710,114910240571529),(1717,9298167934925336166493),(1720,91267048939569),(1721,29319845686888028321480733),(1723,1121516168412782793),(1727,56825306493165181198278796),(1729,69823362217046124644319377),(1730,824246703410618515),(1731,515045625596097268704669745178),(1733,9298217483321558556819),(1738,8707921672960638042284),(1739,12349530258),(1740,100617059295383),(1741,9150449853955188408377),(1744,1135036313881641130),(1749,26297162157928485549760526),(1751,12952928352),(1755,9150625516330956480680),(1759,124806650757288),(1761,138546586230896),(1762,8043627195683057156252),(1765,1008911880251703329),(1767,309520072249192106574746091552),(1769,37782289463144991374442527),(1771,1040432681274720431),(1772,950361788238839958),(1773,1040437628540108969),(1775,8375664084311025746090),(1776,1139513522210095258),(1777,118210453299353),(1779,1053941280395296874),(1783,27808651527870649867649046),(1788,138554170458236),(1789,7600923335263932358715),(1790,1008893188151312417),(1794,11437373169657520111647),(1796,96722588789153246367678496),(1799,118208976855191),(1800,129665559276916373820473366),(1801,1396207697665654839),(1803,8486213926217247629345),(1805,118761685672083),(1806,206716307021912),(1807,103366643867802),(1808,240186664156269352916145717279),(1811,810742502202146832),(1812,1135036313881764015),(1814,66498483964537087903039633),(1815,76472675473257231524511897),(1816,986401578629161038),(1819,113643491624268673533354039),(1820,56826413324833400894414988),(1821,9150512907648506642489),(1822,123617129618052973334986786),(1825,98967590600816),(1826,13651032017342168522807),(1827,13651612981694099316791),(1828,37783396389387154447810586),(1829,9298212975316300472413),(1838,1008893188419747873),(1840,864774698855833633),(1841,1008923974476628057),(1844,9150422813660022513722),(1845,15436873824),(1848,8634085138376321482785),(1850,1425521),(1853,124808999657623),(1854,8043649714780571410522),(1855,12765561280206010277919),(1857,15436333086),(1860,1008911879848984609),(1862,7896044216647773003834),(1863,7895909108658951888924),(1864,118209782218911),(1866,14362042451),(1867,55616380669045303061651592),(1868,12987070831177367224352),(1869,128658297012282),(1872,15436562490),(1874,8265082711157144895632),(1875,1117015867252408409),(1876,981871590654828571),(1878,15033172015),(1879,12987016787981636984849),(1881,675606471069343827),(1883,27808651527885493341773846),(1887,864778000343957537),(1889,8634085138375918829601),(1892,8265123235304366096417),(1894,1917134),(1896,1878033483897847834),(1897,981897974974726225),(1898,7600923336367873310753),(1900,1008911880251736097),(1902,65289927079803932852248712),(1907,124807120396443),(1909,1008892085954682913),(1910,9150593972440189042721),(1914,11812552750),(1917,71032435529555147406688412),(1918,8523382168583667310797),(1920,127005875372078),(1921,19647221500728248306376718),(1924,9298167939323516395550),(1925,1687726),(1927,124808530092199),(1929,1058466323519627465),(1932,968379483672469568),(1933,215419400557778545337688121373),(1934,26296313544650700127199258),(1935,1400667868462891030),(1939,11409866798),(1940,7084369463005371957271),(1941,8043645194136902647841),(1942,129205166981166),(1946,2398324453952576544793),(1947,96722736381093845670412320),(1948,8301958157414907936913),(1949,106115422871725),(1952,12765583798203610259485),(1959,1013426478417846350),(1963,102814874558576),(1964,5111627763134643937737742280294422),(1966,309514329630048393312789061646),(1967,12987052816778924843040),(1969,869298093518168209),(1971,11843354666614263267366),(1974,299616551934913580619228512281),(1976,12765561280206345822237),(1977,916151800548384049512738865168),(1981,102815948218414),(1983,129204428857517),(1984,9150449851754554531870),(1985,1116998272918880313),(1986,96718677800160054364004384),(1987,864777999537807390),(1988,64986551913254707258335368),(1990,9298140911124588765262),(1993,1135009371148263485),(1994,4462669911486872350414054800654482),(1995,262473514573408822846990909450),(1996,8265006136765312401441),(1997,986393882181984320),(1998,15705047104),(2000,27506272463000450896314394),(2001,105563854987328),(2003,15436611648),(2005,138553901154417),(2006,16913318012),(2007,15436767387),(2008,36573400654127493898756127),(2011,64475265903537215234865257122017591328),(2015,16644685944),(2017,27808651554922486080708630),(2020,4543710409148386094868209466605594),(2021,111830250545357214578073655),(2025,1425515),(2027,7859263322892843270280),(2028,128658297323616)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2505101 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6c75f851f036d 0x15f462b4191895e 0x59407484af0322 0x5965a3855081d3) (w 0x1e140c985d50a39 0x6c0b281211f36 0x118a0b2c17b152e 0x7940cb8e271a9a)) (q (w 0x3e6c3c281e903ce 0x2a5c00d81210a96 0x5ec0ba816502f6 0x2a3c38b8ad482cb) (w 0x6c44388770342 0x3a40b2817b152e 0x64450b85908323 0x3a40b2817b0036))) (q (q (w 0x48436f8af68323 0x3a454b81650322 0x11b2074c01b02f6 0x13e4575412193a6) (w 0x32c16a8f1882cb 0x6461108c6b0036 0x18c03382290039 0x6c03a851c803b)) (q (w 0x2fc428e407597e2 0x6c43b8007033a 0x64403a817b1a46 0x3a440f4834c80eb) (w 0x3f5c25580fd002e 0x6c4a38c0b09a2 0x32c28f817b0d7a 0x16f461f85d48327)))) (q (q (q (w 0x5ec065851f0326 0x27e406884628327 0x201c224801c832f 0x2d1a0cec17b0a36) (w 0x16f44f1858900a2 0x5ec0cb8d4d033a 0x18842e740518326 0x76c0f3875f1596)) (q (w 0x5ec59f86b903be 0x3a402884930852 0x1a32028c0750322 0x251c40386bd156e) (w 0x1d7a03ac4950036 0x2ae43ec406b80d6 0x1ac31e84631e9e 0x14400d807501de))) (q (q (w 0x3b741168d5c80d7 0x1d628f817b018e 0x1d4c003818b10ed 0x3b5431e8418800f) (w 0x6c028806b0323 0x64e17b895880d7 0x5720cbc9390c7a 0x214a035c05100d6)) (q (w 0x57600d863d05ee 0x29c20cec2850021 0x18ec17b41bf8426 0x57c00d8aeb01ee) (w 0x12343e58aeb01ee 0x14400d8dcb13ea 0x1d4003415f80d6 0x6c24987db02fe))))) (q (q (q (q (w 0x1ae0af806b00a2 0x1d659583e90b4d 0x147c0afc5bd0e0e 0x5ec3ed89f502fe) (w 0x60418841cf8036 0x1e438381ed84be 0x6c0bd85bd00ea 0xf7203ac05100d6)) (q (w 0x39c40f78c891572 0x3dc03581cf0c82 0x82600d805100ea 0xf4400c8b3303dd) (w 0x5ec03a8ed90412 0x14403581cf0036 0x6c4c780f680eb 0x3de02880750a3e))) (q (q (w 0x4dc00283970d85 0x19c4f68017097a 0x5ec0f780f700c6 0x14641ee803701d2) (w 0x3b6403581cf0a46 0x14400d80750a3e 0x2cec403815e80c7 0x73c0318dcb1d7e)) (q (w 0x1ac028801b02f6 0x23471640639266 0x26455c84f307ba 0x1af40f74067818e) (w 0x1d6031801b00a2 0x3f41a285c304c1 0x26455c8c9f164a 0x27d42928075018e)))) (q (q (q (w 0x18c35e8dcb1db2 0x18e028801b02f6 0x97432186231ce1 0x2340ab82ed000a) (w 0x3b7427980fd002e 0x24e404c80c702f6 0x1b0a03ac0510036 0x1abc03a85250036)) (q (w 0xf7401b8451088a 0x18c55c87070b26 0x3de2918b2480eb 0x234450815d1271) (w 0xdc03381590a3e 0x5ec07b83dd00ea 0x2ae406380510036 0x2ea03ac09900c6))) (q (q (w 0x5ec03a89f50a3e 0x1d606380510036 0xc442de818100f1 0x3b6412f851f187a) (w 0x3a400d817b00ea 0x1d6031806b00a2 0x30f455681ed00f1 0x3a400d817b0b7a)) (q (w 0x1e6031806b00a2 0x65a05dc5ff0021 0x14403c806315d6 0x147c0f740638036) (w 0x14400d807500c6 0x1d6014846280c7 0xdc00e40e98c7a 0x1e4403851b003b)))))) (q (q (q (q (q (w 0x18c6e58ebf0fb6 0x6c0bd805100d6 0x28c1c2815680a3 0xe2471c81ee80c7) (w 0x372c028817b006a 0x1ae00d89f51db2 0x5c7c48227098d 0x2640318159000a)) (q (w 0x5ec0f78123018e 0x27d476c8dcb00a2 0x20c2031c06b0036 0x5c1ee8005059e) (w 0x48c0638099164a 0xdc0f787cb1666 0x3b644fa806b00c6 0x14400d817b1b96))) (q (q (w 0x16459981e8800b 0x166002817b006e 0xe1402c8e3903d1 0x42a02cc05102f6) (w 0x1ae40f480c7059e 0x14400d817b00b2 0x1c1a02cc0050a3e 0x16f407d809b0032)) (q (w 0x251c046808f0106 0x5ec0638ab909e6 0x147c35c80510036 0x162406d8e4280c7) (w 0x164002806303ce 0x16403181e480b3 0x5b40034059800a 0x5ec28f805902fe)))) (q (q (q (w 0x249a02cc0050036 0x3ce42de8895155a 0x13cc2558083128e 0x55454e40638052) (w 0x18c04484ef0b7a 0x1440918e1b06c2 0x3afc3ed800502f6 0x251a035c01b00b2)) (q (w 0x22403585b11936 0x48c4f9806300fa 0x1ae40bd86bd00a2 0x16400d8ebf0fb6) (w 0x61c43b4063800a 0x16d400e406b8ea6 0x1ac031851b100e 0x16475f87db0a3a))) (q (q (w 0x16002801b02f6 0x765b5818b1f01 0x7940ec86bd0c15 0x1440028cbd03be) (w 0x44324875702f6 0x1440bd8cbd023e 0xb6c0b94059800a 0x5ec2c880cb045e)) (q (w 0x16402880050036 0x1b8c0d084be80c7 0x1640318ad7151e 0x5ec00d8051000a) (w 0x32cc66285f6800b 0x69c691846303be 0x30c3c9401b90ba 0x4743c9405182e6))))) (q (q (q (q (w 0x3b0c0cd883f00a2 0x5ec2ce89031ce2 0xad400b806080a3 0x1441c8838f1bce) (w 0x392c4ea405982f6 0xf7426585511296 0x14007814d081e 0x23ac1b380d911a2)) (q (w 0xad41ca897f0702 0x1441c8838f1bce 0xdc08180ff12fa 0x1640aa81510292) (w 0xe446f38347002e 0x5e028817b071e 0x1e9a02cc46f1251 0xd0c030c3c30562))) (q (q (w 0x3d8c0bd80351bce 0x24a201ac051002e 0x15e446840638c7a 0x35fc082855701b2) (w 0x21844a580bd00c2 0x35fc475811d024a 0x1e4c04c8e39165e 0x3c0bd8017006a)) (q (w 0x14406c88d1000a 0x5c0cf881a802f 0x14044f3401784b6 0x206c1438792806b) (w 0x324c0cc87f7032a 0x25fa00bc017107e 0x1afc35d897d0f7e 0x267c41f4051802e)))) (q (q (q (w 0x24ea028c7a700a2 0x1446f18061806a 0x23ac541879280a3 0x18a028c1af00a2) (w 0x1fb42e0897b122a 0x392c01a876c80c7 0x234405e80170d76 0x252c028886101b2)) (q (w 0x6fa035c0631276 0xc1c1808f5f06e2 0x29b436a8787152a 0x1be437d89911466) (w 0xb1405e8ba3170e 0xdcc039820080f3 0x1ce1978a710e5e 0x13fc03982df1399))) (q (q (w 0x3d7c2d4821309f6 0x1b543c38afd0602 0x1be437d899114da 0x13ec53d4073858a) (w 0xa03ec49f0cea 0xa04005845f0c62 0x1cac50f83010b56 0x702047c7d70faa)) (q (w 0x1cac0f183010016 0xc5c56e879106e6 0x23c4f38f5f063e 0x43c08980731902) (w 0x1f41d280df00f2 0x23ac16286bb12fe 0x2184031893b017a 0x5c06c88d100a2))))))) (q (q (q (q (q (q (w 0x279a039c88f12c6 0x28743948a1f1ebe 0x23ac162801700e6 0x14443080d911a2) (w 0x1662039c0631276 0x11cc2cf846f07be 0xfe4006807a80f3 0x1664673807b8b5a)) (q (w 0x2e1c6778025017a 0x28743948a1f0ede 0x258c4478035058a 0x36446888eb002e) (w 0x18c49d805110c2 0x1aec4bf80730ada 0x1860318060804b 0xf7c22e847300b1))) (q (q (w 0x29543c384e70b5a 0x16600b86fb1322 0x2c122870f0389 0x1ca418082130502) (w 0x339c03d84e680fb 0x44c03e876f143e 0x18402c8ba3021e 0x18c49d80bd002e)) (q (w 0x258c447805110c2 0x36446888eb058a 0x1aec4bf80730ada 0xfe42d64059804a) (w 0x15b4136829509ce 0x4c01a84e680c3 0x2344031893b017a 0xd6028886101b2)))) (q (q (q (w 0x2a541b983710da1 0x84c030803504b2 0x1b5452a87870602 0x1be437d89911466) (w 0x1cc01280591902 0x23ac16286bb12fe 0x2f400b8963111e 0x36446880631276)) (q (w 0x3d7a012c05110c2 0x49c4be82e90aae 0x5c0dd86bf0702 0x94031893b01b2) (w 0x28bc4f3403580d6 0x26443c38035107e 0x234449d80171746 0x25fc028886101b2))) (q (q (w 0xc0201ac0630d76 0x26445258c810016 0x229c4bd4051817a 0x279c35d897f0d12) (w 0x6ec1c082e880b3 0x1642ab8571107e 0x1aec4bf8035020a 0x206a012c0d9004a)) (q (w 0x25ca01ac025141a 0xd44bd863b01ce 0x9440d86bf12fa 0x1d3a012c0d911a2) (w 0x2aec01280170d46 0x16665183cd1276 0x9440883ef159d 0xd4651892900b2))))) (q (q (q (q (w 0xd639582fc804b 0x2a52012c0250f4d 0x28cc072813d027e 0x2bf439487250dd6) (w 0x5c4d3897a80b3 0x250a031c0251206 0x20dc47c89511732 0x1ce79d801080d7)) (q (w 0x4203dc2390021 0x87c008407d9a32 0xa5c23083ba811f 0x253c49684a3022e) (w 0x28e10587968137 0x1c72038c07111f5 0x177c3ca40c3898a 0x1574251866f04aa))) (q (q (w 0x3a643c38ad114b6 0x29541ec84e481b7 0x238206fc9a50daa 0x157475b40e59eb2) (w 0x39447140e78946 0x3de1548f7e81cb 0x1c4207dcd310021 0x250a07ec1ff0382)) (q (w 0xe9c5aa40ff9352 0x962085cafd0207 0x3164204873d00a2 0x4de1b782c518e6) (w 0x4f675385010965 0x37ba09fc7a11b6d 0x128c08b896b01a6 0x2ba428084ff017a)))) (q (q (q (w 0x25320a4c00f14d2 0x42c62c414d8826 0x42e3a3872b0db6 0x1d7a0a8c0bd14cd) (w 0x153447840818102 0x3c47088dd11be 0x3e044d3886282ab 0x2dca0abc85110ca)) (q (w 0x19044684159817a 0x57e1228cdc82bb 0x23ba0b6c7070b79 0x20aa04dc0bd0136) (w 0xdbc43c848f01e6 0x65e1b78b80832b 0x24b20ccc14f1961 0x8520cdcd3d1ebe))) (q (q (w 0x38744b541a18992 0x81c0198198837f 0x7161b6848e8333 0x2a520e7c0a90331) (w 0x241c46a898506de 0x796054873083b3 0x1f7a066c0cd18f1 0x1be45198993053e)) (q (w 0x8440d041ed933a 0x1d1439483af196e 0x24441b583690092 0x235c162831d091e) (w 0x2e7c2ae889b12de 0x123a024c1170c96 0x257446481a186de 0x7b2024c1170092)))))) (q (q (q (q (q (w 0x79608b836f03ca 0x3a0f6c8890875 0x3e14497416582ca 0x23d446e892d1186) (w 0x24b40668c6283ff 0x82641387b28403 0x25e2518117012d 0x2e243e580ad103d)) (q (w 0x3f22108c4f912b6 0x29a428082c5063a 0x8866c3846e843f 0x42111c50102b1) (w 0x242a0f2cdd303ca 0x1cdc537899d191a 0x76608b88d503b2 0x1fe460a80cd1335))) (q (q (w 0x33610381c90c7a 0x18f43fc8ea71829 0x8a406684028453 0x8040e78b88819b) (w 0xf2421541cf840e 0x16fc25185010ec2 0x440e78511001e 0x45c066892d1a36)) (q (w 0x1b9c766860d08fa 0x73e73d8198819b 0x254232833d1455 0x73c0078d831d4e) (w 0x58c103813f0c7a 0xf245b940958806 0x3c25185010ec2 0x4fc2df8bad039e)))) (q (q (q (w 0x254785892d04e2 0x31c422d80cd0dce 0x142c1508a40812b 0x11602285c5078a) (w 0x19c25a84d11f29 0x19e0dc84f3187a 0x1ad40b082f50d09 0x1f2c28c8635006e)) (q (w 0x1143fc81b900ce 0x2e7c2ab85590ab6 0xdac1b480a9001e 0x2e1c40e836713c2) (w 0x1054247842d0142 0x58c4698f830696 0x12431e81c9022e 0x9d201bc5d70392))) (q (q (w 0xa941e288a5007e 0x30f42c980670fd6 0x24bc27c850b0152 0x203c1b38dfb001e) (w 0x104c0d089a71222 0x38ec1628479091e 0x248c43d892d1186 0x45c0b180371256)) (q (w 0x116c373809518e2 0x79431e80dc806f 0x12635c892e808b 0xdc638804503ca) (w 0x234c0d080dc808b 0xdc0228c71022e 0x122033c1c90c7a 0x19c49688c30342))))) (q (q (q (q (w 0xdc0228c71022e 0x11635c8950806f 0x237a01bc03708b5 0x19c2024c4f915d6) (w 0x1244d380678626 0x23b4471863f0022 0x83c6ad409591de 0x186c55140a185c6)) (q (w 0x353409f85c1019b 0x19944068e9482c3 0x1cf43a08ad1134a 0xa943378067075e) (w 0x1ae42df87e711e2 0x18fc008813f02c2 0x238447788ed012a 0x39ec4404095806e))) (q (q (w 0x26443b381988373 0x35c40e4c3af0e7a 0x4fc0ef81e10626 0x260431f8011040e) (w 0x3c75380968453 0x29844ce422d92b2 0x73c054800f1d4e 0x8be4ac813f0332)) (q (w 0x8720dcc1b90449 0xffc1fe8a990652 0xda46aa875b03c6 0x704121821906d6) (w 0x156c05a8b010eee 0xa04023804b0ab2 0x9545b9827b04fe 0x3c753822d0946)))) (q (q (q (w 0x8bc0088fd30372 0x175c4ac889312ce 0x3a10cc11708ae 0x13e4280821d95d6) (w 0x1fc4117c9a7045b 0x282118c1c9054a 0x28610382310626 0x2dcc0f480c5073d)) (q (w 0x31fc00780a913ae 0x2840e78c010332 0x18fc008813f0b82 0x25401b82290432) (w 0xa2c11d83b48143 0x16a10cc2071546 0x1ea40f4809f020a 0x29840b3830308da))) (q (q (w 0x2ba4054861b110a 0x2a8c63f828b1802 0x8640e7800f0332 0x2c0c0088207027e) (w 0x2844a689430c7e 0x37204fc095006e 0x19c0e440a183ca 0x58435c87fd054a)) (q (w 0x2840f2863f0022 0x19e01b809f012a 0x19346eb83130d29 0x269433386a9057a) (w 0x1cfc3a08ad114da 0xdbc3378c590e7a 0x16fc3f78951054a 0x4409f81610d72)))))))) (q (q (q (q (q (q (q (w 0x19c4a7894d0c7e 0x19e01b8095013e 0xdc4698f83082d 0x269c471409580ce) (w 0x27e02488ef1b36 0x1bfc4f780551339 0xb1436587210f66 0x2e1c485891080ab)) (q (w 0xdac1b480550632 0x45c2eb82a50812 0x1c640a44055858a 0x3c25181590ec2) (w 0x28646a82c512b6 0x2bac1f78ae50421 0x1543fd8c890142 0x23540ec897d0d46))) (q (q (w 0x115c2eb896b112e 0x27c08b863f0c72 0x37601b8067012a 0x156c51687771aa9) (w 0x1e1c020803f016a 0x324404b8b7304aa 0x121c575800f14d2 0x26645b5886d0156)) (q (w 0x45c22b85d7063a 0x5944d34097813e 0x1f943f884130293 0x2f475788c882cb) (w 0x2a4440800f043e 0x1d144c88a1f133a 0x59415283af0e7a 0x27c08b8163012e)))) (q (q (q (w 0x20ac05285fa812f 0x88419c80a913a6 0x3c53484a316e6 0x2f3c4cc80ab00d2) (w 0x59608b8313063a 0x220405580a9010d 0x269c464408795d6 0x21c007821f02b2)) (q (w 0x45c06e809702ca 0x58c04a8639013e 0x522043c067006e 0x250c4638413063a) (w 0xdc043894f129a 0x2fa4488408780ce 0x23bc35c81d8812f 0x2bac1f7899481bb))) (q (q (w 0x4c282815e8293 0x339c08a811109d2 0x128c5d180bd1c0a 0x292c52d8149001e) (w 0xebc396873d1322 0x21c422b85d7054a 0x13a41fa877082bf 0xf7c00784a3017a)) (q (w 0x1f9c249846f01aa 0x37445e8d9b02be 0xdc0338087012a 0x159405a877682bf) (w 0x28b4010899d1aaa 0xfc39e873f1322 0xdb47818cbb0082 0xa940a4882b001e))))) (q (q (q (q (w 0x2dac4368aab01e6 0x45c06e8457063a 0x25a0b2c6390c7e 0x2bac055851f058a) (w 0x35542b28776812f 0x1cfc05a8a2d0042 0x321c020803f0e7a 0xa941b68f0315be)) (q (w 0x21b407987e51056 0x25c0078f1d022e 0x115c31f863902ca 0x6543c6403f822e) (w 0x3c1ef84a30776 0x45c01f80d513ee 0xdc04a80dd02be 0x11201fc08700ce))) (q (q (w 0xc7406a89310f5e 0xfc470894f118e 0xde01b8067010e 0xdc0c7807512b1) (w 0x58c31e8938807f 0x1962022c03f006e 0x1d1c3de87cd0626 0xaf43d98ad11bae)) (q (w 0x24bc3b0866506de 0x4fc35c85bf163e 0x18f45d68011125a 0x3c2518c650c7e) (w 0x11401f8037000a 0x65c497406788b6 0x45c31e86b9163e 0x116c002800f18ca)))) (q (q (q (w 0xfc022806701de 0xccc0a7403f806e 0x18fc00882070ce2 0x63c4ac81631b96) (w 0x106c3b78be4808b 0x1d3457e85430e52 0x1140778999017a 0x3bb476480ff0946)) (q (w 0x63c007816301f2 0x11601f8037000a 0x1064033c0e31039 0x58473a407582f6) (w 0x31400340878fce 0x1f6c3b082bd14c6 0x4409f81610b7e 0x1d4043863f0c72))) (q (q (w 0x61c0c58163014e 0x128c022803f08ae 0x1e01b8005001e 0x5ec20c806709b9) (w 0x1f9c071880880cf 0x2bf45718f7280eb 0x14007801d0d72 0x5b200ec0ef058a)) (q (w 0x88423784f907d6 0x1d408b801d0926 0x3bc05e8067026a 0x5ec0b184a3000e) (w 0x61c0c0818b001e 0xfc22b8037000a 0x38c4094007808a 0x11400387d11e56)))))) (q (q (q (q (q (w 0xdc0bd8187007e 0x1a4007400782c6 0x22fc23c880b0446 0x12ec47c88fb05a2) (w 0x1fa00eca7711b2 0x32345c386f90d1e 0x52401bc00f02b2 0x22fc16286391206)) (q (w 0x23e453b801d05a2 0xec200ec8d90976 0x174481403f800e 0x6340528639090a) (w 0x23ec2ae846d0242 0x1162ab8dcb13ea 0x7dc50e8e3d0f31 0x1ecc1b987610e56))) (q (q (w 0x19bc7e58b810c72 0x106c02286b91212 0x3ec431f8d550022 0xfc07782c50e9a) (w 0x97c2518a7708ae 0x241400e8005001e 0x23e425d88d9120e 0x58c003887511fa)) (q (w 0x15b42d540078bae 0xf8c233401d88ea 0x704134804d08ee 0x106c33581f70f2e) (w 0x155c2a88553093a 0x11dc132403f8c1a 0xa642d584c3049e 0x7401f8a890d56)))) (q (q (q (w 0x2b445368a1f06aa 0x44c08789bf0ec6 0x1cf439f8745020a 0xb143068c590812) (w 0xf1c25c403f86de 0x1760e1826c808b 0x1c03ac09d0ebd 0x7846cb407f8c7a)) (q (w 0x3a04ac313010f 0x25e49685010402 0x81c04b8095134d 0x11204ac92d1256) (w 0x20cc20585871c62 0x2bf409681f90152 0xb1452589bf196e 0x12747188550808b))) (q (q (w 0x85439287ab0cd6 0x161c384870d03ee 0xa8c1b48dfb0d96 0x1cf41d78c07053a) (w 0xb14209800f008a 0x4404a88c31c76 0x248c43d892d1a36 0x18342eb807f1256)) (q (w 0x1163618c71000e 0x1b9a03fc13f0021 0x22c5904045808a 0x81c5318dd91896) (w 0x22c67481de8117 0x18fc476408b827e 0x29631f8080812f 0x1c022808b0022))))) (q (q (q (q (w 0x2d605e87ae814f 0x6144218b4b0b01 0xf3c357800f017a 0x23bc46a895b058a) (w 0x2f406f40c5884e 0x235c5a587f281ab 0x1e2c06a88d31822 0x1abc00785011ebe)) (q (w 0xbfa06ec4270aae 0x3741e740df8c7e 0x28e441c40dd884e 0x3c05e8f1b0f5e) (w 0x266416283cf0d5e 0x31406e88e31192 0x1c0228427014e 0xec2053ca79008b))) (q (q (w 0x2e6c5c540c5808a 0x2f45d281051712 0x1c4034800f0a02 0x241c0b180c5117e) (w 0x29c213804511f6 0x1dcc0a54045800e 0x4431e824d1306 0x1c618881070c96)) (q (w 0x24bc7048a270d55 0xc14038892b163e 0x1c2ab857d0af6 0x3c2c0ef813e80e3) (w 0x11463880710a62 0x3a40224071800e 0x39d4066813e814f 0x1c603880a71256)))) (q (q (q (w 0xc14083848f1161 0x1ebc1f840a78622 0x13cc25784d2818b 0x3140548be90a3e) (w 0x11405380f3063a 0x193435440cd800e 0x1cfc1b78a6d0b16 0x230c0ff8b1f125e)) (q (w 0x31c435c80cd1256 0x3360388fbf008a 0x31206ec6b90089 0x29c07980bd063a) (w 0x38ec05a892e814f 0x31c406e80a71186 0x1c47df80cd001e 0x254c6064071808a))) (q (q (w 0x109c1e780a7935a 0x1c0228071016b 0x21da062ca7900e3 0x31421380a70a62) (w 0x116003804500e2 0x58c49c818f06b9 0x12442354071808a 0x16041e740c587d6)) (q (w 0x37621380c5019b 0x27d476c800700e2 0x134a038c163008a 0x125c4a380f394d6) (w 0x4862be852b0b7a 0x1ae409088a30fb1 0xc440c3817b0322 0x1459881630302))))))) (q (q (q (q (q (q (w 0x10d40388007008a 0x1c40c083110afa 0x29e4038c007008a 0x97c00380dd0243) (w 0x58c02289f500e2 0x15f421a812081bb 0x11406e816304be 0x2602022c071000e)) (q (w 0x172038cf5f0336 0x3b3202ec963111e 0x142416540dd808a 0x7600e8b8d046e) (w 0x21a04fc09f11d9 0x4fc3d34087840e 0x30940a841218b82 0x44c52580510382))) (q (q (w 0xb141d684090e7a 0x255c280806280a3 0x4b601e875e80c7 0xc74031813f8c72) (w 0x2aac112800f1426 0x37402285c10242 0x1e0228f9d000e 0x11409040638d72)) (q (w 0x4840228aaa8243 0x596022872c82bf 0x5b67c1831d0965 0x5940b687af07c9) (w 0x894007815f017a 0x18c06e81210b82 0x1147ce4063808a 0x1cf459e406380c6)))) (q (q (q (w 0x292c337836f14da 0x1cb457e83e50e4a 0x5b476680670966 0x3c05e8163030e) (w 0x1ae409080ef000a 0x3e74022800700c6 0xa3c24c4007808a 0x18e4f783c514de)) (q (w 0x27f41ad81fb0839 0x233a06eca4b137e 0x1c750412182ba 0x45c18e806282bb) (w 0x12dc1444063858a 0x1cf41d7828f04ee 0x259c4ba806301ba 0xda44c682710c1a))) (q (q (w 0x45c18e848f06d6 0x122a031c2c50612 0x8da06eca4b137e 0x195c63985ab0ab6) (w 0x37439e8787075e 0x257c44585090a16 0xda4031863b134e 0x2b0c162831d091e)) (q (w 0xc2408b898d1566 0x1c0ae8bbd1cd6 0x37615288a480c7 0xf3c25784110fe5) (w 0x104c4cb800f19ee 0xc74096863b134e 0x1de45de8ab31586 0x39ac49984270b86))))) (q (q (q (q (w 0x1c408800700c6 0x57614886ca80c7 0x28b45368ba10fbd 0xdbc39e873f137e) (w 0x196c1948c4082bf 0x1f3c46580270492 0x373c0d0814b02be 0x19bc08b855d1eba)) (q (w 0x1dd20a5cdd306de 0x1c00a416586de 0x6140a58308830b 0x24ca0a5c007177a) (w 0x3a847d6814b0a2a 0x183403180070b86 0x37e40a5c0071cd6 0x1e6a031c00700c6))) (q (q (w 0x1720c2c0070296 0x43c20280b9056e 0x1ebc3e7873f0226 0x3e140d0858b0aea) (w 0x2acc09082c5063a 0x18c1b781850cde 0x3f64003814b1d36 0x3eb202ec0070296)) (q (w 0x18e02e80070d72 0xeaa090c57d0869 0x2dd418840c18182 0x71c6a6841b01c6) (w 0x20640b286510c0a 0xa46c5863b0612 0xc741958ac319ee 0x2ef435185c30626)))) (q (q (q (w 0x15ca0a5c8111266 0x95c3c08117020e 0x1934202826503ea 0x10fc4df89a50d2a) (w 0x130439e87410b96 0x15d462a87cf0182 0x3a841b789eb0296 0x16740318bbd0cde)) (q (w 0x2fda02ec00700ba 0x2dfc35380b9004e 0x1f340b3816906b6 0x2b4437f86db0efa) (w 0x9e2ae87b30f62 0x2dfc017831f1881 0x1b6c5168cb706b6 0xdc43c887870e56))) (q (q (w 0x15741628e4906e6 0x1740038fa6805f 0x32442398c7480bb 0x2e60638c2e80c7) (w 0x41e4f0863b1551 0x52e0b381051749 0x15742008c8316dd 0x63c0038e6a82cb)) (q (w 0x38c70b416980ba 0x5ec0b18901107a 0x1d7a071c9330302 0x38c31d81858052) (w 0x17602e800702d2 0x38e2a08ccb0d59 0x176003805d1f4d 0xa8c1d741698d6e)))))) (q (q (q (q (q (w 0x31fc4eb418b8632 0x18e444741919802 0x84c0e880fc832b 0x16b474c8ed281fb) (w 0x13d42548038832f 0x3f4180403989e6 0x3f61628afd021e 0x3a0a5c9bb0295)) (q (w 0x66e05480bd1102 0x175c57585170ed1 0x70606c8aaa8343 0x20ac47387bf11ad) (w 0x2d2c3db8131011a 0x29a40e0842714ca 0x16740b180d911aa 0x10e41058c248263))) (q (q (w 0x16a424f83f90026 0x26bc0df84e70b5a 0x18e401e8cb28027 0x4fe09f8024837f) (w 0x4141e785571855 0x109c63a8a6508e6 0x3c09880bd027e 0x4fe06c88b28263)) (q (w 0x4c40e0c6c109ad 0x20e45198d288387 0x1fcc2c086f912ba 0x4141e78ba3014e) (w 0x70c2138a651696 0x3c098813f058a 0x18c280814a8263 0x2f43968d25084e)))) (q (q (q (w 0x23bc00780d9117a 0x2c1c56681318262 0x22da098c13107de 0x84c009414b81b2) (w 0x1b5452a878702a2 0x2d8437d8991134a 0x4e16280bd1902 0xc3948a1f1d5d)) (q (w 0xe087811301fa 0x2c0068f1f0601 0x1aec58f8692801b 0x2e2437d8653134a) (w 0x21ec49580031746 0x4c0068163042e 0x3efc05e82c50bae 0x3efa07ec1311a36))) (q (q (w 0x4c40a580fd0a02 0x72c2d640fd801e 0x22f446f8977017a 0x3642ce80fd11ba) (w 0x1b9a07ec00f0262 0x4c407e81138d82 0x30ec3958e1281fb 0x26cc34b847d0f8e)) (q (w 0x178c05c41c38b3a 0x21f405cc4af024a 0x203c3df8311038f 0x3efc07e86bb125e) (w 0x36409888b7015a 0x740fb8632815b 0x18f403a401d8f32 0x71c2174075815a))))) (q (q (q (q (w 0x24bc3df83110386 0x346c00886bb049a 0x3efc06c88b701fa 0xcec35440ad8262) (w 0x38f45198a6d06e6 0x70e0b58b610df2 0x13422f82591711 0x259c4c1801d0386)) (q (w 0x1d4056863d1126 0x9345d685d71f7e 0x36445b82c50d76 0x2e4231401d8262) (w 0x24bc631801f0622 0xb1435d892310f6 0x118a026c0d9116e 0x74026863d013a))) (q (q (w 0x4c4638813101fa 0x34e200ec1310226 0x29a4463860d01b6 0x36443688d51556) (w 0x88c4c0404d8b3a 0xc5d14075929a 0x564006888314c2 0xb1405e84570026)) (q (w 0x2ba428080a08007 0x1d431c863f0006 0x167406c800f009a 0x1a440e400388ae) (w 0x360a3898108f2 0x199c4a8866f129d 0x1c9453787ab133a 0x17d40fc83010e52)))) (q (q (q (w 0x2cb430d8ddb1a8a 0x4435d88810152 0x1704162800d0c7e 0x2bac11280ab0b7e) (w 0x742eb80d90006 0x1aec29a88f08007 0x238402488ed001b 0x167400e800311de)) (q (w 0x24ac608892e8007 0x3efc35d847b173e 0x74001845b022e 0x136280809a8027) (w 0x127427980c710f9 0x24b44978c6300ae 0x3c35d847b173e 0xb1400984f9009a))) (q (q (w 0xc22d814b022e 0xe0018c71003a 0x4e008863f1b5e 0x45c11282c5006d) (w 0x2c0c2e0872d1426 0x1363608942806f 0x7dc21984c10145 0xa5c75b83fb0b8e)) (q (w 0x128c0ac83bb0ec2 0x115c05e804d022e 0x13345be404d858a 0x1d8423c849d102a) (w 0x5244a180ff12b6 0x13400782250b7e 0x9c422b85d7058a 0x4fc01b860d0026))))))))) (q (q (q (q (q (q (q (q (w 0xc692801d0006 0x4c00181128027 0xb5c01e81de8007 0x4e00887a70c7e) (w 0x2562001c6bf0005 0x25347d886c103d6 0x4c31f88ed1302 0x1400780d901de)) (q (w 0x7635f80110006 0x261a01bc72b02a1 0x6fc00b403d8ace 0x161c17d404d89ae) (w 0x134213862b079e 0x20c3dc404d800a 0x3145908b511bfa 0x160409283eb1e26))) (q (q (w 0x1d6674842702f6 0x300452884db05c1 0x1d41698e5d1912 0x109c1e781df19d2) (w 0x134041c17b0b82 0x1b0400e800302c6 0x150c30882dc809b 0x128c00b813d0e9a)) (q (w 0x2c0c26b8a13022e 0xb14002800f017a 0x195204dc0d901de 0xa2c1018a211cfa) (w 0x7cc2a482b11802 0x3e82050c17b1286 0x18dc119861d0836 0xac46448c010512)))) (q (q (q (w 0x3640778005001e 0x6f470840a38d76 0x3ec47e585630f62 0x28c5d3825b01c2) (w 0x45c05e81630d76 0x183425187610b8e 0x3c22b82710136 0x36407782c5000a)) (q (w 0x128c3b081f70f2e 0x3c2eb81630142 0xb141388457000a 0x26c30680d901de) (w 0x1aec26a86e08157 0x58c05587050276 0x238a055c0d901de 0x238402488ed001a))) (q (q (w 0x284382400d91de 0x18342df88f702c6 0x34162809b0156 0xc0778005001e) (w 0x74138845701b2 0x3636086bf009a 0x56c04483b31d2d 0x24bc60885570aa2)) (q (w 0x5c435d80990032 0x20cc718880f0a02 0x118c049863d125a 0x3b340f981830312) (w 0x3c0bd81630dce 0x1afc0068003000a 0x33245ff8a9e8033 0x45c35d824d08f6))))) (q (q (q (q (w 0x1400780d901de 0x31c435f86e708b6 0x1b0400680030032 0x3f4c00b8ac48007) (w 0x5e00b8956801b 0x204200cc02512ad 0x2994184401d8006 0xc08281171266)) (q (w 0x15fc1e74025803a 0x187463a87151596 0x24cc07b84270b86 0x3acc02b40498006) (w 0xb144bc855d1822 0x39ac05486bb0c76 0x36456186bf177a 0x1c040008c5a809b))) (q (q (w 0xd6c180824b1882 0xc5c51986d5152a 0x244437c86fb063e 0x257c445804d02ce) (w 0xb14138860d0c76 0x1afc5de80d91586 0x1784017878e8003 0x9c3348667093a)) (q (w 0x18344c18dc30aba 0x2a44b38893058a 0x115c13886bb0166 0x2ef44ba83091266) (w 0x9e06c8ac30d7e 0x28cc1ad86bb0a75 0x401381670df2 0x170c1848e6b01ee)))) (q (q (q (w 0x12406c8ac3058a 0x2634001801d004a 0x1aec31540018006 0x742e180051266) (w 0x28a012c0010006 0x263418481170b86 0xc00e81f31266 0xc73580250002)) (q (w 0x636080031d42 0xe05f879d1c89 0x760958ce902e5 0x23b2012c1191835) (w 0x23843f388f10c02 0x1aec00e84d2804f 0xbbc7e98018803b 0x1abc0eb8c10805f))) (q (q (w 0x217c024c3cf0aae 0x2a8443184270c76 0x216c43386bf10ca 0xba026c6bb0002) (w 0xbe026801d803a 0x13e4280821d10bd 0x219c7848c110c76 0x1afc35d886510c6)) (q (w 0xbe017800110b6 0x1162026c2ef1319 0x277a017c02f05de 0x22606c80578002) (w 0x5d204dc00114e9 0x26c050c4630256 0xc9449640a3805e 0x276431e8311125e)))))) (q (q (q (q (q (w 0x116c63884630046 0xbc05186bb14ea 0x65c1f840ab8002 0x1c47c688a90a02) (w 0x116c1268cc880e3 0x554038878715a2 0x28c35d80ab001e 0xbc37386bf005e)) (q (w 0x1c625781b6805f 0xbe06c802f00ad 0x1afc42f804910c9 0x109c35d88670c76) (w 0x126000886310b6 0x135460881bb1521 0x219c6a386bf10ca 0x218c02488590d76))) (q (q (w 0xbc000884f10b6 0x23bc2b88c108093 0xf3a02bc8ed11e2 0x28e0d984270e06) (w 0x22e2055c02f0092 0x2b64a788130642 0x265a02bce6900ad 0x25e2059c4f915d6)) (q (w 0x1e4436d830917d6 0x1e245368787145a 0x3165608aea8173 0xc4405982b90172) (w 0x28b47b840b38c76 0xae43948787015a 0x2cc0078d4f0662 0x2b618880571a3a)))) (q (q (q (w 0x26044c183251299 0x15e1888057015a 0x3c056cd770341 0x1f9c24389490167) (w 0x2e42d540c79d42 0x2e668e89c3107a 0x140c4a0816f1025 0x952070cd1d1d1e)) (q (w 0x310207bc837104a 0x2bf418086770426 0xd5401586ab0c5a 0x204c1ba8c670162) (w 0x3dc7b882c512a2 0x1ec43ea8a2d126a 0xcc43c387290e6e 0x2b400780e10572))) (q (q (w 0x18ec06382c50172 0x2e668e84570c7e 0x1104018850d18bd 0x50c7a08ced18ce) (w 0x1bcc3be8a1f0f9a 0x1eec2508737137e 0x25341ba8987021a 0x20743fc88411306)) (q (w 0x2e447689670696 0x2ac35d8d1d00ae 0x6bc306845701b2 0xbc02481a90366) (w 0x128c0598e6a8063 0x2b1c192898712b6 0x28c4a186bb12ba 0xc44718839058a))))) (q (q (q (q (w 0xc601780490352 0x12601880011541 0xc400c86390505 0x12604d80318092) (w 0x15e631863d1335 0x26cc3df83211041 0x93418880571f7e 0x6bc35d8c710d7e)) (q (w 0x1240d9847d0352 0xc43738031005e 0x208437e8950805f 0x32dc1ac86948063) (w 0x1d92024c2c50cde 0x33cc269409b884e 0x2ae15880108147 0x26e21380a70135))) (q (q (w 0x42053c1df1959 0x8fc00840b98476 0x3861388240818f 0x4207bc2070021) (w 0xaac00840fd8406 0x4c658c80108227 0x4209dcb1b0021 0x1e0c008413f9a26)) (q (w 0x52e4b280108287 0x420aacd990021 0x2a8c008415b9866 0x59e4b6801082c7) (w 0x36520b7cddf0021 0x36dc008417184e2 0x65e13882d68313 0x420d4c3770021)))) (q (q (q (w 0x3bec00841af93ae 0x6de58580108367 0x420ddccff0021 0xbac00841bd8ce2) (w 0x70e7148010837f 0x420e3c6030021 0x2e5c00841c98586 0x47e08f80108397)) (q (w 0x420e7cb5b0021 0x2d0c00841d7972a 0x53e0a7801083b3 0x420f0cddb0021) (w 0xcc00841e5897a 0x7ae17780108067 0x420f9c4850021 0x20c00841f5933e))) (q (q (w 0x36138800c8107 0x420ccc1990021 0xcfc00841918322 0x4e138801283f7) (w 0x42043c0870021 0x58400841ff8c2e 0x25604a801082c3 0x42045c08b0021)) (q (w 0x1400740118c12 0x80e0008e828403 0x7aa103caef1991 0x80c017820b82f6) (w 0x18fc041420399c6 0x218c00280190c56 0x20e35d88630c72 0x29d40418f091821))))))) (q (q (q (q (q (q (w 0x218c43288670a02 0xbc100800110b6 0x635d86bf0406 0x4017817b0039) (w 0xbc0bd80a0803b 0x1bba00ec01d0002 0x260c08280a90aba 0x5d45bb894d1d4e)) (q (w 0x804002825b0c7e 0x5ec35d81eb003a 0x3ab435f8001005e 0x4017817b03d6) (w 0x2a4a000c6c10112 0x174741400583f2 0x4640f1401d8002 0x1f3c4ea8200805f))) (q (q (w 0x219c1b788591e12 0x2260008fa68107 0x18ec050c02319ed 0x414083848e8407) (w 0x32c50c8179034a 0x104c4d3800f132e 0x3a84735820312ea 0x32e18e801d0002)) (q (w 0x32c026c17b0099 0x2265de801d0112 0x30da065c0a90ad1 0x2c1c3c388e707be) (w 0x140421380631696 0x80e0d680a280c7 0x2a9c05780cb091d 0x2f72065c31d108a)))) (q (q (q (w 0x7fe53281ff0466 0x7aa108c6b90111 0x85e67182138356 0x20f45e985670041) (w 0x260a010c9790fea 0x6d4010863b0092 0x26940ff830903d6 0x1d0452589bf15a2)) (q (w 0x3e4c603873d0e7e 0x24cc18e8457042e 0x46718ea11f4e 0x74108860d05f2) (w 0x338c00e820b0112 0x12635b8021977a 0x2e1c0828a651371 0x17342e386668113))) (q (q (w 0x2c0e8815c836b 0x2e64081511746 0xc2408284270971 0x13d43ef8a9507d2) (w 0x1cf40548525137e 0x31543d7800f1032 0x25e4044836f0cc2 0xb1402480210e4e)) (q (w 0x3a0c49980011f4e 0x241198cc68113 0x18ec4c1836f1412 0x170c024860d0112) (w 0x3e9c7358ea1058a 0x22674189330002 0x1022066c4270199 0x26e42ae815d8d3a))))) (q (q (q (q (w 0x3e9c1b7863b0612 0x145414d8fab0002 0x3e9c4998e830112 0x170c02480011cd6) (w 0x193c60240899d42 0xdbc2ae869d0532 0x5e20e8c63b12f2 0x1cf405489bf0db2)) (q (w 0x7fe1b78c550f5e 0x145418481d10141 0x2247358fa71266 0x170c02480011d42) (w 0x3e9c0c78e828093 0x22602480011cd6 0x68c3f38a3f1885 0x447188d9058e))) (q (q (w 0x12402680888143 0x134a010c0210d7a 0x2e142c840499982 0x2992026c17b0146) (w 0x3e5a044cba3020a 0x41476840a3822a 0x219c0448a650df2 0x23ec07388f88347)) (q (w 0x323451a87de81cf 0x106c31386dc83a3 0x39a105c6250c3e 0x392073c851017a) (w 0x3c4048e8d0162 0x2c401a40e591c6 0xc441087710636 0x21142ed8afa8063)))) (q (q (q (w 0x128c01881f5060a 0x4484895d12a2 0x140c3b64031858a 0x20bc0fa880b1e52) (w 0x3edc2188b8e806b 0x14f42d581b503aa 0x287c3d6873d0f9a 0x1cd44df811b0efa)) (q (w 0x8cc1aa81530e6e 0x157401a836f0416 0x128c01e84570c1a 0xc601888f08237) (w 0x32040a8827718b1 0x26fc53786d50e7a 0x1eba0dac7370e6a 0x28720eac31b0162))) (q (q (w 0x2362105c3ab149e 0x55a04fc001013e 0x846432885b0a02 0x8441dc812b14c9) (w 0x109c1e786af001e 0x55e0ab885a842f 0x55c44080d10771 0x2f7a0abcaeb09f2)) (q (w 0x2c9c4058f2900f2 0x140412a8b4d03ea 0x21d448388fb11f2 0x253a03cc45705f2) (w 0x16345b6414d829a 0x2a457e87290ede 0x69c011811d02f2 0x2c9c6a781eb0772)))))) (q (q (q (q (q (w 0x69e17c800f03ea 0x10220a6c14d1285 0x151c2af836d0cae 0x41168ea71086) (w 0x866007814d0946 0x2b6419c84131085 0x3c0a684a30432 0x20e429b81c4829b)) (q (w 0x1e40d3814d12b6 0x175c306800f0422 0x84022809f042e 0xbe40ab800105f2) (w 0x1e60008021008a 0x8404fc04514e9 0x5f4053414d8002 0x5f669180a682af))) (q (q (w 0x15c37341a7834a 0x8541b584c880af 0x1d1c3958489181e 0x1e4444987f9103a) (w 0x16b44d385cd0ce6 0x2c9c02b8fbf1366 0xbe400d847d034e 0x15e37382c50bae)) (q (w 0xc441b6810d091d 0x29e422d80571f7e 0x1e4638814d02ae 0x118a02bc0210002) (w 0x1b9c7df84130046 0x1e40078a790422 0xbe40108001008a 0x404f405780ae)))) (q (q (q (w 0x5f203cc0210292 0xc941f9409f8356 0x27c188845b1f7e 0x1e40ab86b918e2) (w 0x1e602b80210292 0x219c1038ad31f09 0x3c09088590d72 0x714411409f90ca)) (q (w 0x29d404f809b1d52 0x114432884f10a2 0x1e402b80010042 0x53635c8056813f) (w 0x2d40a681ed11e1 0x846388213105a 0x2364477809f00ae 0x1647e1414d8002))) (q (q (w 0x20bc05a850711f2 0x334c47a880b1e52 0x3e8c31e81b10356 0xbe40078907120a) (w 0x55e0d58b8480b3 0x2c40b981b1101d 0x123c05781050152 0x3a418e8dfb1066)) (q (w 0x3c05a81571f7e 0x3a638984628163 0x29fc0ff86b90195 0x2612065c21303fe) (w 0x7d435c887f007a 0x2bfc18e894f0946 0xb1402c80b10196 0x4010809f029a))))) (q (q (q (q (w 0xbe403c800f00ae 0x16603a865c80af 0xa3c1aa8a070751 0x1d67938af50466) (w 0x7e44d880251619 0x402012c2c500ea 0x38bc1cc805b13da 0x164c0f9405b8132)) (q (w 0x16c08282210922 0x264100817b0176 0x1e5c08c835a80b7 0x26c439281f71466) (w 0x3bd40fc8233196e 0x941b3805b15ea 0x128c16280a9017e 0x2bbc04140258402))) (q (q (w 0x2164061802510ca 0x140453a836300b2 0x27d46e58ed910b6 0x15c10085d70c1a) (w 0x213c17c8865161e 0x84022884710a2 0x1eb40a240258002 0x219c103836f13aa)) (q (w 0x216402dc6b910ca 0x219458782010242 0x1e653a885105f2 0x1e404d805b0fa1) (w 0x213c428802514ea 0x11417c8865161e 0x15c10080010042 0x16e15786e6804b)))) (q (q (q (w 0x15c0bd81eb0049 0x15e2708574804b 0x35cc2d589c10205 0x20e04b802480f3) (w 0x26600082bf0049 0x346a04dc0c51a35 0x6c42080af11e6 0x840228ce10136)) (q (w 0x20c31f831d0002 0x17ca00dc0250132 0x138c7238e3703f2 0x296c56889a513fa) (w 0x26e39e87411496 0x1c240fb82791361 0x301c1d78369175e 0x175c30684a30136))) (q (q (w 0x346a04dc31d058a 0x260c04d894d00c6 0x6c0078ea70aea 0x18fc449896712b2) (w 0x20c0108025063a 0x6e0128b530132 0x236a031c1491a35 0x3c35c898300ae)) (q (w 0xbe418e863f00c6 0xb140008021004a 0x2d4c04c801b0106 0xabc756401b804a) (w 0x1140128ce100af 0x11600d80010042 0x1cac36d827313fd 0x65a031c36f0e8e)))))))) (q (q (q (q (q (w 0x2314333894d0b7e 0x260c6e180630f66 0xb1431f8d1b0d72 0x9418e80450106) (w 0x2d4c04c801b0402 0xac001401b804a 0x1cf405b87b3137e 0xb1462a87af00c6)) (q (w 0xa4c2d5400386de 0x2fc0fe8300804b 0x1f3401283ac8057 0xba012c73d0f0e) (w 0xac1aa8357046a 0x6a015ca4b137e 0x18f442a402f8d6e 0x383c02980d114d6))) (q (q (w 0x20ec1ee803909a6 0xf7201cc5151826 0x294a022c60701e6 0x7e41ef83b91932) (w 0xbc02285f10bde 0x116162801b0042 0x23d4029c36f06a9 0x274392863d1466)) (q (w 0x309c0fc84d302a2 0xe7418880450b02 0xfcc1198001017a 0x8428a8c71058a) (w 0x80c23e4045805e 0x287c67685ab1aae 0xc441aa85710e6e 0x29e2031c001060a)))) (q (q (q (w 0x18c0248a8d03aa 0x8cc000804514ea 0x1b9c17c8039001e 0x145463882c507e6) (w 0xe601780210036 0x1b9c01c804d083d 0x14546d0863702e2 0x76a01cc02f0002)) (q (w 0x10946728a290a62 0x77a01cc02f0072 0x1984546804580e2 0x31c40ee8a7514f2) (w 0xbc01c800107e6 0x8400d883b1626 0x213c07c808880c7 0x38431140838002))) (q (q (w 0x195c1d64089884e 0x1e1c09285ab060a 0x3e44c88a650e7a 0x238c00088d90106) (w 0x26609581788107 0x299400f81250621 0x7e43a88fd10a2 0xd5434e89bf1175)) (q (w 0xd5200fc01f06de 0x23ec42d836f036a 0x7e16281a3003e 0x7c02cc0591db1) (w 0x33a42ab80990106 0x8cc26983cf013a 0xbc00084270c46 0x18f4491401f8042))))) (q (q (q (q (w 0x43c028810312ce 0xd5454a831903a6 0x18340c781b50416 0x134a041c36f058a) (w 0x15c46b9869d0046 0x124101831108fa 0x29d402681d5151a 0x31c453c836f0106)) (q (w 0x400f86e707e6 0x3c010802f0bae 0x7c0448d1a803f 0xbc31b80630093) (w 0xf3c357804880c7 0x20e0108063084a 0x198454685250089 0xfcc6388a7914ea))) (q (q (w 0x8400d800103ba 0xe40418049005e 0xb141b787c2808b 0x4141f98c7114f2) (w 0x114477e849d0aa6 0x1142238acb18da 0x16fc01780210002 0xe603184250072)) (q (w 0x195c11b88990759 0x16ac27f84fb08fe 0x1162ae818b04aa 0x1e1c02282af01f1) (w 0x14f43bf8a2d0e8e 0x23c4470855d0946 0x239446c88ed11c6 0x175c306800110e2)))) (q (q (w 0x2422024c02f0042 0x34dc7d0406381ce 0x112041c86712a2 0x1164318859108e) (w 0x2e8c0a3829d0015 0x2c022885a8017 0x24d462a8c590632 0x287c36a87ad0e7a)) (q (w 0x1cdc39a89bf14de 0x18c041836f06aa 0x842eb860d0002 0x3c02482c5005e) (w 0x17 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1581242),(1,1393940871581241285207314601599130955407441952),(2,50474866843942231130456086),(3,1117019714067316767),(4,4422025841144512265602971390443551),(5,2620642490053913161349299136845520671735103520),(6,128657893220385),(7,1753174),(8,1053969318881452078),(9,120410416300079),(10,136354878382177),(11,128657893703713),(12,128657894416490),(13,136355213951031),(14,136354878406814),(15,584378731199729600216900755502),(16,129208052826167),(17,10671513712),(18,308306420481840937629328893057121098478408033208909856),(19,871585958027161600006392594464),(20,15100698736),(21,4605240011565075224372085322213559627661246498),(22,1013423727491358865),(23,139103993020471),(24,5111721883151140871131088418168878),(25,1040432131384459310),(26,261367100957328161932868771705403946041372),(27,15975272213439337250847),(28,8670978641369027149879),(29,5030513005690957106148773049131034),(30,4612095891077415190557),(31,1440709695088756688569878332935977468912063044087326179359),(33,711647913478316047),(36,4766920919889062149639522335801399),(38,76170997614363007436185633),(39,37782510941170765541007391),(40,9318043108884027991865889510412403775380962664466),(41,11585118263981107462186),(42,1416180786877588071389649153561866605150634329836001419281),(43,71032915307033398144786465),(44,4766938252864218899988812601122849),(45,71032915307041096941690913),(46,136352328269855),(48,67797768039999964398932169738355474454),(49,41875225666775959367975164287654486048),(50,623992510224929416717212721184),(51,557135586673847535387002806296),(52,127008023109785),(53,623989487689375270816709279792),(55,1013428127551561878),(56,986407080079597715),(57,106115422855214),(58,50172819860985109985771566),(59,1040432131183132718),(60,1182075624587647030552472838133117444212129821),(61,102815948431406),(62,102815948292142),(63,9150625516331157872686),(64,14698340464),(67,1040433780853497902),(69,614089292400833139998123810862),(71,129205167005742),(73,120407127646320),(74,41210753616038353584019927225667534880),(75,12482723887),(76,120407194779795),(78,14698045552),(80,1008908581783158817),(81,17614299410440978063892817466552999963),(82,14698340399),(83,16644890770),(85,106114751537198),(86,1121523315439755471),(89,1121523315439689814),(90,1058472921126363343),(92,129204227498030),(96,37783211994006760236449824),(99,129205167022126),(102,1058466322848481437),(105,14315123814493904920648),(106,127243907022870158676254751),(108,1581239),(109,20771641868173960503573341986724528160),(110,4169401060404111015953),(111,74961038587844394049863711),(113,7708172374925484602595248007774234),(114,5111721883152174010411797308694560),(116,927829494840139929),(117,1008893188419485729),(118,119307683184793),(119,12214255649),(120,128655344058414),(122,129204227285038),(123,127005875298350),(124,8265006138415519318049),(125,1058470170803527726),(126,127004935774254),(127,8265123232001669980187),(129,6368939089060496846576744915148846),(131,69520319015320778973880379),(133,71947000835532541952055006751979995158),(137,97318390079534),(141,175868523022670033270863878757718357669276195741876256),(143,118210050646062),(150,14698537072),(152,12684992558),(154,391236204690501154117192523804),(155,4560672553060346798519302003057408087020535839),(157,11409891374),(158,74962034901257475687391319),(159,101716235460654),(160,309514329630138468605683499040),(161,8670987648019868377134),(164,1058472921126330575),(165,810744701494034478),(167,101716906524718),(169,27808651550404043046469658),(170,100615985487918),(172,27506309415035393471152159),(173,101167351980078),(174,20771479586612698466441779156892254234),(175,794795287732159825144460042271),(176,614088083253598541743832309806),(177,127005875322926),(178,512544958775088601273431482390),(179,7121294495597609680942),(180,139101107339295),(182,74962034757124693277745207),(183,8375664084310824402990),(191,864778000343892001),(194,1843312),(196,9150625516330956423214),(198,9298167925029865488417),(200,1058446529826791470),(201,1008911880251375649),(202,15704399907),(204,127005875159086),(205,1040445317067300887),(206,96768433111086),(207,6509830169),(208,1121523315238363336),(212,1121523315976249390),(215,98967590600750),(217,71032435529555146265821230),(219,129205167063086),(220,1117019715610992823),(221,6899793932026177134622),(222,127005942538286),(223,1103511113872875566),(224,15705055328),(225,1135036313881763886),(227,9150517408498549981230),(228,1117019716348854318),(229,8670951612624504242222),(231,56523111940708485220802590),(232,2535526531840143661293822783258655),(234,37782141889192402234900505),(235,1121525514999652398),(236,1058472368820109358),(237,1400978),(238,1040451924875919519),(239,1859730),(240,1040437628204556334),(241,14905419600110310195234),(242,8264938577274283081761),(243,1417362),(244,1482898),(245,10738720814),(247,1008911880251654177),(250,87421711753262),(251,194620672491619),(253,1121498574078943278),(255,48059413308466352213123104),(256,704545),(257,9298217479469240885393),(258,1040455771018895529),(260,1670871199909281824),(261,215421214094086426220741001247),(262,1396198901304148006),(263,105565264421008),(264,614085966415816501887655739422),(269,1916975),(274,1117019716349255887),(277,8523359635189951356974),(279,571990864525631769989467275296),(286,1058448728984494237),(289,1751918947952836614),(290,1769933346462318598),(296,14942272545964605792262),(297,12215115830),(298,17614339990117884059277381986131656736),(301,9664471073),(305,1058448728715903022),(307,129206173704365),(308,14942425704640249831496),(321,1302640),(323,87421443268753),(332,37782916774043986778521632),(339,2271877479334687806636249575604240),(343,8671010151721199214625),(351,12885426223),(352,127005874454574),(356,1562782060006268954),(360,12281847872),(370,3579082724898160951313),(379,864777997390716961),(381,139098825392161),(383,614080828111832955135581224991),(386,1135012671697158205),(388,15436824666),(389,15704752156),(391,6752224486338085789729),(392,1277980),(401,824246153520488512),(403,3579082731498452017181),(406,100617461899411),(411,136351724069010),(449,12765709898994048802842),(453,1139535512979595432),(461,8523377664983972364434),(472,12886401088),(476,1196078),(479,97020909219052509039394848),(480,8302025743848468324497),(485,1053942378966736919),(487,1058466873409659082),(489,34231515423619814515075923824446013471),(493,871585958248666644077842006032),(494,14228750536),(496,3579060206902842753046),(498,16913350780),(499,12027736546106405347334),(505,16913121404),(516,19647258443769187041280026),(521,36574175444400187866800160),(542,12765583798204147130397),(545,13893214406),(550,129206643695786),(551,1302575),(554,105562780344367),(557,14631419994),(573,1135026966690013277),(574,123159127916625),(600,119861331804371),(617,16913358994),(619,15705309280),(620,16711024736),(650,1135036313882026191),(659,1860019635412680746),(665,1008925627905581208),(709,36574286156377732552253472),(712,1008911880117485601),(733,1121523315976560841),(736,1917155),(737,1884387),(744,1917074),(770,1035907086716248113),(795,138554371571884),(816,4611978784842451247129),(830,224307486441571),(835,138554908508340),(837,1135036313881780394),(840,50478224155869445255217178),(846,37783101264017565484982304),(867,126458200187082),(869,14315123789751604543522),(875,103371201177208931308200006),(877,3547451),(882,1008911880117420065),(883,15034073184),(895,3547423),(900,3187043),(906,130306356666570),(910,1540281106246066198),(918,15704997946),(931,3547457),(944,2150178081740865013046400839434271),(950,29319845736440270485192726),(969,15704670314),(973,136355147202680),(977,1121530463204606041),(994,123705729720470),(999,37783211921949166198521888),(1008,8302003222551797006486),(1009,100616052662425),(1017,139103053766856),(1032,1917158),(1043,1950094376806252576),(1044,1013410532143898771),(1050,1932094823784398922),(1053,136903762043084),(1077,972895731307503763),(1079,136903761952921),(1091,15033581664),(1096,29319808829440772280672285),(1103,5111707020012651614580096152895518),(1104,1040449725315375251),(1109,102816485294234),(1111,940940819941210074808477777952),(1115,13825916982),(1126,120410416431258),(1147,2150178081741049480487137934950431),(1151,1040449724308774976),(1162,1040455773166624921),(1166,856730677555863171586124382286),(1176,8043744286519219970071),(1177,1884366),(1220,98967590625448),(1221,13893189833),(1224,3383583),(1247,3383611),(1261,981870488190722141),(1265,10738720915),(1268,1008911879446331425),(1270,121510599196879),(1273,102816485187731),(1274,1008911880251637793),(1275,123708951281809),(1276,123705729663121),(1280,98967926169768),(1289,16644915320),(1290,1139513522008596634),(1295,3514721),(1302,3383643),(1304,2842939),(1309,29319845686888028388589600),(1317,3383607),(1320,1040451924674601105),(1322,3449175),(1324,26599578080260235488083990),(1325,3383639),(1334,3416445),(1338,13825720350),(1340,13825998912),(1349,1121523315238363334),(1350,13825671192),(1356,3416411),(1359,1558296054712688666),(1360,15704768542),(1365,15704965174),(1369,126456119107681),(1370,8265123215508995563547),(1375,842274297670213779),(1377,15436529718),(1379,1135030266030686301),(1383,128657491878086),(1392,94018915770523),(1395,102816753819802),(1397,127008090284239),(1399,1135043456143368222),(1402,11812519982),(1409,15705260122),(1417,1121523315238363340),(1440,96721149830542548432846878),(1445,129207314800841),(1451,15235342503),(1464,176479401689170),(1468,87421711704209),(1480,15975443353523980795952),(1486,124806851977367),(1489,10551929453568162258970),(1498,8707921672962785788108),(1501,869297544366366874),(1503,702645114417717281),(1520,16912449583),(1529,2398324453952106733582),(1530,15237942961063468875798),(1533,37782510941183411803652118),(1537,118208171548817),(1538,309514329630138468605683433504),(1557,29319845686869884500394006),(1562,864793393506418749),(1566,1040451375187288265),(1571,37782916796570231252451357),(1578,11806479192865622130720),(1580,11806479192865622065184),(1582,846779546498138282),(1583,262473514573395310948597170186),(1589,10671538209),(1592,13825949754),(1595,711654512695975969),(1600,10551929453568162258958),(1604,129206509478033),(1605,1058460275534569670),(1611,990912328840200339),(1640,1445686270402904102),(1647,12349530278),(1648,10603585566),(1649,1884207),(1659,1884306),(1660,56826413423925238221193367),(1671,824250002012627091),(1672,102816753819818),(1674,1139513522277163178),(1677,1687599),(1706,1558295504688332826),(1717,9298167934925336166493),(1721,29319845686888028321480733),(1730,824246703410618515),(1744,1135036313881641130),(1749,26297162157928485549760526),(1759,124806650757288),(1761,138546586230896),(1762,8043627195683057156252),(1765,1008911880251703329),(1776,1139513522210095258),(1783,27808651527870649867649046),(1796,96722588789153246367678496),(1807,103366643867802),(1808,240186664156269352916145717279),(1825,98967590600816),(1827,13651612981694099316791),(1838,1008893188419747873),(1840,864774698855833633),(1841,1008923974476628057),(1845,15436873824),(1855,12765561280206010277919),(1857,15436333086),(1860,1008911879848984609),(1872,15436562490),(1874,8265082711157144895632),(1875,1117015867252408409),(1878,15033172015),(1887,864778000343957537),(1892,8265123235304366096417),(1894,1917134),(1900,1008911880251736097),(1907,124807120396443),(1909,1008892085954682913),(1914,11812552750),(1920,127005875372078),(1924,9298167939323516395550),(1927,124808530092199),(1939,11409866798),(1942,129205166981166),(1946,2398324453952576544793),(1947,96722736381093845670412320),(1963,102814874558576),(1969,869298093518168209),(1971,11843354666614263267366),(1974,299616551934913580619228512281),(1981,102815948218414),(1984,9150449851754554531870),(1987,864777999537807390),(1996,8265006136765312401441),(1998,15705047104),(2000,27506272463000450896314394),(2001,105563854987328),(2003,15436611648),(2006,16913318012),(2007,15436767387),(2015,16644685944),(2028,128658297323616)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2505101 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x11647d811b11f1 0x1ab41ed8b79158d 0x31643288657054a 0x26fc50f873d0f9a) (w 0x1141b783550e6e 0xb6400580310046 0x6a4119898909a6 0xbc00d80011b42)) (q (w 0x3c02482c50042 0x2e01c845705f2 0x11643388f712a1 0x184252869d00a1) (w 0x1e443d981370cd6 0x42c18a83190ee2 0x216444189310416 0xbe4007894d128a))) (q (q (w 0x822041c36f058a 0x157472388630d3a 0x175c306808303a2 0xdbc2df82c5001e) (w 0x216c0e889428113 0x183403180450112 0x2262df82c5001e 0xaec02f85ed08dd)) (q (w 0xee44f18f270276 0x2c30d80891dea 0x124010802f0002 0xe422b800f0836) (w 0x14f451883548017 0x45c4288f0906de 0x26e25182c51f42 0x1d843d88f091069)))) (q (q (q (w 0x8cc30f85bf1c8e 0x3b240c684a30136 0x5ec0f582c50c1a 0x420d80490016) (w 0x3c22b8039005e 0x16ac5fa87868017 0x37bc08a8c5f08fe 0x3a9204dc457017a)) (q (w 0x26c427846d050e 0x39412a84ff09f6 0x21c422b85d70c1a 0x238c2ae88ed11ca) (w 0x2384251802f11e2 0x6c0108b13001e 0x27e05080f88137 0x115c00080490136))) (q (q (w 0x6c0108b13001e 0x126c02f8af48093 0x11b44f1898b0bda 0x1b6c029405f88e2) (w 0x391c3b087b310a2 0x1140448ec90946 0x134c02482c500be 0x187431185bf0466)) (q (w 0x4589800f0016 0xe4010801b0c1a 0x2e22b802f0c6e 0xf4c004811702b9) (w 0xfcc53c8a7508f6 0x1834000845b0dce 0x77a004c02f18e2 0x20ec61e83dd10d6))))) (q (q (q (q (w 0x6940744049976a 0xf4546831100a7 0x3c251805f83aa 0x29e422d82c50092) (w 0x4638800907e6 0x18dc01c80210036 0x29d2024c00b005e 0x1b9c53c818f055e)) (q (w 0x84000800b0092 0x5ac02082508017 0x78c427819b1856 0xeb4182837903ea) (w 0xc643a386ff1012 0xa943c883150636 0x1574013848701ba 0x238c47888e10fce))) (q (q (w 0x21c447288d911da 0x216a013c0210002 0x82020c001113e 0x19f2024c01b015a) (w 0x250c4418083026e 0x3c4a6894512a2 0x260c02a87fc8107 0x20c0e8889b12de)) (q (w 0x6a415d814b05b2 0x124007808900c6 0x175c30680010082 0x115c00d86890042) (w 0x2c6448027058a 0x1aa020c02f0072 0x4141828ac702a6 0x13e429980ed03ea)))) (q (q (q (w 0x83c11386870d42 0x17b457a828f0576 0x113430e82330bce 0x11b42388c890002) (w 0x108c1eb8715015a 0x9c02080ad001e 0x322401c802f0036 0x1b92020c0210016)) (q (w 0x1044fa8e8903ea 0x2e00580011912 0x1d41d581f919a1 0x1066018a8d0636) (w 0x1a7436d89670205 0x16ac0a08c050f22 0x11ec1b7804108fa 0x23fc22d86e707e6))) (q (q (w 0x17c1f94041858a 0x3c53c845b0946 0x31c400482c50082 0xbc010860d0002) (w 0x1060008a788013 0x104373818f14e9 0x2c004805580b6 0x2e01c80210002)) (q (w 0xc5418c802b0049 0x95427d800309fe 0x2cc2ae836f058a 0x259c4828983129a) (w 0x3ab404b863f1126 0x842eb860d0002 0xe22b802f0036 0x4015c63f0325)))))) (q (q (q (q (q (w 0x84000800300ae 0x2c02bcd1b0007 0x99c77a400b8072 0xe600580b9084e) (w 0xf401a40498092 0x12400780630946 0x242447c82c50aba 0xbe400088d911f6)) (q (w 0x3bd201ac039005e 0x2e401780270226 0x34a013c0390016 0x2f43848def09fe) (w 0x128c0fb811702b2 0x25bc4a8804510ce 0xc54041403d858a 0x3c16281d10416))) (q (q (w 0x3d444f404586de 0x2c2eb803d008a 0x9c3068035001e 0xbc01c804908ae) (w 0x216a01ec0010042 0x183401e895d008a 0xe401780210bae 0xf60248027006a)) (q (w 0x414525820d02f1 0x7e462c84090e7a 0x3bd4793836f051e 0x124007803d0062) (w 0xe401a8027058a 0x9e005802f0172 0x4e01380130005 0x2a34292807103cd)))) (q (q (q (w 0x29e40ee8a750cc2 0x2c0098c7107e6 0x4010801b005e 0x1f5c03088ae804f) (w 0x42c09b87710f22 0x2f431e892310f6 0xb141b7820b062a 0xa9c13482e48063)) (q (w 0x24ac01f81e307c2 0xc64018889312ce 0x183405e820b062a 0x311a018c36f058a) (w 0x80c188862708fa 0xc453a8053003e 0x3c0ea8247151a 0x29e437383f3004e))) (q (q (w 0x2c00985d718e2 0x346c0008021005e 0x15c004401f8026 0x79a004c013003e) (w 0x2c004804d00b2 0x4e0008021005e 0x13453a401f8082 0x400f86e7031e)) (q (w 0x4e0098009005e 0x6743bf81f9006d 0x128c0f288511cfe 0x242447c8fa30aba) (w 0xbc00088d911f6 0x4c004820102f6 0x27a00fc00b0172 0x79477a40278002))))) (q (q (q (q (w 0x672018c2af0172 0x216c05e80ff000a 0x9c05c820103ca 0xc44ae836f03d6) (w 0x400f8027058a 0x5ec005802f0042 0x4c00180130012 0x8400080548007)) (q (w 0x6c35e80030012 0x1635e805c8007 0x26000805d15dd 0x2e433836f1681) (w 0x3e72009c0031021 0x255a00dc0030002 0xa0c00fc6390826 0x40038aa11426))) (q (q (w 0x3b342e08225001e 0x6c35c80130006 0x3b342dd81a0800f 0x434164401b8b82) (w 0x41858c35087a 0x1a010c0030e5a 0x5a455040078d6e 0x1c0bd81eb0002)) (q (w 0x18403240078006 0x1b43b8879100a2 0x255c3c9810b026e 0xc540ca863912c6) (w 0xb141b7820b0632 0x744581812d0d7a 0x17400d800f0796 0x4c2eb82f91542)))) (q (q (q (w 0xb1400383e51d9a 0x40018f9d0e5a 0x1e43278298805f 0x7d418585710d3a) (w 0x18e44b189571036 0xc60ff831b06de 0x7d458184a30041 0xc44ac881d025a)) (q (w 0x5b400d800f0636 0x3b341f2802f03fe 0x1cb40008f9d000e 0x1af417c80030026) (w 0x3e7401781ff02da 0xbe400083e50e5a 0x213a009c0070006 0x6e0008027000a))) (q (q (w 0x3bac73081f505ed 0x3e7400b863912b2 0x840028aa08043 0x1a4407840278002) (w 0x9c0ba8177020a 0x1cb47ce836f058a 0x1c009817b07ca 0xc10d80030002)) (q (w 0x1e1f78a8a8007 0x35ca009c52515d5 0x15c434e82990c9e 0x54735402786de) (w 0x56001801d04a6 0xee2017c0031585 0x6f2018c179023a 0x214442d822f0626))))))) (q (q (q (q (q (q (w 0xc426886310ca 0xd600a800100ba 0x66201bc00304a5 0xd401b803982aa) (w 0xb344c44015802a 0x2a477a830d0172 0x31540b2828f0626 0x33dc2ae815f18b2)) (q (w 0x3a847d38fad0612 0x14540fd80011d06 0xbc00a86b70b86 0x6440e640359cd6) (w 0xc40ad8341066a 0xd4017815502ee 0x52018c0150002 0xc440840358d6e))) (q (q (w 0x55404c83b88063 0x20ac01388d6807b 0xf3c5a580cd0fe6 0x2aac46488d3084e) (w 0x1a740af8c58804f 0xd446b836f0aba 0x23244268027118e 0x445f88bd11a6)) (q (w 0xcd404340278006 0x7ec0b18af51402 0xc4013803581ee 0xc401a8037002a) (w 0xcb40c84015802a 0x9e4fa8dcb03de 0x9c018c15502ed 0x54077817b0002)))) (q (q (q (w 0x6f2013c8110006 0x27d46e581910666 0x3bc008817b0062 0x5401380010006) (w 0x5600e86bd0023 0x1dfa00ec06f0fc1 0xa46aa8605104e 0x3c36383b90836)) (q (w 0xc240838faf003a 0xf40008ea11f4e 0x41400889f90f8a 0x54017815502f2) (w 0x3bc0188014803b 0x56001801d02f6 0x4400080051099 0x1600182530006))) (q (q (w 0x216400584a316e1 0x2442781610b7e 0x402e807f0116 0x52400786b90582) (w 0x1af400a80050022 0x1400a80390022 0x762e0807e8017 0x1af40058015000a)) (q (w 0x2e443d940058022 0x16fc0de86650626 0x1fc00484a31f0e 0x2d442c886702c2) (w 0xc400d86bd00ba 0x5ec00880010d72 0x1407782c10402 0x72004c0150006))))) (q (q (q (q (w 0x1407780110d7a 0x1600480150006 0x2644380cf18d5 0x218c005c63f0009) (w 0x234a008c00100ba 0x1200ac0030016 0x41d8401b812e 0x113c002401d802a)) (q (w 0x1642008c011004f 0x5ec7cc83230fc6 0xc635b8010805f 0x5600a80a50009) (w 0x25644c1804f1299 0x5401880050016 0x14670801b003a 0x1f8a002c0110d7a))) (q (q (w 0x9c002400b835a 0x241878176800b 0x17453a4009805e 0x22da008c0050002) (w 0x24ca00ac0050006 0x5400dc005006a 0x760028d1b0022 0x448282d1117d)) (q (w 0x18f404a40278006 0x5401380051266 0x5400d801d0506 0x6e0028932802b) (w 0x346c00280150dcd 0x20a419b4015800a 0x1cf42938c70804f 0x8cc35c83051c12)))) (q (q (q (w 0x6c415e8351027e 0x2e7468780770066 0x403f80a7010e 0x9c16080f7000a) (w 0x5400880370036 0xbc0118336805f 0x5435e8011006e 0x346a00ac0051a36)) (q (w 0x2b842c84023800a 0x5ec005817502c6 0x4400d80010046 0x2e001801501de) (w 0x2c68d815513f1 0xc00a80ef0022 0x36144f44005800a 0x3bc0bd80010dca))) (q (q (w 0x140088003002a 0x2efc06481988017 0x2c01182c1004e 0xc07780110036) (w 0x22002c005002a 0xc077817b0002 0x54002801d0d7a 0x109c2e180fa8003)) (q (w 0x6ea001c9330002 0x160008c770306 0x2004c2cf0001 0xe1c000400b86fa) (w 0x5606380008023 0x200dc12f0001 0x4a4000401d824e 0x9e1c080008047)))))) (q (q (q (q (q (w 0x2017c1230001 0xd84000403186be 0xd61c680008067 0x201bc3650001) (w 0x2afc000403d80f6 0x10667c8000807f 0x2022c1430001 0x1f400040499e5a)) (q (w 0x13e5738000809b 0x2028cd110001 0x59c00040539b8a 0x15e6f0800080ab) (w 0x202cc16f0001 0x3dec000405b93e6 0x17e70f800080bb 0x2030cee70001))) (q (q (w 0x6cc000406398ba 0x1be131800080db 0x2038cbbb0001 0x6dc00040759eae) (w 0x1e6047800080ef 0x203dcf370001 0xe2c000407380e6 0x1fe07d800080fb)) (q (w 0x2041cd150001 0x6fc00040878376 0x22e0e180008113 0x2047c8ab0001) (w 0x72c0004095838e 0x26608f8000812f 0x204dc22b0001 0x75c000409f839e)))) (q (q (q (w 0x2960ec80008143 0x2056c23d0001 0x4ec0d74001942a 0x136047804d015f) (w 0x12001c0031021 0x2e8c428408f8272 0x1d1c37f83ad117e 0x2ce35f89f48163)) (q (w 0x2d63cd8ab31fb1 0x252052c0a51021 0x39ac00a80451566 0x2d405280030b86) (w 0xbc0f44003814a 0x170c0508810812b 0xc7403d40038006 0x170c35c808a80f7))) (q (q (w 0x3e72001c0031022 0x284c00f86390032 0xc112800f1556 0x5a00cc06f0b82) (w 0x1bc04980190c72 0xf9409e8bfa802f 0x1aec26b83cb1606 0x1bc2e08225001e)) (q (w 0x157400083e48033 0x3a9c448876d0616 0x2c0c7ce801f12b2 0x8445558a130796) (w 0x1704112800f0032 0x1c4188400180de 0x8403784d7011e 0x1bc00180170002))))) (q (q (q (q (w 0x162a00bc6c10003 0xc7433780c10c9a 0x2aac7ce8a1307ca 0x1bc01983670d72) (w 0x5e00080170052 0x6604f81810269 0x16c4c480fd0391 0x115c01e8f9d0032)) (q (w 0x1bc2e086c10052 0x3c00080170006 0x1bc2e08003044a 0xdc0378ecd03b6) (w 0x542e081c88003 0x76c004898901fa 0x6001803d0002 0x13200bc0151d99))) (q (q (w 0xedc02a40018002 0x17ac567401983c2 0x1f3a010c01515ea 0x219c57788230ace) (w 0xa64288f8110b2 0x3e7406a801f1d4d 0x3c5558ba30df6 0x170411286b9003f)) (q (w 0xdc35c8210806f 0x1704112800f020a 0xc35d8001002a 0x2c0c54c8382806f) (w 0x1565d186f907ca 0xc44037caa11556 0xbc00d803700e3 0x8940078a1303b6)))) (q (q (q (w 0x41400a85c10006 0x7c10840378002 0x3c50986bb0d72 0x5401b8ecc803f) (w 0x3e7400a81c0806f 0xc440028aa10302 0xdc00a81db005e 0x77c03f40378002)) (q (w 0x18a03fc4270036 0xbc0f484d3006a 0x20c00880ae811f 0x1fc047806d006e) (w 0x1b0a008c0370002 0x27dc15d40838032 0x3f45ab80770262 0x1a2c04180191e4e))) (q (q (w 0x1fc047806d0022 0x4601b80010006 0x400d80a70005 0x29e47b3807a8107) (w 0x1240fc88b71f7e 0x1aec03e8031057a 0x4403c8083008a 0x2c6df4031806e)) (q (w 0x23427b400b80e6 0x3c9c5ab8133010a 0xdc0478011008a 0x247203dc0830002) (w 0xa3c058877f0c7a 0x1ec007803b00ee 0x4141b3800b0052 0x1e40478083008a)))))))) (q (q (q (q (q (q (w 0xc400080370022 0x20c01b808f00a6 0x6c2e840118002 0x1742014c0110002) (w 0x89400f4031805e 0x408280110b82 0x3c01880710006 0x40828003044a)) (q (w 0x7e01480110b82 0xa6001802f014d 0x46008801f1d99 0x5fc79384931e1d) (w 0x1b404580191db2 0xc03f808f05f6 0xc4400281c08033 0x4401b80190052))) (q (q (w 0xb477a40058002 0xa476c8ebf02fe 0x4401b8001000a 0x1b040308e5c800b) (w 0x16400583c30156 0x1aec0f080730116 0x25a005c17b0006 0x29e200cc01d005e)) (q (w 0x5fc04383110302 0xdc000800b0032 0x1476680050022 0x6241028f008003) (w 0x3dc02485c0800b 0x60018001000a 0x18e40328a3b12ad 0xf742568d6b1f3a)))) (q (q (q (w 0x11bc221809308e6 0x1afc02b85ef0042 0xcc1b3805b0d7a 0xf40d489890012) (w 0x170400180010b76 0x27b464b4005802a 0x11a421086a107ba 0xc57a88cd0bd6)) (q (w 0x2401982f3009e 0xf40d4898903b6 0x2e00180010b76 0x16a45508ab514b1) (w 0x24452d80a90f0e 0x3c27c84b10dae 0x4401086a08023 0xf7c1f7800b158e))) (q (q (w 0x13c35e8057000a 0xcc17982f100b6 0x6a44c481db0012 0xc00080150b82) (w 0x1600a8ecd007a 0xeb2005c10900a9 0x18e47ce8957077e 0x29442568d6b07ca)) (q (w 0xcc1b380570126 0x17040d489890012 0xf40018001002a 0x2aac0058b028023) (w 0x83c55083110022 0x3c35f86bd00b6 0x76c0048057000e 0xa3c01e81a91312))))) (q (q (q (q (w 0x542e08001000a 0x3b62002c0170006 0x6a44c486bd00b6 0xf400180150b82) (w 0x76c00280010d7e 0x1400d81da800b 0x46037800e8013 0xc4400888a1002d)) (q (w 0x1adc00481db012a 0x542e081a91312 0xc0028105007a 0x25476c40098002) (w 0x1435f86bd0012 0xf42e081a91312 0x160008003002a 0x245406b4009809a))) (q (q (w 0x2c18540118736 0x2e5508aab1606 0x23c03181310745 0x1400086b70d7e) (w 0x1afc1d140158012 0x7400d806303ce 0x5401840178d6e 0x228400840198012)) (q (w 0x44005800e8023 0x542e080170032 0x1400180010d6e 0x6c0f4400b8012) (w 0x17a43d1806a8033 0x2c43bf8049153e 0x2b1c35f80a1051e 0x3c03b86b70d7a)))) (q (q (q (w 0x1441b384d31142 0x435b808900da 0x25408280050006 0x6e004800b0032) (w 0x17040088071001d 0x2c04a80190036 0x41400180010d6e 0x6400b400b8012)) (q (w 0x2c00a8ecc8023 0x28b453680e2802b 0x1a741d6873d0e7e 0x1b9c193837b1256) (w 0x29e453a845b07e6 0x1af41888ac7020a 0x25476686b70d7e 0x240058011002a))) (q (q (w 0x2ba005c0050002 0x1af4059401180ba 0x3b62008c0010022 0x2a00ac6bd0d7e) (w 0x52002c0050022 0x2c0028009012a 0xcd40a740058002 0x1407b800119be)) (q (w 0x4c402040018006 0x8c0f3400582f2 0x7c401e80050002 0xc00080990136) (w 0x1401c8000800b 0xe67180018006 0x2002cce10001 0x2004c8d30c7e)))))) (q (q (q (q (q (w 0xafc000400b9a36 0x37c00040118d76 0x4400286b70016 0x565f080008023) (w 0x322c5f9848d08a9 0xfbc0098b13103a 0x77a009c9050002 0x16aa00bc515013a)) (q (w 0x13ec6f7853d0146 0x36ac1fd84d90aba 0x5c4a684a30e3a 0x264454c8a550f0e) (w 0x2f464086f90df6 0x241417f8013001e 0x4306863f12ce 0x410d801508ae))) (q (q (w 0x13a452d80248027 0x13ec36583e706f2 0x95418c831509fe 0x25643ac855d1c42) (w 0x44435e8243048a 0x259c000804b008e 0x253425180bd1126 0x15741e089588033)) (q (w 0x128c00c8def0aae 0x3c05e8017129a 0x322440e800710de 0x24140218f3505fe) (w 0x183431f828104f6 0x5422b85d70002 0xc008800b0026 0x2072009c0010436)))) (q (q (q (w 0x2bac03484f91eda 0x3c75380da8033 0x370c4ac855d0032 0x260400b894d0d82) (w 0x183435f863f1126 0x4c00a84570002 0x86c00180110016 0xe00480050002)) (q (w 0x134a003c0070015 0x9547318341007e 0x2564040894d0aba 0x260c00386bd127a) (w 0x2c22b821b1126 0x431f86450c92 0x467180030d6e 0x1c0dc800a800f))) (q (q (w 0x260008ce30006 0x276c03a803500bd 0x256475386c304aa 0x253449e889301b2) (w 0x115c0048081030a 0x192400380030016 0xe000863f0c8a 0x1e001802b0001)) (q (w 0x134a004c63f01d5 0x20747b18e4300b6 0x2564056819f04b6 0x24013863f001a) (w 0x400380d90d76 0x61c03340078006 0x2c000863f120a 0x1c36080070006))))) (q (w 0x113c0004003800a 0x6 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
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
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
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
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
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
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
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
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h55 h57 h59 h61 h67 h69 h71 h95 h97 h120 h128
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u119 := (R u55 Z2806 55)
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2505101 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3919,(R u1 Z8 1),(R u1 Z8 1)⟩,Z948,(R u34 Z1810 34),Z2664⟩,⟨⟨(R u65 Z440 65),Z3996,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u55 Z1148 55),Z2026,(R Z3012 u121 121)⟩,⟨⟨Z616,Z4073,Z616,Z616⟩,(R (R Z1367 u31 31) u59 59),Z2229,Z3488⟩,⟨⟨Z780,(R Z4163 u120 120),Z780,Z780⟩,Z1529,Z2362,Z3745⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3939,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u82 Z998 82),Z1880,(R Z2749 u119 119)⟩,⟨⟨Z492,Z4018,Z492,Z492⟩,Z1199,(R u57 Z2070 57),(R Z3121 u123 123)⟩,⟨⟨Z648,Z4105,Z648,Z648⟩,Z1404,Z2257,Z3561⟩,⟨Z796,Z1551,Z2448,Z3816⟩⟩,⟨⟨⟨Z305,(R Z3957 u120 120),Z305,Z305⟩,(R Z1070 u69 69),(R u34 Z1924 34),(R u63 (R u55 Z2817 55) 63)⟩,⟨⟨Z534,Z4036,Z534,Z534⟩,(R u57 Z1239 57),(R u34 Z2128 34),(R u128 (R u127 Z3300 127) 128)⟩,⟨⟨Z694,Z4123,Z694,Z694⟩,Z1430,(R (R Z2300 u47 47) u61 61),Z3616⟩,⟨Z818,(R u128 Z1652 128),Z2511,Z3860⟩⟩,⟨⟨⟨(R Z400 u71 71),Z3976,(R Z400 u71 71),(R Z400 u71 71)⟩,(R u82 Z1109 82),(R u55 Z1970 55),(R u57 Z2922 57)⟩,⟨⟨Z572,Z4055,Z572,Z572⟩,(R u18 Z1302 18),Z2174,Z3385⟩,⟨⟨Z723,Z4142,Z723,Z723⟩,(R (R Z1496 u95 95) u125 125),Z2335,Z3670⟩,⟨(R u18 Z890 18),Z1751,(R u55 Z2607 55),Z3899⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3924,(R u1 Z99 1),(R u1 Z99 1)⟩,(R Z964 u67 67),(R u98 Z1827 98),Z2682⟩,⟨⟨(R u65 Z447 65),Z4004,(R u65 Z447 65),(R u65 Z447 65)⟩,(R (R (R Z1179 u71 71) u95 95) u119 119),Z2034,Z3071⟩,⟨⟨Z622,Z4078,Z622,Z622⟩,Z1381,Z2235,Z3495⟩,⟨Z784,Z1534,Z2367,Z3759⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3943,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1008 82),(R (R Z1900 u69 69) u97 97),Z2755⟩,⟨⟨Z512,Z4023,Z512,Z512⟩,Z1210,Z2091,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z656,Z4109,Z656,Z656⟩,Z1412,Z2265,Z3578⟩,⟨Z806,(R (R Z1628 u31 31) u64 64),(R (R Z2458 u47 47) u64 64),Z3833⟩⟩,⟨⟨⟨Z315,Z3962,Z315,Z315⟩,(R u18 Z1077 18),(R u98 Z1938 98),(R u63 (R u55 Z2824 55) 63)⟩,⟨⟨Z544,Z4041,Z544,Z544⟩,Z1256,(R u34 Z2137 34),Z3319⟩,⟨⟨Z705,Z4127,Z705,Z705⟩,Z1439,Z2311,Z3620⟩,⟨Z825,(R u34 (R u1 Z1668 1) 34),(R u34 (R u18 Z2557 18) 34),Z3866⟩⟩,⟨⟨⟨(R Z404 u71 71),Z3981,(R Z404 u71 71),(R Z404 u71 71)⟩,(R u82 Z1119 82),Z1985,(R (R (R u57 Z2935 57) u59 59) u61 61)⟩,⟨⟨Z591,Z4059,Z591,Z591⟩,(R u82 Z1322 82),(R (R Z2196 u47 47) u59 59),Z3430⟩,⟨⟨(R (R Z748 u31 31) u47 47),(R Z4146 u120 120),(R (R Z748 u31 31) u47 47),(R (R Z748 u31 31) u47 47)⟩,Z1501,Z2341,Z3716⟩,⟨(R u82 Z903 82),Z1777,Z2624,Z3903⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3929,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z971 18),(R u98 Z1837 98),(R u55 Z2712 55)⟩,⟨⟨Z455,Z4008,Z455,Z455⟩,Z1184,Z2044,Z3091⟩,⟨⟨Z631,Z4085,Z631,Z631⟩,(R (R Z1393 u95 95) u123 123),Z2245,Z3505⟩,⟨Z788,Z1540,Z2371,Z3764⟩⟩,⟨⟨⟨Z249,Z3947,Z249,Z249⟩,(R u82 Z1012 82),(R u34 Z1906 34),Z2776⟩,⟨⟨Z522,Z4027,Z522,Z522⟩,Z1216,(R (R Z2111 u97 97) u121 121),(R u128 Z3219 128)⟩,⟨⟨(R Z665 u69 69),Z4114,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1421,Z2270,Z3589⟩,⟨Z810,(R Z1632 u64 64),(R u128 Z2475 128),Z3840⟩⟩,⟨⟨⟨Z323,Z3966,Z323,Z323⟩,(R u18 Z1087 18),(R u98 Z1948 98),(R u55 Z2863 55)⟩,⟨⟨Z551,Z4045,Z551,Z551⟩,Z1273,(R u98 Z2152 98),Z3328⟩,⟨⟨Z714,Z4132,Z714,Z714⟩,Z1446,(R (R Z2325 u111 111) u125 125),Z3637⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1735 98),(R u98 (R u82 Z2583 82) 98),Z3875⟩⟩,⟨⟨⟨(R u1 Z411 1),Z3985,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1129,(R (R (R Z2010 u71 71) u111 111) u119 119),(R u57 Z2968 57)⟩,⟨⟨Z605,Z4064,Z605,Z605⟩,(R u82 Z1331 82),(R Z2218 u111 111),Z3452⟩,⟨⟨(R (R Z772 u71 71) u111 111),Z4152,(R (R Z772 u71 71) u111 111),(R (R Z772 u71 71) u111 111)⟩,Z1507,Z2345,Z3724⟩,⟨(R u82 Z910 82),(R (R Z1794 u67 67) u97 97),(R (R Z2642 u119 119) u123 123),Z3909⟩⟩⟩,⟨⟨⟨⟨Z185,Z3934,Z185,Z185⟩,(R u18 Z983 18),(R u98 Z1841 98),Z2736⟩,⟨⟨Z486,Z4014,Z486,Z486⟩,Z1192,(R Z2058 u120 120),(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z637,Z4099,Z637,Z637⟩,Z1399,Z2253,Z3524⟩,⟨Z792,Z1546,Z2380,Z3774⟩⟩,⟨⟨⟨Z293,Z3952,Z293,Z293⟩,Z1051,(R u34 Z1916 34),(R u63 (R u55 Z2808 55) 63)⟩,⟨⟨Z529,Z4032,Z529,Z529⟩,(R Z1231 u120 120),Z2117,(R u128 (R u127 Z3293 127) 128)⟩,⟨⟨Z671,Z4118,Z671,Z671⟩,Z1426,Z2276,Z3596⟩,⟨Z814,(R u128 Z1648 128),(R u128 Z2480 128),Z3849⟩⟩,⟨⟨⟨Z392,Z3971,Z392,Z392⟩,(R u18 Z1095 18),(R u55 Z1961 55),Z2872⟩,⟨⟨(R Z560 u67 67),Z4050,(R Z560 u67 67),(R Z560 u67 67)⟩,Z1288,(R u98 Z2160 98),Z3337⟩,⟨⟨Z719,(R Z4137 u120 120),Z719,Z719⟩,(R (R Z1471 u31 31) u61 61),Z2330,Z3644⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1740 98),(R u55 Z2595 55),Z3881⟩⟩,⟨⟨⟨(R u1 Z423 1),Z3991,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u55 Z1136 55),Z2019,Z2977⟩,⟨⟨Z612,Z4069,Z612,Z612⟩,Z1341,Z2223,Z3462⟩,⟨⟨(R (R (R Z776 u71 71) u95 95) u111 111),Z4157,(R (R (R Z776 u71 71) u95 95) u111 111),(R (R (R Z776 u71 71) u95 95) u111 111)⟩,Z1515,Z2357,Z3735⟩,⟨Z917,(R u34 Z1800 34),Z2647,(R Z3914 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3921,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z950,(R u34 Z1812 34),Z2665⟩,⟨⟨(R u65 Z441 65),Z3997,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1156,Z2028,(R Z3013 u121 121)⟩,⟨⟨Z617,Z4074,Z617,Z617⟩,Z1369,Z2230,Z3489⟩,⟨⟨Z781,(R Z4164 u120 120),Z781,Z781⟩,Z1530,Z2363,Z3746⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3940,(R u1 Z201 1),(R u1 Z201 1)⟩,(R u82 Z999 82),Z1881,(R (R Z2750 u119 119) u125 125)⟩,⟨⟨Z497,Z4019,Z497,Z497⟩,Z1200,(R u57 Z2076 57),Z3177⟩,⟨⟨Z650,Z4106,Z650,Z650⟩,Z1406,Z2258,Z3572⟩,⟨Z797,Z1552,Z2453,Z3823⟩⟩,⟨⟨⟨Z308,Z3959,Z308,Z308⟩,(R Z1072 u69 69),(R u98 Z1932 98),(R u63 (R u55 Z2820 55) 63)⟩,⟨⟨Z539,Z4038,Z539,Z539⟩,(R u57 Z1242 57),(R u34 Z2131 34),(R u128 (R Z3316 u120 120) 128)⟩,⟨⟨Z695,Z4124,Z695,Z695⟩,Z1432,(R (R Z2302 u47 47) u61 61),Z3617⟩,⟨Z819,(R Z1653 u95 95),(R (R Z2538 u97 97) u121 121),Z3861⟩⟩,⟨⟨⟨(R Z401 u71 71),(R Z3977 u120 120),(R Z401 u71 71),(R Z401 u71 71)⟩,(R u82 Z1113 82),(R u55 Z1974 55),(R u57 Z2932 57)⟩,⟨⟨Z581,Z4056,Z581,Z581⟩,(R u18 Z1303 18),(R (R Z2191 u47 47) u59 59),Z3412⟩,⟨⟨Z724,Z4143,Z724,Z724⟩,(R (R Z1497 u95 95) u125 125),Z2337,Z3680⟩,⟨(R u18 (R Z900 u2 2) 18),Z1753,(R u55 Z2613 55),Z3900⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3925,(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z966 u67 67),(R u98 Z1828 98),(R Z2699 u120 120)⟩,⟨⟨(R u65 Z449 65),Z4005,(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R (R Z1180 u71 71) u95 95) u119 119),Z2039,Z3085⟩,⟨⟨Z626,Z4079,Z626,Z626⟩,(R (R Z1389 u95 95) u123 123),Z2240,Z3496⟩,⟨Z785,Z1535,Z2368,Z3760⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3944,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1009 82),(R (R Z1901 u69 69) u97 97),Z2767⟩,⟨⟨Z517,Z4024,Z517,Z517⟩,Z1211,Z2094,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z657,(R Z4110 u120 120),Z657,Z657⟩,Z1413,Z2267,Z3579⟩,⟨Z807,(R (R Z1629 u31 31) u64 64),(R (R Z2459 u47 47) u64 64),Z3835⟩⟩,⟨⟨⟨Z317,Z3963,Z317,Z317⟩,(R u18 Z1081 18),(R u98 Z1942 98),(R u63 (R u55 Z2826 55) 63)⟩,⟨⟨Z545,Z4042,Z545,Z545⟩,Z1262,(R u98 Z2145 98),Z3321⟩,⟨⟨Z706,Z4128,Z706,Z706⟩,Z1440,Z2320,Z3632⟩,⟨Z827,(R u34 (R u1 Z1669 1) 34),(R u34 (R u18 Z2560 18) 34),Z3868⟩⟩,⟨⟨⟨Z405,Z3982,Z405,Z405⟩,(R u82 Z1120 82),(R (R Z2005 u111 111) u119 119),(R (R (R u57 Z2938 57) u59 59) u61 61)⟩,⟨⟨Z594,Z4060,Z594,Z594⟩,(R u82 Z1323 82),Z2198,Z3437⟩,⟨⟨(R (R Z749 u31 31) u47 47),Z4149,(R (R Z749 u31 31) u47 47),(R (R Z749 u31 31) u47 47)⟩,Z1502,Z2342,Z3718⟩,⟨(R u82 Z906 82),Z1778,Z2630,Z3906⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3930,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z972 18),(R u98 Z1838 98),(R u55 Z2713 55)⟩,⟨⟨Z459,(R Z4009 u120 120),Z459,Z459⟩,Z1187,Z2046,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z632,Z4091,Z632,Z632⟩,Z1394,Z2247,Z3506⟩,⟨Z789,Z1541,Z2374,Z3765⟩⟩,⟨⟨⟨Z262,Z3949,Z262,Z262⟩,Z1023,(R u34 Z1910 34),Z2778⟩,⟨⟨Z524,Z4028,Z524,Z524⟩,Z1222,(R (R Z2114 u97 97) u121 121),Z3222⟩,⟨⟨(R Z666 u69 69),Z4115,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1423,Z2271,Z3591⟩,⟨Z811,(R u128 Z1645 128),(R u128 Z2477 128),Z3841⟩⟩,⟨⟨⟨Z353,Z3967,Z353,Z353⟩,(R u18 Z1088 18),(R u98 Z1949 98),(R u55 Z2865 55)⟩,⟨⟨Z554,(R Z4046 u120 120),Z554,Z554⟩,(R Z1283 u121 121),(R u98 Z2154 98),Z3331⟩,⟨⟨Z715,Z4134,Z715,Z715⟩,Z1447,(R (R Z2326 u111 111) u125 125),Z3639⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1736 98),(R u98 (R u82 Z2586 82) 98),Z3876⟩⟩,⟨⟨⟨(R u1 Z415 1),Z3986,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1130,Z2011,(R u57 Z2969 57)⟩,⟨⟨Z606,Z4065,Z606,Z606⟩,(R u82 Z1332 82),(R (R Z2219 u111 111) u123 123),Z3456⟩,⟨⟨(R (R Z773 u95 95) u111 111),Z4153,(R (R Z773 u95 95) u111 111),(R (R Z773 u95 95) u111 111)⟩,Z1509,Z2351,Z3726⟩,⟨(R u82 Z912 82),(R (R Z1795 u67 67) u97 97),(R Z2643 u119 119),Z3911⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3935,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,(R u18 Z985 18),Z1852,Z2745⟩,⟨⟨Z488,Z4015,Z488,Z488⟩,Z1196,(R Z2063 u120 120),(R u128 Z3115 128)⟩,⟨⟨Z638,Z4101,Z638,Z638⟩,Z1400,Z2254,Z3525⟩,⟨Z793,Z1548,Z2381,Z3784⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3954,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,Z1053,(R u34 Z1917 34),(R u63 (R u55 Z2811 55) 63)⟩,⟨⟨Z530,Z4033,Z530,Z530⟩,(R Z1234 u120 120),(R u34 Z2119 34),(R u128 (R u127 Z3294 127) 128)⟩,⟨⟨Z675,Z4119,Z675,Z675⟩,Z1427,Z2283,Z3613⟩,⟨Z815,Z1649,(R u128 Z2481 128),Z3854⟩⟩,⟨⟨⟨Z395,Z3972,Z395,Z395⟩,(R u82 Z1103 82),(R u55 Z1964 55),Z2875⟩,⟨⟨(R Z562 u67 67),Z4051,(R Z562 u67 67),(R Z562 u67 67)⟩,(R u18 Z1290 18),(R u98 Z2161 98),Z3339⟩,⟨⟨Z720,Z4139,Z720,Z720⟩,(R (R Z1473 u31 31) u61 61),Z2331,Z3651⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1742 98),Z2597,Z3895⟩⟩,⟨⟨⟨(R u1 Z424 1),Z3993,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u55 Z1139 55),Z2020,Z2978⟩,⟨⟨Z613,Z4070,Z613,Z613⟩,(R (R Z1363 u31 31) u59 59),Z2224,Z3463⟩,⟨⟨Z777,(R Z4158 u120 120),Z777,Z777⟩,Z1516,Z2358,Z3737⟩,⟨Z926,(R u34 Z1801 34),Z2652,Z3916⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3922,(R u65 Z31 65),(R u65 Z31 65)⟩,Z952,(R u34 Z1813 34),Z2670⟩,⟨⟨(R u65 Z443 65),Z3998,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R Z1176 u71 71) u95 95),Z2029,(R Z3015 u121 121)⟩,⟨⟨Z618,(R Z4075 u120 120),Z618,Z618⟩,Z1370,Z2231,Z3491⟩,⟨⟨Z782,Z4167,Z782,Z782⟩,Z1532,Z2364,Z3756⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3941,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1000 82),Z1886,(R (R Z2752 u119 119) u125 125)⟩,⟨⟨Z498,Z4020,Z498,Z498⟩,Z1202,(R u57 Z2080 57),Z3194⟩,⟨⟨Z651,Z4107,Z651,Z651⟩,Z1407,Z2259,Z3574⟩,⟨Z804,Z1606,(R (R Z2456 u47 47) u64 64),Z3826⟩⟩,⟨⟨⟨Z309,Z3960,Z309,Z309⟩,(R Z1074 u69 69),(R u98 Z1936 98),(R u63 (R u55 Z2821 55) 63)⟩,⟨⟨Z541,Z4039,Z541,Z541⟩,(R u57 Z1248 57),(R u34 Z2132 34),Z3317⟩,⟨⟨Z703,Z4125,Z703,Z703⟩,Z1436,Z2307,Z3618⟩,⟨Z820,(R u34 (R u1 Z1663 1) 34),(R (R Z2539 u97 97) u121 121),Z3863⟩⟩,⟨⟨⟨(R Z402 u71 71),Z3979,(R Z402 u71 71),(R Z402 u71 71)⟩,(R u82 Z1114 82),(R u55 Z1977 55),(R (R (R u57 Z2933 57) u59 59) u61 61)⟩,⟨⟨Z588,Z4057,Z588,Z588⟩,(R u82 Z1316 82),(R (R Z2193 u47 47) u59 59),Z3417⟩,⟨⟨Z725,Z4144,Z725,Z725⟩,(R (R Z1499 u95 95) u125 125),Z2338,Z3691⟩,⟨(R u82 Z901 82),Z1754,(R Z2618 u59 59),Z3901⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3926,(R u1 Z101 1),(R u1 Z101 1)⟩,(R Z967 u67 67),(R u98 Z1829 98),Z2700⟩,⟨⟨(R u65 Z450 65),Z4006,(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R (R Z1181 u71 71) u95 95) u119 119),Z2041,Z3086⟩,⟨⟨Z628,Z4081,Z628,Z628⟩,(R (R Z1390 u95 95) u123 123),Z2241,Z3498⟩,⟨Z786,Z1536,Z2369,Z3762⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3945,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1010 82),(R (R Z1903 u69 69) u97 97),Z2768⟩,⟨⟨Z518,Z4025,Z518,Z518⟩,Z1213,Z2097,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z660,Z4112,Z660,Z660⟩,Z1415,Z2268,Z3582⟩,⟨Z808,(R (R Z1630 u31 31) u64 64),(R (R Z2460 u47 47) u64 64),Z3837⟩⟩,⟨⟨⟨Z318,Z3964,Z318,Z318⟩,(R u18 Z1082 18),(R u98 Z1943 98),(R u55 Z2860 55)⟩,⟨⟨Z548,Z4043,Z548,Z548⟩,Z1264,(R u98 Z2148 98),Z3325⟩,⟨⟨Z711,(R Z4129 u120 120),Z711,Z711⟩,Z1442,(R (R Z2323 u111 111) u125 125),Z3633⟩,⟨Z829,(R u34 Z1719 34),(R u34 (R u18 Z2561 18) 34),Z3873⟩⟩,⟨⟨⟨Z406,Z3983,Z406,Z406⟩,(R u82 Z1121 82),(R (R (R Z2008 u71 71) u111 111) u119 119),Z2965⟩,⟨⟨Z598,(R Z4061 u120 120),Z598,Z598⟩,(R u82 Z1325 82),Z2205,Z3439⟩,⟨⟨(R (R Z750 u31 31) u47 47),Z4150,(R (R Z750 u31 31) u47 47),(R (R Z750 u31 31) u47 47)⟩,Z1503,Z2343,Z3719⟩,⟨(R u82 Z907 82),Z1780,Z2636,Z3907⟩⟩⟩,⟨⟨⟨⟨(R Z164 u2 2),Z3931,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u18 Z974 18),(R u98 Z1839 98),(R u55 Z2716 55)⟩,⟨⟨(R Z483 u2 2),(R Z4010 u120 120),(R Z483 u2 2),(R Z483 u2 2)⟩,Z1190,Z2052,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z633,Z4093,Z633,Z633⟩,Z1395,Z2250,Z3509⟩,⟨Z790,Z1542,Z2375,Z3771⟩⟩,⟨⟨⟨Z287,Z3950,Z287,Z287⟩,Z1025,(R u34 Z1911 34),Z2787⟩,⟨⟨Z525,Z4029,Z525,Z525⟩,Z1225,(R (R Z2115 u97 97) u121 121),(R Z3228 u125 125)⟩,⟨⟨(R Z668 u69 69),Z4116,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1424,Z2274,Z3593⟩,⟨Z812,Z1646,(R u128 Z2478 128),Z3847⟩⟩,⟨⟨⟨Z372,Z3969,Z372,Z372⟩,(R u18 Z1089 18),(R u98 Z1950 98),(R u55 Z2866 55)⟩,⟨⟨Z557,Z4048,Z557,Z557⟩,(R Z1285 u121 121),(R u98 Z2157 98),Z3333⟩,⟨⟨Z717,Z4135,Z717,Z717⟩,(R (R Z1469 u31 31) u61 61),(R (R Z2328 u111 111) u125 125),Z3641⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1737 98),(R u98 (R u82 Z2587 82) 98),Z3878⟩⟩,⟨⟨⟨(R u1 Z417 1),Z3987,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u55 Z1133 55),Z2013,(R u57 Z2971 57)⟩,⟨⟨Z607,Z4067,Z607,Z607⟩,(R u82 Z1334 82),(R (R Z2221 u111 111) u123 123),Z3458⟩,⟨⟨(R (R (R Z774 u71 71) u95 95) u111 111),(R Z4154 u120 120),(R (R (R Z774 u71 71) u95 95) u111 111),(R (R (R Z774 u71 71) u95 95) u111 111)⟩,Z1510,Z2355,Z3732⟩,⟨(R u82 Z914 82),(R (R Z1796 u67 67) u97 97),(R (R Z2645 u119 119) u123 123),Z3912⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),(R Z3936 u120 120),(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,Z995,Z1866,(R (R Z2747 u119 119) u125 125)⟩,⟨⟨Z489,Z4016,Z489,Z489⟩,Z1197,Z2064,(R u128 Z3116 128)⟩,⟨⟨Z645,Z4103,Z645,Z645⟩,Z1401,Z2255,Z3546⟩,⟨Z794,Z1549,Z2435,Z3794⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3955,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,Z1058,(R u34 Z1918 34),(R u63 (R u55 Z2814 55) 63)⟩,⟨⟨Z531,Z4034,Z531,Z531⟩,Z1235,(R u34 Z2122 34),(R u128 (R u127 Z3296 127) 128)⟩,⟨⟨Z678,(R Z4120 u120 120),Z678,Z678⟩,Z1428,(R (R Z2297 u47 47) u61 61),Z3614⟩,⟨Z816,(R u128 Z1650 128),(R Z2483 u111 111),Z3858⟩⟩,⟨⟨⟨Z398,Z3974,Z398,Z398⟩,(R u82 Z1107 82),Z1965,(R Z2885 u64 64)⟩,⟨⟨(R Z563 u67 67),Z4053,(R Z563 u67 67),(R Z563 u67 67)⟩,(R u18 Z1297 18),Z2166,Z3341⟩,⟨⟨Z721,Z4140,Z721,Z721⟩,(R Z1494 u95 95),Z2332,Z3661⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2598,Z3896⟩⟩,⟨⟨⟨(R u65 Z434 65),Z3994,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u55 Z1142 55),Z2021,Z2991⟩,⟨⟨Z614,Z4071,Z614,Z614⟩,(R (R Z1364 u31 31) u59 59),Z2226,Z3465⟩,⟨⟨Z778,Z4160,Z778,Z778⟩,Z1527,Z2359,Z3739⟩,⟨Z934,(R u34 Z1802 34),Z2655,Z3917⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97),Z3923,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97)⟩,Z961,(R u98 Z1826 98),Z2681⟩,⟨⟨(R u65 Z446 65),Z4000,(R u65 Z446 65),(R u65 Z446 65)⟩,(R (R Z1177 u95 95) u119 119),Z2031,(R Z3016 u121 121)⟩,⟨⟨Z621,Z4077,Z621,Z621⟩,Z1375,Z2233,Z3493⟩,⟨Z783,Z1533,Z2365,Z3758⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3942,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1007 82),Z1892,Z2753⟩,⟨⟨(R Z510 u66 66),Z4022,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1205,Z2086,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z654,Z4108,Z654,Z654⟩,Z1411,Z2262,Z3575⟩,⟨Z805,Z1617,(R Z2457 u47 47),Z3829⟩⟩,⟨⟨⟨Z314,Z3961,Z314,Z314⟩,Z1076,(R u98 Z1937 98),(R u63 (R u55 Z2823 55) 63)⟩,⟨⟨Z542,Z4040,Z542,Z542⟩,(R u57 Z1254 57),(R u34 Z2135 34),Z3318⟩,⟨⟨Z704,Z4126,Z704,Z704⟩,Z1437,Z2309,Z3619⟩,⟨Z821,(R u34 (R u1 Z1666 1) 34),(R u34 (R u18 Z2551 18) 34),Z3864⟩⟩,⟨⟨⟨(R Z403 u71 71),Z3980,(R Z403 u71 71),(R Z403 u71 71)⟩,(R u82 Z1115 82),(R Z1980 u47 47),(R (R (R u57 Z2934 57) u59 59) u61 61)⟩,⟨⟨Z590,Z4058,Z590,Z590⟩,(R u82 Z1319 82),(R (R Z2195 u47 47) u59 59),Z3418⟩,⟨⟨(R (R Z747 u31 31) u47 47),(R Z4145 u120 120),(R (R Z747 u31 31) u47 47),(R (R Z747 u31 31) u47 47)⟩,Z1500,Z2339,Z3706⟩,⟨(R u82 Z902 82),Z1769,Z2623,Z3902⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3928,(R u1 Z102 1),(R u1 Z102 1)⟩,Z970,(R u98 Z1836 98),(R u55 Z2704 55)⟩,⟨⟨(R u65 Z452 65),Z4007,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1182,Z2042,Z3087⟩,⟨⟨Z630,Z4083,Z630,Z630⟩,(R (R Z1392 u95 95) u123 123),Z2242,Z3500⟩,⟨Z787,Z1538,Z2370,Z3763⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3946,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1011 82),Z1905,Z2773⟩,⟨⟨Z519,Z4026,Z519,Z519⟩,Z1214,Z2103,(R u128 Z3218 128)⟩,⟨⟨Z663,Z4113,Z663,Z663⟩,Z1420,Z2269,Z3585⟩,⟨Z809,(R (R Z1631 u31 31) u64 64),(R u128 Z2473 128),Z3839⟩⟩,⟨⟨⟨Z320,Z3965,Z320,Z320⟩,(R u18 Z1083 18),(R u98 Z1944 98),(R u55 Z2862 55)⟩,⟨⟨Z550,Z4044,Z550,Z550⟩,Z1267,(R u98 Z2151 98),Z3327⟩,⟨⟨Z713,Z4131,Z713,Z713⟩,Z1444,(R Z2324 u111 111),Z3635⟩,⟨Z830,(R u34 (R Z1729 u2 2) 34),(R u98 (R u82 Z2577 82) 98),Z3874⟩⟩,⟨⟨⟨(R u1 Z408 1),Z3984,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1126,(R (R (R Z2009 u71 71) u111 111) u119 119),(R u57 Z2966 57)⟩,⟨⟨Z599,Z4063,Z599,Z599⟩,(R u82 Z1328 82),(R (R Z2217 u111 111) u123 123),Z3451⟩,⟨⟨(R (R Z771 u71 71) u95 95),Z4151,(R (R Z771 u71 71) u95 95),(R (R Z771 u71 71) u95 95)⟩,Z1504,Z2344,Z3722⟩,⟨(R u82 Z909 82),Z1789,(R (R Z2641 u119 119) u123 123),Z3908⟩⟩⟩,⟨⟨⟨⟨Z184,Z3933,Z184,Z184⟩,(R u18 Z981 18),(R u98 Z1840 98),Z2732⟩,⟨⟨(R Z484 u2 2),Z4013,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1191,Z2055,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z634,(R Z4095 u120 120),Z634,Z634⟩,Z1398,Z2252,Z3521⟩,⟨Z791,Z1545,Z2376,Z3773⟩⟩,⟨⟨⟨Z288,Z3951,Z288,Z288⟩,Z1046,(R u34 Z1912 34),(R Z2805 u120 120)⟩,⟨⟨Z528,(R Z4030 u120 120),Z528,Z528⟩,(R Z1230 u120 120),(R (R Z2116 u97 97) u121 121),(R u128 (R u127 Z3291 127) 128)⟩,⟨⟨(R Z670 u69 69),Z4117,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1425,Z2275,Z3595⟩,⟨Z813,(R u128 Z1647 128),Z2479,Z3848⟩⟩,⟨⟨⟨Z391,Z3970,Z391,Z391⟩,(R u18 Z1094 18),Z1958,(R u55 Z2869 55)⟩,⟨⟨(R Z559 u67 67),Z4049,(R Z559 u67 67),(R Z559 u67 67)⟩,(R Z1286 u121 121),(R u98 Z2158 98),Z3335⟩,⟨⟨Z718,Z4136,Z718,Z718⟩,(R (R Z1470 u31 31) u61 61),Z2329,Z3642⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1739 98),Z2594,Z3879⟩⟩,⟨⟨⟨(R u1 Z421 1),Z3988,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1135,Z2016,(R u57 Z2972 57)⟩,⟨⟨Z611,Z4068,Z611,Z611⟩,Z1337,(R (R Z2222 u111 111) u123 123),Z3460⟩,⟨⟨(R (R (R Z775 u71 71) u95 95) u111 111),Z4156,(R (R (R Z775 u71 71) u95 95) u111 111),(R (R (R Z775 u71 71) u95 95) u111 111)⟩,Z1513,Z2356,Z3733⟩,⟨(R u82 (R Z916 u66 66) 82),Z1799,(R (R Z2646 u119 119) u123 123),Z3913⟩⟩⟩,⟨⟨⟨⟨(R u1 Z195 1),Z3938,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u82 Z997 82),Z1875,(R (R Z2748 u119 119) u125 125)⟩,⟨⟨Z491,Z4017,Z491,Z491⟩,Z1198,(R u57 Z2067 57),Z3117⟩,⟨⟨Z647,Z4104,Z647,Z647⟩,Z1403,Z2256,Z3559⟩,⟨Z795,Z1550,Z2446,Z3813⟩⟩,⟨⟨⟨Z302,Z3956,Z302,Z302⟩,Z1064,(R u34 Z1922 34),(R u63 (R u55 Z2815 55) 63)⟩,⟨⟨Z532,Z4035,Z532,Z532⟩,Z1236,(R u34 Z2125 34),(R u128 (R u127 Z3297 127) 128)⟩,⟨⟨Z690,Z4122,Z690,Z690⟩,Z1429,(R (R Z2299 u47 47) u61 61),Z3615⟩,⟨Z817,(R u128 Z1651 128),Z2488,Z3859⟩⟩,⟨⟨⟨Z399,Z3975,Z399,Z399⟩,(R u82 Z1108 82),(R u55 Z1968 55),(R u57 Z2921 57)⟩,⟨⟨Z565,Z4054,Z565,Z565⟩,(R u18 Z1299 18),Z2170,Z3352⟩,⟨⟨Z722,Z4141,Z722,Z722⟩,(R (R Z1495 u95 95) u125 125),Z2333,Z3666⟩,⟨(R u82 (R u65 Z866 65) 82),Z1746,(R u55 Z2606 55),Z3897⟩⟩,⟨⟨⟨(R u65 Z437 65),Z3995,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u55 Z1145 55),Z2025,Z3010⟩,⟨⟨Z615,Z4072,Z615,Z615⟩,(R (R Z1366 u31 31) u59 59),Z2228,Z3467⟩,⟨⟨Z779,Z4161,Z779,Z779⟩,Z1528,Z2361,Z3741⟩,⟨Z940,(R u34 Z1803 34),Z2656,Z3918⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
