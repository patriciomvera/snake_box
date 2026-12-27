import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s2568061 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3211639) (lf 90119) (lf 90119)) (lf 35736342749209) (lf 1532079) (lf 59930564976683)) (node (node (lf 112709673787531) (lf 128653330300956) (lf 112709673787531) (lf 112709673787531)) (lf 7046766601) (lf 120410416439435) (lf 133605831098546)) (node (node (lf 3422740499) (lf 12214362166) (lf 3422740499) (lf 3422740499)) (lf 1450033) (lf 132505178546321) (lf 3547567)) (node (node (lf 17044376608779) (lf 133055537627226) (lf 17044376608779) (lf 17044376608779)) (lf 11437233557518980268054) (lf 1558296054712582170) (lf 3473729))) (node (node (node (lf 2617368583) (lf 85771570872336) (lf 2617368583) (lf 2617368583)) (lf 123705863954585) (lf 598083) (lf 68726792478765)) (node (node (lf 25840603750407) (lf 10604027934) (lf 25840603750407) (lf 25840603750407)) (lf 58827831861259) (lf 15906480331) (lf 1135043461982617780)) (node (node (lf 29139004497941) (lf 123157785346106) (lf 29139004497941) (lf 29139004497941)) (lf 132503030833297) (lf 5973385299) (lf 3375385)) (node (node (lf 102815008792731) (lf 138554169589866) (lf 102815008792731) (lf 102815008792731)) (lf 66524816023605) (lf 68725987057741) (lf 3490127))) (node (node (node (lf 13745036271623) (lf 133050571571216) (lf 13745036271623) (lf 13745036271623)) (lf 368681) (lf 13893165191) (lf 1135039063399416012)) (node (node (lf 113811198697607) (lf 704547) (lf 113811198697607) (lf 113811198697607)) (lf 7315234859) (lf 114363102478478) (lf 136905641238745)) (node (node (lf 47832447049751) (lf 16643981376) (lf 47832447049751) (lf 47832447049751)) (lf 133602945163411) (lf 5973401671) (lf 3227941)) (node (lf 51129237069837) (lf 1414163272303001626) (lf 123709555343520) (lf 3408225))) (node (node (node (lf 2885902347) (lf 131951596797976) (lf 2885902347) (lf 2885902347)) (lf 12282306727) (lf 15638143177) (lf 1085497268139327664)) (node (node (lf 97317584773263) (lf 100067235512366) (lf 97317584773263) (lf 97317584773263)) (lf 15906218125) (lf 62128917192721) (lf 16980541676)) (node (node (lf 101715094462613) (lf 131955220676686) (lf 101715094462613) (lf 101715094462613)) (lf 12685058227) (lf 53332287234073) (lf 3522863)) (node (lf 1288047087694594070) (lf 68723570860085) (lf 1908841) (lf 3457387)))) (node (node (node (node (lf 1138823) (lf 3424633) (lf 1138823) (lf 1138823)) (lf 53330676293663) (lf 1433759) (lf 1630361895557480490)) (node (node (lf 112711552868493) (lf 138548935098396) (lf 112711552868493) (lf 112711552868493)) (lf 15637749927) (lf 1053955576194228362) (lf 112434528969722038816768052)) (node (node (lf 10134659219) (lf 123157516910646) (lf 10134659219) (lf 10134659219)) (lf 35737416622097) (lf 8855446076609772716176) (lf 3227913)) (node (node (lf 32437539397643) (lf 128657893703776) (lf 32437539397643) (lf 32437539397643)) (lf 12416639143) (lf 14698561690) (lf 3178821))) (node (node (node (lf 9597689991) (lf 95667175669776) (lf 9597689991) (lf 9597689991)) (lf 123705863938193) (lf 696393) (lf 110016824868412175078228012)) (node (node (lf 81605370651179753903570950) (lf 136350046027806) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 129204361732267) (lf 15906480269) (lf 942167)) (node (node (lf 954862087250813074) (lf 133053390143546) (lf 954862087250813074) (lf 954862087250813074)) (lf 1080961229026328720) (lf 7852466261) (lf 3375389)) (node (node (lf 102814874558603) (lf 136355683172466) (lf 102814874558603) (lf 102814874558603)) (lf 94300641405253634983526424) (lf 1843297) (lf 3342675))) (node (node (node (lf 84122371432583) (lf 86871619387416) (lf 84122371432583) (lf 84122371432583)) (lf 1417379) (lf 5973286983) (lf 1974385)) (node (node (lf 1187857) (lf 15033172003) (lf 1187857) (lf 1187857)) (lf 4094009357) (lf 53331750412365) (lf 136905574121688)) (node (node (lf 87421443301511) (lf 14630469699) (lf 87421443301511) (lf 87421443301511)) (lf 1482805) (lf 5839052823) (lf 3162407)) (node (lf 103914654638235) (lf 12685107371) (lf 133056612294818) (lf 3539297))) (node (node (node (lf 11476770955) (lf 86871887822876) (lf 11476770955) (lf 11476770955)) (lf 12282290311) (lf 58829979639883) (lf 64329148424243)) (node (node (lf 114910844559497) (lf 113261375242286) (lf 114910844559497) (lf 114910844559497)) (lf 1360113478899417126) (lf 114912858316945) (lf 139104597409980)) (node (node (lf 119309428007063) (lf 14630469718) (lf 119309428007063) (lf 119309428007063)) (lf 12416622741) (lf 136903762026649) (lf 3359031)) (node (lf 10805829787) (lf 68723839311901) (lf 13282160193960214593576) (lf 3309933)))) (node (node (node (node (lf 1335435) (lf 3375485) (lf 1335435) (lf 1335435)) (lf 53330676293661) (lf 1441187618913452080) (lf 129758144512170)) (node (node (lf 17043571204107) (lf 100066161770526) (lf 17043571204107) (lf 17043571204107)) (lf 15637749897) (lf 6241755211) (lf 139104664576213)) (node (node (lf 10403111059) (lf 133053121708086) (lf 10403111059) (lf 10403111059)) (lf 62126769446957) (lf 102158438002440724053245970) (lf 3326221)) (node (node (lf 32437673615371) (lf 138553498501216) (lf 32437673615371) (lf 32437673615371)) (lf 828762948696850582) (lf 53332555817045) (lf 3342661))) (node (node (node (lf 10134610055) (lf 9664225296) (lf 10134610055) (lf 10134610055)) (lf 319523) (lf 1745101) (lf 132507057873069)) (node (node (lf 87420906365063) (lf 12214255651) (lf 87420906365063) (lf 87420906365063)) (lf 129204361715851) (lf 44535523139599) (lf 2039929)) (node (node (lf 17044108140551) (lf 13825065024) (lf 17044108140551) (lf 17044108140551)) (lf 32439284441139) (lf 14564368595) (lf 3359007)) (node (lf 120407194820747) (lf 136901614297241) (lf 1585320401323098144) (lf 3359067))) (node (node (node (lf 110511187435657) (lf 10201071640) (lf 110511187435657) (lf 110511187435657)) (lf 1482925) (lf 7047159881) (lf 1657386792259289136)) (node (node (lf 82209907429036952849072140) (lf 16107044899) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 12684992683) (lf 62128917192783) (lf 136904768684216)) (node (node (lf 819738705199775878) (lf 16241279043) (lf 819738705199775878) (lf 819738705199775878)) (lf 7852171315) (lf 48934106603545) (lf 3162411)) (node (lf 6936696433977169445004) (lf 12550824091) (lf 958565) (lf 3342691))) (node (node (node (lf 13624270987) (lf 102265050841116) (lf 13624270987) (lf 13624270987)) (lf 3825541159) (lf 99740291179273090748661770) (lf 134706483716307)) (node (node (lf 7674638247921714299016) (lf 11677769774) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 97318524510375) (lf 132506252353743) (lf 3195139)) (node (node (lf 6789122479188201341064) (lf 16107044950) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 16443154581) (lf 136903761928345) (lf 3473723)) (node (lf 10671579287) (lf 103916399599773) (lf 16175145129) (lf 3408241)))) (node (node (node (node (lf 1006706695) (lf 3506557) (lf 1006706695) (lf 1006706695)) (lf 88521357631641) (lf 581699) (lf 1941613)) (node (node (lf 43433863553039) (lf 113260301500446) (lf 43433863553039) (lf 43433863553039)) (lf 58827026571307) (lf 7315628109) (lf 139104933028021)) (node (node (lf 14161240211) (lf 12482797626) (lf 14161240211) (lf 14161240211)) (lf 132503030849709) (lf 119860996235410) (lf 3490065)) (node (node (lf 50031738707979) (lf 16912449637) (lf 50031738707979) (lf 50031738707979)) (lf 35737953558553) (lf 68725718605909) (lf 3342667))) (node (node (node (lf 13355901063) (lf 123154966773776) (lf 13355901063) (lf 13355901063)) (lf 1368227) (lf 47834057990151) (lf 139104396091597)) (node (node (lf 113811198713999) (lf 524323) (lf 113811198713999) (lf 113811198713999)) (lf 8633913991695749628042) (lf 1504245711217672206) (lf 8121032793)) (node (node (lf 30238650327059) (lf 827456) (lf 30238650327059) (lf 30238650327059)) (lf 133602945179827) (lf 14564368533) (lf 3490079)) (node (lf 8043618172539944263826) (lf 1116994424628740264) (lf 15101264080) (lf 3539291))) (node (node (node (lf 1812045835) (lf 119856968712216) (lf 1812045835) (lf 1812045835)) (lf 30239724199943) (lf 15638012103) (lf 132506990739632)) (node (node (lf 114908697059469) (lf 16643981347) (lf 114908697059469) (lf 114908697059469)) (lf 11879686285) (lf 53331750395921) (lf 1711436585663037500)) (node (node (lf 84628054252200188107210772) (lf 119860592590926) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 4094074901) (lf 66526426882073) (lf 3359023)) (node (lf 846763051944411276) (lf 35738222026805) (lf 15571108038) (lf 3342697))) (node (node (node (lf 7453250302387237781643) (lf 10469687324) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 3288670217) (lf 113813212455051) (lf 134156727894226)) (node (node (lf 1204243) (lf 136351119769646) (lf 1204243) (lf 1204243)) (lf 11745452199) (lf 123709085556881) (lf 3326211)) (node (node (lf 7969822190145161576584) (lf 123159932829786) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 3825655831) (lf 1794139) (lf 3350935)) (node (lf 18144022470673) (lf 139100905906333) (lf 136905372803273) (lf 3539313))))) (node (node (node (node (node (lf 155655) (lf 3252619) (lf 155655) (lf 155655)) (lf 53328528793625) (lf 1532063) (lf 1630362445917470794)) (node (node (lf 112710479093899) (lf 131951865233436) (lf 112710479093899) (lf 112710479093899)) (lf 11879653543) (lf 129206509461643) (lf 2007157)) (node (node (lf 5570224147) (lf 113261912113206) (lf 5570224147) (lf 5570224147)) (lf 35737416622125) (lf 132506252353681) (lf 3383707)) (node (node (lf 32437673631771) (lf 136354072559706) (lf 32437673631771) (lf 32437673631771)) (lf 12416639155) (lf 1558295504352788506) (lf 3506497))) (node (node (node (lf 4764852231) (lf 86871082516496) (lf 4764852231) (lf 4764852231)) (lf 123705863954577) (lf 630851) (lf 68727060930637)) (node (node (lf 43432789794823) (lf 128653464518686) (lf 43432789794823) (lf 43432789794823)) (lf 90067113590792198824411146) (lf 13758980237) (lf 991347)) (node (node (lf 86321931657363) (lf 12483076154) (lf 86321931657363) (lf 86321931657363)) (lf 132503030800529) (lf 6241820755) (lf 3424537)) (node (node (lf 120407194837147) (lf 133057014022256) (lf 120407194837147) (lf 120407194837147)) (lf 35737953443865) (lf 53332555702301) (lf 3539279))) (node (node (node (lf 40134926082057) (lf 136349106503696) (lf 40134926082057) (lf 40134926082057)) (lf 434217) (lf 113263121064070) (lf 1080994218401956012)) (node (node (lf 113811198828687) (lf 1335382) (lf 113811198828687) (lf 113811198828687)) (lf 4094042157) (lf 114363102445710) (lf 136905641238713)) (node (node (lf 84023517546404981246148614) (lf 16912449600) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 133603213598867) (lf 5973401623) (lf 3260709)) (node (lf 85835946946058649289785356) (lf 1414163272302936090) (lf 1859683) (lf 3473761))) (node (node (node (lf 5033385995) (lf 133051108442136) (lf 5033385995) (lf 5033385995)) (lf 11342766215) (lf 15638012041) (lf 1990771)) (node (node (lf 114910844559503) (lf 102266258800686) (lf 114910844559503) (lf 114910844559503)) (lf 8707709976289488486540) (lf 101553310987325458780586000) (lf 139104597409980)) (node (node (lf 119307280507029) (lf 133054732320846) (lf 119307280507029) (lf 119307280507029)) (lf 12148170901) (lf 66526963769369) (lf 3162419)) (node (lf 1288047087694594062) (lf 68723570860061) (lf 66528037642313) (lf 3506539)))) (node (node (node (node (lf 1204359) (lf 3449251) (lf 1204359) (lf 1204359)) (lf 35736342732825) (lf 102266796621982) (lf 130307900334283)) (node (node (lf 112711552966797) (lf 10603487262) (lf 112711552966797) (lf 112711552966797)) (lf 12416589993) (lf 1053962173263995018) (lf 139104933028083)) (node (node (lf 10403094675) (lf 12214640694) (lf 10403094675) (lf 10403094675)) (lf 62126769446959) (lf 1728595) (lf 3178765)) (node (node (lf 50031738724379) (lf 131956428636256) (lf 50031738724379) (lf 50031738724379)) (lf 12282388647) (lf 14698496154) (lf 3195205))) (node (node (node (lf 10134560903) (lf 100065222246416) (lf 10134560903) (lf 10134560903)) (lf 123705863905425) (lf 11953940565911115726914) (lf 110016824881924623227781164)) (node (node (lf 87420906365067) (lf 138549069316126) (lf 87420906365067) (lf 87420906365067)) (lf 102815948431499) (lf 1062963875027697804) (lf 942135)) (node (node (lf 954862087519273109) (lf 136351925076026) (lf 954862087519273109) (lf 954862087519273109)) (lf 1080961229026295952) (lf 5973385237) (lf 3391773)) (node (node (lf 120407060603019) (lf 138554706460786) (lf 120407060603019) (lf 120407060603019)) (lf 136901614297269) (lf 53332555800657) (lf 3359063))) (node (node (node (lf 92918464454791) (lf 95667712540696) (lf 92918464454791) (lf 92918464454791)) (lf 1482915) (lf 4899528713) (lf 1657386792527921232)) (node (node (lf 26940249612303) (lf 15033720928) (lf 26940249612303) (lf 26940249612303)) (lf 7315365933) (lf 62127843434573) (lf 136905574121656)) (node (node (lf 100615985504407) (lf 15033172035) (lf 100615985504407) (lf 100615985504407)) (lf 3825639475) (lf 12617969311018801217558) (lf 3211559)) (node (lf 86322065875085) (lf 12685107355) (lf 827491) (lf 3162467))) (node (node (node (lf 13624254603) (lf 10469269532) (lf 13624254603) (lf 13624254603)) (lf 6715398561535624495238) (lf 58829174300683) (lf 7718330419)) (node (node (lf 114910844690577) (lf 11677646894) (lf 114910844690577) (lf 114910844690577)) (lf 1360113478899417102) (lf 123709085573321) (lf 139104597409980)) (node (node (lf 119307280490633) (lf 15033172054) (lf 119307280490633) (lf 119307280490633)) (lf 16443187381) (lf 136904298930377) (lf 3211577)) (node (lf 10805829783) (lf 95509714816837451367415836) (lf 13282196222757233557544) (lf 3342701)))) (node (node (node (node (lf 1335443) (lf 3391869) (lf 1335443) (lf 1335443)) (lf 35736342700049) (lf 1441187618913452064) (lf 1062978719843958954)) (node (node (lf 17043571204103) (lf 102265185058846) (lf 17043571204103) (lf 17043571204103)) (lf 8560118009301034123400) (lf 7315497035) (lf 139104664576181)) (node (node (lf 12013723795) (lf 136351656640566) (lf 12013723795) (lf 12013723795)) (lf 35737416572945) (lf 133605361361107) (lf 3211535)) (node (node (lf 50029859659787) (lf 16107044965) (lf 50029859659787) (lf 50029859659787)) (lf 1515577) (lf 53332555817037) (lf 3162443))) (node (node (node (lf 11208351879) (lf 113259361976336) (lf 11208351879) (lf 11208351879)) (lf 352291) (lf 14228750536) (lf 139104127639757)) (node (node (lf 96216999387271) (lf 12215148598) (lf 96216999387271) (lf 96216999387271)) (lf 129205167022219) (lf 1504246261309063238) (lf 8121131113)) (node (node (lf 30238650343447) (lf 704576) (lf 30238650343447) (lf 30238650343447)) (lf 32439284424723) (lf 16443416787) (lf 3408159)) (node (lf 120409073868947) (lf 136901614280857) (lf 1585320401323032608) (lf 3391835))) (node (node (node (lf 756688309946753158) (lf 10201096216) (lf 756688309946753158) (lf 756688309946753158)) (lf 98967590600866) (lf 5973286921) (lf 132507057856721)) (node (node (lf 82209907429036952849072136) (lf 16107462768) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 11611234445) (lf 53331750412305) (lf 2072701)) (node (node (lf 819742003734659206) (lf 16643981379) (lf 819742003734659206) (lf 819742003734659206)) (lf 4094107701) (lf 53332287348809) (lf 3195179)) (node (lf 720662262378037388) (lf 102816351084699) (lf 15638225095) (lf 3178857))) (node (node (node (lf 11476885643) (lf 10469507100) (lf 11476885643) (lf 11476885643)) (lf 2751782921) (lf 99740291233316286277107722) (lf 134706483716275)) (node (node (lf 7674638256168252850316) (lf 128654538260526) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 11879702699) (lf 123709085573265) (lf 3227907)) (node (node (lf 7969714099905612644488) (lf 16241279062) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1499191) (lf 1117015867454554312) (lf 3506491)) (node (lf 720663361889681550) (lf 139100906021037) (lf 16712016073) (lf 3457393)))) (node (node (node (node (lf 1543577607) (lf 3539325) (lf 1543577607) (lf 1543577607)) (lf 88521357631633) (lf 614467) (lf 68727060930667)) (node (node (lf 25840603750411) (lf 10603905054) (lf 25840603750411) (lf 25840603750411)) (lf 58827831877675) (lf 6241755149) (lf 139104664330421)) (node (node (lf 14161436819) (lf 113262180548666) (lf 14161436819) (lf 14161436819)) (lf 97318524493969) (lf 133055135768722) (lf 3522833)) (node (node (lf 85232590957988797898440714) (lf 131957099724906) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 66524816023607) (lf 68725718605853) (lf 3359055))) (node (node (node (lf 13356032135) (lf 9664503824) (lf 13356032135) (lf 13356032135)) (lf 1400995) (lf 13893181639) (lf 139104396091565)) (node (node (lf 113810124955787) (lf 1335360) (lf 113810124955787) (lf 113810124955787)) (lf 1417261) (lf 114912858300615) (lf 8121032761)) (node (node (lf 47830836371475) (lf 15704342592) (lf 47830836371475) (lf 47830836371475)) (lf 133603213615283) (lf 16443416725) (lf 3522847)) (node (lf 8043618172539944263818) (lf 1531963) (lf 15101264032) (lf 3244381))) (node (node (node (lf 1812062219) (lf 123155503644696) (lf 1812062219) (lf 1812062219)) (lf 10846928731713944436742) (lf 13490512009) (lf 1085497268139327664)) (node (node (lf 88520417992841) (lf 16644333688) (lf 88520417992841) (lf 88520417992841)) (lf 15906250925) (lf 62127843418129) (lf 1711436585662906428)) (node (node (lf 84628054252200188107210760) (lf 123159127523406) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 7852236853) (lf 66526963769429) (lf 3408175)) (node (lf 846764701413179532) (lf 35738222026797) (lf 15571108006) (lf 3359083))) (node (node (node (lf 9887797121270329483274) (lf 119857237147676) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 7046832169) (lf 129207314784459) (lf 134156727894194)) (node (node (lf 1812111379) (lf 138550143057966) (lf 1812111379) (lf 1812111379)) (lf 96218744414351) (lf 132505178579089) (lf 3350935)) (node (node (lf 7969822190145161560200) (lf 14630559834) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 3691405351) (lf 51133398278219) (lf 3375425)) (node (lf 35736342749213) (lf 851282596235411612) (lf 136905372803241) (lf 3277173))))) (node (node (node (node (node (lf 548871) (lf 3309943) (lf 548871) (lf 548871)) (lf 35736342749201) (lf 1499311) (lf 1630362445917470762)) (node (node (lf 95118293082253) (lf 133051376877596) (lf 95118293082253) (lf 95118293082253)) (lf 12416524455) (lf 129207314768011) (lf 68727597867123)) (node (node (lf 3422773267) (lf 12214517814) (lf 3422773267) (lf 3422773267)) (lf 35737416622121) (lf 8265082710607389065360) (lf 3178761)) (node (node (lf 50029859676187) (lf 138553095848026) (lf 50029859676187) (lf 50029859676187)) (lf 101717107957927) (lf 120410684874907) (lf 3522881))) (node (node (node (lf 2617434119) (lf 9663963152) (lf 2617434119) (lf 2617434119)) (lf 88521223381137) (lf 696387) (lf 68727060930605)) (node (node (lf 43433863536647) (lf 131951999451166) (lf 43433863536647) (lf 43433863536647)) (lf 90068884532266470469812234) (lf 15906513101) (lf 991319)) (node (node (lf 99516339658901) (lf 128655343566906) (lf 99516339658901) (lf 99516339658901)) (lf 797232803100295312) (lf 7852433491) (lf 3522841)) (node (node (lf 102814874558611) (lf 136355548954736) (lf 102814874558611) (lf 102814874558611)) (lf 66524816023593) (lf 68725987057693) (lf 3293521))) (node (node (node (lf 9740205152083120300038) (lf 138548129792016) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 10773348927599370633250) (lf 1646665) (lf 1135037413930401964)) (node (node (lf 6420178585566483398790) (lf 14630469667) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 3288702989) (lf 113813011087502) (lf 136905641107641)) (node (node (lf 87421443301523) (lf 13825065027) (lf 87421443301523) (lf 87421443301523)) (lf 6863008549520194945170) (lf 5839151175) (lf 3309861)) (node (lf 85837127663781805736280084) (lf 1414162721943142426) (lf 13060808269526108487714) (lf 3490145))) (node (node (node (lf 5033517067) (lf 136349643374616) (lf 5033517067) (lf 5033517067)) (lf 12282355879) (lf 8560262142083443769480) (lf 7852679267)) (node (node (lf 114908697043081) (lf 11677466670) (lf 114908697043081) (lf 114908697043081)) (lf 1433647) (lf 123709085573325) (lf 16980541628)) (node (node (lf 119307817394327) (lf 136353267253326) (lf 119307817394327) (lf 119307817394327)) (lf 16443154611) (lf 136904298930389) (lf 3309875)) (node (lf 1288047087694561294) (lf 68723839311925) (lf 66528037642281) (lf 3539307)))) (node (node (node (node (lf 1335431) (lf 3187075) (lf 1335431) (lf 1335431)) (lf 35736342732817) (lf 35738222010417) (lf 130307900137643)) (node (node (lf 918828891648401546) (lf 10940039198) (lf 918828891648401546) (lf 918828891648401546)) (lf 15637815465) (lf 1679437) (lf 136905641320661)) (node (node (lf 12013707411) (lf 128655075131446) (lf 12013707411) (lf 12013707411)) (lf 62125695688721) (lf 50033618231379) (lf 3244301)) (node (node (lf 32437673615379) (lf 133055940280416) (lf 32437673615379) (lf 32437673615379)) (lf 12282388631) (lf 120410617757850) (lf 3227973))) (node (node (node (lf 11208302727) (lf 102264245534736) (lf 11208302727) (lf 11208302727)) (lf 725166411895472272) (lf 1679561) (lf 139104396091627)) (node (node (lf 96216999387275) (lf 11677319203) (lf 96216999387275) (lf 96216999387275)) (lf 129205167038635) (lf 1695823) (lf 712759)) (node (node (lf 1237015) (lf 138550948364346) (lf 1237015) (lf 1237015)) (lf 1080961228892078224) (lf 7852499029) (lf 3490077)) (node (node (lf 120409073885339) (lf 138555109113976) (lf 120409073885339) (lf 120409073885339)) (lf 101717107875993) (lf 53332287299617) (lf 3424599))) (node (node (node (lf 92919001325703) (lf 100065759117336) (lf 92919001325703) (lf 92919001325703)) (lf 1417385) (lf 5973352521) (lf 1657386792527921200)) (node (node (lf 44532435656719) (lf 1335397) (lf 44532435656719) (lf 44532435656719)) (lf 7315234829) (lf 53331750412361) (lf 136905573990584)) (node (node (lf 100615582834823) (lf 15704342595) (lf 100615582834823) (lf 100615582834823)) (lf 4094074931) (lf 1777753) (lf 3309863)) (node (lf 103914386186389) (lf 103916399648939) (lf 860261) (lf 3195235))) (node (node (node (lf 10403045515) (lf 95667980976156) (lf 10403045515) (lf 10403045515)) (lf 1384489) (lf 58829979607051) (lf 7718199347)) (node (node (lf 6493974569610265067656) (lf 119858445107246) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1360113478899384334) (lf 132505178595529) (lf 3162371)) (node (node (lf 119309428007061) (lf 827478) (lf 119309428007061) (lf 119309428007061)) (lf 12685058197) (lf 123709622395033) (lf 3359035)) (node (lf 10805829775) (lf 103916399665309) (lf 16712081641) (lf 3285391)))) (node (node (node (node (lf 89070240874630) (lf 3416479) (lf 89070240874630) (lf 89070240874630)) (lf 53330676293657) (lf 1441187618913386528) (lf 129758144315562)) (node (node (lf 25840603766799) (lf 10603724830) (lf 25840603766799) (lf 25840603766799)) (lf 1400875) (lf 7315529805) (lf 134706483601589)) (node (node (lf 14161207443) (lf 138550679928886) (lf 14161207443) (lf 14161207443)) (lf 62126769446953) (lf 133604958691475) (lf 3244303)) (node (node (lf 50031738740763) (lf 16241279077) (lf 50031738740763) (lf 50031738740763)) (lf 35737953558581) (lf 68725987057755) (lf 3195211))) (node (node (node (lf 13355835527) (lf 9664380944) (lf 13355835527) (lf 13355835527)) (lf 417827) (lf 1630279) (lf 139104127639725)) (node (node (lf 113809185431687) (lf 12482723875) (lf 113809185431687) (lf 113809185431687)) (lf 6862972516324592599178) (lf 1504246261309063182) (lf 8121131097)) (node (node (lf 47830836387863) (lf 14630469696) (lf 47830836387863) (lf 47830836387863)) (lf 63225878470707) (lf 14295916693) (lf 3440927)) (node (lf 120409073868939) (lf 136901614182553) (lf 1585320401054597152) (lf 3473755))) (node (node (node (lf 900812294652502150) (lf 113259898847256) (lf 900812294652502150) (lf 900812294652502150)) (lf 1368103) (lf 14027399367) (lf 132507057660081)) (node (node (lf 79724190736521) (lf 16241279011) (lf 79724190736521) (lf 79724190736521)) (lf 15906218155) (lf 62127843434513) (lf 68726792364093)) (node (node (lf 1253401) (lf 16912449603) (lf 1253401) (lf 1253401)) (lf 3825639445) (lf 66526963769431) (lf 3244331)) (node (lf 846764701413228692) (lf 846779546229620890) (lf 15638225063) (lf 3211625))) (node (node (node (lf 13624369291) (lf 10469531676) (lf 13624369291) (lf 13624369291)) (lf 7046766631) (lf 120410416455883) (lf 134706483585203)) (node (node (lf 7674638256168252850312) (lf 131953073193006) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 11879702695) (lf 132505178595473) (lf 3260675)) (node (node (lf 7969822190145161576596) (lf 16643981398) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 3825655859) (lf 1008925627771322520) (lf 3522875)) (node (lf 1318945) (lf 139100906021021) (lf 16712016041) (lf 3482023)))) (node (node (node (node (lf 2617319431) (lf 3383707) (lf 2617319431) (lf 2617319431)) (lf 123705863954589) (lf 680003) (lf 62129722712141)) (node (node (lf 43432789794827) (lf 119857371365406) (lf 43432789794827) (lf 43432789794827)) (lf 58827831894059) (lf 7315496973) (lf 1117027414004367540)) (node (node (lf 7748434236364146507923) (lf 12482953274) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 132503030849705) (lf 133055538421906) (lf 3211543)) (node (node (lf 87421711769747) (lf 133056611369066) (lf 87421711769747) (lf 87421711769747)) (lf 66524279136281) (lf 68725987057749) (lf 3408207))) (node (node (node (lf 7305658333200028598407) (lf 128652524994576) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1466531) (lf 113812943986823) (lf 132507057627309)) (node (node (lf 113811198697611) (lf 1335363) (lf 113811198697611) (lf 113811198697611)) (lf 4094009387) (lf 114363102478534) (lf 8120901689)) (node (node (lf 30238650327047) (lf 16107044928) (lf 30238650327047) (lf 30238650327047)) (lf 133602810945683) (lf 1098997070630109332) (lf 3178789)) (node (lf 8043618172539877081226) (lf 33539064422427) (lf 15101198496) (lf 3318163))) (node (node (node (lf 2885804043) (lf 10201374744) (lf 2885804043) (lf 2885804043)) (lf 96218610196615) (lf 14564335817) (lf 132506990543024)) (node (node (lf 97316511015049) (lf 16912449571) (lf 97316511015049) (lf 97316511015049)) (lf 12684992653) (lf 62128917192777) (lf 1711436585126035516)) (node (node (lf 84628054252200188107194376) (lf 13825253454) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 7852171285) (lf 53332287332377) (lf 3457327)) (node (lf 1302559) (lf 35738222026781) (lf 15570878630) (lf 3391851))) (node (node (node (lf 9887797121271134789642) (lf 123155772080156) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 3825541129) (lf 120410282221707) (lf 134156727763122)) (node (node (lf 3422724115) (lf 102266795671606) (lf 3422724115) (lf 3422724115)) (lf 11745419407) (lf 132506252353737) (lf 3482023)) (node (node (lf 1269787) (lf 128657491050586) (lf 1269787) (lf 1269787)) (lf 3691405335) (lf 1558296054712647754) (lf 3408193)) (node (lf 53328528793629) (lf 1135011022429913260) (lf 1117024664621220008) (lf 3309941))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 3342711) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 53328528793617) (lf 1499295) (lf 1630362445917274154)) (node (node (lf 112710479126669) (lf 136349911810076) (lf 112710479126669) (lf 112710479126669)) (lf 11342766217) (lf 981897982156300426) (lf 68727597867061)) (node (node (lf 5570256915) (lf 119858981978166) (lf 5570256915) (lf 5570256915)) (lf 62125695688745) (lf 8855378520966094717072) (lf 3211529)) (node (node (lf 32437539397651) (lf 15033213024) (lf 32437539397651) (lf 32437539397651)) (lf 101717107957911) (lf 14698561738) (lf 3547567))) (node (node (node (lf 4764917767) (lf 10939924496) (lf 4764917767) (lf 4764917767)) (lf 123705863938201) (lf 630857) (lf 110016382146554406048989228)) (node (node (lf 43433863667727) (lf 133051511095326) (lf 43433863667727) (lf 43433863667727)) (lf 102816082665643) (lf 14027432077) (lf 991287)) (node (node (lf 117108525703317) (lf 131953878499386) (lf 117108525703317) (lf 117108525703317)) (lf 1080961229026328744) (lf 6241853525) (lf 3277083)) (node (node (lf 120407060603027) (lf 138554572243056) (lf 120407060603027) (lf 120407060603027)) (lf 66524816023577) (lf 105180088500219139439820828) (lf 3277139))) (node (node (node (lf 9740205152083657170950) (lf 85772107743256) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 1384611) (lf 5436416071) (lf 1135039063399170220)) (node (node (lf 7600842271574514024582) (lf 14631067738) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 7315267629) (lf 1712209) (lf 136904835801273)) (node (node (lf 100615582834835) (lf 704579) (lf 100615582834835) (lf 100615582834835)) (lf 8929061900174174208146) (lf 5839151127) (lf 3326245)) (node (lf 85837127663781805736280076) (lf 12685107379) (lf 16309379299) (lf 3514795))) (node (node (node (lf 10403029131) (lf 138548666662936) (lf 10403029131) (lf 10403029131)) (lf 11745419399) (lf 1663051) (lf 7852679219)) (node (node (lf 114910844559501) (lf 11677491246) (lf 114910844559501) (lf 114910844559501)) (lf 26941189349391) (lf 132505178595533) (lf 16980476092)) (node (node (lf 119307280507017) (lf 138552290541646) (lf 119307280507017) (lf 119307280507017)) (lf 12685090997) (lf 123709622493337) (lf 3326259)) (node (lf 1288046537603203086) (lf 68723839311917) (lf 62129453998121) (lf 3244397)))) (node (node (node (node (lf 1204363) (lf 3219847) (lf 1204363) (lf 1204363)) (lf 53328528777233) (lf 11806208974138999439392) (lf 129758144512202)) (node (node (lf 1171471) (lf 95668115193886) (lf 1171471) (lf 1171471)) (lf 15637881001) (lf 5436448843) (lf 136905641320629)) (node (node (lf 14161191059) (lf 131953610063926) (lf 14161191059) (lf 14161191059)) (lf 35737416605713) (lf 50033618214931) (lf 3293453)) (node (node (lf 50029859659795) (lf 136354475212896) (lf 50029859659795) (lf 50029859659795)) (lf 12282290327) (lf 120410617757850) (lf 3293509))) (node (node (node (lf 13355786375) (lf 9664200720) (lf 13355786375) (lf 13355786375)) (lf 1008894837821472912) (lf 1745097) (lf 132507057873101)) (node (node (lf 113809185431691) (lf 11678277678) (lf 113809185431691) (lf 113809185431691)) (lf 129204227498123) (lf 44535523139655) (lf 1684412238985347126)) (node (node (lf 17044108140563) (lf 548928) (lf 17044108140563) (lf 17044108140563)) (lf 1466419) (lf 7852433429) (lf 3522845)) (node (lf 120407194820755) (lf 136901614297257) (lf 1585320401323098192) (lf 3539287))) (node (node (node (lf 92919001391241) (lf 102264782405656) (lf 92919001391241) (lf 92919001391241)) (lf 1482921) (lf 7047094345) (lf 1657386792527724592)) (node (node (lf 82208726765350394861289480) (lf 15704809578) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 11879686315) (lf 62127843434569) (lf 1121530463204868280)) (node (node (lf 711652314142883974) (lf 16107044931) (lf 711652314142883974) (lf 711652314142883974)) (lf 3557187605) (lf 53332287348821) (lf 3326247)) (node (lf 103914386186381) (lf 12550824107) (lf 893029) (lf 3309923))) (node (node (node (lf 11476787339) (lf 100066027552796) (lf 11476787339) (lf 11476787339)) (lf 3288670247) (lf 99739700883462732043010058) (lf 63228563054643)) (node (node (lf 7674566190327676371080) (lf 123156980039726) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1360112928808026126) (lf 114912858284177) (lf 3187075)) (node (node (lf 101715631349897) (lf 15704342614) (lf 101715631349897) (lf 101715631349897)) (lf 16443220149) (lf 136904298930329) (lf 3391803)) (node (lf 87421577519247) (lf 139100906021045) (lf 16175145161) (lf 3375473)))) (node (node (node (node (lf 1105927) (lf 3473789) (lf 1105927) (lf 1105927)) (lf 53330676293649) (lf 1441187618644951072) (lf 129207784521898)) (node (node (lf 43432789811215) (lf 10603749406) (lf 43432789811215) (lf 43432789811215)) (lf 32438747504683) (lf 5436448781) (lf 139104933028053)) (node (node (lf 12013756563) (lf 12482773050) (lf 12013756563) (lf 12013756563)) (lf 62126769446929) (lf 133605361344659) (lf 3457297)) (node (node (lf 50031738707987) (lf 16643981413) (lf 50031738707987) (lf 50031738707987)) (lf 35737953558569) (lf 53332555816989) (lf 3244363))) (node (node (node (lf 11208417415) (lf 119856431841296) (lf 11208417415) (lf 11208417415)) (lf 811043) (lf 47834058006599) (lf 130307900154029)) (node (node (lf 113810124972175) (lf 12483584058) (lf 113810124972175) (lf 113810124972175)) (lf 8633859947400709554314) (lf 1504246261309030414) (lf 8121131065)) (node (node (lf 47832447000599) (lf 15033172032) (lf 47832447000599) (lf 47832447000599)) (lf 92487031301390908245950482) (lf 16443449557) (lf 3473695)) (node (lf 6862900449933387776138) (lf 833265998702641304) (lf 12986944727638820388896) (lf 3490139))) (node (node (node (lf 1138699) (lf 10201251864) (lf 1138699) (lf 1138699)) (lf 30239724216359) (lf 14564270279) (lf 132506990739664)) (node (node (lf 97316511015053) (lf 16241680498) (lf 97316511015053) (lf 97316511015053)) (lf 12685025453) (lf 62128917192781) (lf 1711436585663037532)) (node (node (lf 48929945346057) (lf 13825130574) (lf 48929945346057) (lf 48929945346057)) (lf 7852204085) (lf 53332287348761) (lf 3326251)) (node (lf 846764701413228684) (lf 1548349) (lf 15235342503) (lf 3309929))) (node (node (node (lf 13624500363) (lf 113260167282716) (lf 13624500363) (lf 13624500363)) (lf 3825606697) (lf 129206509478091) (lf 133605898215603)) (node (node (lf 7674638256168252833928) (lf 133052584837166) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11879702671) (lf 132506252353741) (lf 3293443)) (node (node (lf 7969822186296669536392) (lf 16912449622) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 3825655847) (lf 1117012018828214424) (lf 3277117)) (node (lf 18144022470681) (lf 139100905971869) (lf 15638012073) (lf 3506545)))) (node (node (node (node (lf 1543626759) (lf 83572547584016) (lf 1543626759) (lf 1543626759)) (lf 88521357598865) (lf 811075) (lf 62129722712109)) (node (node (lf 43433863536651) (lf 123155906297886) (lf 43433863536651) (lf 43433863536651)) (lf 58827026554891) (lf 14027432139) (lf 1135041812513849524)) (node (node (lf 15944596496403) (lf 119859250413626) (lf 15944596496403) (lf 15944596496403)) (lf 132503030849681) (lf 1744981) (lf 3277079)) (node (node (lf 87421711769739) (lf 136355146301546) (lf 87421711769739) (lf 87421711769739)) (lf 35737953542169) (lf 53332555767837) (lf 3457359))) (node (node (node (lf 1122313) (lf 131951059927056) (lf 1122313) (lf 1122313)) (lf 1859747) (lf 13490512007) (lf 139104127393965)) (node (node (lf 113810124955783) (lf 13825761358) (lf 113810124955783) (lf 113810124955783)) (lf 3020251149) (lf 936862535504150670) (lf 13872496542763149099064)) (node (node (lf 47830836371463) (lf 16241279040) (lf 47830836371463) (lf 47830836371463)) (lf 133603213631667) (lf 5973401683) (lf 3195173)) (node (lf 1286173) (lf 1414163272303001642) (lf 123709555343520) (lf 3375457))) (node (node (node (lf 5033287691) (lf 128653061865496) (lf 5033287691) (lf 5033287691)) (lf 11745435815) (lf 15638077641) (lf 132506722107568)) (node (node (lf 114908697059465) (lf 16912769148) (lf 114908697059465) (lf 114908697059465)) (lf 15906349229) (lf 62127843385361) (lf 139104664527037)) (node (node (lf 84122774184073) (lf 128656685744206) (lf 84122774184073) (lf 84122774184073)) (lf 12416622771) (lf 66526963769417) (lf 3506479)) (node (lf 17044242358287) (lf 68723839311931) (lf 15168225446) (lf 3441003))) (node (node (node (lf 86321394720907) (lf 10469810204) (lf 86321394720907) (lf 86321394720907)) (lf 7046897705) (lf 129207314800843) (lf 1099011914909499570)) (node (node (lf 1812127763) (lf 12214337590) (lf 1812127763) (lf 1812127763)) (lf 792729753094504590) (lf 123709085524113) (lf 3514795)) (node (node (lf 17044376608787) (lf 131956025983066) (lf 17044376608787) (lf 17044376608787)) (lf 3691307031) (lf 1558296054712647706) (lf 3440961)) (node (lf 18144022437905) (lf 1532087) (lf 1925227) (lf 3342709))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23924d7c5cf0c51 0x20ba4d8c30d062e 0x26ce4d888290616 0x10ca4dac4d10965) (w 0x115426049b788ba 0x25417549b9898a 0x26f640e87309377 0x27060f089bf8ef6)) (q (w 0x20743bd49c3882e 0x271e4df8414938b 0x8244e4c19503c1 0x272e4c188a91256) (w 0x13024e6c06f0189 0x274605c89cf89d2 0x105c4e9c7010f09 0x105c37f878293ab))) (q (q (w 0x202c40449d78e72 0x276618b84169013 0x17624edc1951241 0x20743ac49dd8b8e) (w 0x278610485b493bf 0x7944f1c9bd0f7d 0x1db640e876c93cb 0x1d124f3c3c30f7e)) (q (w 0x27a6122878f0f7a 0x27143ac49eb8856 0x27be23f858693db 0x26da4f8c2890bf9) (w 0x27d626189f3893e 0x10ca4fbc81d0fdd 0x267a277c4e909de 0x1c0439d49f98d4a)))) (q (q (q (w 0x1e3440187e68e77 0x1c62314c42b0c52 0x1f9e3fb87198f8e 0x105a4fdc9df0fdd) (w 0x165c44149fd8616 0x1fd439b49ff92fe 0xf744414a018eba 0x281635289a49407)) (q (w 0x2502503c6a5131d 0x6540f14a098d4a 0x23aa506c2091417 0x284647c8a0f8d4a) (w 0x284e35286ad1225 0x284c4ba86a71209 0x27d64fa84c4942b 0xbaa50bc06d0b15))) (q (q (w 0x223c4498a19853a 0x82410288389437 0x8f41a18014943b 0x1cf440687628687) (w 0x10423b1c245066e 0xdac3504a1f87be 0xba44f68a1e9443 0xc1c2f2864c9447)) (q (w 0x289650081e2860f 0x289e101813303c9 0x1b8a514c35f0689 0x1dea515c2d105aa) (w 0x104c1df8a2d8eda 0x195a517c20907be 0x1d741764a318c5a 0x28ce0f287370dfa))))) (q (q (q (q (w 0x16ec2de853113e5 0x1e3251ac58b0b12 0x169c21587bb1006 0x1eee13285da8b4f) (w 0x79251bc68b0cf9 0x1f0251cc415137e 0x16fa51dc813102a 0x230c00a4a3d8ade)) (q (w 0x29063818810947f 0x25da521c6ad11fd 0x5c2522c9150d5a 0x1f1c3e24a47875a) (w 0x16cc525c7831493 0x1e7a527c415149b 0x1d64176479f8fea 0x1d6620a877b0e06))) (q (q (w 0x2946381879b096d 0x1f1c3d04a538f7e 0x224252ac75f0f43 0x1cc252bc8a90d4e) (w 0x278c2d947319482 0x204c40a877c9483 0x1bfc3c1841494b3 0x6ac00a4a5b8f8a)) (q (w 0x20743d84a5d834e 0x1dca530c7bf14bf 0x20543b74a638dfe 0x1eda533c73314cb) (w 0x297448f4a6394c6 0x231c00a4a5d916e 0x29740d681a50352 0x297652f8810918f)))) (q (q (q (w 0x29a64b486ad120d 0x5246fc8df0029 0x232c00a48bb9176 0x22de45b80149197) (w 0x10cc535c4e50b79 0x29b62dd856d0ace 0x162a537c6a91135 0x1bf43ae4a7188ea)) (q (w 0x6ec00781b88ebb 0x6ee27284328373 0xf023b4c81d0ed1 0x202c3d64a73865e) (w 0x1eae40e87aa8f5b 0x29d64bb86a51359 0x1e1432887010ff1 0x290e52189328f0b))) (q (q (w 0x29de44886ad1135 0x1d82459c8b30029 0xe6c4ba47618e02 0x1efa53cc933120a) (w 0x20544094a7b8f56 0x1bfe37f87389027 0x9143b5880f0e7d 0x281e503896a8e73)) (q (w 0x10aa461c8c304a5 0x1a944954a7d8f12 0x1a944544a7f923a 0x15bc50a4a819136) (w 0x91437d87469507 0x10ac1aa89e88df7 0x1d1e34586cc86ab 0x1aa449f49e98ade)))))) (q (q (q (q (q (w 0x1a2c33d4a859266 0x2a262e38610950f 0x1efc545c81d0f35 0x2a3e40a87b2951b) (w 0x17e421984f70b71 0x2a4636686d10d2e 0x1cda549c68b0d91 0x2a5e25b8a958f3e)) (q (w 0x197254cc5ed12e1 0x17c42ee4a9b8c72 0x2a7e54b81e4953b 0x130c25e80710189) (w 0x2a8e24085869543 0x2a961ef83dd1111 0x2a9e44283dd1251 0x2aa643683e911f5))) (q (q (w 0xea2555c9d703c9 0x22bc00a47398e72 0x22fe45f8014955b 0x11dc15486370c25) (w 0xa0c144865e8c27 0x1174230865e955f 0x117424f85089563 0x1fca559c4c3098a)) (q (w 0x155447c4ab58dfa 0x166c4bc4ab791d6 0x185255cc87d1322 0x191a55dc2d105be) (w 0x10c42844abd894a 0x20743ed4abf885e 0x2b0622084c2903b 0x2b0e1f1829d0785)))) (q (q (q (w 0x1932562c309082d 0x127c2454ac793f6 0x2b2e26184c51593 0x181432689f70fb5) (w 0x93412883b88fb7 0x2b3e1458324959b 0x130a568ca590825 0x1dec2094ad3898e)) (q (w 0x104c51683c095ab 0x2b6640686ec95af 0x2b6e12280070e7a 0xbba56ec299053e) (w 0x27b420a4adf853a 0x2b8e1ef8ae185d6 0x1bb637786ed000d 0x130a377c8130fe1))) (q (q (w 0x1a0c36c4ae58072 0x2ba640a875a95cf 0xf5c2094aeb8ede 0xe641cd886495db) (w 0x2bc651683c295df 0x2bce495829d11f1 0x1dd257ac4ed0865 0x186436e47018e02)) (q (w 0x2bde3b688108eeb 0x2be603980750c2d 0x131257dc6190c21 0x1c430b4afd88fe) (w 0xf744984aff80de 0x2c0e31686109603 0x1e023cdc9f70f35 0x105c37ec7f30dfa))))) (q (q (q (q (w 0x2c1631686e093ef 0x1622583cac705d5 0x1fd43f04b098366 0x1b82585c7710fc3) (w 0x181a586c6e706de 0x2c2c1e14b0f853a 0x20543ee4b0b8c0e 0x2c4e299851a9623)) (q (w 0xbaa58ac6190dcd 0x2ba43ee49fb93f6 0x2ba630c86568fbb 0x1e243c9c80d0f25) (w 0x16e258bc42b08de 0x30c5564b1989e2 0x11fc2c74b1b817e 0x2c7634b86e48b1f))) (q (q (w 0x2c7e22d84590525 0x2c8647a8309107d 0x2c82591c2e50616 0x186c36e4b219366) (w 0x2c9e2f086c8964b 0x130a1cec39d1281 0x186c3274b298876 0x2b1e56382ec9657)) (q (w 0x1302596c3e310e5 0x14dc2194b2f8186 0x2cce2b584329663 0x245a59ac4570865) (w 0xdac34f4b37853a 0xfea59cc6c90da2 0x9341944b3b86c2 0x20543ce43298656)))) (q (q (q (w 0x7ac2dd432b8ede 0x178434186c88edf 0x2cfe2f086d0967b 0x9ac2ed4b418726) (w 0x6ee27581ba9687 0x13124fdc9fb0c9d 0x204436e40c38186 0x2b643c447038e06)) (q (w 0x1a8256cc42b000e 0x91c00a4b4586de 0x2d1e27e8432848f 0x1b2a5a4c45f0865) (w 0x11742dd4b4b8bc2 0x14dc3704b4d8b7a 0x23841cc884a969f 0x2d4e22b844296a3))) (q (q (w 0x16d25aaca5b0b61 0x1f1c3fb4b5789c2 0x2d6e289858896b3 0x1b325aec47f0979) (w 0x20aa5afc6c9051e 0x2d8e4708b61812a 0x128416f860b0c85 0x2d9637286e10cf2)) (q (w 0x1cca5b3c13503c1 0x299c0f14b69902a 0xf7c10283c116d7 0x117c22a85dc96db) (w 0x2dc62e3867896df 0x2d9c5b9ca670785 0xb7c3704b758306 0x1d42444b778dca))))))) (q (q (q (q (q (q (w 0x104a5bcc5890b0e 0x8a42834b7b87d2 0x10c421785b90b76 0x1c0e38187b096fb) (w 0x1525bfc61b0c05 0x197a02ac02f08b6 0x150c2d8445b8bda 0x1ece5b487b29703)) (q (w 0x143e287850d15b1 0x15b62b685670865 0x2d1a599c5651665 0x6142c04b4789ee) (w 0x1fd43da4b6988d2 0x196431e84329707 0x278c2da4b859562 0x134c5c4c1e3170f))) (q (q (w 0x60c0f04b8b812e 0x1b0c1c485da971b 0x2e462ca8580971f 0x2e4e26180331541) (w 0x2e5603a806d0981 0x2e5e2bf8a610b61 0x1e625ccc9b3082d 0x1c23886f90ef2)) (q (w 0x2e76319860e9737 0x19ea3e2cb590f89 0x2e0c2c14b59867e 0x82447247f38fe6) (w 0x2e7e10b88e49707 0x7825d0c21111c9 0x13443254ba3970e 0x2e9e2f885da974b)))) (q (q (q (w 0x13342da4ba984c2 0x2eb61fa886c9757 0x223a5d7c21511c9 0x1e442154b839706) (w 0x191c1318ba68f23 0x296436e4ba784a6 0x130404781e49763 0x2ed61ef88e29767)) (q (w 0xacc1a14bb791ca 0x2eee2cd886c9773 0x2ef61a2800f0569 0x2dea5dfc9e303c1) (w 0x12f25e0c7c913a6 0xd425e4bc3898e 0x100c5db4bc58982 0x2f042d84bc7911e))) (q (q (w 0x2f261f183c09783 0x2f2e32587c50b5d 0x16f25e6c4f11789 0x1a345084bcf83ea) (w 0x2f4e2e3867917a3 0x7d418080f31051 0x223a065c08f0196 0x1b425eac829016e)) (q (w 0x13443274bd7875e 0x9845dc8bbc97b3 0x17d42ec85db0076 0x185c1b282530d42) (w 0x18dc2e386790d02 0x2f4c21984a10c66 0xec44254bbd915e 0x1f2c406878897b7))))) (q (q (q (q (w 0x8245cb47898856 0x238c44788e5032a 0xad25eec3ff080e 0x185c2c5807307fe) (w 0x144c21984a10c6e 0xe0c3664bdf8b8e 0x176c14286d097c3 0x18dc1294be38bea)) (q (w 0x1b34299868f0866 0x23825f2c5c717c6 0x2f7c4758be78d5a 0x185a5efcbbd115e) (w 0x128431b800f056a 0x19ea5f4c4330a32 0x14cc5f28beb8706 0x23841ff8be90a62))) (q (q (w 0x22bc5ef88eb0d5a 0x176a5dec5c7177a 0x19ea5efc5f504c2 0x110a5f2c68f0672) (w 0x23825f4c4870012 0x1ab45edc55717b6 0x1e342154bed91d6 0x2fbe08d85188f1b)) (q (w 0x1bbc36b4bf18cf6 0xec2214bf38c96 0x2fde2ec8bf58bb6 0x28425fcc4410bbd) (w 0x27c42ef4bbd977a 0x17b436449f18bb2 0x2ff601984c297f7 0xf125ffc68b0dc1)))) (q (q (q (w 0x2aa44724c01832a 0x161a601c5bb043a 0x8a44144c0588f6 0x301e26384d50b7a) (w 0x302634783390cf9 0x1b2c605c3b10ae9 0x303e0ca8580981b 0x1a823c7c78f0855)) (q (w 0x304633c868106ca 0x2f56104821717a9 0x25c25a8a8d0b65 0x238a546c4d3040e) (w 0x2eb60ca8185175a 0x1b32529ca530b69 0x1f1c3db4c138ad2 0x238c201888e8f6f))) (q (q (w 0x104c4e287b0982b 0x6140c58c148f63 0x14f6093853c938b 0x18443078077090d) (w 0x305e34886e0982b 0x30662ca86e111f5 0xad412685fd17ed 0x1dc243858907a6)) (q (w 0x9342fe8b429837 0xd0c00a82b50682 0x1a344f88c1b0882 0x1dc34086790862) (w 0xf3416882b49687 0x25c5b688e4879b 0x7a44718829111e 0x16ec0be83d30a06)))))) (q (q (q (q (q (w 0x23a424385890b72 0x23ec58c832f00ee 0x10c429b86911686 0xf4e33c8681115e) (w 0x2d0e2dc86c117ed 0x11dc24f86e71822 0xf3433c83d30866 0x171c340860f00ee)) (q (w 0xf4e4578bbd1512 0xf7c1df8af70db5 0x94c15688e311ca 0x1a0c14a88af0bea) (w 0x16545fb8365065e 0x19e437388fb1822 0x2a243408077079a 0x11dc1e988ef115e))) (q (q (w 0x2f4c219847b11da 0xf4e5de85c70c1e 0x78a457c5ed0cad 0xe6420b4bd3812e) (w 0x25c54b81e29837 0xd1e11e8346952f 0x1722135c23904d5 0x8ec15a45c9847e)) (q (w 0xade11d82b6856b 0xae21a2c23d0689 0x8f451442b98476 0x2c6e05d8b1a9453) (w 0x17a21e6c23d0799 0x106c23945e98b9a 0x11c620d847088e7 0xa92237c41b08dd)))) (q (q (q (w 0x17342f542a58466 0x1a262e886888bd7 0x18aa19bc235066d 0x173c313462b8b9e) (w 0x144620e85108c4f 0x96a151c2330545 0x8dc2e2425b8462 0x171611a8762846f)) (q (w 0x2b723b1c41b1735 0x10742874add8466 0x2e6e0068ba68a1f 0x1a37bc6f7000d) (w 0x1bc400346f98df2 0x1bce37980068de3 0x912003c6f5000d 0x1cfc12246f58e7a))) (q (q (w 0x1cfe3a082448e7b 0x9123a0c7430489 0x1e2c21542458e8a 0x1d0e40086ae8857) (w 0x1aba3a2c8050d5d 0x205439546af900e 0x1c8e40587228e57 0x1cb238bc7f50e2d)) (q (w 0x1e1c38d472d8f8e 0x1c963c387248e37 0x1f2a397c7870e5d 0x20343a44787901a) (w 0x1d4640687508e93 0x1d4a3c5c80f0f99 0x203c3ca4753901e 0x1bc640786f08f2b))))) (q (q (q (q (w 0x10aa39ec80f0e79 0x200c384442b901e 0x1bce40186f28e13 0x1e3239fc8030e7d) (w 0x1fb4003478d9006 0x1d063f68740800f 0x1e92387c7bd0e1d 0x1ef437b47a58f7a)) (q (w 0x1e3e3de878e8def 0x1d3a388c7790e21 0x1de43ab474f8ef2 0x1d9e3bc87668eaf) (w 0x5237cc7790df1 0x92c00a42398472 0x8fe11f80148497 0x5211dc23b0029))) (q (q (w 0x92400a423d847a 0x1de645e80148493 0x523dec8cd0029 0x235c00a47c7911a) (w 0x1f3646980148f97 0x523f6c8db0029 0x209c00a47f5919e 0x360068252802b)) (q (w 0x94a008c01104a5 0x107c11b40138026 0x7dc5ba42378b96 0x20061038b8a84a7) (w 0x1b3413483cf1451 0x2c6422089f10bbe 0x14cc243823b0cf6 0x10cc28985150a62)))) (q (q (q (w 0x9a41a2480380ee 0x19ec5a18a10900b 0x11dc24f843117de 0xf4c544880308f6) (w 0x200e5de85c70c1e 0x1b62403c18b1791 0x8f2405c3c115ee 0x2d9a406c011001a)) (q (w 0x874425888f032a 0x104a407c1f5044e 0x209e1d3881587ba 0x193a446c3e911c9) (w 0x1d9245ec4150dfa 0x23a2466c3370dee 0x8a423a8829012e 0x2e340be886d0b16))) (q (q (w 0x7d409a8b6703ca 0x19ec2998680919f 0x235e54a81e291a7 0x2f8447048db8972) (w 0x193a5a1c6ad1422 0x223a5bac7ef1362 0x1c42454b8b83c6 0x23aa038c4c3097a)) (q (w 0x28425a1c67d1686 0x10cc5e88b431666 0x197c16d86449687 0x1ecc2c14ba78cae) (w 0x238c09a8b8d1793 0xffc425888f138a 0x141c1d8886d0446 0x23845fd86cd16fa)))))))) (q (q (q (q (q (q (q (w 0x23a423486ad1422 0x23b447585330a16 0x7d42dc88f30a26 0x10cc5a185310b76) (w 0xb7c3214bd19006 0x192a5f0c6e10dca 0xe4c47289b313ee 0x284436486cd0bc2)) (q (w 0x23d45f088fb0c36 0x23cc5e88b1909e6 0x7d42dc84c70a66 0x10cc5a185310b76) (w 0x26cc3274b439006 0x4fc09d86f897a3 0xf9c37d4c1d83ca 0x30865548414983f))) (q (q (w 0x62c36e8a5d0b01 0x2fea611c3e30b36 0x10dc56c4c258d1a 0x1bf420a4ad98872) (w 0x1f845bf4c2787be 0x30ae55a864e9853 0x20a44d9881709aa 0x1b4c60182230dba)) (q (w 0x16ec10e8bbb0b76 0x10d42e189f09777 0x2a2c40e84b30c06 0x13e44d9864f0fde) (w 0x223436e4c03898e 0x2dd2446ca5f1022 0x223c04b84b51516 0x20a447a861b1776)))) (q (q (q (w 0x16e426384f909ee 0x170c3014b7588d2 0x166c3818b689777 0x1c0e369886d1552) (w 0x200c4798b751685 0x2dd627285b896d3 0x23a25d8cbb10829 0x2da65a18b6916ea)) (q (w 0x1f425bac1150a31 0x16f2616c2370df2 0x30c627c8c2f8452 0x1b62619c06f056d) (w 0x1c0c4724c358dde 0x308c4718403111e 0x2f42381c469037e 0x23cc30d8a8b0fde))) (q (q (w 0x2d442084c379006 0x300c3fc856f13a6 0x23944d985bd0c9e 0x223c5e38407043a) (w 0x20a461b84b5012e 0x1c0c4368c071862 0x186c5b48b4308d2 0x1c0e40188f311ea)) (q (w 0x7ec36e873103c5 0xffc47188e507c6 0x2f9a398c6ad11c2 0x1cc45a8c88f080e) (w 0x2ed2398c59b138a 0x238451c8bb587fe 0x223c42586ad026a 0x87411389b111ca))))) (q (q (q (q (w 0x30c42de882903ea 0x23ac047873110da 0x1602398c4e50982 0x22362cd89c5111a) (w 0x203c4e2c3df138d 0x23ac5f383ff11c6 0x21b461889b311ca 0x119c2de81f5111a)) (q (w 0x1c0c47484e50e62 0x23cc47a861b1686 0xc0420a47039006 0x203e13b85c48e63) (w 0x2722446cb6b0785 0xffc47183df138e 0x2d44425813517ce 0xc042de81f511ca))) (q (q (w 0x28442f6856f0cbe 0x1c0c5a184f711d6 0x34556470396d2 0x19f25b4c0110026) (w 0x2f1e1978b6b8a16 0xf040e1811f0b89 0x181423682a300f6 0x1c3c43682370c06)) (q (w 0x91411487870ea2 0x26c4188839f0dea 0x104c35682771366 0x2994588877b082a) (w 0x78439989bd0e56 0x22b44788135175a 0x2d4447281f507ae 0x16e42de856f1096)))) (q (q (q (w 0x186431c84a511ea 0x28443458bff0dca 0x23cc246866311d6 0x2d0c38188fb1006) (w 0x11b646b84b4823f 0x13542364703812e 0xc045d84751812e 0x17b432b865f0c32)) (q (w 0x17c416b832491af 0x18e432b865d0dce 0xf7c0d688e29363 0x2d465bd841310da) (w 0x2d9c55481a3111d 0x2eb60be8213082a 0x16ec0fa82271841 0x1cec5d6884b0ade))) (q (q (w 0x186c32787f913a6 0x20a42c588f51642 0x131c27c849f09ee 0x27aa5d6c8fb11e6) (w 0x1b7436c829b0a5a 0x238c21b83df0786 0xe8c1ff84bd11d2 0x152c5a88435073e)) (q (w 0x299440987ad0ef6 0x2d9c3998735137a 0x22b447388f1026a 0x161c2c5850b02fa) (w 0x1b64341867893d7 0x8a45bf8aa90b86 0x1ccc4148b111026 0x16240be8b670ea2)))))) (q (q (q (q (q (w 0x1d4647d861b03ea 0x1b643c3852d14f9 0x8dc21b83df0dba 0x204c3d68b7f0a96) (w 0x233c39987351622 0x186c24688e711e2 0xffc47148cf826a 0x23a43a8850b119e)) (q (w 0x223c4f5846708ea 0x186c35688e1080e 0x1234479866311ea 0x15342de81f511f6) (w 0x27ac5f347518b72 0x12842c581e9111e 0x1d442f686570c32 0x7d42a6856f1096))) (q (q (w 0x23945d685bd0b72 0x1d4647988fb091a 0x111c30184af09c5 0x1e943c3864b046e) (w 0x1b2c12286f50bc2 0xe4c1cf83a30622 0x1dec2a58413082a 0x32458887ad156a)) (q (w 0x1ccc39a8737137a 0x77409a8b67045a 0x7a4447444783ea 0x15bc42588e5088e) (w 0x724285817d0a9a 0x162c2de85b907ae 0x129437288f50b0e 0x1a2c30c86390942)))) (q (q (q (w 0x2844475875117fe 0x22b4478811f11da 0x200c47986630b52 0x309208fcb43091a) (w 0x1aa447541c98aca 0x47c223c8f703d3 0x138e3d9857e895f 0x1d460f089bf0825)) (q (w 0x1e1e325879b0965 0x191a3cdc3f50dc9 0x183c3d2c61705aa 0x1b8430c864a9007) (w 0x27ae3c787d6919f 0x1fa2554c62d1829 0x162a313c6270f1e 0x2f145564b4388fe))) (q (q (w 0x192a2c2c585172a 0x1a5c5f04b518c36 0x119c0be858a975b 0x200e23f88029763) (w 0x105a601c5ed17ed 0x166c2bf47858f0a 0xdbc3734c07830a 0x1a761b7869c9843)) (q (w 0x76c0eb810b0251 0x1b8434e86e6986f 0x30e61088b548d3b 0x239261dc6390dc1) (w 0x119c2be4c3d8826 0xf4c2e3850b0c1e 0x310614a8a88987f 0x2da2621cbaf0b61))))) (q (q (q (q (w 0x8542094c458642 0x312630d86d6988f 0x312e22c84550cad 0x313632e845f0cb1) (w 0x313e180841711c9 0x30b2628c5c71821 0x180c02d8023020e 0x12cc25a85810afa)) (q (w 0x1efc5458a5f103a 0x183a011c4690b5e 0x9842ee41078b8e 0x314e349867a985b) (w 0x144c1e94c558672 0x11ec3074c578866 0x17c2394c598c5e 0x3ba62dc4b70966))) (q (q (w 0x1bec3ec4c5d8946 0x318623d8c5698bf 0x1b6c631ca3b0b61 0x238c44783df0412) (w 0x31961ff840711ca 0x319e2098a4b0b61 0xa4a634c9e111c9 0x10b43234c6b809e)) (q (w 0x41c30b8bbd05aa 0x10fc2ef4c6d8b8e 0x31c65568c6f84d2 0x176a639c5c70682) (w 0x30e263ac5df08b2 0x29040f04c3987ba 0x11742308a3098ef 0x31ee091811c98f3)))) (q (q (q (w 0x31f62c581190a35 0x31fe218847b180a 0x29ca640cb470b79 0x320e2c4867d02fa) (w 0x3216243800f0a31 0x12ba643c6230c95 0x2e9a27ec5b909fa 0x2f42644c42d0bde)) (q (w 0x2a5425a4bd1956a 0x138e27181e09917 0x104a646c6fb0ffd 0x1a0c3654c8f8726) (w 0x104c36d83931923 0x1f243e089d31026 0x17b446b84c70b66 0x27ae4f585ea91af))) (q (q (w 0xf8c2d98a3b0db9 0xec1354a3b8b4a 0x105a649c5db0bb2 0xe246494c958726) (w 0x325e2ed8be30da2 0x195c1458c450a09 0xe4c3654c458cb2 0x326e317860e9933)) (q (w 0x176264ec5f90865 0x153c2d74c9f8be6 0x115c5fb4ca18b3a 0x274c64a4ca38bb2) (w 0x15c42b48432992b 0x329e09a8ba2994b 0x2ce2654cca3192d 0x195a655c42f0bf2))))))) (q (q (q (q (q (q (w 0x31f42c34cad8c5e 0x32be319843298fb 0x31361c98c4f1899 0x313e069815703c9) (w 0x1622658c3df0825 0xf7c20a4cb3834e 0x32de2f68ca2996b 0x233a65cc5ed192d)) (q (w 0x1b2a467c5e10d82 0x1d3265dc6990756 0x11ec5ce4cbd8dee 0x10bc22f8b38973b) (w 0x1b5c59e864a9673 0x1f0440987c3156a 0x32fe1d586cc967b 0x330631a83f90dcd))) (q (q (w 0x2f5a661c3af16d1 0xa2c3684cc58bea 0x331e31685fb0cb2 0x12ba664c04f02f1) (w 0x309c32844af885e 0x2e665cc88e4984f 0x2da259ecb3d0b65 0x2d52665c3f707f2)) (q (w 0x332c3724ccd87be 0x2d4a667c59710da 0x2d1c6564cd18072 0x13443e085ae995b) (w 0x17b461f88f5151e 0x11842a68595177a 0x23b423d810699a7 0x2ef4298843319a6)))) (q (q (q (w 0x328a669c46107a6 0x111c2568cd30b8e 0x32c2d94cd39422 0x2ad43e084b50ca2) (w 0x2a3c251849f0f3e 0x13442338c150f6a 0x23d46368bbd187e 0x12b42e385ed0be6)) (q (w 0x178447d85950af2 0x30fe3478cbe8197 0x32e22380cb1421 0x2ed4568cad10db5) (w 0xec4472884b042a 0x2f8c6494cbf8726 0x1a0c65f85c719ab 0x165406586c90da2))) (q (q (w 0x23ec66984471422 0x17cc6308c6c8197 0x145c3404c618bda 0x33662e38c9699af) (w 0x334c06588ed18c2 0x111c4778a1111f6 0x31865de8bfe8197 0x334e22b846113b9)) (q (w 0x334c66dc5f30d91 0x111c065868b18c2 0x186c5e540cb9422 0x17b447a4c6189a2) (w 0x284466ec5e118c2 0x337e2ca854d11e6 0x19823d8c3df0f61 0x8a330c63d0642))))) (q (q (q (q (w 0x8e2ca84d10c36 0x15f2670c3df11ad 0x238c52f833f16d6 0x235c2d883df0f7e) (w 0xec4472884b042a 0x165450884470d96 0x339622e8c8899c7 0x338c632c68318c9)) (q (w 0x1ab4470859508d2 0x23cc2a6802311ea 0x337c47388ad0cc6 0x32c47d88eb088e) (w 0x292c2da402391de 0x15142be4a4b8826 0x1efc5458a5f136a 0x333c2a2c4d10b5e))) (q (q (w 0x337e2f685f511ea 0x18ec4e98c4d1889 0x16c447a87c91876 0x32ec5b484ad0a8a) (w 0x212c4728215075e 0x153466f86cb0762 0x111c34588f308d2 0x23ac35688e11422)) (q (w 0x311647780cb0046 0x3064626c2df0dc9 0x32ec1d78b69188a 0x1ab44708cdf0d96) (w 0x1534011868b11d6 0x11a44778a11088e 0x20a2011c0cb11e6 0x131c2698ba70cc2)))) (q (q (q (w 0x15142a087869833 0x17b447a84d10c36 0x15162ca84690bc2 0x1b243688683197d) (w 0x23842a285951422 0x284447d88eb0d5a 0x2f6c66f454591e6 0x1b2436688eb0d5a)) (q (w 0x11a401185450d16 0x23cc4778a11088e 0x10a42f540238196 0x1cf43fd87d50d12) (w 0xd6c214c2c30e82 0x193c36b86dd04f6 0x1f0c3e08ab51026 0x134430d8c610b5e))) (q (q (w 0x4cc0f045458cc6 0x3116250858697b7 0x20a4191866116d1 0x153435885448cc3) (w 0x8545da88d68a8b 0x28441d8884b11ca 0x31943654c6191f6 0x23c42a288f518c2)) (q (w 0x1ab44708447115a 0x153447588fb19ba 0x284447780cb11e6 0x134430c8bca8a8b) (w 0x17842f688f517fe 0xf5c3724bcb8a9a 0x1f244e9841318c3 0x212c47282150b62)))))) (q (q (q (q (q (w 0x2f2c36583930762 0x1ab447085450d16 0x111c4778a1111d6 0x1e2411b45458a9a) (w 0x1e1c5bf84370f13 0x31a444747878c36 0x1e1c233858b0346 0x1fbc3fb881d1492)) (q (w 0x239c47885e10c96 0x16842ce854d0cc6 0x15142d2886d11d6 0x1344223802311da) (w 0x32c479861b11de 0x8541ef8a4a9797 0xcfc42588e511c6 0x1b2c33e83930762))) (q (q (w 0x32a2525ca11088e 0x53413483910ce6 0x6ac0d38575155a 0x1a345bc8589085a) (w 0x12b4525ca4b0d8a 0x23ac35688e10a9a 0x23b42a285a510da 0x284422380cb0046)) (q (w 0x31965e588ef09a2 0x18141ef846b0545 0x274c40e841316fe 0x1f3c3e487bf046e) (w 0x1e443c785b50eae 0x2da422282150576 0xebc425857511ca 0x23c41c983ab0762)))) (q (q (q (w 0x16742a6866311ce 0x23ac35688e10b42 0x134450884470a8a 0x32c479861b11de) (w 0x1b2c3388ca28547 0x12b463285310546 0xa8e5e58a11088e 0x16d23abca490fc5)) (q (w 0x15345254bcb842a 0x23d42f686ad11c2 0x169443688eb0546 0x32c01188ed0a8a) (w 0x12b4508844711de 0x2e9c330865e8a8b 0x30242a284c709a6 0x23d42f686ad11c2))) (q (q (w 0x32c47d88eb0546 0x1516508844711de 0x151429886711819 0x23d42f68ca319ca) (w 0x23ac35688e10546 0x284422384ad11f6 0x29242da42a38196 0x233c43687f71742)) (q (w 0x17d447a8ccb09a2 0x1b2a2a2c54d0bda 0x23842a28cbb1986 0x1b9416f88eb0d5a) (w 0x2844151868b17fe 0x1b32151c44711de 0x1a0c42585458762 0x178466e8bf30aae))))) (q (q (q (q (w 0x17b447a861b09a2 0x233e23385868cc3 0x23c433085a10f0e 0x2074223866311ce) (w 0x1fdc5248ca10fde 0x13442f0861b0c96 0x292e50885ed11ea 0x212c47285571795)) (q (w 0x6b45db4ba18762 0x1b3434186d90b16 0x204c33085a510da 0x1fdc5248ba10fe2) (w 0x13442f0861b0c96 0x1e1c23385ed11ea 0x292c2898433091a 0x1fdc40e8a491942))) (q (q (w 0x134430d864b0fde 0x17842f985ed11ea 0x284433188e711e2 0x2ed42094661888e) (w 0x23943e4821513a6 0xe4c1d88ba11096 0x134436887879422 0x23ac35688e10cc2)) (q (w 0x292e47988fb1422 0x30fc3c38c1916d1 0x292c47a86d1198a 0x23ac35688e10cc2) (w 0x23cc508844711f6 0x2da46268bfe8cc3 0x23ac35688e1187e 0xa8c330868b16be)))) (q (q (q (w 0x111c065802311da 0x2d42011c8ef1422 0xcec33e40cb89a2 0x131c57442a38d1e) (w 0x10cc31c8bfe8cc3 0x19e2525c5130f0f 0x7d45cc4ae997e2 0x2e662dc85bb09fe)) (q (w 0x2e6427f8bd10f01 0x2e66479861b0b72 0x13f608f856b09f9 0x15ac2dc845f19b1) (w 0x28440118447023e 0x117c36883931732 0x13f447a85b9098e 0x111c08f856b11f6))) (q (q (w 0x336a27eca110046 0x47c2b584fd0d16 0x8e50884470046 0x10ca27ecbd511c9) (w 0x19458b4b998c5e 0x2e8629889ee80cb 0x2e2a5dac6391949 0x31f258dc08f1636)) (q (w 0x11dc2194b8b88ea 0x2f4616a82b49797 0xfea5eac5330865 0x1e4c2384bf186ce) (w 0x2d4447a479394fa 0x310a5f9c5e10bda 0x13f42614c0d8aae 0x1b441d88cd489fb))))))))) (q (q (q (q (q (q (q (q (w 0x310e5d684329833 0x193a5c5c4311715 0x6540f34c4d8f8a 0x1be03784c083cf) (w 0x326a632c4830c2e 0x4642c24c6988ee 0xc4418a86fa8b0b 0x32860a081e49937)) (q (w 0x1a02654c34b0b89 0x15f428583d318e6 0x119c23f848311da 0x1ab447085c718da) (w 0x8c47488eb18e7 0x32fe3df8a5f088e 0x13f4285843b07a5 0x31b423f88ed17ba))) (q (q (w 0x10ca27ec6ad11c2 0x2ab41e98cc38a2a 0x2e0a665c4410876 0x13f44754b83880e) (w 0x32fc2d784c70b62 0x8c474844711de 0x193c13d842889fb 0x2eda13dc35b0c96)) (q (w 0x1ab4470842987fe 0x1f0440986dd11d6 0x2ede47d88f30c36 0x1ff63c787fd0d11) (w 0x23ac5f3cb8317cd 0x13f45db85b1197f 0x272227ec8f511de 0xffc4718bdd0a8e)))) (q (q (q (w 0x1ab44708407111e 0x1a2c5b28586976f 0x17741c486ca96cb 0x16125eec5f30876) (w 0x2ffc5388cdb894a 0x2d942898bdd0866 0x1ab44708bb711da 0x23a43e4873b0d16)) (q (w 0x16c25dbcbe70046 0x13f44758bb717ce 0x13f622388ef11f2 0x12f25dbc47f18d9) (w 0x315c21d89dd08be 0x2f9e2e3847f173a 0x1ff227eca0f09f9 0x1b5c13d835b09ae))) (q (q (w 0x31cc479861b0dba 0x23a445688e711e2 0x23ec47a86630046 0x1f0c55a87bf14be) (w 0x154c2a787c11026 0x9a4470427b91d6 0x10cc28a8aad0d5a 0x27742ef85f307a6)) (q (w 0x31b423b84831996 0x2e0c2d943d38b8e 0x206c39d89c8915b 0x101c47186dd111e) (w 0x22b42d683ff0852 0x11d45d945ad8c36 0x223c40d84330e76 0x101c36e868d0be6))))) (q (q (q (q (w 0x23a421486cd0da2 0x2e0c2d984c70046 0x23841d885ad11da 0x155c42586ad0a86) (w 0x23ec30d854d11d6 0x23ac47a83d311e6 0x8c47488f904f6 0xf4e646868884f7)) (q (w 0xd6e1ad85290ff9 0x1b5a2d6c68d0cf1 0x23ba1adc6dd06b6 0x9ee27e844704f6) (w 0x1a2c3668bed11dd 0x13f42a6844704f6 0x1ac455b427b91f2 0x9ee13d88ef09fa))) (q (q (w 0x10cc27ec477139d 0x238e2508656915b 0x10a45c188d711c9 0x23bc47586ad11c2) (w 0x2bd2214c8fb04f6 0x17e45d348f189ce 0x33624e7c43309da 0x10a447c4af58bda)) (q (w 0x31e45a784328853 0x27543e44b838c5a 0xe4c5d78c0d11ca 0x15c436583011096) (w 0x197a425c5f91562 0x17b436589d58516 0x19f431d836116d2 0x10cc2988b4f0dca)))) (q (q (q (w 0x30f25d7c68b1876 0xf5c4e986cb0726 0x1b943e48b9f0ca6 0x13d42d7882917fe) (w 0x23ac4258baf098e 0x8c474868b0a9a 0x212c3458bfa9097 0x111c47788f90852)) (q (w 0xd1213dca0f04f6 0x238c5d3442986c2 0x238e23384c49097 0x2ab4349833d0cf9) (w 0x18ec557803316d2 0x283e2f786570bba 0x2e7e32587c50b69 0x18225d7c46f0c05))) (q (q (w 0x2edc4744bb38542 0x165447684470046 0x2ede477827b11f6 0x11d428b8c710865) (w 0x162c2c48b5b0902 0x30361348bf897db 0x2fb40d581a7155a 0x10f413485dc97db)) (q (w 0x145c2198aad0be6 0x162424084750a26 0x2b4c2da4c3d8b16 0x1f8c39d8a491636) (w 0x2b4e01188e90fca 0x13142638b871635 0x2b4c5bf8467178a 0x6ac0d38aad0882)))))) (q (q (q (q (q (w 0x2fb42e18c3d02fa 0x21b450886ad11c2 0x23ec2ca88ed0b4a 0x8c47488ef04f6) (w 0x23cc47a88eb088e 0x145c65948f5976e 0x2c6e22085dc95a7 0x6ac5568bb784d2)) (q (w 0x23d42f688e1187a 0x2b4c4758a110d5a 0x165447685a510da 0x23a413d88ef11f6) (w 0x177247ac4470046 0x110427685ef17fa 0x11d42898aad0866 0x2ff62c585890902))) (q (q (w 0x177439b8ab517e5 0x223c220826903c2 0x6ac0d188f3155a 0x2fb461e85c702fa) (w 0x2b4c356854311c2 0x16ac55b802311d2 0x21b422388eb11ea 0x23ec2ca85a511da)) (q (w 0xad2436c27b11de 0x11844f848f38906 0xed436848f58bb2 0x10ec64f48fb8bea) (w 0x2fb62528432956f 0x2fce2fa83af0d95 0x1ab434588e1199e 0x9ec47788eb1422)))) (q (q (q (w 0x9ee476886d088e 0x2f745b28cdb1885 0x1a2c5ff88e1187a 0x2f9c4758a110d5a) (w 0x29c42c2858691db 0x23b44364b6588ea 0x8c474827b088e 0x11041348a9c91db)) (q (w 0x2ab41a28b69153b 0x19f41e5811706c2 0x1612556caa30b12 0x145c2198bfd09da) (w 0x18ec31c8aad0a26 0x283a2c2c6e10dca 0x130c2ec84810ce2 0x10cc21d85ef097a))) (q (q (w 0x1a44478869116ca 0x9ec43688ed0b0a 0x9ee223802311d2 0x2d5c223c7c50ca1) (w 0x32fc13d458589c2 0x15ac508427b91de 0x9ec0f488f7023e 0x23b653183c290db)) (q (w 0x10ec36883890bb9 0x284435685f311c2 0x7a447b811f11d6 0x9ec01188e910da) (w 0x115c63c80708047 0x1394599411f885a 0x13846268b5683d3 0x21b622385b484f7))))) (q (q (q (q (w 0x27c2474c18b0afd 0x45411c48ef8b8e 0x1a8c48949f1806e 0x28462ca8ccc941f) (w 0xd52531c59516a9 0x9dc16284970a56 0x22ca162c1c7038a 0x15042da4355833a)) (q (w 0x1e8c3e48497896e 0x2ab62d28bc08a57 0x2d961f485a516a9 0x244a5b4c61b1219) (w 0x293465a4bc1874e 0x171c30b4bdd8b2a 0x2ff61f186dc97cf 0x23fa1aac19f06a9))) (q (q (w 0x83447f4c3d8426 0x1bf45954c4d90de 0x17a62f486be98af 0x1be2636c2c70db9) (w 0x104a638c18d0322 0x31e61d08c7387ca 0xf9420983570db5 0xc0c18286f4991b)) (q (w 0xf7c5788cb4993f 0x63c0c986f69967 0x30e62cb8c38997f 0x332e1ec839f0825) (w 0x91254dc4fb1535 0x22ca666c303060a 0x333e00680130022 0x19e266cc21511fd)))) (q (q (q (w 0x2f7266dc5370a62 0x336a66ec2170612 0x2f42624cdf8b8e 0x339e298851899c7) (w 0x161a674c3610dc9 0x2cca675c58b0232 0x176a656c565195a 0x14c45ba4ced84be)) (q (w 0x16c4530857c96eb 0x33be27985bc94c3 0x42e0eb810b03b5 0x33c616b82db0dcd) (w 0x1e9608385c70f49 0x328c679c4610865 0x335a67ac5c719be 0x19ea67bc8b30686))) (q (q (w 0x2b0a67cc33b0d1e 0x6140f14cfb8316 0x33fe21d843299fb 0xf5c20a4d0194e2) (w 0x341610788689a07 0xf8c5618af71649 0x342627684bc9a0f 0x8f2685caf10829)) (q (w 0xd941a24d0d8226 0x130a687c6810cf2 0xaf456d4ac99592 0xc5c62b8cb49a23) (w 0x177c144826a98af 0x83420a4d138bb2 0x48c0ba4d1587ba 0x346657583be9a2f))))))) (q (q (q (q (q (q (w 0x2f4630b8bd10c1d 0x177268dc7dd0c0d 0x1f142db4d1d88c2 0x186430a45b79656) (w 0x1a0c61a864c9a3f 0x30d636886cd0bc2 0x1b22690c6ef0ca1 0x306a691c6830a9a)) (q (w 0x27b41744c1b8616 0x349e23386089a4b 0xd601980350bbd 0x32d2694c5e10c99) (w 0x68c2c54d2b8612 0x193c14a8d1e9a5b 0x2400781509a3f 0x34c65ad84329a5f))) (q (q (w 0x1b2a699c5ed0bb5 0x324c66a82850a6e 0xf841df4d358bb6 0x2fc56043e18662) (w 0x34e621d8d1c9a6f 0x203269dcab11731 0xd7c1e786110c6a 0x34f63668b5f1452)) (q (w 0x1a2c33d83c70dc9 0x28a467986ca9a7f 0x46c69e8d3f19e7 0x34f6345867b0cf2) (w 0x1b8a69fc6330dc1 0xd7c406863507e6 0x35063668b5f1452 0x34fc6a08cdb1a79)))) (q (q (q (w 0x1a2c33d86790236 0xa2c32f86469a7b 0x118436583b7049a 0x185c652843313e6) (w 0x33cc1e78cf90c22 0x19ec33c811b1a7a 0x128430b4cf399b6 0x25c5b64d418c22)) (q (w 0x249c452893d134e 0x22aa6a1c961107e 0x135418b8a97184e 0x351435688349a8b) (w 0x259c18b8cb29a8f 0x2a5a6a3cd471066 0x246c416889309aa 0x240c6a2882a952f))) (q (q (w 0x350c54b8a431a8e 0x16f40be8a9783ea 0x1542ba858b01e2 0x10242ef843517de) (w 0xad45e2803504ce 0x93c14a832f0476 0x46c1e7834504a2 0x350e2218d1280ab)) (q (w 0x351600482b118ca 0xcbc02a8a9702e1 0x10d41b18a29052a 0xbc0788bc50072) (w 0x162c0be803505e6 0x8ec13385df17de 0xd1412882b50812 0x18bc6a2811b079e))))) (q (q (q (q (w 0x10b425284a10952 0x2ba2017c5e11a82 0x1b2c017860f08f6 0x33cc6a083cf1452) (w 0x19ec33c811b1a7a 0xc2c583402f99b6 0x264053882280ab 0x226404a8832952f)) (q (w 0x13543284b07952e 0x2e7e2688b9e97df 0x24dc44a8207105d 0x22640c1887699e7) (w 0x60c4414d459236 0x16c26a3c927114a 0x1ab454c4d498b4a 0x353631886109a97))) (q (q (w 0x192a6a5cd4b121d 0x131c6a58a690fe6 0x8f401a84410986 0x1fce23385e10906) (w 0x350e24380091a85 0x192c4fbc30b13ed 0x6144414d4b9486 0x1fcc6a5897f114a)) (q (w 0xd426184c70bc2 0x7d4241823d0882 0x177c4f8802d02e6 0x350c241823d0882) (w 0xf445de83b703b2 0x144c29a84030802 0x35341c9850b0866 0xb7c30c86171a82)))) (q (q (q (w 0x28a4156861105c2 0x2d7c366835f101a 0x19e408d802f0d92 0xbc36485f30cf6) (w 0x1fce26884b4805f 0x10c45744bbd92ae 0x1cc307858b0c8e 0x29c44a4d4380ee)) (q (w 0x343e54d4b9262 0x3445b4d4f8022 0x1f1a6a8c0130022 0x354e009800d0022) (w 0x3400880131175 0x191625286449aab 0xf26abc6590cbe 0x31d42214d598882))) (q (q (w 0x35762e385de9ab7 0x22226afc5c70bb5 0x197a6b0c5950b2e 0x18b432c4d63968e) (w 0x359e3e882369acb 0x11a42594d698df6 0x35b623484b49ad7 0x35be2de84a703b5)) (q (w 0x358443d85a51309 0x35c634586e29ac3 0x1f4a6b9c68d0375 0x1a0c5b54d758e92) (w 0x2ae66b08ab896d7 0x10ca6b0c61b1145 0x354a27cc4f909fe 0xaa46a644ff85aa)))))) (q (q (q (q (q (w 0x35e60d5858a9aef 0x740234d7b890a 0x10c4282401d88a6 0x35fe26885b29afb) (w 0x354a6c0ccdb0b71 0x32226c1c3210646 0x354a6c2c42f168e 0x195c32f863b0506)) (q (w 0x18b46108b049b0f 0x36262f686589843 0x1b8a6c5c075036d 0x22426c6c69907de) (w 0x1a2c1d788a70d56 0x363e2fd8b5f0da2 0x29da6c8cb470b71 0x2fea6c9c6cb075e))) (q (q (w 0x363e6c78d530d32 0x22426cac3670d95 0x361c2ed4d978d5a 0x28c46c9868b0b92) (w 0x85c52d85b49b0f 0x2d3c1eb8b47113e 0x2254263854d0dce 0xc046c186551046)) (q (w 0x32642094a5b9b0e 0x8542da87c913a6 0x1a5c37283d7112a 0x2ccc2198849113e) (w 0x296c32c8639194a 0x361c22e84c70a9a 0x296e2f68d8f1aa6 0x296c34c8d950dc9)))) (q (q (q (w 0x11a444e4a5b8bda 0x361e23485809933 0x1b926c7c5010865 0x2fac0174d9387ee) (w 0x11842fe4beb8b8e 0xcda363c6c7051e 0x1d343b2825b0486 0xf0c01081050dee)) (q (w 0x1db417482eb077e 0xa74208877b13be 0xbac02d83c29b2b 0x1dec6ccc9df0eda) (w 0x365614e84111b2a 0x18126ccc29d1b31 0x171c33d4d9b853a 0x1b6a6cfc6c11b3b))) (q (q (w 0x227c2ca84d11a42 0x127c44c889d0b72 0xc2c083847708f6 0x17844528405111e) (w 0xffc449889507be 0x1a3445584331a43 0x367c6ce86830d16 0x367e2ca889c9b3b)) (q (w 0x97c1a2800f17a1 0x1a3c5dc8d5304c2 0x36862e386790d02 0x46c33a8d430f8d) (w 0x354c1308d969a87 0x36846a1867b0d1e 0x18dc44d85c71a82 0x10cc23b81070c66))))) (q (q (q (q (w 0x350c33d4da399be 0x368c2ed4d438cf2 0x41c3198d430d82 0x337c2198c6908ee) (w 0x350e21d84410b8e 0x1a3c6d1cbe31aa5 0x12946324da58b8e 0x369e24181070b8e)) (q (w 0x34f419c8bdf1aa5 0x1f1c2418da70f4a 0x369433d8bfb0236 0x350e22085c71a86) (w 0x41c3e384771985 0x11046a182d5055e 0x14543e34cc38876 0x185c6a084830866))) (q (q (w 0x10ec22085c71986 0x350e2fa85da9987 0x41c31b8da11aa6 0x1a3c2198d4108ee) (w 0x171c66186790d1a 0x76231bc43b0882 0x7644344cc387ae 0x191c61182e105be)) (q (w 0x2a026d2c8ab0c32 0x101415a46378c6e 0x2c28c4da7849a 0x10cc23d8da98886) (w 0x145c24287c69b57 0xc040784c85990a 0x36b617782e9160e 0x12dc26a865f1149)))) (q (q (q (w 0x2a5e0788823152e 0x41c30b82d51b45 0x10b422b843f190a 0x1a3c34686370b8e) (w 0x17d427f4da39502 0x36ac5fb8d41020e 0x18dc2e38da30866 0x13fe540868f0d1a)) (q (w 0x17d42ed803b1b41 0x171c08382d51aa6 0x2ee415a4da19502 0x17d42ed803b04be) (w 0x368e54085c71aa6 0x324c01d83410f8d 0x34841a24daf8bb6 0x36bc36084430016))) (q (q (w 0x368c12682ad0552 0x368424f84a1115e 0x1a0c31b84331a82 0x1a04540868f0d1a) (w 0xd046cb4d218b8e 0x348421f889b0f8e 0x22ac2e384ff0d02 0x19ec19c8d9689ff)) (q (w 0x337c6d54d218b8e 0xe0c20286cd17a2 0x19e433d811b068a 0xcfc0174d978b8e) (w 0x1f1c21f8d211b2e 0x19e433d811b1136 0x2a0431b85c709fe 0x18d45158a88887f)))))))) (q (q (q (q (q (q (q (w 0x19ec19c8bdf1aa6 0x13fe2e3868b1a7a 0x339c36485f30885 0x121400780090cf2) (w 0x13fc21f82af0c2e 0x28ae31b85c71502 0x17cc63a83850da1 0x28ac346843308ae)) (q (w 0x2f7c6a982af1a82 0x2a0427f843f0672 0x100466a43858b8e 0x350421984570be6) (w 0x1a3434783451772 0x10fc00780090b8e 0xbc1c28a8109fe 0xe1654085c7070a))) (q (q (w 0xa1c54b8a551b59 0x354c55e888f0506 0xa5416a82b100d2 0x3212034c2551132) (w 0x2431b86171a82 0x1a0454084ff087e 0x28ae2e3838511a6 0x2bfc31b843500d1)) (q (w 0x17d42ed8077020e 0x10fc51582af1aa6 0xe1433d868f09fe 0x2f8a034c5c71502) (w 0x1a431784331562 0x354c2fa85db0506 0x28ac03b82af020e 0xe1433d88d30d1e)))) (q (q (q (w 0x171c54084ff087e 0x18bc2f7843280d3 0x17f421687a4870b 0x1a3c21fc693070a) (w 0x354c19c867b11a6 0xac415781071a26 0x177c144800900ee 0x18de03489dd0b8e)) (q (w 0xad408d82670f8d 0x1a3c67c86790cf6 0x1f1c13382b49457 0x19e433d811b0676) (w 0x2a5c34a843e952f 0xb543068d531456 0x27742e385df0512 0xad221fc63700d2))) (q (q (w 0x28ac52b826507fe 0x1a42e385df04a2 0x36746894a2b8c6e 0x1a8400585f30bda) (w 0x10fc29986750a32 0xa245158d530552 0x171c03485df13ba 0x201640287c6952f)) (q (w 0x11ec54b4c858236 0x234c35085f30866 0x41c31b8c850cf6 0x354c36982ad087e) (w 0x171c2ef82891456 0x344a21fc06913ba 0x177c402800b0682 0x22ac3458a80900b))))) (q (q (q (q (w 0x2014340867b087e 0x354c15686370552 0x171c2ef82891456 0x295a21fc06913ba) (w 0x1a4c33d86378672 0xa2427f86351aa6 0x184403489dd0bbe 0xd1227fc5c7087e)) (q (w 0x28ae12882650802 0x208c583830d158d 0x201457f848301e2 0x177c12a89dd0bc2) (w 0x184430c861700d2 0x3c644785c7087e 0x28ac078833f14ad 0x117c23186a10cf6))) (q (q (w 0x177c14485fd085e 0x944452806913ba 0x350432382e105b6 0x171c21f861109fe) (w 0x201403a8da481e3 0x227453b833f1126 0x19e451585130a6a 0x17cc219868d11a6)) (q (w 0x2774323825101e2 0x350430880690bbe 0x171c21f861708ce 0x18dc46940f189fe) (w 0x17b46a683851aa6 0x27742ef828901e2 0x171c21f861100d2 0x354c19e88d281e3)))) (q (q (q (w 0x177c1448d4d070a 0x10fc308806913ba 0x23ba19fc0f10b8e 0x10ca27fc42f0d1a) (w 0x18d427f8c110be6 0x46c19e86791aa6 0x1a44ee85df0512 0x171c21f8d410c22)) (q (w 0x1a82078c33f01e2 0x191a27fcd530c6a 0x17cc27f82510d26 0x3c433d88d30866) (w 0x10fc3088d41067e 0x1a44ee85df0512 0x1d40de40698b8e 0xcfe23f84c081e3))) (q (q (w 0x10fe27980b90981 0x17f227fc3f90dd5 0x156442d463788be 0x155c4c745598aaa) (w 0x215a2acc55910ca 0xd1a2b1c96b0ac6 0x20161b286750236 0x15662ac856312e9)) (q (w 0x158e43185571319 0x1302447c4c70b71 0x12a40464a2b8376 0x7540ed86e700ce) (w 0x13c42818b06811b 0x2a5e03488a694af 0x355c36585371a75 0x122c4dc4ac78da2)))))) (q (q (q (q (q (w 0x17ec6ab4aff885a 0x2f6e0fb8bda9823 0x1d24215800504b5 0x9d42f587d30faa) (w 0x85c44f47d38b9a 0x15b250eca1d1046 0x128c2604c859ade 0x34ee31986e69a43)) (q (w 0x354e48784d11205 0x240a6cbc12502f5 0x13442da4d9d814e 0x1a6e34d84329b43) (w 0x94455e84a50dca 0x368e2b285ba957b 0x1b9c37284a51661 0x8445274da588ba))) (q (q (w 0x7c40e84a4f87ba 0x4946cb817306ce 0x5140a488b283e3 0x21c1fd86e6828b) (w 0x10c42ba4dab8952 0x28746794dad885a 0x76139801c99e7 0x20320a2c14b0289)) (q (w 0x117408f480d8026 0x1ff62e887fc823f 0x2d923c9c41b0f25 0x9346084b658422) (w 0x7c610c81f09823 0x19ea044c0891b55 0x6da6d5c8d30d42 0x358a6d7c0090016)))) (q (q (q (w 0x171c5fa4db1863e 0x29242d84bf593ba 0x36d624f84869b67 0x36de3e088131649) (w 0x17f26dcc61b0c09 0xad26ddc5db18ea 0x36f6308860f00ee 0x41c03b82cf0569)) (q (w 0x317c2f54dbf9512 0xdbe1b786ca98bf 0x37063088d410c8d 0x3400880130fd9) (w 0x356e6ad85de9b87 0x2e9a6e2c4690c11 0x19fa6e3c6570952 0x11a4645467f8d2a))) (q (q (w 0x372631d86e69917 0x8fa3f3c7e701a5 0x372e00680110026 0x1a7a6e6c0130471) (w 0x13544b1469f8a66 0x1d043bb4dcf9082 0x6040bf86f88eef 0x6066db8d7e82ff)) (q (w 0x162a6dbc1310df1 0x1bbc5954dd1835a 0x1f1459546ef964a 0x117c22e86d09ba7) (w 0x10f621e84be9bab 0x18426ebc56f029d 0x208a6eccdc105b6 0x9846ad4ddb861a))))) (q (q (q (q (w 0x15fc5b586da9bbb 0x229c03488a296d7 0xeac1d78dca9bbf 0x335469a8b349bc3) (w 0x15240f24b358bda 0xbac4f684109a6b 0x4c006823a9bc7 0x4400688be9bcb)) (q (w 0x60c43d48bf8026 0xa7468d8a189bcf 0x37a62f68c929a37 0x1b2a648c5e11921) (w 0xa745854deb8d16 0x256c23489789617 0x379e0ca8de69bdb 0x215a6f7c09912c5))) (q (q (w 0x24326f8c1410266 0x21a26f9c8fd053a 0x21c26fac18b032a 0x4d448e4df7830a) (w 0x24126fcc84f1126 0x37ee6f8884d026a 0x37f61758a011415 0x12d26a7c0131a9d)) (q (w 0x181a52ac2eb14aa 0x2546fe4dff88ce 0x380e27a865e9c03 0x27966bf80a713c9) (w 0x12e2702c1bb1729 0xcec6294e07814e 0x382e18584149c13 0x38361cc82010825)))) (q (q (q (w 0x17aa707c4a90c8d 0x29c4ad4e1184ea 0x38560538a329c27 0x2a2270bc4910f25) (w 0x2545554e198c32 0x2adc2194e1b8612 0x1a243b387fe9c3b 0x25ca3b3c351066e)) (q (w 0x16ea3ffc6ab0d5a 0x38861108e1f8ade 0x388e59189b31279 0x366a712c28b064d) (w 0x23b42c04e278c36 0x38a6352896891db 0x1a9c1ec83a11b29 0x9546dd4e2b8d46))) (q (q (w 0xa5415a82e9049a 0x171c0838a8900ee 0x3cc41a4e2d85ca 0x3360fa84c7019a) (w 0x654717c09503c5 0x38ce14e8e009c63 0x1e3a71ac0951135 0xf9460f4e378b3a)) (q (w 0x321e26b8c86983f 0x16842ce83570ff9 0x186c59286d90826 0x16842ce87909c73) (w 0x38f624286169c77 0x38da5d5c55f1755 0x34641744e378b42 0x38fe18588ea9a33))))))) (q (q (q (q (q (q (w 0x1b6434286871ad1 0x2fe61338bf88d0b 0x317a6b4cc9b0fa1 0x8412d4e4184fe) (w 0x1e22721c2e905d6 0x16842ce866509ba 0x2ad459286d91656 0x10543be87811026)) (q (w 0x192c22885b48ccb 0x186c332478989ba 0x391616089ae8ccb 0x16842ce84d1162d) (w 0x2c9459587890b2a 0x1e0c4098ab51492 0x186c20a877d0f02 0x391e0d28a3e962f))) (q (q (w 0x2d0a066c08f0199 0x31d42194b43835a 0x1bd43a48e429c93 0x39362a689e09c97) (w 0x1d3c3f48e451c85 0x156c24c87910f1e 0x16d42d985e50bc6 0x2ad452486510c9e)) (q (w 0x1ffa2f1c7810f06 0x171c4b945e58b8e 0x2c223f4c9750d46 0x2d45604b098a2e) (w 0x393e53c84169c8b 0x18a2620c6191881 0x2b4c43c46298932 0x39462ca85a512d2)))) (q (q (q (w 0x28fa729c5950b65 0x11fc5e24e55978a 0x206435e8db29caf 0x319a568c6db15a2) (w 0x1ad656886b70d6a 0x20741e18bb10c11 0x179433d4ad18eda 0x1bb2633c96f120a)) (q (w 0x17b43654db38322 0x1b342c58ce69cb3 0x39762b786cc9cb7 0x171c12fc25f1a85) (w 0x285434788c31a87 0x1ffc4b782a918ce 0xb546ab42a9920a 0x319e4b88a991b12))) (q (q (w 0x14c42ba83b31185 0x2fec18e831919ca 0x397e4b88c671cb2 0x398641a85030cb9) (w 0x1fbc40887891c71 0x1f8c40e89d31492 0x38e630d86050fca 0x251c2d482091cbe)) (q (w 0x16a62ff82950da6 0x28d2179c2f318cd 0x25a443c8e5f844e 0x215c0be81950306) (w 0x274c3808e0d0786 0xbcc30d86050fca 0x285435385a912d6 0x241433d867d0b86))))) (q (q (q (q (w 0x226c49983df0da6 0x247415485ff052a 0xc6446142f38cc6 0x25c463385a9863a) (w 0x8dc6b48a1e98cf 0xefc1f0860506ea 0x20444e98701103a 0x319c30d86d91036)) (q (w 0xbcc3418a150d1e 0x1b4c48288c112da 0x17fc14a893307be 0xaa6331891d0552) (w 0x1ffa179c48f0f21 0x2e42154c9050552 0x119c23f8969032a 0x162c0d58e5498cf))) (q (q (w 0x35a62ca89691ca2 0x274c32f8301143d 0x1b644ee881b08aa 0x234c3418433070a) (w 0x171c30c862f0cf6 0x230a1c2c3df1512 0x33425c4e55810a 0x10d41c984130966)) (q (w 0x277436889d31516 0x204417082db12ae 0x2adc66985f31036 0x119c21986d91186) (w 0x350c341868f0c32 0x3504308861711a6 0x241450a85e5005e 0x3364b7893307be)))) (q (q (q (w 0x2412259c4f30b7d 0x3360668e638ffe 0xbde25082f70981 0x399631e831d1185) (w 0x16ea733c3171069 0x2e9a734cc310ada 0x1b4c6b488af0942 0x39ae2d288790bda)) (q (w 0x23c44f0854d1849 0x82446b8e6b098e 0x16742ca80649cdb 0x2dfc71c87890b42) (w 0x39b44b8861b164a 0x17fc4b68947095a 0x2fea032c2090cc6 0x20d434184d31c9a))) (q (q (w 0x197c30c831f0db2 0x362271cc5ed115e 0x1a3c36c86190b52 0x27842a68bfb0d06) (w 0x27822d4ce39098e 0x134436c85e11a46 0x16a44b8861b0196 0x186c573867a9a47)) (q (w 0x39b403289710b86 0x2ad45248d2312ae 0x1e043c1881d1026 0x2854353877b0efa) (w 0x24144b582090826 0x381451f4e398bfe 0x39142408a3e9c0b 0x162c5e28e049c9b)))))) (q (q (q (q (q (w 0x1dec40e8b7f08ce 0x7d451e4e058376 0x3814706841310ae 0x170c28985170376) (w 0x195a51ec67b0cfa 0x13c42198d6305ee 0xbde6c285ed0392 0xf041be8bcf1391)) (q (w 0x38160ca89bd0eda 0x38143bd8bcf0825 0x81462b4e0587be 0x39be26384f3106a) (w 0xf7c51e8e0512d1 0x2a0c2df4a3d9cde 0x3834209885703ea 0x1a0c36c881b13a6))) (q (q (w 0x25c430d8e6f147a 0xf7c369890505ee 0x37ea17bca150bfe 0x26f45fd81e50ade) (w 0x1dec3478205012e 0xc7c50f88c3106a 0x358c180831d0632 0x78251ec5ed0392)) (q (w 0x16e40be856f1bf6 0x20745bf84670b16 0x2f3c209877b137a 0xf7c4828e0512d2) (w 0x15945934bcf942a 0x20d455a84f90c96 0xf7c2098c570f02 0x21e2325c4c70c36)))) (q (q (q (w 0x215c593c8351cd2 0x7d4100820503f6 0x170c50a8bcf0c96 0x13e42e0464b8cf6) (w 0x8145418835179f 0x3834209885703ea 0x1a3436c881b13a6 0x25c430d864b0d06)) (q (w 0x285417b8957147a 0x226c1ef89051c72 0x192e4788e6a85ef 0x17b44578e650cbd) (w 0x2e8c0be858c947b 0x19c451e84c713e6 0x32944b4864b1946 0x1654346868f0a9a))) (q (q (w 0x17b446b8e590da2 0x399c51c458d8412 0x255c4fa808f0172 0x174c2a68569173e) (w 0x19ec36586cd0bc2 0x11bc5bf464b8412 0x1e645d28c87046e 0x326c02d8c5f0fa2)) (q (w 0x7940f087890622 0x2ad452484151392 0x20644e9873b103a 0x1b6440d8811102e) (w 0x25c430d864b0d06 0x25ac10483790b1a 0x17fc1ef88c112da 0xe5c1cd83930cc6))))) (w 0xc461cc8857072a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14794586003383372562438),(6,98967590600839),(8,98967590600843),(9,98967590600851),(10,657604719695413264),(14,1188999232510689289),(17,1425454),(23,9187577560622870315190),(26,15167774855),(42,34156139369243293977493518),(50,19084645379924379392714019743139236442145770973538088806481951),(52,133606434652190),(55,936862535503929483),(56,8634058125577939419334),(68,9334975841487306236045),(70,76471494841104117466824848),(97,932356186829086879),(101,111225787599529900205940815),(102,450663977955977377523142672443),(120,8043694749126906568850),(131,133606502392010),(133,846764701413171340),(143,9335137988668561154249),(162,716156463526002742),(191,123615100178952994481725446),(192,309519165923789313519502458912),(220,981886983952629915),(221,123709286916303),(228,1121529914053107925),(243,10551947470165627813902),(244,1121520016837714127),(248,65288672696703320975310984),(283,23757471843),(284,91819019944070),(285,94018043199622),(286,98416089710726),(287,124804368777350),(290,14905419600110310195234),(291,92918531571846),(292,95117554827398),(293,99515601338502),(297,26296350451642499535708185),(301,1324087979945549830),(303,136904365695145),(309,819750800968704134),(317,34156139337730741036646417),(337,1121529911972421813),(338,10994736881380184383498),(340,460568707306783042084161953878),(346,837765199746654346),(347,1053937981860438154),(348,1053944579064422538),(354,212523165492200682788326650029407069528578917757329434),(377,123314123327853821684154434),(379,330784704194758529543437941321848781758520),(387,13577348635934796931113),(392,22747329076426377769054817431075515933191402086431),(404,131953275027600),(405,2744635),(411,11289920813158069854226),(415,1058466322915647630),(417,1094477525801844870),(418,837769598330101906),(419,1089973376486105234),(426,6715331001493094449206),(429,517249969341432039186687935647780430217282),(439,1121523863249158325),(450,4929222291817251175242048547020856),(462,1116927895785627673),(486,851278747542053002),(489,2434178864865468816020628893401122),(496,11585118260682304167978),(532,851282596369686674),(533,14499591248083033849922),(542,7674777890850203615367),(543,1013423729169260689),(547,1589832797848731696),(557,136905372598448),(566,24181431311140196295327758),(567,12175256455500821782538),(568,12175328513094859710474),(569,12175328519691929477130),(587,871610736541905742518072639502),(599,123709353738286),(601,1013428677307007121),(625,27808651527870649867649046),(631,116562259992721),(636,123709286916241),(638,1058459725644046478),(639,1139544861982433437),(647,2028466291749516060052333485178886),(648,12470512451469814947858),(661,130567567578587403869487118),(670,9002984002601855721625),(674,1121530462130856089),(684,136354475475033),(689,8929233021562488823895),(694,123709622419609),(706,34155991763778151360233489),(711,1058466323049865370),(723,2028478672963555933725056765018140),(724,34714589156725503339131132768901643897917246242847),(726,1121529913046376658),(731,2535581007247682056356713288040480),(738,282280554095039643588122443794),(740,16242262243),(753,240228304324824094957177096666585914711925151592996896),(754,15772442679),(756,7627077364375599745621268613234728),(757,1621361843598065704),(777,8670987641972487217325),(787,2271899778577775247328590166507564),(788,2515288693821595332952751874785324),(789,13429788193594314162220),(795,1117024664621293736),(802,1135037413930442924),(816,132506721296465),(818,170159960976375139191470882493631566315552),(831,8966135550450710519986),(834,63140865400598094615720154376354201634),(836,13724918087124272185396),(845,1139545409590984885),(846,1139547061408858324),(847,1135041812513841332),(855,1837534626315943990),(858,37783396411922745173442592),(867,131957033476281),(886,14351864145614343323654),(887,37783101309053563100954672),(888,14499438098204019736582),(889,14647012050793696149510),(890,14315123789751604543522),(891,14942159955973048975366),(892,15089733908562725388294),(893,15089887040847405711394),(894,3023169),(895,3514655),(896,3547451),(897,24181431311140196295327761),(900,3252489),(903,3318029),(904,3350797),(907,3481873),(908,3514641),(909,3547409),(913,3449113),(914,3547417),(917,3416349),(918,3514653),(919,3547421),(920,1441249191900184608),(924,2434136757675242939008448914014232),(925,3547423),(926,14499591230488700059682),(927,14647165183078376472610),(928,14794739135668052885538),(929,1765477032278016054),(930,1819520227806462006),(931,1139547611231617208),(932,3186983),(935,3350823),(936,19647258430245742634549270),(937,3219755),(939,2974049),(940,19647258394225192422604814),(942,3481903),(944,3547439),(945,262466865186225991416331452422),(947,36272091640008663909163026),(948,3383607),(950,3383611),(951,123709554942103),(954,1711498158918041660),(955,11695686131284848214050),(956,80273610948675),(962,34155991687204313848217632),(963,9335174031211086119112),(964,111234162421339913628229664),(965,3219811),(966,14647165200672710262850),(967,14942313105852063088706),(968,15052993570294320398402),(969,262473514573395310948597170186),(970,3219787),(973,139104597008541),(975,3481935),(976,3514703),(978,9298253519816232632522),(981,3383639),(982,3449175),(984,12802603372845937917984),(985,2842911),(987,3514715),(989,127558516924591),(990,80273610948709),(994,3023201),(995,711649014735487006),(997,1089951383434608754),(998,1080944184179867760),(1001,36271648783038509220282407),(1005,34156139382775536758947882),(1006,2973999),(1008,3481963),(1011,111526358554691710335696904),(1012,136355214286934),(1014,1116972981198831736),(1017,12322934001327489499150),(1018,1053922586415644778),(1022,297140974714950986839901093940),(1023,1982519),(1024,3579064710499651502097),(1025,76171182131347190535807180),(1026,134704335896755),(1027,11585118278274758623261),(1028,3449209),(1029,37783211994004011390222362),(1030,98968060395688),(1031,2312442300053332916468614301057042),(1033,3416445),(1034,11806208973589243494429),(1038,3383659),(1043,96718529974002585207808025),(1061,9298244509318241714379),(1078,34155991763778153507848224),(1094,18136064199188913963876366),(1095,15101263953),(1110,8670924591577368240270),(1111,136905372827856),(1113,819735405792378934),(1115,837749804301860922),(1117,80273610948672),(1118,34156139261156903793066016),(1119,927840490828922958),(1121,98967590600790),(1123,707150362641645626),(1125,1008886590141939808),(1126,2312358119223893354409706884513798),(1127,14698561611),(1129,133605831123122),(1131,616566981956874076480680198176),(1133,23879015370781403396653070),(1135,1134987379708313724),(1137,113812742193227),(1140,12765561280206010277917),(1142,27808651491857247890653210),(1143,9150679567226556186822),(1144,132505379938511),(1145,71032029768738970384302251),(1146,1117024664151597254),(1149,136903694557337),(1239,13429788191944845393964),(1240,9335137983170197438608),(1241,95667176218673),(1242,12322934001327489499206),(1243,119311240405196),(1244,113813011112078),(1245,11142049619144025038865),(1246,3383583),(1247,2629919),(1248,1445673074652561430),(1249,19647110820264355939172374),(1250,10588994084000791658528),(1251,1292568831210160160),(1252,10551947470165694996502),(1253,5801383230797183359292692140400662),(1254,6420237140058287759494),(1255,76171514199766512648708300),(1256,932357836364963985),(1257,3547457),(1258,1085495067505270953),(1259,1292568830941724704),(1260,11806425149669892161553),(1261,8264979067335235330075),(1262,133606435258566),(1263,3383599),(1264,12986944725439260139551),(1265,2892063),(1266,279803768724178316658479456278),(1267,1589803657770385434),(1268,9335174031210012147865),(1269,297137347420983308888509530152),(1270,2629935),(1271,129207314825423),(1272,116009685147786),(1273,119311240405195),(1274,977397681265098894),(1275,13614206068893428342816),(1276,136355146186839),(1277,34156139261147557071765518),(1278,11806425149669892284448),(1279,8855419025868775497821),(1280,2482463),(1281,8855139778499468304443),(1282,136355548889175),(1283,16644833376),(1284,16643711040),(1285,10551947470165694996494),(1286,86441775180659589822799886),(1287,136351656599606),(1288,309514329630174497402702397472),(1289,16644489303),(1290,2031798),(1291,120410080403595),(1292,11142315338119512449038),(1293,747772005199160331514836926478),(1294,1008893187613794337),(1295,11806479192865622130736),(1296,1135043461982617785),(1297,309504657042881835117163397158),(1298,1364608281359892494),(1299,10551974489564368805902),(1300,837771247731761298),(1301,1013426478284095630),(1302,2629947),(1303,309514328670813196232205615135),(1304,1139543212648366288),(1305,14508844000472858901004302),(1306,123709756276890),(1307,1139547611231568050),(1308,19647258394216945615552526),(1309,37782916796570231252451357),(1311,80273610948694),(1312,1292586425543950368),(1313,1491008),(1314,16912924796),(1315,55314591967526261657600136),(1316,3514721),(1317,76473745663681217957617864),(1318,1445708812874547232),(1319,29319845686888028321480733),(1320,1860030631871299598),(1321,29319698112943135964528654),(1322,24181431311148993462222862),(1323,8892344068353730928655),(1324,3121473),(1325,9335174030106943537182),(1326,3121499),(1327,3383643),(1328,29319845736440270149992480),(1329,309514329630174497402769506336),(1330,3416379),(1331,2580767),(1332,14631223386),(1333,123708951339168),(1334,123708950970521),(1335,10604142622),(1336,120410416455834),(1337,1414228693312036890),(1338,16913465468),(1339,12215107614),(1340,136351656362041),(1341,2892119),(1342,14315123807345938333762),(1343,16644522042),(1344,16644292638),(1345,123709622239385),(1346,1982528),(1347,1139547611231699122),(1348,133606502391978),(1349,3383631),(1350,3579082724901046706193),(1351,3416411),(1352,9335174030110500782264),(1353,1139547611231748312),(1354,2744607),(1355,129203220398110),(1356,136904834941014),(1357,1139543210634641553),(1358,1085481321932071047),(1359,24181431293125797785813006),(1360,62871780463815627174445190),(1361,120410617798795),(1362,1134992872366907451),(1363,8929061886975671803965),(1364,76473450479738995181469900),(1365,19647110820264355939139598),(1366,37782510927659966457446429),(1367,132505111175335),(1368,132505715417264),(1369,72543814295617704243101838),(1370,3481969),(1371,136904365957321),(1372,1135030266030686301),(1373,129206173802669),(1374,8855504623404659998901),(1375,1080987070167130256),(1376,114363101986951),(1377,94905289007684416478355482),(1378,11806208971939372072977),(1379,623997044324500793410673049772),(1380,70730204160228680669446282),(1381,8634058125027579117706),(1382,136351858475181),(1383,833263249520951440),(1384,124829671031053787297439786),(1385,133605360902291),(1386,1855518784631537696),(1387,19647258443769736931311642),(1388,16617114724944771795730637837180223498),(1389,2028404384168011861222355525255174),(1390,2170465435547780508135207559380998),(1391,11142315338119445266446),(1392,19647258394225192691040270),(1393,309504657042845805770052993038),(1394,936862532081139847),(1395,1711502556964683836),(1396,1099011914909565140),(1397,2580783),(1398,1441255788969918496),(1399,1116976274834137143),(1400,1445688469694529562),(1401,9150422825756194070571),(1402,9187573055923731234990),(1403,3121467),(1404,129207784136843),(1405,129207784259693),(1406,1058466322848465038),(1407,8634058125027780444298),(1408,927784408285929501),(1409,1139543212648317098),(1410,139104597450987),(1411,927828394320977935),(1412,133605361148051),(1413,32644945066126123295170586),(1414,16980476085),(1415,13355929156954310008879),(1416,3416427),(1417,134706416476306),(1418,16980082797),(1419,1393950400318465135298120220238428231199621130),(1420,132506252411087),(1421,127557241716871),(1422,139104932765884),(1423,7416487435123968778406),(1424,1080959577744744497),(1425,1080943079768596527),(1426,14020088508102268911676),(1427,8301755493228088623120),(1428,114363102470286),(1429,13577366650333239574576),(1430,702630265642000443),(1431,936862535503962271),(1432,134704738697416),(1433,136904298930380),(1434,75264524619579873457258670),(1435,837728358858350635),(1436,9298280542512233455817),(1437,851282596168302748),(1438,5050854819189338533401534304747552),(1439,136903694680169),(1440,136903694032953),(1441,1058466322848374941),(1442,1135043461982617789),(1443,132506252378321),(1444,128107333427404),(1445,136905573728361),(1446,15101141152),(1447,139104060383445),(1448,13577366650333239771216),(1449,119310837670022),(1450,29319845722916825407553568),(1451,12987016787981636993041),(1452,1099011914909311159),(1453,133605361361050),(1454,1058466322915647686),(1455,136905573990569),(1456,6715263390866586460175),(1457,6715398548333900587023),(1458,4612122915974116933661),(1459,10551929440923711389721),(1460,8633895950355312517174),(1461,7708172377343631389729685710012442),(1462,309504657042854804172140847118),(1463,14027399334),(1464,134156727967954),(1465,1292566082363932698),(1466,119861331779735),(1467,16980541613),(1468,1053962723422486732),(1469,11806479192865420607517),(1470,8855450584058294812829),(1471,13356005721448725102666),(1472,12986944727638752886807),(1473,1139543212648243404),(1474,8892375597952793968813),(1475,1292586425275514912),(1476,29319698112917294823981070),(1477,133055605498061),(1478,10551803340134145040406),(1479,1121531012557775031),(1480,12765709902292852490266),(1481,62871780463815627778539664),(1482,114363102093451),(1483,29319845736440270149648410),(1484,1085497818096500936),(1485,76171071410338254386724999),(1486,1139539913509396685),(1487,34156139369260888915304480),(1488,1058466323519676623),(1489,29319698112917294823981078),(1490,13577312604388730871887),(1491,9298244509318241714380),(1492,132506319249577),(1493,12987052816778052313120),(1494,9335174029561348923596),(1495,7343049349592778218679346689310730),(1496,14697455643),(1497,13355924648406880313355),(1498,9335174030111306096793),(1499,127557241856135),(1500,8966176068551625236614),(1501,1630427866926506058),(1502,100952906505339994402013198),(1503,1589788262728417302),(1504,9150404751430072582169),(1505,113813011087441),(1506,114363102478471),(1507,134156726722611),(1508,1292583126337929242),(1509,1058462474557808840),(1510,1085491219147604103),(1511,1013428677642551441),(1512,8670987639222433071242),(1513,10551893412126692425745),(1514,134704336044232),(1515,1121523865061089449),(1516,13577312604388260962352),(1517,10551785325185745502233),(1518,309514329630138468605683433504),(1519,136904365760681),(1520,1139544862251368652),(1521,136904366031017),(1522,1121529913046130869),(1523,133606435012778),(1524,8043708269824413597895),(1525,1121530463943221433),(1526,130306356682952),(1527,13577312602188029493265),(1528,851282596570955932),(1529,136905573720233),(1530,1094503917638238408),(1531,127558517113032),(1532,124258706907271),(1533,136905574195416),(1534,14020088505352482938909),(1535,139104933011692),(1536,11584965138294637936671),(1537,1121528813534691528),(1538,129207314825421),(1539,12765709898993713274909),(1540,1121529911972389045),(1541,75263897389753368799813815),(1542,124258706972807),(1543,12765561280205473407007),(1544,9298280541963685331113),(1545,1121530461929537689),(1546,8707921672962785788108),(1547,139104530301141),(1548,9187523508080217538713),(1549,96718234826095207838384153),(1550,8296213655892576140887563882840074),(1551,123617277192009961460531234),(1552,139104396075189),(1553,4612172457219889520669),(1554,1121529914053034197),(1555,309519165813032273038830600224),(1556,15680295474736128606282),(1557,1914091971287842864),(1558,127556637876393),(1559,123709018054801),(1560,123708816728209),(1561,1053937981860438159),(1562,616559428347343398083389521968),(1563,64080005226082965445083276),(1564,29319808829428677921341469),(1565,139104597450957),(1566,819684821210177553),(1567,1121529912375042229),(1568,133606434250795),(1569,9335174029561348849864),(1570,130306826453197),(1571,11806353092076122865689),(1572,14020088509751939129436),(1573,132506990485703),(1574,819740897712545809),(1575,47525417885100442990887960881211252750),(1576,9298276039463636992210),(1577,1139544311555596466),(1578,1139544311555612853),(1579,309519165923712737481087778833),(1580,1085496717980950733),(1581,827043686533867342118183862342),(1582,62871706699349633019265160),(1583,297137347420929252496962289698),(1584,16980541501),(1585,1715924790516842528),(1586,1058470171206344843),(1587,7018295617251343201569222909452319),(1588,1085496717980852429),(1589,70124486732194071539032209),(1590,14020088496554242351149),(1591,124258304319623),(1592,123615100291544634567647238),(1593,11806479192865420779552),(1594,15168250022),(1595,29319845686869884500394006),(1596,11806479223652350337056),(1597,63475173277808086433841299),(1598,133055605539018),(1599,133056679338189),(1600,132506252378272),(1601,94909679945351480543248443),(1602,68010084087015582435844244),(1604,1135039612953690313),(1605,10588913033502559690766),(1606,114859759342597481028821024),(1607,1441253589946695712),(1608,136901546647657),(1609,1044959370579132584),(1610,1950160347839463456),(1611,1121523865732448430),(1612,8043492043707663343646),(1613,123616834470152191827386402),(1614,1121528814004502732),(1615,117269494144196338226946082),(1616,10551929453568162258958),(1617,127558517203150),(1618,136903761952921),(1619,240186967199489069562191888409),(1620,282280554205729115229634494482),(1621,9298280542513911234761),(1622,9187564045425740357849),(1623,1139541013624946888),(1624,11806479192865622130720),(1625,37781330205425513064038426),(1626,11806479192865622065184),(1627,1121528813534781646),(1628,1121528813534773422),(1629,1139547610493149365),(1630,10883876259756947619846),(1631,122407096840658888262115334),(1632,139103992914077),(1633,707149813825765437),(1634,136903694672041),(1635,9335174030111171870889),(1636,65288783422205408773849233),(1637,11806208973589042167833),(1638,122105197422654854925770786),(1639,819754099772031030),(1640,119310837670039),(1641,133606435135689),(1642,9187523508080217604270),(1643,1094498968963268755),(1644,819708462119526425),(1645,133605831155925),(1646,309514329630138468605683425297),(1647,133606435135701),(1648,616566981956874076480680189984),(1649,932356186829086859),(1650,1135039612953764041),(1651,119861331779730),(1652,139104596959411),(1653,14698496147),(1654,127558516859049),(1655,123708950970513),(1656,16979992749),(1657,123155906691105),(1658,1094503916631605452),(1659,601707171482019217629267410998),(1660,1121529913046163637),(1661,94905289007702009469853725),(1662,10551947455322220896270),(1663,116562125750471),(1664,986404880519848090),(1665,1441255788969852960),(1666,5829873742162616893457),(1667,309519165923766777377276010522),(1668,1085481323207401670),(1669,19647258443765338347929626),(1670,98416425255046),(1671,8966135548799832473746),(1672,16616688737389691836617105506075492358),(1673,1017922379652120710),(1674,11806208973588706598929),(1675,65288783381671362860073107),(1676,18136064235226508149735462),(1677,32644945066125572801159182),(1678,119310502117542),(1679,111229846284049780067139627),(1680,936862535705018509),(1681,284383377022029199090520636589139283761617571074768927),(1682,1445681871819456550),(1683,1630414672719790122),(1684,1657452763561164848),(1685,96718677547955175890878481),(1686,120410080534685),(1687,100065759912075),(1688,1094495119666118810),(1689,136905372745894),(1690,10551929462364255281166),(1691,114363102126215),(1692,119310904795302),(1693,139103993176252),(1694,9335174031210683580598),(1695,139104597401805),(1696,129207784546474),(1697,1121529913650045097),(1698,7600896314770914394139),(1699,8855274911783164182555),(1700,12987070831177165439005),(1701,927828388952268815),(1702,1085496717980573866),(1703,1089970077414260850),(1704,837768498281513018),(1705,8855364996965891448886),(1706,98967590600768),(1707,9298244509318241452204),(1708,7637699726526800527495),(1709,124258639724678),(1710,133606434980006),(1711,133606435258534),(1712,8633787863964255625246),(1713,1085495068646342832),(1714,1139543212648366256),(1715,27381350499),(1716,4929140579313062988010246032302166),(1717,12322906976431257542726),(1718,12322906976431257542670),(1719,8301958174457740894356),(1720,1139547611231781052),(1721,9187582064221826457807),(1722,2957607),(1723,1085496717980590253),(1724,120410080518283),(1725,129207314391179),(1726,8265100726655300206736),(1727,12987016787981905813536),(1728,1094498969366208720),(1729,8892141388778314014750),(1730,1135039612953829577),(1731,12765628834750780792858),(1732,136905372827824),(1733,7490215850328657715346),(1734,1139547610761617589),(1735,1085484072456257681),(1736,132506252411092),(1737,139104596959389),(1738,155186539079191546771280519075977541050402),(1739,65288783476248604570755208),(1740,124825538748690652589318155),(1741,13355929156955920621615),(1742,7600878243190485016591),(1743,8043492053604476100638),(1744,12987016787981637378080),(1745,136904298897568),(1746,139102785249468),(1747,837770147481854090),(1748,8043735295270669844679),(1749,9298276039463032750258),(1750,123159866613912),(1751,837756402579759239),(1752,8892375602350840471697),(1753,963137300016918435382201303046),(1754,981899631557959818),(1755,1012654900665982928595003260938),(1756,13356005721448725102634),(1757,1117024664151195814),(1758,8707921672960638042284),(1759,8966180598540001484974),(1760,9298240006267967209642),(1761,1116991675178483832),(1762,13355924648408021327914),(1763,9298244509318241714317),(1764,139104395690157),(1765,124806650757288),(1766,6641602578041531351174),(1767,8929151952371149840465),(1768,120410080764061),(1769,13023964328121953026096),(1770,136903225057464),(1771,75263934283211826116313222),(1772,9298240006267967250602),(1773,5829819707764255350814),(1774,1017926777765699718),(1775,86869069873182),(1776,1121521114201645228),(1777,19647258430254539801444366),(1778,810742502403670154),(1779,981870484633411611),(1780,9187564040474582171816),(1781,1139547611231748280),(1782,8265123242997524987979),(1783,8929151935873978343439),(1784,83566574952471),(1785,8633913996085943459883),(1786,711654509138894875),(1787,6862891406993494630427),(1788,837756402310529047),(1789,100065758928919),(1790,225322920576877649162462814222),(1791,1630414672786972714),(1792,225322920576877649162462814225),(1793,1085495067438088337),(1795,12322780866295170981919),(1796,1139544311555645621),(1797,11806425149670160719904),(1798,11806208974138932191257),(1799,1135039063398908045),(1800,1621361843598065703),(1801,8265069139324829949967),(1802,23878056036510077672480790),(1803,262473514905463726972644950026),(1804,133606434750573),(1805,19647110815760756311769105),(1806,1121520566257967308),(1807,136904298463385),(1808,136904298455193),(1809,1080959577744613423),(1810,1080965627274182828),(1811,109412398870107956040917039),(1812,14630723674),(1813,2454436501159933558788927737159714),(1814,6125901792013389058371239960510511),(1815,10551749296938616569873),(1816,86441553675605619815735313),(1817,264946673646399610962649014289),(1818,711616023278788623),(1819,122408351372412926619615298),(1821,123315045737123898500644930),(1822,1058470171944239243),(1823,783688463341330481),(1824,297137347420929255246278262818),(1825,91284746309640615218200616),(1826,114363102011527),(1827,6899789433930282745942),(1828,124259042689190),(1829,50180385215554181418736295569766285346),(1830,66196363401792343583629398),(1831,96723215973933309457989664),(1832,8965779717694052606038),(1833,12987070831177367158816),(1834,6641584557594231545942),(1835,1058466322915647623),(1836,136905574195384),(1837,75264635232489220785520786),(1838,1121530462734844057),(1839,1013430323218956441),(1840,8892393616746933305360),(1841,16241836118),(1844,1013397887625928849),(1846,3925270116559031939719700537966364996953145375)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568061,get4 s2568061 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568061 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13e42c6c22b0b7d 0x186c61a8317106a 0x1b34368868d1532 0xe6442b83110ade) (w 0x241417b839314f2 0x33444d893307be 0x247448282a90ffe 0x7ec593896a819b)) (q (w 0x215c0fa8209040a 0xc5c5f742a98402 0x1a04469851885ef 0x33620480cc8623) (w 0x123c290844d0ff9 0x1b6c2d985b10662 0x1efc1e08b910afe 0x26f45328a8f1026))) (q (q (w 0x2d1a198c5950e66 0x2a3c5b5464b8392 0x14bc3fe4a3d9026 0x71436d8495089a) (w 0x16942d886dd0b66 0x2c9e2708e52892b 0x11fc30b867713dd 0x365c015815296d7)) (q (w 0xcf41b1835f02ea 0xe541878ada8057 0x104c20a8139072e 0x24437f877b03c2) (w 0x2db43b9876d0126 0x25a219ec3df0782 0xcf40be8195146a 0x25b44a38e69106a)))) (q (q (q (w 0x17946ec435f9182 0x1b4c69185a912de 0x194332897086c7 0x255c5b5896f1cda) (w 0x25ac3538a1506c6 0x2074482896d128e 0x2ad43be88130ef6 0x10543c18a490f02)) (q (w 0xcb2032c1f50602 0x201412782511cb2 0x162450a83451452 0x21e4032822915a6) (w 0x6540c1829512d2 0x1db41e083bf02fa 0xcbc18084150ef6 0x226c49983df019a))) (q (q (w 0x1bb2032c1f5123a 0x201472c432d827a 0x338472885891452 0x394468745a9923a) (w 0x179401785b3100a 0x315c3c1896f1492 0x25c418b84e1082a 0x6544b48a150b52)) (q (w 0x25ac41a833d02fa 0x25b44a38227044a 0x33419789051182 0x28a60fa891d07be) (w 0x23c12a829505fd 0x1db40f28381077e 0x38343bd89bd0ed2 0x241442b8dfb0732))))) (q (q (q (q (w 0x20d23b4c3df0703 0x12544b5822b067a 0x2044209839b072a 0x1db43968a490ef6) (w 0x21e40c183c10ee6 0x7d403287691452 0x2414460896d128e 0x24cc1ef80cd065e)) (q (w 0x19648e86631136 0x11fc4b7866516fd 0x16a44b8858b08ce 0x251c50a836312ae) (w 0x204c40e890512da 0x29243c08ab50efa 0xefc14a817d0f06 0x1db41e0819512d2))) (q (q (w 0xf7c18084150ef6 0xd8e48e80cd065e 0x25a41b18a3512d5 0x1db41e0817d032a) (w 0xcbc18084150ef6 0xd8e48e83df019a 0xe6e6528c250865 0x193c14a8e1912dd)) (q (w 0x2ad452483bf1a46 0x1e043c1876d1026 0xf7c20a877b0efa 0xde420945a989a2) (w 0xcc43b689c90ef6 0x1a9c1ef81950782 0xd14652802a8663 0x362432f8e51094a)))) (q (q (q (w 0x199648e85ed19c2 0x179401788050b1d 0x16a462b895712de 0x25a450a831709c2) (w 0x33419786630662 0x16a64a3891d120a 0x28a60158ad30689 0x75c0e9836d0689)) (q (w 0x28a4652808715a6 0x25a450a85a9106a 0xcbc44d86630662 0x251c48e8905019a) (w 0x329404380ec8b53 0x20d401580b30092 0x6ac19e8345147e 0x25b44a3817d022e))) (q (q (w 0xcbc482891d1182 0x25c219ec89b019a 0x25a419e85a90cca 0x24144a38a150662) (w 0xd8c33180cd065e 0x24cc44d891d00ca 0xcf61af889a8663 0x1dec4088c8d0929)) (q (w 0x1dcc3b6872d1492 0x21e40c185a50782 0x24144a383310d4e 0x24cc1ef80cd065e) (w 0xcc648e86631136 0x1dec2098e1f14f1 0x21e40c183c10eda 0x2414198896b067a)))))) (q (q (q (q (q (w 0x24cc1ef80cd065e 0xcc6032891d1136 0x45c086808503a5 0xac47d83451186) (w 0x20d443c8a151506 0x82410281fb12d6 0x226c49980cd0662 0xd8c3b4402b80ca)) (q (w 0x19401588570402 0x24cc066832f123a 0x102448287ff1136 0x6542ca8c768057) (w 0xfdc1fc88c280cb 0x4362f88d64819b 0x37ac198c6a712e9 0x25dc066828d0516))) (q (q (w 0xd7e5ff8a14867b 0x1b941b1c68b1429 0x16a65e98956892b 0x25da332c68b0661) (w 0x1da6015872d892a 0x1b32514ce591429 0xfec1b38a151506 0x1b925b5c6e105be)) (q (w 0x24144bb833d0cca 0x1dec4de8bda867b 0x21e41ee8183081e 0xe6444d8301067a) (w 0x1dec706433d920a 0xf740c18bdb137a 0x182c301896e881f 0x182e30c85c308ce)))) (q (q (q (w 0x5f40ca858b12d1 0x1db41be83c08ccb 0x182c33281e117b7 0x104c3bd89bd103a) (w 0xd8c33d86e107ae 0x182e44d8933120a 0x29e45f7c5f51bd5 0x1254066860b0726)) (q (w 0x182e0158977123a 0x2e32643c1bb0b71 0x10543bd89bd17b6 0x60c49983dd120a) (w 0x23a25edc91d10f2 0x27444ab4d238b2e 0x15346528b9f0942 0x37ac36688350bc2))) (q (q (w 0x28a44b88a15062e 0xb7c1fd8bdb06ce 0x12544b586e10c32 0x274601589771266) (w 0x12544e886df06bd 0x1b921afc02b12ee 0xd7c015897716d6 0x25dc1b1889b0c16)) (q (w 0x36942de435f8056 0x103c42b43638b76 0xd7c499889b10f2 0xd7e482891d0c16) (w 0x60c1e0440f9cc6 0x3341da8bee892b 0x398c50a868b0dca 0x2cea305c02b12ee))))) (q (q (q (q (w 0x1a2c5ff86e505be 0x25dc3058e63142a 0x25ca207c02b081e 0x2474197833506be) (w 0xcf43ff435f920a 0x226c1c0890510ae 0xcf41eb872c867b 0xac1af840f1266)) (q (w 0xcf648287ff123a 0xd7e1c989e914f1 0x1a2c3b48b5f0199 0x80442b8a151506) (w 0xac4bb81fb10f2 0x24cc19e820912d6 0x102448287ff1136 0xcf66d18c808057))) (q (q (w 0x13e21c0c53903b5 0x103e2dd85bd0ace 0xf02305c68b0dc9 0x22ba396c41306ea) (w 0x1b644f08619098e 0x396436886830a9a 0xefa3b4c9711532 0x2fea1bdc2e906f6)) (q (w 0x1b644f086830a9a 0x362432f8619098e 0x2e124e8c9711532 0x2b1c36889e98a6e) (w 0x25c454c8d891cb2 0x2b1e05389569453 0x25c454c81c91ac5 0xbc30c8ae69677)))) (q (q (q (w 0xac2054ae79512 0x27746348b3496d7 0x13ec4574b358b8e 0x2a643688ca50c5e) (w 0x18646cd4bdb92e2 0xdec62086d89b2f 0x1df44ef876d1026 0x22b2620c3df0ef6)) (q (w 0x317a456c0b7156e 0x19442d7829708a2 0x1d8455a8a4905d2 0x1b6c40d88171032) (w 0x17cc36845af87be 0x162c23d8ca50866 0x16bc2ca89690346 0x2f6c456895709a2))) (q (q (w 0xddc43c8857106a 0x85c1c98397072a 0x32d450f8211042a 0x1ac4460896d1882) (w 0x33521cac7ff0bca 0xc2c5148a990d8a 0x1a0c34683950602 0x25dc3ff85e5005e)) (q (w 0xdea1cac90511d6 0x34621bdc9df0eda 0x1dec50f837506ee 0xeda2d7c3df06f6) (w 0x129412885010736 0x36246088d570cbe 0x28a44b88a99106a 0x16bc180830b0612))))))) (q (q (q (q (q (q (w 0x1ffc1ca896f053a 0x241448e896b142a 0x24cc4bb802b11d6 0x140c2de439596d6) (w 0x20d42d7c2230737 0x205e185830912e2 0x366a40cc5e11925 0x1f3c31088ad846e)) (q (w 0xccc37686f70dea 0x36641df83e1066a 0x96412b876d103a 0xf7c50f8a230ef6) (w 0x17d44614bdb853a 0xbc2ed82bb0d1e 0x25cc37b85c7048a 0x96412b83350666))) (q (q (w 0xf841e1805b04aa 0x251c6f18a23077e 0xf7c48288c112da 0x95e50f877b0eda) (w 0xa543ff85c715cd 0x287c3be881304ae 0x215a12bc3df120a 0x95c12cc3991c42)) (q (w 0x95e4bb8905102e 0x25bc40b825917b5 0x2dac1ca8a1504ae 0x23044b689471266) (w 0x25dc01588eb120a 0xa744b74257923a 0x255c633858a84b3 0x6544b4817d014e)))) (q (q (q (w 0x25c454c8e028667 0xe560c68db2866b 0x1bd21f0c61b0c99 0x4e41964a23872a) (w 0xc2c6c48970865b 0x181417486190602 0x170c2e3896f053a 0xdec3bd841095cf)) (q (w 0x310631c843297b7 0x2fec6c48ab10a62 0x2f6c180830b12e2 0x19f42f2896f053a) (w 0x1a2c1978375150e 0x24142f28d3c98cf 0x2fec19a8ca28bcb 0xc244b88a99106a))) (q (q (w 0xba457383010616 0xefc3b8875d0fc2 0x319c2f2896f053a 0x215a573c68b120a) (w 0x311c5fd8d89176a 0xc04185877b12e2 0xa741df8bdb0eda 0x319c2f2837712de)) (q (w 0x241448e868b15ce 0x25ac12b802b11d6 0x2ed634b88f095cf 0x2b9e4828ae70ffd) (w 0x28525edc5c71a79 0x1ffa573c93315ce 0x2b9c50a83d70c16 0x2f42573c257120a))))) (q (q (q (q (w 0x11fc5f3858b00e6 0x171c47580a712ae 0x119c23f8bbc988f 0x319e30c8d28977b) (w 0x3356050809b0ded 0x1b9268cc11b0689 0x113c2f54d298d22 0xb0c165864f0c9a)) (q (w 0x140c316865c9a7b 0xc2c1848971106a 0x8a46404da38602 0xc2c1848971106a) (w 0x171c3488e489b67 0x378e6fd889a9bb3 0x215a702c3d70c15 0x24cc482839906be))) (q (q (w 0x179412c837a86bf 0xd7c48284110ef6 0x205c12b891d1c0a 0x24cc50a8ae716d6) (w 0x4a2015c02b11d6 0x129408586eb0d32 0x15bc2b28d6f094e 0x8742de85bb1666)) (q (w 0x95e1eb83dd10f2 0xae482802b0ffd 0x28f212cca0105d5 0x31c21afc595032a) (w 0xdee0f081e50146 0x28fa40bc4050055 0x11ec242843318de 0x78c0be866516b6)))) (q (q (q (w 0xac48e87e9188e 0x36ac1a485c495cf 0xc0c197818d0b86 0x28bc1e18ad1060a) (w 0x2b9c4b7829d1b2a 0x1ad42ca8e5112d2 0xdcc460896d128e 0x23ac015866312ea)) (q (w 0x1dec3b689bd102e 0x25dc1ef82090826 0x226a517c96b123a 0xac5178b6b880e) (w 0x31be3518972945f 0x162a517c975145e 0x35a26b7c61700e6 0x25c441a84f51c9a))) (q (q (w 0x169443c830b0612 0x35a6728859512d2 0x25bc310829d1c95 0x277c4098ae70db2) (w 0x1adc3bd877d137a 0x23044b68d69082a 0xe841d2802b06e6 0x39442ca896911d6)) (q (w 0x226c10488170d6a 0x25ac48e83df12ea 0x333235bc977145e 0x32d45d58d699c6e) (w 0x17125d5c77b0f7e 0xa7450c83bf0606 0x7940f1896f01fe 0x26f44ef876d15ce)))))) (q (q (q (q (q (w 0x1adc4ab80a71756 0x23044b689471ca2 0xe841d2802b06e6 0x16544b488eb0cc6) (w 0x82451788170d6a 0x24741ef89751136 0xac203897712d6 0x25cc35189748d6f)) (q (w 0x25d435b8c6e945f 0x654539835e8d6f 0xeac1d788c286bf 0xdec0988c7094e7) (w 0x1b621bdc5611c76 0x16546704bab9922 0xb3c16d86149923 0x366458b86069c33))) (q (q (w 0x1dec40e829d0c36 0x2c5e1ef830b082a 0x26f4710c66503c5 0x8241ef84150ef6) (w 0x131c68f4e3992d6 0x23c199833f1966 0x1e0455a877b14be 0x8241ef830b082a)) (q (w 0xc2c514433388fe 0x104c65a83930602 0x204c52489d09a3f 0x32724e8c77d0f06) (w 0x18f632e865f0c7a 0x18f464ec4fb1b1d 0x363e14e83be8c7b 0x392619183211185)))) (q (q (q (w 0xc045708099106a 0xefc0828ca89c9b 0x29243b44ca98786 0x39463be87831026) (w 0x27461ef89d112d5 0x23aa729c4070055 0x3ca731c02b080a 0x17843dd4e65810a)) (q (w 0x60c0eb88789ccf 0x8bc04a81e302fa 0xc8416b82d9106a 0x1adc01583b114e6) (w 0x1dec4de889b1cc6 0x25dc1ef8301082a 0x29243b48933123a 0x10543be87831026))) (q (q (w 0x25dc1ef896b0602 0x226c49986b7123a 0x18c46c442d992e2 0x28a435b802b14e6) (w 0x24cc35b897105b2 0x40426b876285b3 0x35fc1e080a10136 0x282c4e48bdd181e)) (q (w 0x1db44de8595032a 0x1e0c524877b14be 0x1d8e1ef830b082a 0x1da623f8ac71779) (w 0x35fc0f1837b0b69 0x38e21bdc0a709a2 0x215c1bd89570666 0xac4b689470762))))) (q (q (q (q (w 0x1e0c52489bd0d6e 0x17fc3b189690ed2 0x10543bd8a8b1182 0x24744bb83df0616) (w 0x396a1bdc96b1cc6 0xe442c7811b100a 0xbb4096817d04aa 0x1adc19981e503c6)) (q (w 0x1da44ef89bd0056 0xf7c20a877b1516 0x25dc2ff876312d2 0xc2c460891d12d6) (w 0x255c0538e208667 0x25a43b4837b0666 0x1dec4de8a8b0ec6 0x17fc16c830b082a))) (q (q (w 0x25dc1ef896b1182 0x226c4998e63123a 0x286404a883485b3 0x27444ef83010642) (w 0xe4c53984130ef6 0x24744bb83df0056 0x1052199c9710d6e 0xdee1ef896b1ca2)) (q (w 0xccc1bd83011451 0x24744b786b712ee 0xb644b78b171cc6 0x24744b689471136) (w 0x24cc731897712d6 0xcce233858a85b3 0x2daa16cce5305b1 0xac16c837b8412)))) (q (q (q (w 0x5da16cc96b1266 0x171c62a405180a2 0xb640158c6f02ef 0x1d8e16886e68d6f) (w 0x36fc544810d1186 0xb9435b8c6f0c5a 0x1ade16c8e6312ea 0x255c54488f3020d)) (q (w 0x178c32684d10c32 0x1dec3c089df156a 0xac1b9896d128e 0x37622f1c5ff05ca) (w 0xf5c37386e50c66 0x176c2f085e3082a 0xc2c36988c304c2 0x178e01581770b8e))) (q (q (w 0x178c31a87631511 0x1adc637897112ea 0x398c16c893312d6 0x1e5423745e392ea) (w 0x18243a5848f0962 0x292472185b51872 0x1af44ef881d1b32 0x21e43bd8783074a)) (q (w 0x33420a8ae11b2a 0xdcc460894707ae 0x1b9448e829d0056 0x93c3498c550b86) (w 0x366a2ffc6630056 0x207452485b50cc2 0x36543bd87830d7a 0x124c3154661882a)))))))) (q (q (q (q (q (q (q (w 0x2c44249cd9b0c12 0x1fac3a58e430eb6 0x19841ed86fb0e7a 0x17c413085db0b86) (w 0x38ac2ff88c304da 0xdcc460896d128e 0xa744ba86d312d6 0x198c324802b123a)) (q (w 0xe943b68ca88bff 0xa7420a8d950ef6 0x18ac1eb86e68c57 0x198c2ff82bb0c76) (w 0xdcc460896d128e 0x31bc48e89750056 0x61c2e245ff92ea 0x124a330c3bf0786))) (q (q (w 0x1fac33087710fc2 0xfdc37d85c310f2 0x23044b6834918aa 0xa74369802b06e6) (w 0x323a249c663123a 0x12c3f2829313a6 0x2dbc22185c31b36 0x380c2ed85dd0c32)) (q (w 0x17c413086590cbe 0x17bc280865e8097 0x1a4c24986e48a03 0xac48e804b1186) (w 0x1a4421944938c92 0xf5c37386e50c72 0x13ec60b84328cc3 0x1984249863b0cba)))) (q (q (q (w 0x20d463784938a02 0xc0418483050606 0x17fe4b789750bfe 0x365430f86bb0c99) (w 0x1e043518ab50c56 0x366a330c30b082a 0x390c3ad8b11162a 0x1cf43e8874b046e)) (q (w 0x1ade331829d0df6 0x1e0455a8b15060d 0xc2c35b83a5082e 0x19841ec83db07ae) (w 0xac1b9897512e2 0x251c4b688c1123a 0x178c4b785ff18de 0x398c16c893312ea))) (q (q (w 0x1b444f98614860f 0xb5c7268a73052a 0x1b9c478895707ae 0x28c46b286e10d2e) (w 0xac2f68cbb0c5a 0x172433186ae8bc7 0x8408285db0df2 0xba41e183bf04aa)) (q (w 0x1dec4ef876d1b32 0x17fe14e841515c2 0x20d431d804b1185 0x17fc18083091b12) (w 0xdcc48e88c1128e 0xac2f68cbb0d62 0x2ed427f404b92de 0x18ec4578c4b17ee))))) (q (q (q (q (w 0x17245ef85d91186 0xf5c1ee88790c16 0x17b465d85e30096 0x2ffa2f1c02b123a) (w 0x37ac2f0864d0c32 0x18d41688a888d6f 0x2ad401586b714e6 0x1ade1eb84150f02)) (q (w 0x224255847712ad 0x16d421984c709a2 0x17742a68b4f08ae 0x93c2fa8261198a) (w 0x29241728329064e 0xc2c1eb84150f06 0xb6473185e312e2 0xac183893312d6))) (q (q (w 0x15d402788348113 0x15345a78b1f16ae 0x98466285dd0526 0x1b823b1c96b0bea) (w 0x2243b188c30d32 0xf5c20a87831492 0x398c2f189710616 0xc1c539893305b2)) (q (w 0x2d2c32640898056 0x29cc04486190dbe 0x10543c08ab50056 0x178c4b8830b07ae) (w 0x24cc73182d9060e 0x24740c18b6a8113 0x226a3b1c8790056 0x348c4b484070ed2)))) (q (q (q (w 0x21e43b183c10cda 0x25cc04483f91576 0x1db45458a5f0d6e 0x24741eb84150ef6) (w 0x25c4185896b0056 0x398c49983070bc6 0x115c2ee408985b2 0x1a5c65282610aea)) (q (w 0x32ec36586d11186 0x2c7421946b794e6 0x18cc35b85f30ed3 0x1b9a35bc02b0dce) (w 0xc1c04486b70c6a 0x62c237408985b2 0x182430e84d110f2 0x19ac3268651019a))) (q (q (w 0x17fc3a285e10bea 0x41437b86f30f2e 0xba41e183bf0042 0x1db440e8d99156a) (w 0x2b843bd878113be 0x23044a383d7082a 0xc2c01586b106e6 0x1ade48e896f053a)) (q (w 0x1b92402cb150c99 0x2f7c46188f38d32 0x25c435b860b0b92 0x27464b5802b0bc6) (w 0x2a4304819508dd 0x1d1438a87970cd6 0x134427086f70de6 0x194401081050c3a)))))) (q (q (q (q (q (w 0xba41e183bf0c9a 0x1db440e8d99156a 0x1dec3c085e113be 0xc2c20a8ae10bfe) (w 0x1e2472046f3853a 0x1dec3f784170c9a 0x1c563af89df1492 0xba412a8c750ed1)) (q (w 0x1b9c30c863f0e2a 0x1bcc1ec860b0b92 0xa7435b89d10576 0x25c4185808912de) (w 0x398c18386b10bc6 0x2474460896d128e 0x24cc4b5802b06e6 0x15c4368408985b2))) (q (q (w 0x22216cc3b10be6 0x24cc4b5802b06f6 0xc1e01283948113 0x1d941c283a1066d) (w 0x40466a8295065e 0x272450583c30782 0x26f433183df032a 0x334c2dc437b8eda)) (q (w 0x5f45ad8b470866 0x25a462c8c4703c6 0x23044a389bd06f6 0x2244998373123a) (w 0x101c44d85c705ca 0x2e6432e437b8056 0x20d428185011b02 0x1dec65a8d2b0602)))) (q (q (q (w 0x224499891d06f6 0x1acc326437b8b8e 0x2ad471686190db2 0x1df43c089df1026) (w 0x25c41858cb50ef6 0x24cc48e83df06f6 0xc24730437b92ea 0x1864310862b0602)) (q (w 0xdcc460896d128e 0x24741ef80890056 0x1a146cd43859266 0xc1418187e11022) (w 0xf0c65987710eda 0x36422f1c29d07be 0x162411385130aee 0x60c4b48879146a))) (q (q (w 0x5f4203889b032a 0x25c46c283850bc6 0x198c1bd896f0cc2 0xdcc460896d128e) (w 0x24741ef80890056 0x25dc73189751266 0x282a1bdc97518de 0x13cc6174385814e)) (q (w 0x29c41a89570bc7 0x18860ca81e31c62 0x255c2638a5714a1 0x2c642dc877b086a) (w 0xe4c1c484130bba 0x2242f68cad0da2 0x24cc48e897707be 0x101c40b88eb06f6))))) (q (q (q (q (w 0x166c51e462b8056 0x18841e08879065e 0x166c4744661832a 0xf0443c89730cda) (w 0x19860ca86210cc2 0x78c176802518e1 0x198c62386af1472 0xdcc48e88c1128e)) (q (w 0x20d2342c8eb0056 0x16e427986651c5e 0x10ca35bc91d08fe 0x1d8c5be85b91672) (w 0x1adc4ab80a703c6 0x25a43428c7f1666 0x277c3b68a5f0cc2 0x32d43bd877d137a))) (q (q (w 0x226c31589710616 0x25dc1ef8089080e 0xdec3588933123a 0x18ae40b88eb0056) (w 0x1dd2330c6651239 0x140c43c865d0b36 0x20444b888350c42 0xc0418583090dfe)) (q (w 0xf0c65987730eda 0xa745b583df032a 0x24744b4881711d6 0x25dc04489330056) (w 0x2862332c62b12de 0x144c41a8db3012a 0x21e451a85890452 0x1db41e1817d0306)))) (q (q (q (w 0x2cea342c29d13be 0x1dec65a83010616 0x25dc1ef80890d0a 0x25bc1bd8933123a) (w 0xc042ff46f38c56 0x18644b88a991b12 0x199c33586d91c4e 0x1db440e8813077e)) (q (w 0x23044a3877b0efa 0xac35883df06e6 0x347c4b7891d053a 0x24744bb83df12e6) (w 0xdee315837b1266 0x398c1bd86f316d5 0x20d21bdc02b0cca 0x141a2ffc30b066a))) (q (q (w 0x2d34734862d0c66 0x89c3738a6d0b7a 0xf741d3887910ae 0x18ae20a841707ae) (w 0x1be43d486a30a21 0x160c60785230206 0x255c27984c108ce 0x26c05380a1106a)) (q (w 0x282c4e48e31011e 0x26f44608947032a 0x18ac3bd8b6b14be 0xdec044802b1b46) (w 0x205c475893312ea 0x4044664103923a 0xf1404d80a107b2 0x65450589c90786))))))) (q (q (q (q (q (q (w 0x1db435184071136 0xdcc4608947137a 0x148e48e829d0056 0x21e442b822914d9) (w 0x20d41ee83a712ae 0x380420a8417014e 0x124c41a462b9bfa 0xc24182830312e2)) (q (w 0x25cc31583010616 0x247414e80890d46 0x40c4b785230ef6 0xdec4ba881711d6) (w 0x40e0158b6b1266 0x2b9c249c34119ad 0xac35187e912e6 0x25a43bd89bd12ea))) (q (q (w 0x255a291c8170206 0x119c04780a71456 0x18646d986071432 0x1b9437388790d22) (w 0x25cc34283d707ba 0x148c4b7829d0d46 0x23ac4998975123a 0x2240818969102e)) (q (w 0x1dec40e89df06f6 0xd8a081c02b16d6 0xe9c43c8857044e 0x105420b83d707ba) (w 0x215c41388788a47 0x16e42de856d0452 0x25c441a8a9b0a06 0x148c180830b0612)))) (q (q (q (w 0x25d440b88eb0206 0xdec0448933123a 0x13f459985b88207 0x2544ab883509e6) (w 0x282c475808f014e 0x2474203889b080a 0x21e2291c9bd0056 0x65431083c307ba)) (q (w 0x23ac14e84071136 0x26f40158933102e 0x148c4b7891d0eda 0x148e044810312d2) (w 0x18cc5398b330e8d 0x18ae3458bff16ee 0x12d40f184670cc1 0x16e44ab84c7014e))) (q (q (w 0x18ac63f8b330d6e 0x101447584071136 0x3814342462b8056 0x18646ff8c7c8cc3) (w 0x199637286e70d2e 0x60c43c8bdf0199 0x172433283d70786 0x18ac4b7829d0cc2)) (q (w 0x101c44d840511d6 0x1db4545881d0a46 0x224499891d137a 0x336015810306f6) (w 0x2ccc2198dd50b71 0xe4c58e8d3b0a47 0x368c20a841707ae 0x224499840511d6))))) (q (q (q (q (w 0x25c2315c02b06f6 0x12e20a830b0096 0x6ec461808b0955 0x1bac34b86990866) (w 0x11a430c8957156e 0x160c6cd8bdf08ce 0x2c441e2866d0cd6 0x6543998a65151e)) (q (w 0x95c43c889b0c42 0x172402583d707ba 0x224499802b12e6 0x23ac14e837b12d2) (w 0x18ac4b7891d102e 0x22e08180cd0ef6 0x24cc0458e050095 0x3343bd862b06f6))) (q (q (w 0x22e40b88eb0206 0x18ec5998a731521 0x12c49942578c72 0x23ac066877b0c56) (w 0xac081837b080a 0x9c42278c5e8097 0x105c174864d0c9e 0x95c6d9876112e2)) (q (w 0x21e434b87e50c32 0x381437286650dce 0xf5c1ed83dd07b2 0x24cc460896d0096) (w 0xa7404487ef0d62 0xdec045840511d6 0x18ac4b7891d0056 0x12e08180cd0ef6)))) (q (q (q (w 0x16ea044c469161d 0x8ac207408b9666 0x24cc1548b6a819b 0xf0a025c02b0096) (w 0x40e14e8a1915d6 0x95e184809905d5 0xdee35286a91351 0x103e4d685951305)) (q (w 0x18861f683f1199d 0x12da315c6a512c9 0x1a9442146618a82 0x19ae3528dc28ccb) (w 0x1ff2336c5f11c05 0x2804177468589ae 0x25451946b783ca 0x1c564df81e28de7))) (q (q (w 0x2e5c2d88547177d 0x14fc2a184e28e8b 0x34d425b44e38e8a 0x1d8e39d8a8b0e8b) (w 0x2a7a3b4c7c90f7e 0x1da42da85430a82 0xfae3bb83ea8a83 0x28e23b4c5950db5)) (q (w 0x171c6a04775812a 0x19d433b802e8eef 0x1ea62f6890e8ceb 0x1fa616f82d71b11) (w 0x1b2a3bac3090ee9 0xc8c32f48178bea 0x10ca413c4f50bf6 0x367444849d1810e)))))) (q (q (q (q (q (w 0x2bbc5e0884c9403 0x2bbc1ce88509453 0x37ec09b8848873b 0x28ae05381e4826f) (w 0x17b459a4a31826a 0x29460088de4947b 0x295e34c83b30d99 0x183a539c68b15d1)) (q (w 0x131c2554a919796 0x2b1e6578a90953f 0x2b9e21986390dcd 0x2bae562837705d9) (w 0x2b12577c2831925 0x1bfc3bd81e506f2 0x2c3e175875f13be 0x2b8258ac6fd0c99))) (q (q (w 0x1cda58ec3090132 0xc2c5ec4b1f9856 0x2ce61858d4a966b 0x111e26884471afd) (w 0x2cee4228595106d 0xbb25a7cd9f1155 0x2dae3bd89df06fe 0x2e6644183e9134d)) (q (w 0x2ef6441818512fd 0x2efe4c186a7120d 0x168e2d1859f0f21 0x138a5e0c5ed0da1) (w 0x1ab447e44e3832a 0x15342f0858497b3 0x30ae1fc8dc8981f 0x311e4ac818b10ed)))) (q (q (q (w 0x221a52bcca514ad 0xd2c1e04c4b8d4a 0x31fe2cb84e298df 0x26f43ae877b15d5) (w 0x1c32575c3090e6e 0xb9c1e147098e12 0xb9e3c18773082a 0x1bd2332c6651069)) (q (w 0x399213ec6ed04fa 0x21c077470d8642 0x3562657cca509d2 0x1240a680b504d2) (w 0x347e0d48e4699af 0x28ba69dc4c701dd 0x2140eb4a2f86f6 0xa0c14685dc9ab3))) (q (q (w 0x1fb43528a3e9acb 0x19ae33588c29b33 0x28fa625cc4b10f1 0x22ca6cec8b30d5a) (w 0xd944064d9f8d5a 0x2400581bc9b47 0x36fe65989a69b67 0x74a6e4c03102a5)) (q (w 0xfe46ac4dd5810e 0x37961848e329bb3 0x37fe09283f703a9 0x267a700c59509c5) (w 0x18c2384af395e6 0xddc1bc8e1488e3 0x2dae5b58aaa9c43 0x3322715ce21082e))))) (q (q (q (q (w 0x8c41774cc9875a 0x1dec3964e2d8466 0x1cb639989bd14ca 0x3332336c3230cd9) (w 0x1fc0774e2f8692 0x2f665ec804a9c73 0x390610882171041 0x8fa723c1470f8d)) (q (w 0x1a3c3664e4d84d2 0x1ab44b84e518766 0x1b9a72dc90f1ca7 0x186c4b04e618c5a) (w 0xfb44614e6392be 0x3996093817a87db 0x354240bc3b5102d 0x5d2735c3f907ee))) (q (q (w 0x22ba736c569024e 0xb7c6ab4e6f8c5e 0x16544be4e718cb2 0xb740e94e739342) (w 0x2040764e7587fa 0x39620b3c167194a 0xb6c0764e778d1e 0x39ee34786ca9cf3)) (q (w 0x21ca73ec6730d95 0xa746004e7f83fa 0x3a062cb88729803 0x39ba741c639115d) (w 0x15a46528e6f91e2 0x3a161d885ed0da2 0x3a1e14682cf14a1 0x3a2640680130621)))) (q (q (q (w 0x24944518e311079 0x165c5208cfc9d17 0x7f4103882099fb 0x376e6ed88a49d1b) (w 0x260a747c80d0621 0x267c4d6888719f6 0x28644af4cfb9256 0xa744cd4e919236)) (q (w 0x34144114e93924e 0x29c4494d059d1a 0x18644fd4e8d9236 0x7e443e49fb852a) (w 0x3a2e745897c9d2b 0x3a5e104820310a1 0x3a6610482151091 0x3a6e48786a71349))) (q (q (w 0x3a3e0098dcb1d1d 0x3a76352813510c9 0x313a74fc4d1170d 0x1772627c73b0e36) (w 0xb540834ea1886a 0x35145b34ea397ce 0x16944414d4590aa 0x155c4bb4ea5934e)) (q (w 0x18ac4ab4ea790ce 0x38a671489828c57 0x1b72502ca0512e1 0x2a1a754c9671cc6) (w 0x18b46de4eab901a 0x3abe2fd82929d5b 0x3ac649681951309 0x25441b81951059))))))))) (q (q (q (q (q (q (q (q (w 0x2102759c1e503c2 0x268275ac96309a6 0x75275bc92d053a 0xacc30b4eb987ae) (w 0x440068dcc9d77 0x3af618685849b9b 0x3afe5c689c910f5 0x3b06130828d0bb5)) (q (w 0xbaa761c23b0c2d 0x155c4b84a25944a 0x13844414ec590c2 0x155c48e4ec79042) (w 0x37bc4204ec9909e 0x383e1708e0e9bdf 0x4da711c2e51c45 0xfd4735413786e6))) (q (q (w 0x17962f28a149cd7 0x189a62fc5cd18bd 0x173c31446278b9e 0x39a61128e688c53) (w 0x386a3bac2050ee9 0x90469e4e1b840a 0x313e0ff8c4e9a7b 0x18f2765c69117c1)) (q (w 0x844556463d8642 0x7f60fe8cfc955b 0x12d20b3c16502cd 0x10bc6be4cfd89a6) (w 0x3b3616a8a509afb 0x2e32767c61b1311 0xe042dd4ed1826a 0x22940fb88829da7)))) (q (q (q (w 0x16ec2b38c809dab 0x341e0c58d069daf 0x4400982391ab5 0x15544904011801a) (w 0x3b444414013923a 0x227a2aac861114a 0x247668288391d2a 0x15564b88555124d)) (q (w 0x11ba682ced510c1 0x2f1c474446f8f32 0x23a63b68a5f0782 0x341a5e3c3e30929) (w 0x228c434889d0b36 0x96a683c8a51126 0x1cf42e2874b0006 0x173c6cd4003846a))) (q (q (w 0xd3413780030b96 0x30041e182ef0586 0x2c443ae829d1432 0x654399873714ca) (w 0x9be50d88a2846b 0x24aa1a6cd451131 0x379c44e40138026 0x8d41c245cb9bea)) (q (w 0x81c5ab4a1b814e 0x356e11d8dc09a8b 0x3a5674b8e991129 0x2ce61748b3905dd) (w 0x3a6648b8215109d 0x1da276ac47f19d5 0x35aa631c59518c6 0x18643744d6b89a2))))) (q (q (q (q (w 0x52e0a58e468dd3 0x27f2692cd250829 0x21b43e486bb13a6 0x1942723c30b0b6a) (w 0xc2c35c86bd13ee 0x48c11281708d7b 0x3b6623f8bd093ef 0x1e4a73fce7f1129)) (q (w 0x1e4e2c0857f0a4a 0x194271ec2b11c79 0x74235dc4170d76 0x3a0449a41d1844a) (w 0x84410488689d03 0x226273fce7f1db7 0x1f1a76ec9310412 0xf0a76fc8bb0412))) (q (q (w 0x1dc0374ee195e6 0x8f45818daa80df 0x3b8e11f823b0496 0x3ab25e1c4671785) (w 0x35a2756cb0305a2 0xd946744c7998f2 0x35a61ee83c299d3 0x1a02772c4050045)) (q (w 0x10ca773c1170232 0x83c4174ee98a62 0x2cca107ce4110e6 0x80442a4e4188ea) (w 0x19fe19c867e9dd7 0x161a776c1b50b15 0x2e542c54eef88fa 0x3bbc5bc4ef18902)))) (q (q (q (w 0x3bce185864c9ddf 0x3bd65bc84850b0d 0x378a776c4811dd9 0x3b2c0dd4137826e) (w 0x3bde2788de389ca 0x2abc17a802d04d5 0x17bc32f85dd08ca 0x3be626a8c56805b)) (q (w 0x3bee218851316f1 0x356e11f82491ab5 0x25dc77ec3e91649 0x3bfe43c896f12e2) (w 0x17b42ed82831821 0x11fc63e4c119bd2 0x3c0e11085ba9e03 0x1042782c48b0989))) (q (q (w 0x315c47e4f078dfa 0x12943074f099056 0xe761ce88fe9e17 0x3c36234829d14a9) (w 0x3c3e10281fb1041 0x1ecc788c1950afd 0x3b744ad47b39392 0x2624104893a9dbb)) (q (w 0x227410489349e27 0x3c4e78988a29e2b 0x21cc42881f71129 0x3c5e100884683ef) (w 0x23b60c583e311d9 0x3c6e14e8f1988d2 0x4ce70681331381 0x25e24e0c68f17f5)))))) (q (q (q (q (q (w 0xe4c6584f159e2a 0x1dec4de83849e3b 0x28b46584f1f8046 0x29045e94a2d8782) (w 0x17ec5eb4a4189a6 0x2c9452e8d8697af 0xd7e532835e94bb 0x174c33c4f218e66)) (q (w 0x35844524f238d92 0x3c5e0fd8f169ac3 0x1852767cecf1315 0x186c0444f25856a) (w 0x2564268897e8113 0x3ca62348b7e9e4f 0x391a795c3dd1639 0x7ec44f46bd8d7a))) (q (q (w 0x391e73f893710fa 0x1bd273fc31f0a01 0xc2c2084f2d8742 0x3cc640e8d9a9e5f) (w 0x24f2208c3010821 0x62c4744a039406 0x2124105886891d3 0x243a0fbc1f71e2e)) (q (w 0x382a78bc8610732 0xc8c6a84f3394b2 0x69411f4f358642 0x3b3c4c84f378352) (w 0x3cce7998b249d9f 0x2f4a79ccb0705d5 0x3a341754f3b840a 0xc5c5554f3d8616)))) (q (q (q (w 0x1c8c3bf4f3f812e 0x21a410688229e83 0x263c10488a89e87 0x242410488909e8b) (w 0x326664c88a29e8f 0x382a755cdcb1d55 0x3c3c7a14f49937e 0x1a9c35589a89e1f)) (q (w 0x3d0c50789109e87 0x37ec09b8890941f 0x23b62cd88ec826f 0x3d0e574868f1d11) (w 0x3d2e27b86531829 0x37de0f089c91bed 0x79271ace351069 0xb2c62f4f4d812e))) (q (q (w 0x3d46328864f1e9f 0x289a7a9c09503c9 0x2dac4fe49e393c6 0xc2c49f4a278616) (w 0xc2c7108a2696d7 0xfa436d4e21814e 0xa9e15382e29eab 0x2b5e1be837915ad)) (q (w 0x1a7a7abc73b1e99 0x1a7e5fd8bc106d6 0x28e27acc07f03a5 0x1e427adc097062e) (w 0xeda2aec55d0ac2 0x954750456186d6 0x277c54582ed096e 0x37bc10984170ef6))))) (q (q (q (q (w 0xc8426388f71082 0x362445783010632 0x258c5fb85c90c62 0xec46a78b1910c6) (w 0x32ac49f839306d6 0x24443688bfb17ae 0xc926f7c5ed0ffe 0xb6c26085bd01c2)) (q (w 0x212c3dd8cb71752 0x13dc2e48d63115e 0x37bc5998cad0aca 0x37be2f687ff1222) (w 0x22ba750c4f71d05 0x1a5c6a78b470c76 0x3a845998bfb17ae 0x24442f68def1976))) (q (q (w 0x26fc6584def8ffe 0x1dec65a4f5d9416 0x3d860f485ba9ebf 0x16f27b1ce0b1dc9) (w 0xc347724f619ec2 0x1ffc20289109ecb 0x3da61ff89289ecf 0x3b463ff89111da2)) (q (w 0x1b442f0888f0ca1 0x2ad476888630ade 0xc2c3bd8781137a 0x3d840fa8f6711ee) (w 0x37bc4d188a712e6 0x2a9a7b5c885127e 0x1ffc4888f6d87fe 0xec476888629edf)))) (q (q (q (w 0x24443bd8f6b137a 0x25cc7b081f50ffe 0x3dbc7b18885114e 0x268c3ff8911127e) (w 0x3b467b081f51bde 0x1f27b5c7751dc9 0x10406980cf09b6 0x1d24387825b0002)) (q (w 0xbac15e86f5048a 0xe8c39b87170eba 0x386c0f28a3306a6 0x3dac7b388f7012a) (w 0x218c4208135062e 0x6fc1138229127e 0x25cc7b081f51da2 0x1ffc48888d5132a))) (q (q (w 0x1064538def1346 0x3d44069844b096d 0xe8c55a87170f3e 0x3cfc3ba873706a6) (w 0xc2c05381351462 0x1fe43b187ee819f 0x15bc36885e105ee 0x373c06788630762)) (q (w 0x1ffc48888d51082 0x29c6f789a30d62 0x33e453804112c6 0x218c09a8f6d1471) (w 0x7d4067822b0452 0x258c05387ff1222 0x268c18588a70082 0x11ca17bc9731bde))))))) (q (q (q (q (q (q (w 0x1544300854b0a1a 0x132c2f587910c9a 0x10e425b84b9099e 0x1f643a4825b0002) (w 0xaf437d86f50f32 0x2ad43ae879f05d6 0x1cdc13883530f5a 0x385451c8aab0e6a)) (q (w 0xc2c05381351462 0x9c41a987388873 0xbb420a84170596 0x2ad43ae877b0c9a) (w 0x11ce1858737137a 0x4b40ba853b179d 0x1b442f084731456 0x218c1d8856f1cba))) (q (q (w 0x23544a889950872 0x268c35887ff1222 0x1044b180a71bde 0x10617b8973114e) (w 0x7ec4318e691109 0x10645380410402 0x1044208205019d 0x244477288a712e6)) (q (w 0x2444203893f0ffe 0x1c5468a40418ffe 0x2bc26140cf8306 0x1060208a2e82eb) (w 0x1cdc55a8b3f0ca1 0xffc48842f783c2 0x9fc7a744b98ffe 0x2b0424087ca8a1b)))) (q (q (q (w 0xa044f5453b8982 0x194406985b30932 0x2ad438b87bf0c9e 0x81c0f28737137a) (w 0x254772420789c2 0x26544208f65040e 0x268c020898d12a2 0x1ffc48883b11782)) (q (w 0x1c560538ee48aa3 0x1ce63ff891112c6 0x1d8e3668b131545 0x6545b585ab05ed) (w 0x24a447b820909c6 0x26341ff8405127e 0xec45e089a30a86 0x1ffc48880410ac6))) (q (q (w 0x1d8c4c0837b0a9a 0x24441d88cd70f96 0x153c2a185510ffe 0x26342a9837b0ac6) (w 0x153445386a50082 0x2634104893e85ef 0x135c7a845518082 0x27f413a87d306a6)) (q (w 0x23dc5b58a3308e6 0x2ad43bd8f631ece 0x26540f28737137a 0xec45e089a311aa) (w 0x1044c6893f0aa2 0x1ce2239c7ff1222 0x229c2a6847305ee 0x153c2ab85530d4a))))) (q (q (q (q (w 0x1042b18543131a 0x126432742f786f6 0x135c3df87ef0b66 0x22141128d168933) (w 0x29f424c89bd171a 0x11cc050809b0dda 0x3e446a8951132a 0x268c5b583ff1252)) (q (w 0x23dc49f82091782 0x24441d88147080a 0x11ce020898d0ffe 0x11cc4208095040d) (w 0xbdc20288f716d6 0x150c1d88bc11346 0xdec2b185570a9e 0x25444ca86a50aa6))) (q (q (w 0x1044c687ff1222 0x2f52103c8a70a9a 0xbde36886cd0bf2 0x25ca1bdc0a7096d) (w 0x13840694473840e 0x154654a87f28933 0x7922b1c18303c5 0x17e604a825984b2)) (q (w 0x1ce6004800f029d 0x76a3b1c407114d 0x15d421981650952 0x1e6674f8a2a8953) (w 0x3e40c7853b1301 0x1f2e13882e88a77 0x1f664fe8f4102b1 0x164164801b04f9)))) (q (q (q (w 0x34406981e301fe 0x6e1a9809503ca 0x18401282711a21 0x78c17682eb01fe) (w 0xd4c39d876103ca 0x1bb409d897284fb 0x23544a889950dea 0x27ae1ed8f688593)) (q (w 0x2a5649f87ff1222 0x244414e8e851339 0x3da47b388f70ffe 0xe9443182e91352) (w 0x1ffc48883a304e2 0x105c3b08f6711ee 0x1bb2589c93f13a6 0xb2437a8ba30a76))) (q (q (w 0x258c27a8a951626 0x23c05080a70136 0xd4c00d884104fa 0x25444ca8417082a) (w 0x3d9c47b893f11aa 0x1f2438d873b13a6 0x6e020898d0b6a 0xc0451785ed1c05)) (q (w 0x3d9c47b83091082 0x112c02242c9927e 0xe7c209835902ba 0x1c1464f871f0286) (w 0x9c03186ed000e 0x12d40f180ff1a6a 0x258c0538a2b06f6 0x6c18483050592)))))) (q (q (q (q (q (w 0x274c39d87251516 0x26542da87c90f7e 0x26343ff88d512a2 0x3d9c47b893f0082) (w 0x24441ec8f688037 0xbba013c93f0ffe 0x29c37b806104b6 0x1cec51580ff0ec2)) (q (w 0xef47b440458e92 0x327c022802505de 0x26542098027199a 0x1ffc48888d512a2) (w 0x1d8449f8305014e 0x3d9c47b873b1456 0x38ec35a402792c6 0x19742808c40808b))) (q (q (w 0x25444ca80451356 0x11649f8041131a 0xea409883951ed1 0x1e3c3b5851f008a) (w 0x333464f86fb0e7a 0x244446a8951132a 0xc0c18283010ffe 0x24fc2068f6711ee)) (q (w 0xe8422d89a8808b 0x1cec5158027008a 0x23dc75a84c7127e 0x258c26484cd1ece) (w 0xc04020898d0036 0x116180845a804f 0x147c6a7878f1c5d 0x18ec31c84330be2)))) (q (q (q (w 0x57632e85010cbe 0x1144d48c791356 0x265401387c90b62 0x23dc49f88d512a2) (w 0x133475a84c71ece 0x263400d89630992 0x572013c3010082 0x24fc46a8951132a)) (q (w 0x1161808f6711ee 0x1f5c1d086870bd1 0x26ac71d8e370df6 0x25444ca89a9008a) (w 0x1924020898d11aa 0x3d9c47b8303060a 0x1162d8845b127e 0x1dfc3c188091492))) (q (q (w 0x133475a84c7004e 0x263400d89630992 0x112013c3010082 0x1cd44de88090f7e) (w 0x131c180802703c6 0x3d9c47b80a71d6a 0x6c4b184c9099a 0xfaa013c041131a)) (q (w 0x1bec3e885a3115a 0xd4c3698041131a 0x105c20a827d0fca 0x23547b388f7127e) (w 0x26a2022c99512a2 0xe946a7886314ae 0x57649f826d0746 0x10540ae89eb0089))))) (q (q (q (q (w 0x24fc3ff8911082e 0x1167b388f7014e 0x1e442d185910335 0x18400386f90e4e) (w 0xbac50c80ff004a 0x277c51581e305da 0x2674022877b137a 0x2654316863b0c72)) (q (w 0x1044c688d512a2 0x18647b388f7014e 0x9403086f8808b 0x78c17682eb01fe) (w 0x29c4de89df1456 0x66e65a8f6882bb 0x26ac71d815d0ef6 0x23544a88995008a))) (q (q (w 0x23dc49f87ff1222 0x258c26484cd1ece 0x9c020898d0036 0x1ffc0cd8910808b) (w 0xf5c37389ab127e 0x1a720cdc93f082a 0x38ec28f89ab115e 0x66c3bd815d0f22)) (q (w 0x23544a88995008a 0x13347b388f7098e 0x263400d89630992 0x105a022c0270082) (w 0x2d543e489d304fa 0x29c01380450b62 0x23544a8899512c6 0x23dc49f8041131a)))) (q (q (q (w 0x172470e40279ece 0x32d44d5862d0c72 0x2f0429b83ff1252 0x1ffc48888af1cb2) (w 0x28bc49f84170726 0x229c013801b098e 0x17245ef8d4e808b 0x17b4316863b1976)) (q (w 0xebc6a7415d915e 0x1b643418e590756 0x26ac1ff892907be 0x116c0ae861905b6) (w 0x1df44098a2f115e 0x24fc3ff8911008a 0xb24453801b098e 0x6e23988a7004e))) (q (q (w 0x9842f883ad18d5 0x11634b8bfa804f 0x57645782db08b5 0x14dc3e48c951cb1) (w 0x66e26388f10b6a 0x1ffc48884070035 0xa7465a89ae8037 0x244420382068593)) (q (w 0x3da2103c9730ffe 0x1bec21387eb0592 0x9fc1658e4b1ea2 0x105c20a864f06a6) (w 0x1f0c4e98761156a 0x265443685b50f92 0x26343ff891111aa 0x268c5b5893f0082)))))))) (q (q (q (q (q (q (w 0xb267b388f70036 0x201413fc27f18bd 0x23544ef877b082e 0x6c4d18b6b127e) (w 0x317a1bdcf6711ee 0x18646a7864d04da 0x235437286e70d32 0x26a47b388f716d6)) (q (w 0xba413a88048743 0x33044ce829d1c96 0x1ffc46a89950742 0x24a47b388f716d6) (w 0x263416484dd06f6 0xf5c00d89a30082 0x26ac1ec83db154e 0x24fc25c892907be))) (q (q (w 0xe863e58e4a86f7 0x10cc1308d391989 0x1a6434b86331a9e 0x267466086e50dce) (w 0x1d8420b83a1053a 0x26541bd87f913a6 0x2dac3ff891111aa 0x13444b18f6711ee)) (q (w 0x268c020898d0592 0xf6c55383d70036 0x24a41ef89ab07b2 0xdee4d4893f0972) (w 0x18542c8847f1301 0x26744a886d30c52 0x11fc30a43a58c32 0xe944d58a111302)))) (q (q (q (w 0x24fc020898d0c32 0xa5400d89a316d6 0x3d9c47b829d133a 0x32ec6608d4e874b) (w 0x284461c89ab110a 0xbb4047833f1302 0x178462f827504da 0xa744ce83a50c9a)) (q (w 0x24fc3ff891111aa 0x26a47b388f716d6 0x13444b184dd098e 0x268c020898d0592) (w 0x84466433f8036 0x3494570805b020a 0x254419f83c3077e 0x26345aa87ff11aa))) (q (q (w 0x1db44ef8b6b0082 0x382c3c08ab50ef6 0x23dc00d89a3127e 0x8465e433f9ece) (w 0x2b84721805b020a 0x16e1e183bf1a4a 0x147c2c88f011301 0x19342f587d50856)) (q (w 0x16c14e83a5133a 0x25444ca833f0486 0x135c26e87ff11aa 0x2d5416484d112c6) (w 0x277c5b58041131a 0x1e0455a877b0eda 0x6c4d1893f1c16 0x16a121cf6711ee))))) (q (q (q (q (w 0x25441218241052e 0x277c5b587ff11aa 0x24fc705877b0eda 0x3d9c47b801b1346) (w 0x1ffc488837b1ed2 0x6c3588a2e8037 0x9f420a401b840e 0x78202dc9d3082e)) (q (w 0x3ee097815901f6 0x24fc00d82090ec5 0x1ffc4888041131a 0x72c64e80ee8037) (w 0x39c0ed4041824e 0x81e252861481cf 0x3da120c0af1c71 0x21c121c1d302d6))) (q (q (w 0x1fc0cf81d284fb 0xcfe05388da8593 0x105459a83d70dd1 0x1f243e189d3156a) (w 0xdee268830b0b6a 0x2d721d2c3e91c15 0x26ea1d6c45d08ae 0x16c3fc43bd861a)) (q (w 0x109e0ff8850881b 0x3da225c4f102b9 0x227a16ec2d705ba 0x11ce41c89891c66) (w 0x19f43f483611d1d 0x17742e482850c16 0xd8672c85ed0bb2 0xb0616582c10785)))) (q (q (q (w 0x16f2165ca290739 0x12e6111839d89f2 0x16ea280c2011461 0x3d5c3d1453b8452) (w 0x17a610e85ba8b47 0x17222f5cb470cad 0x17ec5498be3198e 0x16e426384b48c2b)) (q (w 0x11a40f187370f3e 0x18ec3f486e68d0f 0x2fec34c8615117e 0x372c31c8e1c8d3b) (w 0x1a74478815d115e 0x2fec02286150d32 0x2a4c3298d70808b 0x3afc6fb891e8c2b))) (q (q (w 0x1a764748ad48d33 0x1ad6307849f1829 0x1762099c2010265 0x193a374cbf708aa) (w 0x8045b3471f862e 0x1d8e0fd88768e4f 0x8a3e5c54703c1 0x100c44d47d18802)) (q (w 0x226c71a81e28fd7 0x2cc02480f4900b 0xaa43f5804a9083 0x2ccc50a42a99266) (w 0x101c201802a8fd7 0x1340a68a4690c7 0x229e1da8a14910b 0x393a456c5950b61)))))) (q (q (q (q (w 0x3d40438301194a 0x131c4bb81db011a 0x32144b58ba3115a 0x6b44b4817b0a9a) (w 0xc4026824d0796 0x26f43df877b1a3e 0x218c44d812d03c2 0x12c49982a902fa)) (q (w 0x19542008328811b 0x17de2fb829308ca 0xc04263864f12e1 0x17dc07680ef0082) (w 0x72c68f804d0c32 0x105c47d8a788083 0x26f43bd80ed0602 0xaa40be889b03c2))) (q (q (w 0x10f22fbc1cb1266 0x16cc2338957098e 0x25dc2ca8b911482 0x1042fb88350dce) (w 0x1341e581ad12d2 0x347c01c8031006e 0x1cdc55a8733151e 0x4b40f089bd0f7e)) (q (w 0x58c154817d1136 0x16cc2338a9e8083 0x1b9c4bb85951722 0x1efc3998a8f0552) (w 0x11a467e443d937a 0x16544bb863312de 0x20d44ab80971482 0x129425080ef097e)))) (q (w 0x25ac0208433087a 0x49c0e581630b76 0xf2c0d68969011a 0x347c01c8031009a) (w 0x4b40f087370f3e 0x5f4431889b0096 0x20c8a70552 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,282280554095039643588122443815),(3,14794586003383372562438),(6,98967590600839),(8,1017926777564397736),(9,1117015865373171770),(10,657604719695413264),(13,1982578),(14,1188999232510689289),(17,1425454),(19,8892154899028178575505),(21,12483739734),(22,8892303535410215698614),(23,9187577560622870315190),(26,15167774855),(32,450661257319422392096886284374),(34,1139547611097399374),(37,1523798),(40,65289410679054060817121425),(42,34156139369243293977493518),(45,71946493676246668789299004826024402958),(50,309514329630138465305336471574),(52,133606434652190),(55,114363102224523),(56,8634058125577939419334),(68,896306371543924372040243961903),(69,136904298823840),(97,932356186829086879),(101,111225787599529900205940815),(102,15100747921),(103,160950038533970314825782403086),(115,63173310847861194681909393),(120,8043694749126906568850),(125,708186330525489717430808944659),(129,32340979549718945017839630),(131,133606502392010),(133,846764701413171340),(134,1139543212647907497),(143,9335137988668561154249),(153,2398346975798534291481),(155,100066162573335),(162,716156463526002742),(165,6752197464743073595422),(174,136905372598445),(179,616559730283776518244101374091),(186,936862535235281035),(187,1139544312159592629),(191,123615100178952994481725446),(192,309519165923789313519502458912),(205,41377109966849137658022013781867364384),(220,981886983952629915),(221,123709286916303),(228,1121529914053107925),(232,56825306493165181198278796),(243,10551947470165627813902),(244,1121520016837714127),(248,65288672696703320975310984),(251,86871888822305),(254,3579078221848289452046),(259,1058460825156141226),(263,85771571437601),(282,5821333838919109726230351664373774),(283,23757471843),(284,91819019944070),(285,94018043199622),(286,98416089710726),(287,124804368777350),(288,62871780292669494613074056),(289,4401797920247394928487996469682316),(290,14905419600110310195234),(291,92918531571846),(292,95117554827398),(293,99515601338502),(297,26296350451642499535708185),(299,11142189240628413808657),(300,14508844018487257410486286),(301,1324087979945549830),(303,136904365695145),(309,819750800968704134),(311,747786512751789650465547075598),(317,34156139337730741036646417),(318,4401797929012697430016864908681361),(319,36271648728984866989113378),(337,1121529911972421813),(338,10994736881380184383498),(339,71333560175304735186067596),(340,704545),(346,837765199746654346),(347,1053937981860438154),(348,1053944579064422538),(352,1414190210337841178),(354,212523165492200682788326650029407069528578917757329434),(356,5903674262249404506251),(357,136351656902713),(364,136902688039065),(366,7674696810111240904840),(371,1059696320886729280101571313679),(377,123314123327853821684154434),(379,9187564034978970435768),(387,963137300016940955029874106391),(392,1094498968896159890),(404,131953275027600),(405,2744635),(406,117570471175457090184601610),(408,16643702839),(409,14698102859),(410,9187410890596977344598),(411,11289920813158069854226),(414,136905372737696),(415,23879015370789649801011226),(417,1094477525801844870),(418,837769598330101906),(419,1089973376486105234),(422,5801279234161443803774831741747232),(426,6715331001493094449206),(429,517249969341432039186687935647780430217282),(431,1032515439619671655611281924127),(432,626472924513770033903031697606),(433,139103321948320),(439,1121523863249158325),(445,5132053778618777351656581466808352),(448,8006846298075407032460),(450,86441553765684210439553055),(458,117570471193471488694116358),(461,132506251952273),(462,123709286514833),(464,50180385222982426264936842372453842978),(466,96718677764131256539545629),(470,1058466323519627465),(478,11142342353119804121105),(486,851278747542053002),(489,2434178864865468816020628893401122),(496,13577366650333239771184),(501,2515266397298923014271456770277404),(502,6973711527561804357718),(518,61312669709967341806068548343781646350),(519,9298276025712023183453),(520,1441249191900184632),(531,684582329947250705),(532,851282596369686674),(533,14499591248083033849922),(540,10962522408212892592038465779626861628013003661337),(543,1013423729169260689),(547,34155991763780352463994912),(549,1121528813467590829),(557,136905372598448),(566,24181431311140196295327758),(567,15052948530999511834634),(568,12175328513094859710491),(569,38884462527692584542482336373040078880),(585,1094498968963309715),(586,11584825526706189361181),(587,871610736541905742518072639502),(588,673473537104535523494402834440),(596,4807485738795093775242829044572308),(599,123709353738286),(601,1013428677307007121),(604,123709286506641),(625,29319845736439718850330655),(631,116562259992721),(636,123709286916241),(638,1058459725644046478),(639,1139544861982433437),(640,86441406191734919298015257),(646,297138556531216312811907350562),(647,2028466291749516060052333485178886),(648,12470512451469814947858),(657,1121520016502128824),(661,130567567578587403869487118),(669,123709554925713),(670,9002984002601855721625),(672,29319661219454985995280398),(674,1121530462130856089),(680,10588940058398791647246),(682,708174244883314844925967597600),(684,136354475475033),(686,123314123386405014953541657),(688,1103483625746530456),(689,10551803340134145040398),(694,123709622419609),(706,34155991763778151360233489),(710,1013428677374058641),(711,1058466323049865370),(721,12359674331350228451345),(723,2028478672963555933725056765018140),(724,86445796548331516547252241),(726,1121529913046376658),(727,132506251944081),(731,2535581007247682056356713288040480),(738,282280554095039643588122443794),(740,16242262243),(741,981871590654828571),(753,123708950945937),(754,1139544312159584342),(756,123709554942109),(757,1085497268139466964),(764,14508844018487257410486289),(767,616556707968925693210687561744),(773,139104933011644),(777,8670987641972487217325),(778,76473745663681217756274876),(784,6973711533059362496566),(787,277331515939597768003812868140),(788,307042076882487431396084695084),(789,16644685902),(795,1117024664621293736),(798,1121528812594897041),(802,1135037413930442924),(805,1121529914053107921),(816,12322825909438941618190),(818,16644177936),(821,136351522848936),(822,132505044066449),(826,9187573052623585460403),(831,8966135550450710536373),(834,19940793260981850029514220887196844084),(835,4564076983260720467581598351704078),(836,13724918087124272185396),(844,86446239720617418101612566),(845,1139545409590984885),(846,40546382724782094168732315915011751965),(847,9298280542513911234771),(855,1837534626315943990),(858,8707921672962785812686),(859,14206428078128464511811598),(861,911220587444230069240163860512),(862,36574175444396339576037408),(867,131957033476281),(884,127558517137614),(886,14351864145614343323654),(887,37783101309053563100954672),(888,14499438098204019736582),(889,14508844000472858901004305),(890,14315123789751604543522),(891,14942159955973048975366),(892,15089733908562725388294),(893,15089887040847405711394),(894,3023169),(895,3514655),(896,3547451),(897,24181431311140196295327761),(900,2203913),(902,72845455256526777952116878),(903,3318029),(904,3350797),(906,100610615795727),(907,3481873),(908,3514641),(909,3547409),(911,13577312604387119996945),(913,3449113),(914,3547417),(915,10551929459065653248025),(917,3416349),(918,86742825904327642453377050),(919,3547421),(920,1441249191900184608),(924,86871620378763),(925,3547423),(926,14499591230488700059682),(927,14647165183078376472610),(928,14794739135668052885538),(929,1765477032278016054),(930,827030387648830269847115128846),(931,1139547611231617208),(932,3186983),(935,3350823),(936,19647258430245742634549270),(937,3219755),(939,2974049),(940,19647258394225192422604814),(942,3481903),(944,3547439),(945,7600761162795520892959),(947,36272091640008663909163026),(948,14020088509750865256508),(950,3383611),(951,123709554942103),(954,2398346971400487747601),(955,133606435037354),(956,80273610948675),(962,34155991687204313848217632),(963,9335174031211086119112),(964,111234162421339913628229664),(965,3219811),(966,14647165200672710262850),(967,14942313105852063088706),(968,15052993570294320398402),(969,470970237928200221631537325737655631298570),(970,3219787),(972,279803768576604364068803043350),(973,139104597008541),(975,3481935),(976,3514703),(978,9298253519816232632522),(980,1121524412534620214),(981,3383639),(982,3449175),(984,12802603372845937917984),(985,27808651527885493341773846),(987,3514715),(989,127558516924591),(990,80273610948709),(994,3023201),(995,711649014735487006),(997,10551929468961325047834),(998,1080944184179867760),(1000,1531950),(1001,36271648783038509220282407),(1004,2292130182306663800595177550299156),(1005,34156139382775536758947882),(1006,2973999),(1008,3481963),(1011,111526358554691710335696904),(1012,136905372442797),(1013,123709622419638),(1014,1116972981198831736),(1017,12322934001327489499150),(1018,1053922586415644778),(1022,297140974714950986839901093940),(1023,1982519),(1024,3579064710499651502097),(1025,76171182131347190535807180),(1026,86444025922138906705526810),(1027,11585118278274758623261),(1028,3449209),(1029,37783211994004011390222362),(1030,98968060395688),(1031,2312442300053332916468614301057042),(1033,3416445),(1034,11806208973589243494429),(1035,136905573605529),(1036,1017913583022178409),(1038,3383659),(1043,1121528812259319953),(1056,62870636662092568835793031),(1061,9298244509318241714379),(1073,1302614),(1078,34155991763778153507848224),(1090,6752269527285920596103),(1094,18136064199188913963876366),(1095,15101263953),(1107,101717040767129),(1110,12987070831177367224352),(1111,136905372827856),(1113,819735405792378934),(1115,837749804301860922),(1117,80273610948672),(1118,34156139261156903793066016),(1119,927840490828922958),(1121,98967590600790),(1123,707150362641645626),(1125,1008886590141939808),(1127,14698561611),(1129,133605831123122),(1131,616566981956874076480680198176),(1135,1134987379708313724),(1137,113812742193227),(1142,4612095886679368613917),(1143,9150679567226556186822),(1144,132505379938511),(1145,139104932561077),(1146,1117024664151597254),(1149,136903694557337),(1166,1008893188419747873),(1240,9335137983170197438608),(1241,95667176218673),(1242,12322934001327489499206),(1243,119311240405196),(1244,113813011112078),(1246,3383583),(1247,2629919),(1248,1121529914053034165),(1249,19647110820264355939172374),(1250,10588994084000791658528),(1251,1292568831210160160),(1252,10551947470165694996502),(1253,5801383230797183359292692140400662),(1254,6420237140058287759494),(1255,76171514199766512648708300),(1256,954873082702602381),(1257,3547457),(1258,1085495067505270953),(1259,1292568830941724704),(1260,11806425149669892161553),(1261,8264979067335235330075),(1262,133606435258566),(1263,3383599),(1264,12986944725439260139551),(1265,13023838195441448722446),(1266,279803768724178316658479456278),(1267,1589803657770385434),(1268,9039990091185789468845),(1270,2629935),(1271,129207314825423),(1272,116009685147786),(1273,119311240405195),(1274,977397681265098894),(1275,55616380669045303061651592),(1276,136355146186839),(1277,71635164107590728847581198),(1278,11806425149669892284448),(1279,8855419025868775497821),(1280,7600878300365559554063),(1281,1080949679992578107),(1282,16644964464),(1283,16644833376),(1284,16643711040),(1285,10551947470165694996494),(1286,86441775180659589822799886),(1287,16644980918),(1289,16644489303),(1290,2031798),(1291,120410080403595),(1292,11142315338119512449038),(1293,2312459641490674747247342876098591),(1294,1008893187613794337),(1295,11806479192865622130736),(1296,1135043461982617785),(1297,16616688732437931716369072554770653190),(1298,14508844018487257410519054),(1299,279794095989347739926937198606),(1301,10551893420373096783894),(1302,309504657079788838461712367642),(1303,2031858),(1304,86441406191725022686732313),(1305,14508844000472858901004302),(1306,123709756276890),(1307,1139547611231568050),(1308,19647258394216945615552526),(1309,37782916796570231252451357),(1310,75264598474127205673124014),(1311,80273610948694),(1313,1491008),(1314,16912924796),(1316,3514721),(1317,76473745663681217957617864),(1318,1445708812874547232),(1319,29319845686888028321480733),(1320,98967590625448),(1321,29319698112943135964528654),(1322,24181431311148993462222862),(1324,3121473),(1325,9335174030106943537182),(1326,309519165923766794971609792538),(1327,3383643),(1328,29319845736440270149992480),(1329,309514329630174497402769506336),(1330,3416379),(1331,2580767),(1332,14631223386),(1333,123708951339168),(1334,123708950970521),(1335,10604142622),(1336,120410416455834),(1337,9335174031210079535316),(1338,16913465468),(1339,12215107614),(1340,136351656362041),(1341,2892119),(1342,14315123807345938333762),(1343,16644522042),(1344,16644292638),(1345,123709622239385),(1346,1982528),(1347,1139547611231699122),(1348,133606502391978),(1349,3383631),(1350,3579082724901046706193),(1351,3416411),(1352,8707921672962383143112),(1353,1139547611231748312),(1355,129203220398110),(1356,136904834941014),(1357,1139543210634641553),(1358,1085481321932071047),(1360,62871780463815627174445190),(1361,120410617798795),(1362,1134992872366907451),(1364,76473450479738995181469900),(1365,19647110820264355939139598),(1366,4612122915974116999197),(1367,132505111175335),(1368,132505715417264),(1369,72543814295617704243101838),(1370,3481969),(1371,136904365957321),(1372,1135030266030686301),(1373,129206173802669),(1374,8855504623404659998901),(1375,1080987070167130256),(1376,114363101986951),(1377,94905289007684416478355482),(1378,11806208971939372072977),(1379,9335110971468507898056),(1380,70730204160228680669446282),(1381,8634058125027579117706),(1382,136351858475181),(1383,833263249520951440),(1384,124829671031053787297439786),(1385,133605360902291),(1387,19647258443769185967489047),(1388,16617114724944771795730637837180223498),(1389,2028404384168011861222355525255174),(1390,2170465435547780508135207559380998),(1391,11142315338119445266446),(1392,19647258394225192691040270),(1393,309504657042845805770052993038),(1394,936862532081139847),(1395,1139543211104600252),(1396,1099011914909565140),(1397,86742825881803045703131150),(1398,1441255788969918496),(1399,8560307163784455504039),(1400,1445688469694529562),(1401,9150639005139001606187),(1402,9187573055923731234990),(1403,3121467),(1404,129207784136843),(1405,129207784259693),(1406,1058466322848465038),(1407,8634058125027780444298),(1408,927784408285929501),(1409,1139543212648317098),(1410,139104597450987),(1411,927828394320977935),(1412,133605361148051),(1413,32644945066126123295170586),(1414,16980476085),(1415,1318492812150523987874067647701006),(1416,3416427),(1418,1445717610041507888),(1419,20771479611373918284407259527203119136),(1420,132506252411087),(1421,127557241716871),(1422,23878683284360327426474001),(1423,1292595222710714416),(1424,1080959577744744497),(1425,1080943079768596527),(1426,14020088508102268911676),(1427,106390084321065885076029457),(1428,114363102470286),(1429,13577366650333239574576),(1430,702630265642000443),(1431,936862535503962271),(1432,134704738697416),(1433,136904298930380),(1434,111225344855148633803726895),(1435,837728358858350635),(1436,91281500151093737711550502),(1437,9298140877039728304144),(1438,5050854819189338533401534304747552),(1440,136903694032953),(1441,1058466322848374941),(1442,1135043461982617789),(1443,132506252378321),(1444,128107333427404),(1445,136905573728361),(1446,15101141152),(1447,9298140884736309698590),(1448,13577366650333239771216),(1449,119310837670022),(1450,29319845722916825407553568),(1451,12987016787981636993041),(1452,1099011914909311159),(1453,133605361361050),(1455,136905573990569),(1456,6715263390866586460175),(1457,6715398548333900587023),(1458,4612122915974116933661),(1459,10551929440923711389721),(1460,8633895950355312517174),(1462,309504657042854804172140847118),(1463,14027399334),(1464,134156727967954),(1465,1292566082363932698),(1466,119861331779735),(1467,16980541613),(1468,1053962723422486732),(1469,11806479192865420607517),(1470,8855450584058294812829),(1471,13356005721448725102666),(1472,12986944727638752886807),(1473,1139543212648243404),(1474,8892375597952793968813),(1475,1292586425275514912),(1476,29319698112917294823981070),(1477,133055605498061),(1478,10551803340134145040406),(1479,1121531012557775031),(1480,12765709902292852490266),(1481,62871780463815627778539664),(1482,114363102093451),(1483,29319845736440270149648410),(1484,9298239962829606625341),(1485,76171071410338254386724999),(1486,1139539913509396685),(1487,34156139369260888915304480),(1488,1058466323519676623),(1489,29319698112917294823981078),(1490,13577312604388730871887),(1491,9298244509318241714380),(1492,132506319249577),(1493,114857140170669537115316284),(1494,9335174029561348923596),(1495,7343049349592778218679346689310730),(1496,14697455643),(1497,13355924648406880313355),(1498,9335174032310597722319),(1499,127557241856135),(1500,8966176068551625236614),(1501,1630427866926506058),(1502,8855419025868774957083),(1503,136354073067610),(1504,136905372663992),(1505,113812741693515),(1506,114363102478471),(1507,11585118260681968443421),(1508,1292583126337929242),(1509,1058462474557808840),(1510,1085491219147604103),(1511,1013428677642551441),(1512,8670987639222433071242),(1513,10551893412126692425745),(1515,1121528812863414441),(1516,12483739706),(1517,1139547611231772854),(1518,309514329630138468605683433504),(1519,136904365760681),(1520,1139544862251368652),(1521,136904366031017),(1522,1121529913046130869),(1523,133606435012778),(1524,8043708269824413597895),(1525,1121530463943221433),(1526,130306356682952),(1527,1139547611231355049),(1528,851282596570955932),(1529,136905573720233),(1530,1094503917638238408),(1531,127558517113032),(1532,124258706907271),(1533,136905574195416),(1534,14020088505352482938909),(1535,139104933011692),(1536,94904624852840169098043423),(1537,1121528813534691528),(1538,129207314825421),(1539,12765709898993713274909),(1540,1121529911972389045),(1541,75263897389753368799813815),(1542,124258706972807),(1543,70427935388440226800336913),(1544,76171514199766513588027566),(1545,1121530461929537689),(1546,8707921672962785788108),(1547,139104530301141),(1548,9187523508080217538713),(1549,96718234826095207838384153),(1550,8296213655892576140887563882840074),(1551,123617277192009961460531234),(1552,139104396075189),(1553,4612172457219889520669),(1554,1121529914053034197),(1555,309519165813032273038830600224),(1556,15680295474736128606282),(1557,139104395567261),(1558,127556637876393),(1559,123709018054801),(1560,123708816728209),(1561,1053937981860438159),(1562,616559428347343398083389521968),(1563,64080005226082965445083276),(1564,29319808829428677921341469),(1565,139104597450957),(1566,819684821210177553),(1567,1121529912375042229),(1568,1139543212782420168),(1569,9335174029561348849864),(1570,130306826453197),(1571,8043708243427744768027),(1572,14020088509751939129436),(1573,16644276252),(1574,819740897712545809),(1575,1072082975572320985181528924174),(1576,9298276039463636992210),(1577,1139544311555596466),(1578,1139544311555612853),(1579,309519165923712737481087778833),(1580,1085496717980950733),(1581,827043686533867342118183862342),(1582,62871706699349633019265160),(1583,36271648728982117673140258),(1584,16980541501),(1585,37783211944481459865616416),(1586,1058470171206344843),(1587,1657454970637525040),(1588,1085496717980852429),(1590,14020088496554242351149),(1591,11584825526706659303450),(1592,123615100291544634567647238),(1593,11806479192865420779552),(1594,15168250022),(1595,29319845686869884500394006),(1597,63475173277808086433841299),(1598,133055605539018),(1599,29319808824921777947009053),(1600,132506252378272),(1601,94909679945351480543248443),(1603,123709555376335),(1604,1135039612953690313),(1605,10588913033502559690766),(1606,114859759342597481028821024),(1607,1441253589946695712),(1608,616566981956874075930924376096),(1609,1044959370579132584),(1611,1121523865732448430),(1612,8634058098081557733406),(1613,123616834470152191827386402),(1614,132505379938449),(1615,117269494144196338226946082),(1616,10551929453568162258958),(1617,127558517203150),(1618,136903761952921),(1619,240186967199489069562191888409),(1620,52174511276858908223245567086349860904),(1621,9298280542513911234761),(1622,9187564045425740357849),(1623,5050857319854130620912082506334344),(1624,11806479192865622130720),(1625,37781330205425513064038426),(1626,11806479192865622065184),(1627,1121528813534781646),(1628,1121528813534773422),(1629,1139547610493149365),(1631,122407096840658888262115334),(1633,707149813825765437),(1634,136903694672041),(1636,65288746528717261354746001),(1637,11806208973589042167833),(1639,819754099772031030),(1640,119310837670039),(1641,133606435135689),(1642,122406174417886809864421391),(1643,932345738448478343),(1644,819708462119526425),(1645,133605831155925),(1646,309514329630138468605683425297),(1647,133606435135701),(1648,616566981956874076480680189984),(1649,932356186829086859),(1650,1135039612953764041),(1651,119861331779730),(1652,16980025523),(1653,14698496147),(1654,127558516859049),(1655,123708950970513),(1656,16979992749),(1657,123155906691105),(1658,1094503916631605452),(1659,601707171482019217629267410998),(1660,1121529913046163637),(1661,6369300612288459218998474782474287),(1663,116562125750471),(1664,986404880519848090),(1665,1441255788969852960),(1666,8855148809893817745441),(1667,4868357726708106529163214493966366),(1668,1085481323207401670),(1669,19647258443765338347929626),(1670,98416425255046),(1671,8966135548799832473746),(1673,1017922379652120710),(1676,950361788171845811),(1677,32644945066125572801159182),(1678,119310502117542),(1679,842259452384034902),(1680,936862535705018509),(1681,12765583798204147130397),(1682,19647258394225192691089440),(1683,1630414672719790122),(1684,139104530112700),(1685,96718677547955175890878481),(1686,120410080534685),(1687,100065759912075),(1688,1094495119666118810),(1689,136905372745894),(1690,10551929462364255281166),(1691,114363102126215),(1692,119310904795302),(1693,5903611203607747166289),(1694,13578425000094364835885),(1695,139104597401805),(1696,129207784546474),(1697,1121529913650045097),(1698,12987016787981636984849),(1699,8855274911783164182555),(1700,12987070831177165439005),(1701,927828388952268815),(1702,1085496717980573866),(1704,837768498281513018),(1705,8855364996965891448886),(1706,98967590600768),(1707,9298244509318241452204),(1708,6936754982421794078865),(1709,9298240006262598221958),(1710,133606434980006),(1711,133606435258534),(1712,8855491084563197567006),(1713,1085495068646342832),(1714,13289005225),(1715,27381350499),(1716,11584848044703789326362),(1717,100949475383920686996774982),(1718,12322906976431257542670),(1719,1058470171944501387),(1720,1139547611231781052),(1721,9187582064221826457807),(1722,2957607),(1723,1085496717980590253),(1724,120410080518283),(1725,129207314391179),(1726,1008923428546789520),(1727,12987016787981905813536),(1728,1094498969366208720),(1729,8892141388778314014750),(1730,1135039612953829577),(1731,12765628834750780792858),(1732,136905372827824),(1733,7490215850328657715346),(1734,1139547610761617589),(1735,11585037196439035723823),(1736,132506252411092),(1737,139104596959389),(1738,155186539079191546771280519075977541050402),(1739,13356510121307851415599),(1740,136349240868998),(1741,13355929156955920621615),(1742,100065357152390),(1743,819735405792378967),(1744,12987016787981637378080),(1745,134702188298408),(1746,139102785249468),(1747,837770147481854090),(1748,8043735295270669844679),(1749,9298276039463032750258),(1750,123159866613912),(1751,837756402579759239),(1752,8892375602350840471697),(1753,981886983952621703),(1754,981899631557959818),(1755,1012654900665982928595003260938),(1756,13356005721448725102634),(1757,1117024664151195814),(1758,8707921672960638042284),(1759,5111761465191399221044627149946906),(1760,9298240006267967209642),(1761,1116991675178483832),(1762,13355924648408021327914),(1763,9298244509318241714317),(1764,819742003734659215),(1765,124806650757288),(1766,98967590600871),(1768,120410080764061),(1769,13023964328121953026096),(1770,7563885732483294199953),(1771,75263934283211826116313222),(1772,9334831712004035788945),(1773,8855148803289835233310),(1774,1017926777765699718),(1775,86869069873182),(1776,1121521114201645228),(1777,76473524289237686672826575),(1778,264946673867810079443064709137),(1779,981870484633411611),(1780,9187564040474582171816),(1781,1139547611231748280),(1782,8265123242997524987979),(1784,83566574952471),(1785,8633913996085943459883),(1786,711654509138894875),(1788,837756402310529047),(1789,100065758928919),(1790,225322920576877649162462814222),(1791,9334867740801054752921),(1792,37782510941182860168790047),(1793,1085495067438088337),(1794,139104933011517),(1795,12322780866295170981919),(1796,1139544311555645621),(1797,11806425149670160719904),(1798,11806208974138932191257),(1799,138554573168781),(1800,1621361843598065703),(1801,8265069139324829949967),(1802,23878056036510077672480790),(1803,262473514905463726972644950026),(1804,129206173704365),(1805,2398328957001978265617),(1807,136904298463385),(1808,34155069282441135797829663),(1809,131951059410991),(1810,1080965627274182828),(1811,109412398870107956040917039),(1812,16644784218),(1813,195614173281016867888986054670),(1814,166029410197518),(1816,86441553675605619815735313),(1818,711647911733485583),(1819,122408351372412926619615298),(1821,123315045737123898500644930),(1822,1058470171944280203),(1823,783688463341330481),(1824,9187491979034602627275),(1826,114363102011527),(1827,123155906789409),(1828,1085466478122246230),(1829,50180385215554181418736295569766285346),(1830,1022417731935420554),(1832,1121529912375025817),(1833,16107044919),(1834,6641584557594231545942),(1835,1058466322915647623),(1836,136905574195384),(1837,16107618416),(1838,1121530462734844057),(1839,1013430323218956441),(1840,139104396075196),(1841,8855491110951476633678),(1842,65289853400915678606860424),(1843,124257096294505),(1844,123705595469969),(1845,1139514620849135674),(1846,75263491412736369298186390),(1847,9187564045424398033101),(1848,9298244509318241558704),(1849,9298212975316300472413),(1850,623978908407807981102010941588),(1851,1121529914052772021),(1852,71635238106271946609098888),(1853,1121529913448792245),(1854,9187573050975391776947),(1855,132504641462417),(1856,981870487184056384),(1857,1139547611097333965),(1859,128105185681579),(1860,8966135553197476249768),(1861,5801348568476083368658189708288032),(1862,7600896314764337471503),(1863,1094494568299462824),(1864,747786513489713412628992614414),(1865,8855491099955487432747),(1866,86871619936289),(1867,83569393541151),(1868,837753100084658209),(1869,136355549462640),(1870,1116976276310319127),(1872,1139547611097473229),(1873,133606435012781),(1874,9298239962829606887517),(1875,1134990677303369817),(1876,940910601039015841510602686524),(1877,9335174031206992150696),(1878,76473450479738993235148974),(1879,75264524430413293931511944),(1880,9298140900131283918875),(1881,708167595791243854139286085654),(1883,9298212957725321977899),(1884,720662262378037309),(1885,1058470170803527819),(1886,34155991763778151293124625),(1888,124257096310953),(1889,8670987639219748421766),(1890,1080947480969617497),(1891,8855139796093801996316),(1892,837753100084912186),(1893,9335147007963584700620),(1894,130304208887976),(1895,9298240005718076661856),(1897,8301994203254759858316),(1898,129207314800787),(1899,132506251952281),(1900,71032730817082911062605962),(1901,711654509541597217),(1902,1008919576832491553),(1903,5829828728713110102049),(1904,6369290704535133481679323430084634),(1905,74962367019223544285446278),(1906,1499182),(1907,133605830647955),(1908,119311173255368),(1909,7600743148397011410975),(1910,120410416308363),(1911,1053962723422486667),(1912,120410483581067),(1913,13577312604388730609711),(1914,986403780941152395),(1915,9335147004664445804751),(1916,309519165923708233881460408337),(1917,1094503367010066638),(1918,114852565058373786924490781),(1919,940910601039015814022812057665),(1921,123709554942105),(1922,70730204160229230425260170),(1923,1661864000654606384),(1924,30908242657111673064529238687224348704),(1925,1058470171273437386),(1926,264946674421302480245042307086),(1927,711654512695713825),(1928,12765561280206010277919),(1929,1053965468711075873),(1930,1008926173902356513),(1931,8855256894083166642233),(1932,309517351981630540618521722909),(1933,309517351981630540618521763869),(1934,11806749441829015871520),(1935,97022716900882642953830431),(1936,710651029405472784137509625887),(1937,9187577560621595115719),(1938,71335294236807155785498762),(1939,8855419053355559501905),(1940,109412398870107956041179215),(1941,195614173428586314130256011281),(1942,960678044181140015910979174434),(1943,11806425149670160793647),(1944,15237497052474294886447),(1945,309519165923766780676683456544),(1946,8892168412026620747834),(1947,1022419930287661190),(1948,91281500151110780208930858),(1949,10551893430268634284049),(1950,6125797787819870336855373083172906),(1953,75264598406563865749192872),(1954,9150593953745940783137),(1955,8264961087019841667105),(1956,10588940040805330313248),(1957,596758131924656327539518218446),(1958,10551893412126692392977),(1961,10551749296938616537105),(1962,14020088509750529499165),(1964,5903665253400882323595),(1965,279798327561780294207553060881),(1966,309512515282083774287235506190),(1967,15200680102428179562528),(1968,136904298848416),(1969,11806740428032691372064)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568061 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20d44b88a7913b1 0x25ac7348ed70ade 0x24cc154854d115a 0xbca046c7bf0ef6) (w 0x156c2af85b3183e 0x16545c8841312ea 0x25ac1c983b5115a 0x1efc04685bb02f2)) (q (w 0x1ccc4de8a8f0ef6 0xaa44a388c112da 0x9b40d6896902fa 0x1040258d1f009a) (w 0x13942d442f39266 0x39a42b685bd106a 0x10f6431889b0552 0x9141f38c6d0829))) (q (q (w 0x274c40986f7191a 0x2e443e487c100be 0x10f44b588ad0b2a 0x5e42a6808d14be) (w 0x78c0f08139114e 0x23044b6893305e6 0x218c44d82a9128e 0x9b4482801702fa)) (q (w 0x25a40208d1f009a 0x3da179c04b035a 0x2cd426389711c92 0x25ac475895713c2) (w 0x226c73480b3016a 0x2d5c4b8443d90c6 0x15bc652896b0c72 0x156e50a854d0552)))) (q (q (q (w 0x2ad43df843d106a 0x23c0f18737137a 0x93c0be889b0552 0x5e42a681cb1266) (w 0x229c0b886e70c32 0x25dc68f804d0082 0x12c43183cb05e6 0x156e3df855a887b)) (q (w 0x156c4de88050fa1 0x5e40be82a9106a 0x13402088a70dce 0x25dc43183cb1a3e) (w 0x2fb22adc04b05e6 0x10f42ad80ef08ba 0x5e409381cb0dce 0xbcc4bb88a702e2))) (q (q (w 0xf2c68f804d0082 0x39e446140418096 0xee2026c1250396 0x3da179c6c506d6) (w 0x230c16d863f136e 0x285216dc1250396 0xb6c0b884a90ae2 0x124372853705e6)) (q (w 0x1aac28842db9a3e 0x1b5c00385250f4e 0x1604409813900be 0x297c3e081e303c2) (w 0x2344568b97137a 0x153416d89770b2a 0x226c15489471182 0x5c0d6896902fa))))) (q (q (q (q (w 0x10448288630796 0x39a44b5804b1a3e 0x1340b940078c32 0x78c0f0808f025a) (w 0x8a09cc17d0552 0x105c18083051082 0x123c3c88c1f072e 0x16cc29084c7089a)) (q (w 0x16042bf86dd115a 0xc40b942db8b2a 0x12407b80f50396 0x123e71f8970887b) (w 0x49c0268c9d0166 0xdac72a44a98092 0x1b94254817b03b6 0x24cc0248301087a))) (q (q (w 0x5ec018804c8953 0x12a420b839302f2 0x1dec3df82db12ee 0x1ccc4de8a8f1026) (w 0x25b430c80070272 0x226c15489471182 0xf2c0d6896902fa 0x124020890510c6)) (q (w 0x39a44b5804b1a3e 0x34ec63b40079266 0x34ea026c12d0062 0x29240f185b3011e) (w 0x105c3bd8783137a 0x165402681790726 0xaa40e586e712ee 0x1240d6896902fa)))) (q (q (q (w 0x4b44e1404d9a3e 0x1340bd81730726 0x347c024817d0552 0x25dc52488ac809b) (w 0xbcc20b86e30f06 0x153449982a90726 0xb6e37389768273 0x4b40f089bd011a)) (q (w 0x25a40be889b0552 0x12c43183cb035a 0xe5c37a44a9800e 0x274c02f8417065a) (w 0xf940f181e11722 0x2d544de8a5f0f92 0x25dc2ca808d115a 0x49446186e70576))) (q (q (w 0x153409c84a902e2 0x251c460896d009a 0x25a40be889b0552 0x241443183cb035a) (w 0x12c68f80490082 0x1c4998e6912d6 0xa9c64e848e809b 0x4940e588c301ee)) (q (w 0xc0468f8049024e 0x4e66528a1480bf 0x23c07682a7810e 0x25dc04689bd03c6) (w 0x12a40b882f30dc6 0x25a40be889b0552 0xc0468f8049035a 0x24cc003804d00be)))))) (q (q (q (q (q (w 0x12c43183cb0082 0x31dc2ca82da811b 0x5cc21e812d098e 0x134180805f011a) (w 0x226c1548933000e 0xf2c0d6896902fa 0x347c024804110c6 0x1e734896b0096)) (q (w 0x78a020c4691519 0xfc41f6404d93ae 0x236112800680bf 0x5ea16dc0d903a5) (w 0xed4198432d914e 0x24140a9833182f2 0x894027832d0246 0x123e23289d087db))) (q (q (w 0x24141f680310661 0x4e2198c04f044a 0x13444b88e4904fa 0x16c3e485b5098e) (w 0xaa44a388c112da 0x93c734896b044a 0x9f62a6808d1266 0x15ca1f6c5f10cbd)) (q (w 0xa3c2308171024e 0x5b416d865e88c3 0x13c11284610526 0x11841da8eae88c3) (w 0x9f4180830b12e2 0xc401988eb12ae 0x13c73480b3016a 0xce047808d1266)))) (q (q (q (w 0x2ce04384fb01ed 0xcc402782250272 0x12a6153833088c3 0x274c0568e0b11d5) (w 0x48c3e483d7048e 0x131c16d89e103ae 0x11844b884a901ee 0x39a44b582250552)) (q (w 0x15340468933009e 0x2b644d83310066 0x91c230c12303a5 0x23ac13e89570482) (w 0xc0418d80d701c6 0x23c1988033015a 0x226c046804f044a 0x131c15380ee8067))) (q (q (w 0x25ac11282a90b6a 0x2b6019804f1cd2 0x29c53c8caf12ad 0x1f244e9805b13fa) (w 0x251c460896d015a 0x24cc02782250552 0x23ac18080331136 0x1b4453c40ad8636)) (q (w 0x35e49982a913fa 0x16d4263848f01dd 0xe406b87831492 0x5e4093812302a6) (w 0xa3447580ad02f6 0x894154831b0516 0xcc0278e6912d6 0xe4c2f080d6815b))))) (q (q (q (q (w 0xaa418589fd0ca2 0x58414940e39266 0x117c22a825d007a 0x49c0918433048e) (w 0x274c0718023065a 0x27843e18ab50f92 0x104a071c933098e 0x10cc53c81271d72)) (q (w 0x274c071845d194a 0x1fc04389e10f92 0x2b407a80ed098e 0x39a44b582250552) (w 0x226c0468933009e 0x29e457640ad8066 0x24cc1548ca503aa 0x4b451587d081c7))) (q (q (w 0x274c39d80e302e6 0x278409389570f92 0x3d42638c9d09ea 0x2b44b88e490166) (w 0x39a44b582250552 0xac499804f049e 0x236019889b011a 0x153402782250659)) (q (w 0x115401e40ad811a 0x1fc04382470866 0x584145828501da 0x48c093804f044a) (w 0xa4c0438b488167 0x26f451540e381da 0x13bc06b89570ef6 0x38c18d828d11d6)))) (q (q (q (w 0x5e40968153006e 0xaa464e89710166 0xcc44d804f044a 0x48c093808d0a9a) (w 0xe423240b3815a 0x21c0bc82470866 0x3bc145828d00fe 0x49c09180b301ea)) (q (w 0xcc046854d015a 0xce431804f044a 0xac019805f1ab1 0x752046c225000e) (w 0x17c04688c3024a 0x894003802b0066 0x25bc356890c800f 0x1b2c33985da8067))) (q (q (w 0x185202fc28b0506 0x17c1f68d571b4a 0xedc365405f9186 0x37a447886730ad2) (w 0xcec02f824d02ba 0x285454c897107aa 0xdba02fc02b0802 0xdfc3ac408d86ce)) (q (w 0x20d471a83090eea 0x1fa404688c30cda 0x2a644b882a907ae 0x2bac40240ad9136) (w 0x2ce15488351c6a 0x35e15181190495 0x13d45ca8e451c92 0x25c40be80b3066a))))))) (q (q (q (q (q (q (w 0x100401189330806 0xf5403782b681c7 0x13d41908e490676 0x25c40568335147a) (w 0x100c48287ff142a 0xac20080231266 0x339c2e986c88483 0x3c03b858b098a)) (q (w 0x1a3c67c82b71866 0x97620082510546 0x1a3436485310cf9 0x1bc52884ef0bea) (w 0xba213ec3cf0556 0x274c3b0841706ee 0x19342e188188527 0x1f943fc82ab8c0a))) (q (q (w 0x25c430d830b0526 0xb546b88d89148a 0x2854154824d059e 0x8c49989050ffe) (w 0xac1e482950802 0x38d41848b0e859f 0xb3c15b827d106a 0x2854154829504ba)) (q (w 0x100c44d89050ffe 0xac20080231266 0x2ffc4bb427d8066 0x170c30286190c36) (w 0x37ac4bb42cf8bb6 0x230c43c85f507d2 0xf5441a833b000e 0xde41eb88570bf2)))) (q (q (q (w 0x105c20a83930732 0x24143ff8a150552 0x8c49984031136 0x25da18dc02b0802) (w 0x230c30c861b1b1a 0xb3c2f085f50c9a 0xbac12a8e350482 0xc6c3bd89df05d2)) (q (w 0xcc20187ff142a 0xa4c3fc87e504fa 0xac49984010046 0x35c2120c2a9120a) (w 0x186430d897707e6 0x1ffc50a82ab059f 0x8c14987f90fca 0x241401589330802))) (q (q (w 0x23c2149c24d0552 0x2b402f815d184a 0x2854120829312e2 0x24cc20189050ffe) (w 0xcc01584010046 0xc242ff424184fa 0x19cc65c42938602 0x2b402f83d517f6)) (q (w 0x24143ff8a1512e2 0x100401189330806 0x105a02fc27d0056 0x17841c982cf162a) (w 0x2d7c36486cd1186 0x1c42b40ad8552 0x16c43c8c1b1c6a 0x30d43fc83e913a6))))) (q (q (q (q (w 0x186c2f086c30c9a 0x1a2c3398a45192e 0x251c460896d015a 0x100c44d8a150552) (w 0xcec20080231266 0xaae48287ff0056 0x38d442b800710f1 0x274c02d8c1b074a)) (q (w 0xaa44a388c112da 0x24cc201889b120a 0x1e01584010046 0x1b6422783e518bd) (w 0x1fe440d864d1656 0x2914136861b000e 0x1a0c360868b1926 0x1a9c3ff8a151182))) (q (q (w 0xac4998401120a 0xb3c5388ae8859f 0xa6466d8ab70866 0x1ffc1ea82ab0482) (w 0xa4c019805f04fa 0xac49984010046 0x289a155ca15120a 0x1b2c2608393011e)) (q (w 0x2cac23385e1098e 0x1f943fc8b7f0c9a 0x226c154861b000e 0x100401182930806) (w 0x2854482802b1266 0xc6e3058976859f 0xaac2e18673059e 0x241401587ff07aa)))) (q (q (q (w 0x17c13e8033142a 0x48407d8adc84fb 0x215c09b80a10fb2 0x1b2c1c983b5144e) (w 0x21e413685f50a9a 0x1a2c1fa88c3015a 0x251c4b683ef07e6 0x226c48287ff142a)) (q (w 0x1c8c3bd89bd0806 0x24cc1eb8e0b0efe 0xac20080230552 0x19ec2e182ce815b) (w 0x291430d86d90d06 0x382c3be8813015a 0x17c13e83d7078e 0x1ffc15480330482))) (q (q (w 0x24cc20080230526 0x17e50a89050056 0xf941f3844f18bd 0x1b64326864f04da) (w 0x2a446a086191d9a 0x1a3421987f91036 0x2adc4b880070d06 0x28f45228cf9005e)) (q (w 0x1a9c46085e50b8e 0x100401182930ffe 0x2854482802b1266 0x3bfc2cd8a68815b) (w 0x28fc68f81b310f2 0x2cac2638b951c8a 0x1b4c00387f91036 0x5f405980330526)))))) (q (q (q (q (q (w 0x100c49984010046 0x2b402f80e30c92 0xac48287ff142a 0x2b402f83cb0636) (w 0xac48287ff142a 0x215c4f185b4800f 0x25ac61285690a9a 0x20d42638503193a)) (q (w 0xaa4180830908b6 0x29c71089711c56 0x24cc011800712ae 0xac20184011136) (w 0x24143ff8a150552 0x1b242b086d0800f 0x17e65287468057 0x33fa056c5951afd))) (q (q (w 0x13bc26084c308ea 0x310c5d086cc8167 0x38e218842f0d2e 0x3b5a090c4e10b65) (w 0x1aa40034241844e 0xa4e356800684fb 0xaae2a785530f21 0x23fa167c5570b69)) (q (w 0xd6456d431b98ae 0x56413c80190586 0x7940ad841701f6 0x3ee09b8aaa8033) (w 0xc4c79641598596 0x9e620a8413061e 0x3442da87170f85 0x161c6c585888587)))) (q (q (q (w 0xa40b78052865b 0x1774261828501b6 0x10ec2df86d108ca 0x24f2014c56b0be6) (w 0x2052029c98b0412 0x6420940db83f6 0x5be35489708033 0x221a198cd071155)) (q (w 0x1a9419ac94103f6 0x25fc0ca892686b3 0xf2e74b893686df 0x112174c30b05d1) (w 0x1bf459a44659706 0x1b9c1688610891f 0x120c15886168953 0x138458f81e289f7))) (q (q (w 0x11fc6b74511812a 0x149624f8c5c8a43 0x1f22247c48f1c15 0x89c2de455b80b6) (w 0x436180810c8abf 0x2ca2073c0eb01cd 0x8147a940eb89de 0xc5c4e38bd28ac3)) (q (w 0x16061028f5a8ae7 0xf2a2d4ce231e71 0x3a5442d889f0402 0x1796354801a8797) (w 0x17de20a8a590ed1 0x24ca2ffc30b1655 0x8a404546158d52 0x3584326408b9862))))) (q (q (q (q (w 0x81a32ac8a51156 0x32940a74207893e 0x262c7678ef28d8b 0x3b144c546e3926e) (w 0x1c5e1f48f328dfb 0x10523d3c0cb0dc5 0x227a3ecc93d1732 0x3b467947ff969e)) (q (w 0xc2c6e9480583ea 0xc2c1f048158b66 0xf86430885f10ce 0x1956452830b0ca9) (w 0x20664c4846908d9 0x25e2020c5950081 0x21f2239c92108e6 0x26244c8895b1e36))) (q (q (w 0x20d655c892112f2 0x26f40c287cb180d 0x1a46b047cb94be 0x1df440986dd0f96) (w 0x21062cd85e50ef6 0x227c30c85650bd5 0x235c36e8bfb0bda 0x3d541f486831082)) (q (w 0x1f2c40988a9112a 0x166c352877b0efa 0x2f044f48d568bd7 0x3d8c45285ed1cb2) (w 0xc042f28a7700d2 0x3d8c4584069882a 0x39643fd874111a2 0x14bc2e886830d12)))) (q (q (q (w 0x3d5464686dd059a 0x1ca440881c7038a 0x1ab403481850f96 0x166c36986a50d52) (w 0xfa420a82770726 0x14bc1e9406996f6 0x7147aa8c8d0606 0x101439488110046)) (q (w 0x265c46c81850f96 0x1ab403488a91226 0x9dc2cd86a50d52 0x1a65bd83e9082a) (w 0x119c5ac88ed122d 0x2a2408385c7052a 0x4d4021815a87a7 0xe4c1d8854d10a2))) (q (q (w 0x186c49e8e5917f6 0x1fec3a083d31276 0x186434186890ffa 0xb3424e852f06ba) (w 0x71c0e286dd0db6 0x24bc45c89410b36 0x245a021c1851272 0x10c1f1835d87fe)) (q (w 0x1f2c39087291022 0x17ac03488ff112a 0x1a9435485e50d5a 0x145407881d88087) (w 0x171c5b88ae90a6a 0x46408781d880d3 0x160a1e9c5790a32 0x1bfc3db81e10a8e)))))))) (q (q (q (q (q (q (q (w 0x1a0419783c50ee6 0x654034868d07a6 0xab416982d1122e 0x3a8c2338895052a) (w 0x171c5f28bdf1d12 0x1ab447f86a51282 0x8a156c5e50af2 0x1eec4988435067e)) (q (w 0x10cc2f98ab713ba 0x1a448b868d032a 0x350417082df07fe 0x3a8c23382ad0c22) (w 0x171c5ef8be51d12 0x1a944a085790bca 0xab644a86ad11fe 0xcfe0ca823503c5))) (q (q (w 0xcfc04a808b105d 0x1ab435486a51282 0x1ab420288fe87a7 0x380449b83d311ca) (w 0x2254156835d1276 0x10c356887311fe 0x10042b08022855b 0xd7659387c90e76)) (q (w 0x2d8c2d983090ab5 0x57420084c70046 0x2404064835d121e 0xd762ca890b1162) (w 0x309472c8569076d 0x934128863d0d1a 0x186c3cb847087a7 0xd6c3c6857d0afe)))) (q (q (q (w 0x135c26e854f0a7e 0x206c2d985b11afe 0x1a9435487b90f92 0x1654356890b1202) (w 0x213411281d686b7 0x33541a982450746 0x100401189fd1c16 0x7840f2817d031e)) (q (w 0x243c1ad89d30e76 0xd74415808507a6 0x244c44882bb0bca 0x242c45889010d4a) (w 0xab4021886f07e2 0xd7635683ff1212 0x1bd4011830500b5 0x204c3768401191a))) (q (q (w 0x1f0403181df13a6 0x2e045308b970f92 0x4ec2a1813f0a8e 0xab4484859506ba) (w 0x22c448088910576 0x18e35683ff1216 0x16ea1aec64b02b9 0x135425b4471844e)) (q (w 0x240c0dd85bc893b 0x37ec54184708a5f 0x1f4229fc6ad1122 0x3b4c2974547814e) (w 0x10045b180850452 0x9fa1f8c3f10a8e 0x17fc2a3c64d089e 0x96c00082a50c36))))) (q (q (q (q (w 0x1cf439f874b0eaa 0x96451983e504e2 0x2ad418589fd1c16 0x7944de877b0e6e) (w 0x14fc1f887d10003 0x242c031835d121e 0x224448988b110de 0x1a9435682bb07fe)) (q (w 0x18e2f282ad0086 0x39641c983b301f5 0x4dc2a540fb8d1e 0x180c36b857b0ade) (w 0x242427b88af0c32 0x339421a88ad0866 0x1774341868d0a9a 0xa2c1418e591782))) (q (q (w 0x1f9440d80fb1d1e 0xc0402d87af0f92 0x1b4c2bc85ed1aae 0x240435289131122) (w 0x24342e1890b1162 0x3ee35685e50b8e 0x16f400082271bf5 0x17fc4848299098e)) (q (w 0x1f943fc835b1b72 0x3ec487830b00b6 0x17942e185c7121a 0x22c448086a51122) (w 0x23ea07dc6ad1216 0xf9c51c43f19506 0x24241f881370002 0x2244185805b06b6)))) (q (q (q (w 0x22c448086a51226 0x2fd21f8c6ad1216 0x30445f18cd3147a 0x3a3c2fa83f1121e) (w 0x100401180fb19f2 0x244c2f286d30af2 0x240a07dc6ad0d4a 0x8c5b180a7104e)) (q (w 0x4ec0f043f18802 0x392c1228add197e 0x1cec20a83e507ce 0x242229fc9d30ec2) (w 0x243429f835b0116 0x1a9448985e51abe 0xc2c48588b11202 0x3d22b0c6ad121e))) (q (q (w 0x17fc48484c70452 0x240429f87f906b6 0xc2c356890b1162 0x43c7078cc286b7) (w 0x234c5488d25034a 0xa54159823b0d02 0x171c6e08bb9156e 0x98c143835b0066)) (q (w 0x240c2b082550506 0x2d8c05380a10616 0xfc448784010046 0x1794369826d0bea) (w 0x23c35686a51226 0x11042188f04821f 0x6a40d28f370a32 0x69412e83d4834b)))))) (q (q (q (q (q (w 0x23c01180a71206 0x33e42e382a30676 0x43c66786210802 0x2244489886f01f6) (w 0x17942bc86a50d5a 0xab4021806307fe 0x175473d8dca80c7 0x30fa07dcde104c2)) (q (w 0xce4604839116ea 0x1b3c5ba8390821f 0x76a0d2c6710cee 0x53c041816502c6) (w 0x34840ec4083916e 0x15d404581bb018a 0x3c0a381090222 0x334422b84330106))) (q (q (w 0x101434685dd0072 0x19cc5f940838cfa 0xe42084c5f50106 0x42466241659cfa) (w 0x3a3c2fa81a502ca 0x3ec6f0810f07fa 0x426045892081f7 0xf5c3ba8c63105a)) (q (w 0x19f434186c10106 0x224c2bc854d16ea 0x20b2041c391025a 0x3a3404a84c309de) (w 0x1a344938001011e 0x1b443668bc10ba6 0x101409680230106 0x1ab447e85e50722)))) (q (q (q (w 0x1a9449588b51126 0xe3447e40839246 0x238c5bf410f8d5a 0x16c40e808f1d1a) (w 0xc2c32687f90fde 0x59401185e10ba6 0x249c30d810f080a 0x23f404186731cb2)) (q (w 0x24ac45a88930d5a 0x170c49189190d4a 0xaec2f285c7124a 0x6402e86048107) (w 0x1cec392881d03ca 0x16c43e487bf13a6 0x246445a85951d92 0x20b202ec84f1246))) (q (q (w 0x1014011808b1c36 0x186c02e89210726 0x20c1d88df90726 0x1b4c35688fd01f6) (w 0x17942e389250af2 0x224c352892b0b86 0xab4031804310e2 0x1cec3928018821f)) (q (w 0x31dc3e4819313a6 0x24842ca8ec90b66 0x22d40ae835d098e 0x59642789231232) (w 0x37e40b2810f124d 0xab404183930762 0x1a9449580fb1126 0x1ab447e804310e2))))) (q (q (q (q (w 0x17942bc86d300c6 0x186c02e81088107 0x59470d8927105a 0xab41c983b11bf2) (w 0x171c49285c31126 0x21c4352892b01f6 0x17942bc86d30086 0x23f404182650046)) (q (w 0x205202ec0630d5a 0x24842ca84c3098e 0x23c04a882d0bc6 0x1a9445a86ad0002) (w 0x1f92084c0231246 0x246c7468f2900b6 0x248c48c88b51126 0x156c5c0410f8616))) (q (q (w 0x27d4490808f0b2a 0x1b2c368868d0ade 0xc2c08781091bf2 0x1a9449588b51126) (w 0x24942e189231232 0x42601185e50b8e 0xc043e48b0700b5 0x2e144f08c9d11e2)) (q (w 0x131c490868d0a9a 0x5741ae8e591782 0x8c02e8109124e 0x20c13285d50bae) (w 0x15e42f280fb0576 0x1ab447e82ad0da6 0x22d4449804310e2 0x248c48c86a51256)))) (q (q (q (w 0x5746a8405d80c6 0x17b465b86e9187e 0xeac73b40839752 0x3b24184819a81f7) (w 0x24844168c25194a 0xd7427a88f109ce 0x20c07d8d5102ba 0x17b45d487bb0046)) (q (w 0x193c57d89248107 0x16c43e18ab50b6e 0x152c0ef8b968213 0x42426b84dd0a1e) (w 0xe84050809b052a 0x1d8402d87ab082e 0x1f243df83e513a6 0x22d42ca85b116aa))) (q (q (w 0x176421a89231232 0x249c3dd80230616 0x23f4352892b0106 0x2084c5e50d5a) (w 0x178c6fc882d012a 0x153408489210ade 0x249c49188b51126 0x1794352892b0106)) (q (w 0x1ab447e87bb0046 0x1b246b985b8821f 0x42460c8ec882cb 0x1eec08781651242) (w 0x179435688fd1126 0x1b42084c6a51256 0x2482087c3b10ade 0x213c3e4810f015a))))))) (q (q (q (q (q (q (w 0x246c746843900b6 0x24ac45a889311fa 0x2b618589231232 0x4245ef82bb1aa1) (w 0x249c3dd8023015a 0x1a944958be50106 0x2b62f286ad11fa 0xc2c746840d0c99)) (q (w 0x248c48c88b51126 0x153c2a986848213 0x165445685b30dae 0xf9441685e31242) (w 0x29244098f63012a 0x1fdc3f889d300b6 0x23f4354864d0ff2 0x246435288b50d5a))) (q (q (w 0x596493830b1246 0xb44219868d00d1 0x3a8c308847705a6 0x1a630c861b124a) (w 0x224c03481651dc9 0x17cc2f08083124e 0x2f9405685f51aa2 0x1ab447e86a51256)) (q (w 0x3a8a034c5e50af2 0x15244928e0708ce 0x16c000861b0f46 0x8c1858e8d0212) (w 0xaec034891b080a 0x2b42f085f51aa2 0x174041892717ca 0x22d449589191246)))) (q (q (q (w 0x18c47e88711126 0x10c35285e50d5a 0x2d1c2ba4001855a 0x2f0422d85371562) (w 0x18e487805d9cb2 0x1a6262849f0985 0x3adc42285f91155 0x3c4433487688107)) (q (w 0x299454788130782 0x165450581950e66 0x4267758898815b 0x197a0b2c26718e9) (w 0x5d4550419b8bf6 0x6961858e9282eb 0x21cc44a81f9105d 0x5340a541f99e1e))) (q (q (w 0x97634586788297 0x3b2a014c4eb0051 0xc8c013426d8862 0xa1e10d82c8804f) (w 0x3bba151c2291ba9 0x2a8c77a42ad9546 0xaee2cd8f188567 0x33a164cd050aa9)) (q (w 0x89421e40cf83f6 0x3ae21780ea85a7 0x1e4a0bac00902e9 0xc34288435b8ba2) (w 0xfc62788f4a87cb 0x78a1b0cb0506c1 0x103604a8309138e 0x17e221cc49f0b71))))) (q (q (q (q (w 0xf4c322443d8612 0x2fea1e9cd8908b6 0x143e3458a4b0ae2 0xfce1f983ef1b95) (w 0x1b92288c55103c9 0x378c2dc453787e6 0x2fb4260453f9632 0x19bc6e245519372)) (q (w 0x346c44945558b06 0x158609a88588ab7 0x15ee268861b1475 0x25e46f681950e05) (w 0x231c438457d895a 0x15fe2bc85a50b16 0x16d420a83091071 0x1dcc3b68a490ef6))) (q (q (w 0x262466e897c8b6f 0x17466c789a1107a 0x20b448f830914c5 0x16dc2e88921125a) (w 0x15f62be88388b6f 0xbde00786c505ed 0x155c753859510b1 0x24822e8c5b50b66)) (q (w 0x1a3479145d99d32 0x1846674880c8bd7 0x18861ef8f211419 0x1ad432e8e870cad) (w 0x76a317cd410c5e 0x19e0de81b900ce 0x24b20dcce7503a9 0x22ac4d089851436)))) (q (q (q (w 0x188449e464592ce 0x192e4d3897f124e 0x262a32bcaf90379 0x15f4490464b8c96) (w 0x15f644f895b1312 0x2032029c0531149 0x2a1c3058bff05be 0x19be7a289408cd3)) (q (w 0x256a342c62f1551 0x1a2644f89791032 0x18e464e84550a09 0x289232fc6590cbe) (w 0x2ffa362cb071c46 0x229216fc60b05be 0x384c44f464b8c96 0x229405389608d93))) (q (q (w 0x1b5e1d986ca8da7 0x2a9443883e91259 0x1c863498d928e07 0x185a033c06703a9) (w 0x35e20eac60f1d9a 0x279c2d947298902 0x13c465685b88e7f 0xc2c01147418bda)) (q (w 0x24dc10688388e97 0x24c2107c20f10fa 0x245a3aac93d09a2 0x134449347698e06) (w 0x66e18e819a8f27 0x1eae3478be5005d 0x1ebe024821f02e5 0x28da3ddc7ab03a9)))))) (q (q (q (q (q (w 0x19f23e5c119022e 0x1fc63498ce91dd2 0x20346e588d30865 0x133471d47f18fe2) (w 0x1bd23fdc5b10b6a 0x9dc36e8c8d058e 0xb12163c4150826 0xfd40fb42c5889a)) (q (w 0x20560d68a3487eb 0x206636e8af70785 0x210629d8b4d1661 0x3c3c0fb856f0965) (w 0xec472e44b383ea 0x5e41b4817290af 0x6146fa887090b7 0x12a0c2cde7123e))) (q (q (w 0x1a2c5af48638bca 0x226e354804a90f3 0x257a453cb0110ed 0x383443248b9853a) (w 0x8142b948c19282 0x23fc102882a8ae7 0x231e5d48a149187 0x7ee45281fb1105)) (q (w 0x1c7a466cf070c9d 0xc2c327471f89aa 0x426084893091ab 0x104c2d982c50b61) (w 0x1cac3bd87bf082a 0xb161ee8733137a 0xafc07e834f101d 0x71c0e28413082a)))) (q (q (q (w 0x32aa0e3c72f13a6 0x215c40f42bf8cc6 0xdcc0e3820b041e 0x71e41781bf1076) (w 0x20ac1ba84111b11 0x1a0c3338665038e 0x1c0440888070db6 0x1ee452f883f13a6)) (q (w 0x308c6c38a5d0c32 0x166c23482bb0316 0x18120e3c82f07d2 0x277c40e8e4b0c3e) (w 0x3d8c692877b04e2 0x15bc40f420f86e6 0x30fc4118a1d0402 0x3654107882f080e))) (q (q (w 0x198c412883b1062 0x170c41f834906e6 0xa7441780fb1642 0x171c41e84051052) (w 0xf7c4798844841f 0x20bc5f2820f07ae 0xf7c3058844841f 0x20b215dc3d7105e)) (q (w 0x2fba15dc2bb07fe 0x83c16f8eab1bc2 0x83e1ff882d0cca 0xd3e62a8bdf0cd1) (w 0x19921bac6350951 0x2c1a107c20f069e 0x2b8a1a7c08f13ea 0x83c41e8845053a))))) (q (q (q (q (w 0x20b4417858b08f6 0x83e202882907fe 0xa5414e87771079 0x101441483ff105a) (w 0x20dc0be820e8823 0x20b42088dfd144a 0x20a4203882307fe 0x129422d420f880a)) (q (w 0x10c473744119b12 0x25406789368953 0x262c43e889f061a 0x1efc6a489a6819f) (w 0x158c5c489bd09c2 0x22522cdc0950306 0x166c6ed88ab16ca 0xc1c385459b8192))) (q (q (w 0x16403e82ed03ca 0xb0c5c487610e76 0x2543e486250c46 0x21ac5ab830d04f6) (w 0x3b1c434888910ea 0x2474067859b1106 0x113431340598192 0xa5c4a7852909b2)) (q (w 0x4845fe86db0b66 0xf8c2d28ac30786 0x1ccc4098a650306 0x2542b189bd0f7e) (w 0x167c2288628852f 0x4843288a190582 0x269c270830d07ca 0x1d743df829712aa)))) (q (q (q (w 0x1cdc4de8a65156a 0x2540c185630e66 0x13845278894852f 0x376c45588a50b4a) (w 0x1c1214bc0c9052e 0x126400e8025072a 0x313c17681e503c6 0xc343b0873b0e36)) (q (w 0x1d6443942c1812a 0x1b5471b87d71c22 0x194432786b908a2 0xb043e487f90242) (w 0x21fc435830d012a 0x3b1c434888910ea 0x33c02c82971106 0x384202cc0c9123a))) (q (q (w 0x1f9c32840cf8d72 0x3aaa090c45108a6 0x182c3a3887906ce 0xc2c20288f8852f) (w 0x319c6af42c19282 0x1fe414a8af31512 0x8c053805b144a 0x25044a98997145e)) (q (w 0xb0e02586a511b2 0x2852183c5c71dcd 0x16ec7a243e3880e 0x35041618cf503ea) (w 0xb041468da705fe 0x25040be89a51b76 0x11043158d5f006a 0x177c1ff83e31502))))))))) (q (q (q (q (q (q (q (q (w 0x2be43f68a1504d2 0xb0651783070b8e 0xa54703832b0789 0x35dc6a684670046) (w 0x19fc197880d03aa 0x3164219851311a6 0x2a0432b82c1118e 0x110453f862b07c6)) (q (w 0x31d42ef843507fe 0x2be418387ed04d2 0x5f45178a150b8e 0xf7457880da8583) (w 0x1ee24d807a81b7 0x18ba161cf310ef5 0x287c2ec42ff98b2 0xeb4219432b882e))) (q (q (w 0x1a8c4a043ad9742 0xa5e16f829687cb 0x34cc6c482831bd1 0x13cc2788e22889b) (w 0x183c4fd861688a7 0x20fc10288a48933 0x230c448449b927a 0x20bc120842689b3)) (q (w 0x814120881e884f 0x10ca213c4270402 0x24ea294ccdf19a6 0x7ca2cdc935067e) (w 0x75a2cfc0b10292 0x3c03f812906da 0x18245e186508bb3 0x1d6c4ef8b110fde)))) (q (q (q (w 0x26cc04a829d1432 0xffc20289170046 0x357449d85e1105e 0x110413485df0b86) (w 0x25045db85ed127a 0x1d5c2da460f8d4a 0x24dc1e586090aae 0x131c2798467053a)) (q (w 0x391426289170046 0x177c2e183ff080a 0x214405a844104d2 0x101c44a860f19ae) (w 0x9a42208d5d1276 0x183e45d8933150a 0x16a30bc1950b05 0x3032311c309012a))) (q (q (w 0x80445446258b92 0x12845e2462790ca 0x17c34586e1094a 0x18a60058ce9068e) (w 0x192c107858508e5 0x39641a78cf31642 0x2ba42f085d319ae 0x8c005860f0d96)) (q (w 0xe443148009080e 0xffc1d88405029a 0x11dc23a854d0862 0xb7616e83fc841f) (w 0x83c1a7c6731819 0x5341d88391178a 0x17d4171800c841f 0x183c2db83d7176e))))) (q (q (q (q (w 0xae467980230016 0x11ce1ff8009080a 0x11cc2c386771819 0xce41ff8629065e) (w 0x101c263814d0722 0x41c20283290762 0x127c47884a7094a 0x10c42a6820f09d2)) (q (w 0xca623b8bd0841f 0xe44107834f0d99 0x2f12107c3b1029a 0xad43128477040e) (w 0x2c107834704a2 0x10140a683910012 0xd1a103c3ff0762 0x32943668365069e))) (q (q (w 0x5341c8800b040e 0x81e13483ff0762 0x22941b7872710c1 0x332c5118b66841f) (w 0x264c4688927114a 0x2eda1a3c861129e 0xd1e1a3834f8bda 0x27f420b83050606)) (q (w 0x24005860f002e 0x101401183ff0096 0xc2c1a34473840e 0x2b021a3c0170606) (w 0x249c274c86d098e 0xd1c5db834f0bc2 0x224c1d181e5011e 0x213c4908ec91bf2)))) (q (q (q (w 0x12c004800b0c1e 0x81c202802307fe 0x1784274434788e6 0x2c307830b176e) (w 0x11ce20280230012 0x1bfc11a8e0505cd 0x81c011820f0796 0x2c3078373080a)) (q (w 0x266c49386a90012 0x179413484411aba 0xdbc0ee897f0096 0x10ca107c34f07fe) (w 0x1b840dd84bd0942 0x17cc345820f04da 0x9a42208d5d069e 0x2edc1ff804b0bca))) (q (q (w 0x2c840818022841f 0x1a4722808f0182 0x3d72173c44109ca 0x1b34047849b0726) (w 0x2ccc34684c509e6 0xb9c219848b00e2 0x25fc4cd84410012 0x3802173c3df03ba)) (q (w 0xb9c103898b0796 0x7741b7820f134e 0x17cc004800b0c1e 0x179413484411aba) (w 0xffc4938bb70096 0x2b2a107c34f12fe 0x2410788a5017e 0x9a42208d5d069e)))))) (q (q (q (q (q (w 0x83e1ff804b0bca 0x10cc289868d0cf9 0x1104018838d00d2 0x2182173cbb70be6) (w 0xe36452898b194e 0xc2c2398ecf1179 0x5f417183d7071a 0xf2c2c480e901ca)) (q (w 0x153459985691566 0xe0c07186cd0c82 0x1a34604867d001a 0x12c26384330a26) (w 0x2b04034803d0c1e 0x101c2fa85f30016 0x357415c8023176e 0xffc004844104d2))) (q (q (w 0x396173834f080a 0x227c4c88b6d1071 0x2c5c42240e99242 0x20b441e883b1062) (w 0x3a4c6df42b99d7a 0x5f407482b9124e 0x2ccc2b483cb0b12 0xe0c07186cd0a9a)) (q (w 0x144c346867d065e 0x3a671183ff0866 0xe4c3c286fd0719 0x19dc10383cb0722) (w 0x161c26384e502fa 0x3a423a8bc50b16 0x2d4711860f0096 0x8c17380e5011e)))) (q (q (q (w 0x30340058009080a 0x35742f0834f0be6 0xffc203844104d2 0xffc43140e5976e) (w 0x2d426240e581ca 0x10c424580710a12 0x110400482070aea 0xd3c0728bb70be6)) (q (w 0x20745bf8e8a81d3 0x83c3bd8eb7137a 0x7641eb841515c2 0x20340948b2105be) (w 0x10141c880230672 0x183c60685c30bea 0x159407283ff1b66 0x101c535822d03ea))) (q (q (w 0x2c004834f0d8e 0x23c72286c110ae 0x2f1425184671582 0x35740748b3303d2) (w 0xc45db844104d2 0x357407481e91582 0x2642074c44104d2 0x29241a38cb50ba2)) (q (w 0x1fe43fb89d30e76 0x2edc2f0830b0ca2 0x12c004800b0c1e 0xf2c202802307fe) (w 0xe32094c0e5040e 0x4a445286fd06de 0x12c20387470796 0x39410380e907fe))))) (q (q (q (q (w 0x101c1e54129869e 0x4a41c987848573 0x81c15c8bb70bc2 0x24005860f0616) (w 0xe42094c4050046 0x2b0436680310ce6 0xb8e0748c0d04d2 0xe1c0ad803f0079)) (q (w 0x195433e81350aae 0xb7c28c83e10dc6 0x178425f848b0862 0x9a46ae83ff0096) (w 0x2edc3618d370882 0x1dfc3918c0d1bc2 0xe4c4fe8781156a 0x183c09484c705c6))) (q (q (w 0x101401180090016 0xd3c07282070572 0x3a2c14e8df8807f 0x2d4175826f03ca) (w 0x26f44ef803f011e 0xb8c1c989fd0ef6 0xc2c09484c71a6e 0x24005860f07fe)) (q (w 0x8c22082691aba 0x39410382b9080a 0x83a01fc0e5041e 0x2c842dd81f50f0a) (w 0x1b3426283930182 0x6ec272868d0916 0xfc2dc84c709e6 0x11041348d5d01d2)))) (q (q (q (w 0x2c3078bb70bc2 0x17941a780e50012 0x2b9201fc3ff0096 0x156c45140b58062) (w 0x396185886c8183 0x3a63728b7707f5 0x4a672381f50b7d 0xaa4094856f06b1)) (q (w 0x7dc72381f909e6 0x20403780788253 0x1be0578b9508f2 0x3c3c03cc0cd03ed) (w 0xa442fe40819c8e 0x4c41d4415b88c6 0x171437b876b0d46 0x4041a582450e7a))) (q (q (w 0x1b6430c8d88840f 0x1bd413c83571226 0x22c448583df0dda 0xc3c18983011202) (w 0x83c09d804a841f 0x1db43bd8811041f 0x81c5b683c10126 0x242c1ef83bb0542)) (q (w 0xc3c18989011162 0x244049820e84f3 0x1bfc3bd881103c6 0x9e41e187730eda) (w 0x50a107c3df0776 0x1d9438e83370d52 0x81c37b86f10746 0xf0404981010696))))))) (q (q (q (q (q (q (w 0xa6c4de876d03c6 0x1054659877b0542 0x22c448583df041e 0xc7466741439202) (w 0x1b6430c86590632 0xcdc2f6834906a2 0x81e02586a91426 0xc5c32686b30ecd)) (q (w 0x2c9436c86670a5a 0x1d94103890f0c36 0x24404981010dee 0x204c55a81e30782) (w 0x1df43c089bd0eda 0x103401183bb0ef6 0x24648088b107be 0x104c18b8143121d))) (q (q (w 0x2461ef8091196a 0x1ac41d4815500b9 0x243c50a83930ed6 0xc0418983170e7a) (w 0x32d4209829b0696 0x29943bd83c30782 0x2440f08733137a 0x2461ef890b1162)) (q (w 0x2443968ad703c1 0xdcc149409187be 0x67c05581f28127 0x37346e58d328203) (w 0x5561ef872c8287 0x27241be83791459 0x1b42103c3df02aa 0x1a72107c5fb13aa)))) (q (q (q (w 0x2c5c45d42798422 0x1f343de87790fea 0x71c410429191be 0xce418841c7906e) (w 0xb8e04989128573 0x3b62173c6f10e0d 0x894121430f8a42 0x5f4467846c8487)) (q (w 0x1ba219bc5890627 0x342219cc15d0bda 0x7fc7a643478876 0xd6620288e4869f) (w 0xff20f3c23503cd 0x388c50c42358fd2 0xe0e597822c86fb 0xe1e2e38c5919e9))) (q (q (w 0x6a1c6c31f1c05 0x164c53e43a99aba 0x176414343e18b22 0x11b6305801a88c7) (w 0x240a1afc35f0035 0x2592239c82b012e 0x17e223cc843012e 0x21c44108881053a)) (q (w 0x1c3568df28947 0x12fe27884c0897b 0x6a272c6810035 0x2bbc2ed44e99df6) (w 0x156e51b801a8a13 0x2f3a2c2c6271281 0xcd42b788570d1a 0x7d41dd804b0d4a))))) (q (q (q (q (w 0x391c0fb81f9112a 0xcd630a801b1486 0x16de0ae89c10285 0xcd448b83ff1485) (w 0x1d8c49840818102 0x17665a985dc8b7f 0x322a19ac335122d 0x207a1a7c34f012e)) (q (w 0x21222f2c8230402 0x17962f28213040a 0x17ee2e383f117e9 0x182e02583ff000d) (w 0x1896628869516e1 0x6a056c3df0159 0x171c3d546279512 0xcee19d801a8c53))) (q (q (w 0x6a317c68f0035 0x19ec00d46418d26 0x195633c801a8c97 0x6a32bc67d0035) (w 0xd0c00d45c78b8e 0x172633185c88687 0x6a333c6730035 0x19c400d46738cee)) (q (w 0x19de345801a8ce3 0x6a33cc6910035 0x145400d45138a26 0x146e331851a8a2b) (w 0x6a28ec6630a39 0x1a3400d45178a2e 0xd061a0801a8cf7 0x6a33ecb5b0035)))) (q (q (q (w 0x302400d467f97fe 0x1a2e60b801a8d03 0x6a136c26d0035 0x309400d468d98a2) (w 0x7260e4801a8d1f 0x6a348c9dd0035 0x2bd400d469391a6 0x41e083801a8d2b)) (q (w 0x31f234ecc830035 0x292c00d46b38cc6 0x1b0e574801a8d73 0x6a363c8ef0035) (w 0x2b4c00d46d599b6 0xbe017801a8e0b 0x6a383c7a50035 0x33dc00d470b9a62))) (q (q (w 0x1c8e5f5801a8e3b 0x6a396cd810035 0x36ac00d472f950e 0x1d5e5fa801a8e7b) (w 0x6a3accd710035 0x37ac00d476398a6 0x1d9e687801a8ecb 0x6a3b5ce090035)) (q (w 0x5dc00d47478e8e 0x1dde62a801a82ef 0x6a3bfcbe50035 0x2f6c00d43118622) (w 0x1e965f3801a8f0b 0x6a3d5cb090035 0x198c51747bd9a86 0x201e751801a8fcf)))))) (q (q (q (q (q (w 0x6a407cb710035 0x3b8c00d44938926 0x2096773801a9043 0x6a414c663141d) (w 0x198c34f46758cea 0x218e747801a8d3f 0x6a435ca730035 0x97400d486d9e86)) (q (w 0x21d6549801a84bb 0x6a3c3c7870035 0x17c00d40d781ae 0x21f66af801a80bf) (w 0x6a07dc0fb0035 0x14fc00d43d387a6 0xd761ae801a8a7f 0x6a331c6631715))) (q (q (w 0x17ac00d450f8a1e 0x16b62d6801a8bd7 0x6a16fc2df0035 0x3aac00d47cb8f96) (w 0x1c86390801a90ff 0x6a334c6690035 0x21e400d42bb8576 0x1fc63f8801a90f3)) (q (w 0x6a310c6210035 0x34a400d47bb8f76 0x9e613c801a9113 0x6a15cc2b90035) (w 0x14a400d4307860e 0xa5e14b801a8a53 0x6a461cef70035 0x2fbc00d4387870e)))) (q (q (q (w 0x16de2db801a918f 0x6a467ce510035 0x189400d45fb8bf6 0x6e314801a8c4b) (w 0x142314ca03124d 0x11a42aa40518ae2 0x1b9431c869a88d3 0x204c36e45558dce)) (q (w 0xf742cb873e8ae3 0x6f40eb418b8316 0x348c443410b8216 0x151c32741bd931e) (w 0x13fe31f84fe8a8f 0x24344878d6b1205 0xfa42d288d68c7f 0x1b7610588fe8d37))) (q (q (w 0x1aca39fc0cd1055 0x28d2359c5870a62 0x2e1a469c21d0346 0x21ba46dca310aae) (w 0x1cfc48446dd8dba 0x1cfe47f8211041a 0x7cc077807f0289 0x238e7a388fe91bf)) (q (w 0x118445948e5819a 0x36405580b106aa 0xa343688a1481b3 0x7cc1938e2502c6) (w 0x327406c84091bb2 0x38940bc4163824e 0x5142048da519e2 0x32740b1819f039a))))) (q (q (q (q (w 0xa2c0b84163824e 0xfdc1fc8145199e 0x3b40b181db050e 0x36943d7416381b2) (w 0x7cc1aa81cb039e 0x3640b1807f028a 0x1b9414582f281b3 0x73c0a287af02e2)) (q (w 0x237c03f83550396 0x36606c80f501de 0x5cc142828f0bb1 0x37fc09189f7199e) (w 0x5141aa88b31bb2 0x36405b80ab0162 0x37646ff8cce81b3 0x364024804f06aa))) (q (q (w 0x21ba027c1f511ca 0x2132027c04f0e7e 0x9b206cc04f0dba 0x210413e8531101e) (w 0x30c429d84b90b5e 0x7d447f82151212 0x36606c804f109a 0x364448820111fd)) (q (w 0x1364027c04f109a 0x213454185e881b3 0x23fc10b82131212 0x3134027882b01b2) (w 0x2132027c04f1056 0x834415820b019a 0x21bc47f82111212 0x3d654185ba81b3)))) (q (q (q (w 0x238a0b1c56d0b81 0x51447141cf91be 0x8360fa820b82e2 0x58c10681cb039d) (w 0x7d4077808700fe 0x167c7a3416381b2 0x72c09188b311fe 0x82c06c807f03ea)) (q (w 0x73e06c807f03ea 0x73c2b68e6509f1 0x73e06c81f5094e 0x3d1c105c2870289) (w 0x3640fa817111fe 0xb5c20183fc841b 0x3640fa81d68423 0x129470c8f248427))) (q (q (w 0x11743778433121a 0x36d420481790b2a 0x67c0d18145120e 0x100c47e83df0426) (w 0x243c47f8f470422 0x49c09284ef193a 0xc047348909041a 0x58c26381cf01da)) (q (w 0x364027891503ea 0x2ac05888b2824b 0x58e01888b28163 0x44447182a30ad9) (w 0x5ec06c81451166 0x4940fa81710062 0x3c055815282f7 0x7d40b8803102f6)))))))) (q (q (q (q (q (w 0x2c46e44171824a 0x49406c81710246 0x23fc5418f4682f7 0x48c058817b02f2) (w 0x3640fa812502e2 0x3bc64e8e24824b 0xd9c16e417181da 0x6740f981d105b6)) (q (w 0x5a60b681690806 0x46608c81170cad 0x22c151827d1442 0x13c0fa81691e8e) (w 0x23fc092816d01b2 0xd9c66741698862 0x2b3407b81db0516 0x3640fa808b09f2))) (q (q (w 0xb5c073417b8862 0x2c407680ef02e2 0x5a40bd8f470812 0x5b406c81f50862) (w 0xa9c09c88ff024a 0x167c459413981b2 0x5140b981230396 0x36403f813903ea)) (q (w 0x5a47348f4682d3 0x3b20b4c0d911fe 0xff414581a902c6 0x76c0888367199e) (w 0x7d40458acd03a6 0xff20b1c0d9009e 0x100c0f881d105ae 0x514055819f01da)))) (q (q (q (w 0x13c0fa81631e8e 0x5840b4813901b2 0x2da2055c8ff024a 0xf7c6da88cd1c32) (w 0x4040f988fd0346 0x333c4878f470806 0x131c2778c9d09f2 0x3b407783010516)) (q (w 0x4941c9804f122a 0x5cc093885b02d2 0x36409c81f50156 0xee414580f681db) (w 0x2c47a3808b09f2 0x216c0b4812501da 0x2ac0b98123024e 0x23fc06c813903ea))) (q (q (w 0x3d1c23080b08157 0x2c606c81f511fe 0x364058835511c5 0x2c605580d50092) (w 0x1b45a281191165 0x20a4121856703b6 0x2c404585c102d6 0x7d406f80dd01aa)) (q (w 0x2ac02480d9009e 0x2c673480d8809f 0xd540f9815f0415 0x3640fa88ff1e8e) (w 0x2c402780ab0092 0x24245418f02809f 0x20ac47f84d9042e 0x1aa43d2404f809e))))) (q (q (q (q (w 0x2c62b788ce8157 0x36406ac08b1429 0x36461e882a81b3 0x242206cc04f109a) (w 0x13c42680d919b2 0x41c18d890c809f 0x36602781a111fa 0x238458e8abb0979)) (q (w 0xf5c1b688ff07fa 0x74c0eb84030812 0x243c33f891501b2 0x13dc25284a70a5e) (w 0x13c599856513e6 0x16f426380d51056 0x8742dd821d142a 0x33b40ea40d984fa))) (q (q (w 0x1b04632832908ee 0x19ec64381bb0866 0xa400d85c7005e 0x654538890681bb) (w 0x340c23640df82fa 0x2444de89150ef6 0x23fc18b80df03c2 0x13c2b78b33026e)) (q (w 0x20ac13e80d91122 0xc6a076c90f01aa 0xa5c2dc8915098e 0x13c06e890d01da) (w 0x354415827d11fa 0x4dc2c040dd921e 0x3b6236855f07ae 0x2a2c48383330969)))) (q (q (q (w 0x15cc3bd817d032a 0x224402783df196a 0x3be18b84d501b2 0x19fc07684a51665) (w 0x22440778915052e 0x354415827d01b2 0x224406a847311fe 0x243c06e890301b2)) (q (w 0xe4c55540dd91fa 0x18bc09b8e5911fe 0xa0c2db8ccf0ade 0x17745a38d630602) (w 0x10d43d481c906ba 0x3b63248891009e 0xf7c208877b0e61 0x1e1c7a68915137a))) (q (w 0x15ac5998565026e 0x354415804f0ade 0x36413e89031122 0x358c145802a81df) (w 0x9040e485ed1782 0x9f447e88ff01de 0x2b81ba 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,5829734127279257632800),(1,282280554095039643588122443815),(3,1491030),(6,98967590600839),(8,1017926777564397736),(9,1117015865373171770),(10,657604719695413264),(12,239478555724302879372056982676053456799775627191435274),(13,136904969724018),(14,1188999232510689289),(17,1425454),(19,1085468126852882577),(20,136904298848457),(21,75263934233687625458491446),(22,8892303535410215698614),(23,9187577556224219463794),(25,15704965226),(26,15167774855),(31,136903090692231),(32,37782879903088132489469969),(33,5829734127279257419805),(34,1139547611097399374),(37,1523798),(38,19647110820264355939172366),(39,12214255649),(40,75263048690874751508447377),(41,1080987066475348001),(42,34156139369243293977493518),(44,623994323613861535828511416337),(45,71946493676246668789299004826024402958),(46,1121528810715873432),(47,9335174009766783688818),(49,75262421492581690646593590),(50,309514329630138465305336471574),(51,539798683504857145659517730962),(52,113813212414094),(55,936862535705043083),(56,8634058125577939419334),(60,1013396788047126561),(61,9887873682463994781706),(64,10604478497),(65,41875428411633556984606132144085139478),(68,896306371543924372040243961903),(69,136904298438801),(70,136904768463029),(72,3691708065215589379378009461702673),(73,55),(85,129206173646935),(86,2535585955985303166299219354181646),(88,1121520014421336178),(89,986404880519405710),(90,114363102060679),(96,4746544408705659745456456798027790),(97,932356186829086879),(101,111225787599529900205940815),(102,15100747921),(103,1621353596187115559),(106,123707273224337),(107,75262532168530987465097330),(108,1013409982388084790),(109,19647221536763092773609498),(110,75264487721578229665079350),(111,62569475149814852105789467),(113,76473745650158324044914872),(114,279805884528870633537433624608),(115,7711585796857854591121),(116,1139544858627047580),(117,113812943544462),(118,5050916746416994168652506354597902),(120,8043694749126906568850),(122,123707273248921),(125,1121528810648805490),(129,32340979549718945017839630),(131,129758144315506),(132,927828394858102817),(133,539798683504857145659517665418),(134,1139543212647850033),(135,1121523865665069209),(143,9335137988668561154249),(144,279801350429790208583092281358),(148,932331994753540127),(153,2398346975798534291481),(155,100066162573335),(161,1121528810447405224),(165,824242854582894622),(170,86745039536134485736423450),(172,5030488239638092121295607910621198),(173,136355549880457),(174,136905372598445),(178,124258304254087),(179,616559730283776518244101374091),(183,16107069552),(186,7674777888649368551563),(187,1139539910623404146),(191,123615100178952994481725446),(192,309519165923789313519502458912),(194,8043618172539943247899),(197,240187873635531824351873859613),(205,1121528812326477993),(210,72544183090809514660061227),(220,76169189635252962353954964),(221,123709286916303),(222,856729468851143229779579912251),(227,539789010548616072404778049552),(228,1121528813467639922),(234,1058470170803470504),(243,2312459641489936854962546992660494),(244,1121520016837714127),(251,86871888822305),(252,86871888756769),(253,8855148809891133005857),(254,3579078221848289452046),(259,309512515282083773737479692314),(263,1121528812863619241),(282,9298280541960665514164),(283,23757471843),(284,91819019944070),(285,94018043199622),(286,98416089710726),(287,124804368777350),(288,132506251927705),(290,14905419600110310195234),(291,92918531571846),(292,95117554827398),(293,99515601338502),(297,26296350451642499535708185),(299,11142189240628413808657),(300,14508844018487257410486286),(301,1324087979945549830),(302,1139547610090717298),(303,136904365695145),(309,819750800968704134),(310,1139542662825287794),(311,747786512751789650465547075598),(316,40543766306322926686809543506871648285),(317,34156139337730741036646417),(318,1491059),(319,36271648728984866989113378),(323,716158662347989131),(328,41875550224929795667250472380984057888),(329,1490999),(331,139104932790386),(338,10994736881380184383498),(340,704545),(341,123314123386405015691821122),(342,128657559011467),(345,120410617774219),(346,837765199746654346),(347,1053937981860438154),(348,8338910206652945940594),(349,9187302786611653615632),(351,9298280541962477576307),(352,136355213697144),(353,11843296142911737389103),(354,390660774542806199975480254115423709274138),(355,64475265903537215234865257122017591328),(356,86447051377357769156001904),(357,136351656902713),(359,12986944724889504055321),(361,534852967607865303783185719431),(364,136902688039065),(367,139104932438130),(369,16644489336),(371,9777071615334374522886),(372,11142342363015744405542),(379,5050916742186565573858332400246918),(383,8892389113699075989684),(387,129203019341938),(391,8670987648569691291822),(392,1017933374499733618),(393,542281211531377322690496159758),(404,71032730763038616022532234),(405,792349331851415206456375836720),(406,8080619762471717273746),(408,5111761502069281994995005567393822),(410,837756402579013665),(411,66196436616743308373516302),(412,1121528813534691501),(413,102816485367922),(414,136905372737696),(415,2312459641489936854962547059843086),(416,100617327632498),(417,842271545871089778),(418,837769598330101906),(419,132505044336841),(422,5801279234161443803774831741747232),(423,264946674421302464850335809553),(428,12281446446),(429,57491484122092335728539755907505143818),(430,1121528813467312242),(431,1032479775902164654429017956383),(432,76473745668184817517871302),(433,139103321948320),(439,8855419042361449373723),(442,139103993348269),(445,5132053778618777351656581466808352),(446,91282754466637057448337422),(448,8006846298075407032460),(449,515045625707156075652431675536),(450,86441553765684210439553055),(451,8892389109851523498098),(454,1085495067438080145),(458,117570471193471488694116358),(461,132506251952273),(462,123709286514833),(464,50180385222982426264936842372453842978),(466,96718677764131256539545629),(468,129205905178738),(470,1058466323519627468),(478,11142342353119804121105),(485,123155906756641),(486,851278747542053002),(489,623997044324487255123463118962),(496,117269494288334069109948482),(497,2031775),(498,16643940416),(501,2515266397298923014271456770277404),(502,132505111232681),(504,72846451650959024357851345),(505,1139535512979595432),(506,9334903784441547784225),(518,19647258389713345988214801),(519,9298276025712023183453),(520,136905372573872),(531,8892344039765488967711),(532,851282596369686674),(533,14499591248083033849922),(540,123709555318987),(542,19646778751849431402987537),(543,1013423729169260689),(547,34155991763780352463994912),(549,1121528813467590829),(550,9187564045975093166254),(553,1013424829015400495),(557,136905372598448),(561,524934939556557586977948573835),(562,9335174030111171772494),(564,7343088965789655503642497999257626),(566,139104932561010),(567,15052948530999511834634),(568,123709554925721),(569,7600878292668978028559),(572,9150512881256066441231),(583,279807093454649707523289243680),(585,1017933924591100018),(586,11584825526706189361181),(587,871610736541905742518072639502),(588,581900130225930512271197724686),(589,1080950781652107297),(590,12322933991431280402446),(593,38883691791175883850779100973625475094),(596,1121528814138679501),(599,123709353738286),(601,75263934238175830177488929),(604,123709286506641),(607,1085491219147604110),(625,29319845736439718850330655),(626,124258908258418),(628,1053962723623813234),(631,116562259992721),(636,123709286916241),(637,1058470171138973835),(638,1058459725644046478),(639,1139544859902058653),(640,86441406191734919298015257),(644,1044959370579157166),(646,297138556531216312811907350562),(647,76473745654661923537625202),(648,279803768244540444497489870862),(649,120410819158130),(650,117112149532786),(651,120410684416114),(653,116562393710707),(654,119860928594035),(656,1058470171944542347),(657,1121520016502128824),(658,7564079388915934544008),(660,129207180558450),(661,130567567578587403869487118),(663,8301989696356596957238),(667,1139544861378568360),(669,123709554925713),(670,9002984002601855721625),(671,9335106467319393149042),(672,29319661219454985995280398),(674,1121530462130856089),(675,7464223873909382364845528995692578),(680,1067469673812541582),(682,1139543210299195573),(684,136354475475033),(685,1139547609016713330),(686,123314123386405014953541657),(687,123709018054809),(688,8043465012764586795031),(689,10551803340134145040398),(694,123709622419609),(696,1878069771338743868),(697,34155069282443883503108113),(701,309519165923789306371334471709),(702,38884462676264130927647717288361721888),(703,542278794823679445675146977338),(706,1116979579208007713),(710,1013428677374058641),(711,1058466323049865370),(717,38884340724272059293728334676052140046),(721,12359674331350228451345),(723,2028478672963555933725056765018140),(724,91282754745888277596069930),(726,1121520566325100658),(727,132506251944081),(731,9187564034978768814194),(735,927827290380050463),(738,282280554095039643588122443794),(739,15772442738),(740,15705333875),(741,981871590654828571),(744,871585958027008451779867836448),(753,123708950945937),(754,711652313672458273),(757,9187451443338951581810),(763,309520072249192106574746091552),(764,14508844018487257410486289),(765,596758131629472384766248026226),(767,111225787599529898595065903),(773,86),(775,932345737978658880),(776,139100234809512),(777,8670987641972487217325),(778,942144),(779,12765556771658043711519),(784,309519467786282299260091490318),(785,8782530966338704681682979587874833),(786,9298276035063912505458),(787,129758144053362),(788,1080966175620202557),(789,16644685902),(791,136905640812658),(795,1117024664621293736),(798,1121528812594897041),(799,6774919089568276229852973167591478),(800,139104664068210),(802,343043510197258061073494111458073199894560),(805,134155586650226),(810,134155586912370),(811,134154512908402),(815,626470506219332373586554446000),(816,12322825909438941618190),(817,120410416455795),(818,16644177936),(819,134705409581170),(820,9335174021861143281778),(821,136351522848936),(822,132505044066449),(823,1117015863494377505),(824,134705409843314),(825,124808731189362),(826,9187537010630480781426),(827,139104933027954),(828,139104664330354),(829,136905641074802),(830,120410818691186),(831,139104932954226),(832,1121511768218574962),(834,76473450479738995181469876),(835,4564076983260720467581598351704078),(836,38884462676264129894350790795062362126),(837,139104060350578),(838,9298276035064046960754),(839,1121528812863660146),(840,129208187142258),(841,124259109585010),(842,9187564045424666198130),(844,86446239720617418101612566),(845,75264524164657478226935837),(846,94909679837260135241580603),(847,9298280541962477658227),(855,1837534626315943990),(857,120411087519859),(858,8707921672962785812686),(859,14206428078128464511811598),(860,76473745654661923538010226),(861,911220587444230069240163860512),(862,36574175444396339576037408),(865,1099002568523808882),(866,4868288383930469227183953877917722),(867,9150666053676546179186),(868,8265069173412978876431),(873,8855364983772758269967),(874,124259378307186),(875,1121530463204581529),(881,911200040096166724809433808943),(884,127558517137614),(886,14351864145614343323654),(888,14499438098204019736582),(889,14508844000472858901004305),(890,14315123789751604543522),(891,14942159955973048975366),(892,15089733908562725388294),(893,15089887040847405711394),(894,1080987066072694873),(895,3514655),(896,3547451),(897,1135009371148263485),(898,120407060537458),(899,9298240006266491060338),(900,2203913),(901,986400482003206258),(902,72845455256526777952116878),(903,3318029),(904,3350797),(906,100610615795727),(907,309519165923766780675810918429),(908,3514641),(909,3547409),(910,559615093345517799776568885302),(911,13577312604387052888081),(912,139100368904306),(913,1121530463405940850),(914,3547417),(915,10551929459065653248025),(916,120410416062603),(917,3416349),(918,1017937225139748978),(919,1139547610090455154),(924,86871620378763),(925,3547423),(926,9298276030114096889970),(928,1121528814138826959),(929,1765477032278016054),(930,827030387648830269847115128846),(931,1139547609419415666),(932,3186983),(933,95665095450673),(935,3350823),(936,19647258430245742634549270),(937,3219755),(938,1080977166776803392),(939,1058473469606953074),(940,1139547610761625714),(942,3481903),(944,3547439),(945,1139534962686836850),(946,1139547610493157490),(947,8338874179505261527154),(948,1135009371148230714),(949,1139534963089514610),(950,3383611),(951,123709554942103),(954,2398346971400487747601),(955,1139534962821079154),(956,80273610948675),(959,1121520564311597170),(962,1139547610694467698),(963,9335174030109628235890),(964,111234162421339913628229664),(965,3219811),(966,14647165200672710262850),(967,14942313105852063088706),(968,15052993570294320398402),(969,8855274878243026100282),(970,3219787),(972,279803768576604364068803043350),(973,139104597008541),(975,3481935),(976,3514703),(978,129206173646962),(979,500937519657846371587328445181204653269039),(980,1121524412534620214),(981,120409073803378),(982,3449175),(984,12802603372845937917984),(985,27808651527885493341773846),(987,3514715),(989,9187537018878160076914),(990,1121525511576952946),(994,3023201),(995,711649014735487006),(997,1139547605325471858),(998,1080944184179867760),(1000,1531950),(1001,36271648783038509220282407),(1004,96723363809133163582980128),(1005,34156139382775536758947882),(1006,2973999),(1008,3481963),(1011,2031731),(1012,136905372442797),(1013,123709622419638),(1014,1116972981198831736),(1016,76472564896397571936026738),(1017,12322934001327489499150),(1018,1053922586415644778),(1021,8276094665860160089353458796740640),(1022,297140974714950986839901093940),(1023,9298167939323516395550),(1024,3579064710499651502097),(1025,76171182131347190535807180),(1026,67706339863979995392180257),(1027,129206173671538),(1028,3449209),(1029,37783211994004011390222362),(1030,98968060395688),(1031,134156190892146),(1033,3416445),(1034,1013430325232271517),(1035,136905573605529),(1036,37782916774041237999403034),(1038,3383659),(1040,74962293205176722878677106),(1042,124255217016946),(1043,1121528812259319953),(1044,16644489331),(1050,5111746643766496111482519551737903),(1061,9298244509318241714379),(1067,1121530462734835865),(1073,981883686357368946),(1077,9335174021863693779058),(1078,75263971181233261386203250),(1082,1139547610493419634),(1084,1139547609419292786),(1086,129208186880114),(1087,9335173996571838972018),(1090,6752269527285920596103),(1092,139102516641906),(1094,18136064199188913963876366),(1095,15101263953),(1101,1523827),(1107,927827290380279867),(1110,12987070831177367224352),(1111,136905372827856),(1113,819735405792378934),(1115,837749804301860922),(1116,8634004010904221769771),(1117,80273610948672),(1118,34156139261156903793066016),(1119,927840490828922958),(1120,96723215838844011999059999),(1121,9335106467318923386994),(1123,1139547607271809138),(1125,1008886590141939808),(1129,123709756268701),(1130,13577312604387119996975),(1131,616566981956874076480680198176),(1133,240186664709775253519741476889),(1144,132505379938511),(1145,139104932561077),(1146,1117024664151597254),(1149,136903694557337),(1240,9335137983170197438608),(1242,12322934001327489499206),(1244,113813011112078),(1246,3383583),(1247,2629919),(1250,10588994084000791658528),(1252,10551947470165694996502),(1253,5801383230797183359292692140400662),(1254,6420237140058287759494),(1255,76171514199766512648708300),(1257,3547457),(1261,8264979067335235330075),(1263,3383599),(1264,12986944725439260139551),(1266,279803768724178316658479456278),(1270,2629935),(1271,129207314825423),(1272,116009685147786),(1274,977397681265098894),(1276,136355146186839),(1278,11806425149669892284448),(1279,8855419025868775497821),(1280,7600878300365559554063),(1282,16644964464),(1283,16644833376),(1284,16643711040),(1285,10551947470165694996494),(1286,86441775180659589822799886),(1289,16644489303),(1290,2031798),(1291,120410080403595),(1292,11142315338119512449038),(1293,2312459641490674747247342876098591),(1298,14508844018487257410519054),(1301,10551893420373096783894),(1304,86441406191725022686732313),(1306,123709756276890),(1308,19647258394216945615552526),(1313,1491008),(1314,16912924796),(1316,3514721),(1318,1445708812874547232),(1320,98967590625448),(1321,29319698112943135964528654),(1322,24181431311148993462222862),(1325,9335174030106943537182),(1327,3383643),(1330,3416379),(1331,2580767),(1332,14631223386),(1334,123708950970521),(1335,10604142622),(1338,16913465468),(1339,12215107614),(1341,2892119),(1342,14315123807345938333762),(1343,16644522042),(1344,16644292638),(1349,3383631),(1351,3416411),(1355,129203220398110),(1357,1139543210634641553),(1358,1085481321932071047),(1365,19647110820264355939139598),(1366,4612122915974116999197),(1367,132505111175335),(1370,3481969),(1371,136904365957321),(1372,1135030266030686301),(1374,8855504623404659998901),(1375,1080987070167130256),(1376,114363101986951),(1378,11806208971939372072977),(1379,9335110971468507898056),(1380,70730204160228680669446282),(1383,833263249520951440),(1384,124829671031053787297439786),(1388,16617114724944771795730637837180223498),(1390,2170465435547780508135207559380998),(1391,11142315338119445266446),(1392,19647258394225192691040270),(1395,1139543211104600252),(1401,9150639005139001606187),(1406,1058466322848465038),(1407,8634058125027780444298),(1409,1139543212648317098),(1411,927828394320977935),(1413,32644945066126123295170586),(1414,16980476085),(1416,3416427),(1418,1445717610041507888),(1419,20771479611373918284407259527203119136),(1420,132506252411087),(1421,127557241716871),(1422,23878683284360327426474001),(1424,1080959577744744497),(1425,1080943079768596527),(1426,14020088508102268911676),(1429,13577366650333239574576),(1430,702630265642000443),(1433,136904298930380),(1435,837728358858350635),(1436,91281500151093737711550502),(1437,9298140877039728304144),(1438,5050854819189338533401534304747552),(1440,136903694032953),(1441,1058466322848374941),(1443,132506252378321),(1445,136905573728361),(1446,15101141152),(1448,13577366650333239771216),(1449,119310837670022),(1450,29319845722916825407553568),(1451,12987016787981636993041),(1456,6715263390866586460175),(1457,6715398548333900587023),(1458,4612122915974116933661),(1463,14027399334),(1465,1292566082363932698),(1466,119861331779735),(1467,16980541613),(1468,1053962723422486732),(1469,11806479192865420607517),(1470,8855450584058294812829),(1471,13356005721448725102666),(1474,8892375597952793968813),(1476,29319698112917294823981070),(1478,10551803340134145040406),(1479,1121531012557775031),(1480,12765709902292852490266),(1481,62871780463815627778539664),(1482,114363102093451),(1484,9298239962829606625341),(1485,76171071410338254386724999),(1486,1139539913509396685),(1487,34156139369260888915304480),(1489,29319698112917294823981078),(1490,13577312604388730871887),(1491,9298244509318241714380),(1492,132506319249577),(1493,114857140170669537115316284),(1494,9335174029561348923596),(1495,7343049349592778218679346689310730),(1496,14697455643),(1497,13355924648406880313355),(1498,9335174032310597722319),(1499,127557241856135),(1501,1630427866926506058),(1502,8855419025868774957083),(1503,136354073067610),(1504,136905372663992),(1507,11585118260681968443421),(1508,1292583126337929242),(1509,1058462474557808840),(1510,1085491219147604103),(1511,1013428677642551441),(1512,8670987639222433071242),(1515,1121528812863414441),(1516,12483739706),(1518,309514329630138468605683433504),(1519,136904365760681),(1520,1139544862251368652),(1521,136904366031017),(1524,8043708269824413597895),(1528,851282596570955932),(1529,136905573720233),(1531,127558517113032),(1532,124258706907271),(1533,136905574195416),(1534,14020088505352482938909),(1536,94904624852840169098043423),(1537,1121528813534691528),(1538,129207314825421),(1541,75263897389753368799813815),(1542,124258706972807),(1543,70427935388440226800336913),(1544,76171514199766513588027566),(1545,1121530461929537689),(1546,8707921672962785788108),(1550,8296213655892576140887563882840074),(1551,123617277192009961460531234),(1552,139104396075189),(1555,309519165813032273038830600224),(1556,15680295474736128606282),(1557,139104395567261),(1558,127556637876393),(1559,123709018054801),(1563,64080005226082965445083276),(1564,29319808829428677921341469),(1565,139104597450957),(1568,1139543212782420168),(1569,9335174029561348849864),(1570,130306826453197),(1571,8043708243427744768027),(1572,14020088509751939129436),(1573,16644276252),(1575,1072082975572320985181528924174),(1580,1085496717980950733),(1581,827043686533867342118183862342),(1584,16980541501),(1586,1058470171206344843),(1588,1085496717980852429),(1590,14020088496554242351149),(1591,11584825526706659303450),(1592,123615100291544634567647238),(1593,11806479192865420779552),(1594,15168250022),(1595,29319845686869884500394006),(1597,63475173277808086433841299),(1599,29319808824921777947009053),(1600,132506252378272),(1603,123709555376335),(1604,1135039612953690313),(1606,114859759342597481028821024),(1607,1441253589946695712),(1608,616566981956874075930924376096),(1609,1044959370579132584),(1612,8634058098081557733406),(1613,123616834470152191827386402),(1614,132505379938449),(1615,117269494144196338226946082),(1616,10551929453568162258958),(1617,127558517203150),(1618,136903761952921),(1619,240186967199489069562191888409),(1620,52174511276858908223245567086349860904),(1624,11806479192865622130720),(1625,37781330205425513064038426),(1626,11806479192865622065184),(1627,1121528813534781646),(1628,1121528813534773422),(1629,1139547610493149365),(1631,122407096840658888262115334),(1636,65288746528717261354746001),(1637,11806208973589042167833),(1639,819754099772031030),(1640,119310837670039),(1642,122406174417886809864421391),(1648,616566981956874076480680189984),(1649,932356186829086859),(1650,1135039612953764041),(1651,119861331779730),(1652,16980025523),(1653,14698496147),(1654,127558516859049),(1655,123708950970513),(1657,123155906691105),(1661,6369300612288459218998474782474287),(1663,116562125750471),(1664,986404880519848090),(1666,8855148809893817745441),(1669,19647258443765338347929626),(1670,98416425255046),(1673,1017922379652120710),(1676,950361788171845811),(1677,32644945066125572801159182),(1678,119310502117542),(1682,19647258394225192691089440),(1683,1630414672719790122),(1685,96718677547955175890878481),(1686,120410080534685),(1687,100065759912075),(1689,136905372745894),(1690,10551929462364255281166),(1691,114363102126215),(1692,119310904795302),(1694,13578425000094364835885),(1695,139104597401805),(1696,129207784546474),(1698,12987016787981636984849),(1699,8855274911783164182555),(1701,927828388952268815),(1702,1085496717980573866),(1705,8855364996965891448886),(1706,98967590600768),(1707,9298244509318241452204),(1709,9298240006262598221958),(1712,8855491084563197567006),(1713,1085495068646342832),(1714,13289005225),(1715,27381350499),(1716,11584848044703789326362),(1718,12322906976431257542670),(1719,1058470171944501387),(1722,2957607),(1724,120410080518283),(1725,129207314391179),(1726,1008923428546789520),(1729,8892141388778314014750),(1730,1135039612953829577),(1732,136905372827824),(1735,11585037196439035723823),(1736,132506252411092),(1738,155186539079191546771280519075977541050402),(1739,13356510121307851415599),(1740,136349240868998),(1741,13355929156955920621615),(1742,100065357152390),(1743,819735405792378967),(1744,12987016787981637378080),(1745,134702188298408),(1746,139102785249468),(1748,8043735295270669844679),(1750,123159866613912),(1751,837756402579759239),(1752,8892375602350840471697),(1755,1012654900665982928595003260938),(1757,1117024664151195814),(1758,8707921672960638042284),(1761,1116991675178483832),(1762,13355924648408021327914),(1763,9298244509318241714317),(1765,124806650757288),(1766,98967590600871),(1768,120410080764061),(1771,75263934283211826116313222),(1772,9334831712004035788945),(1773,8855148803289835233310),(1774,1017926777765699718),(1775,86869069873182),(1776,1121521114201645228),(1778,264946673867810079443064709137),(1780,9187564040474582171816),(1784,83566574952471),(1785,8633913996085943459883),(1788,837756402310529047),(1789,100065758928919),(1792,37782510941182860168790047),(1795,12322780866295170981919),(1797,11806425149670160719904),(1800,1621361843598065703),(1802,23878056036510077672480790),(1803,262473514905463726972644950026),(1805,2398328957001978265617),(1807,136904298463385),(1809,131951059410991),(1811,109412398870107956040917039),(1812,16644784218),(1814,166029410197518),(1816,86441553675605619815735313),(1819,122408351372412926619615298),(1821,123315045737123898500644930),(1822,1058470171944280203),(1824,9187491979034602627275),(1826,114363102011527),(1827,123155906789409),(1830,1022417731935420554),(1833,16107044919),(1835,1058466322915647623),(1836,136905574195384),(1837,16107618416),(1839,1013430323218956441),(1840,139104396075196),(1841,8855491110951476633678),(1843,124257096294505),(1844,123705595469969),(1845,1139514620849135674),(1846,75263491412736369298186390),(1848,9298244509318241558704),(1849,9298212975316300472413),(1855,132504641462417),(1856,981870487184056384),(1857,1139547611097333965),(1861,5801348568476083368658189708288032),(1862,7600896314764337471503),(1864,747786513489713412628992614414),(1865,8855491099955487432747),(1869,136355549462640),(1870,1116976276310319127),(1872,1139547611097473229),(1874,9298239962829606887517),(1875,1134990677303369817),(1876,940910601039015841510602686524),(1878,76473450479738993235148974),(1880,9298140900131283918875),(1881,708167595791243854139286085654),(1883,9298212957725321977899),(1885,1058470170803527819),(1888,124257096310953),(1889,8670987639219748421766),(1895,9298240005718076661856),(1898,129207314800787),(1900,71032730817082911062605962),(1901,711654509541597217),(1902,1008919576832491553),(1903,5829828728713110102049),(1904,6369290704535133481679323430084634),(1906,1499182),(1910,120410416308363),(1912,120410483581067),(1916,309519165923708233881460408337),(1918,114852565058373786924490781),(1922,70730204160229230425260170),(1924,30908242657111673064529238687224348704),(1925,1058470171273437386),(1926,264946674421302480245042307086),(1928,12765561280206010277919),(1929,1053965468711075873),(1930,1008926173902356513),(1931,8855256894083166642233),(1934,11806749441829015871520),(1935,97022716900882642953830431),(1939,8855419053355559501905),(1940,109412398870107956041179215),(1941,195614173428586314130256011281),(1943,11806425149670160793647),(1945,309519165923766780676683456544),(1946,8892168412026620747834),(1949,10551893430268634284049),(1950,6125797787819870336855373083172906),(1956,10588940040805330313248),(1958,10551893412126692392977),(1964,5903665253400882323595),(1967,15200680102428179562528),(1968,136904298848416),(1969,11806740428032691372064)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568061 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x245404884a91219 0x2ccc2b2878701be 0x13c447f85b90ad6 0x35441580dd0056) (w 0x9f406c8891009e 0x1eea015ca1511fa 0x119c34885c70bea 0x243424e84b5086a)) (q (w 0x135439b834f0f3e 0x4dc2978f4d012e 0x243c50a85bb0aca 0x20ac06c8891009e) (w 0xac40a890701aa 0x37607a884d04fa 0x37206fc0011229 0x241a06eca15067a))) (q (q (w 0xaf46e883eb0002 0x1dd41d1839f08ce 0x2384562843d1c0e 0x6fc458890b0802) (w 0x213447f802b0776 0x1cdc3cf89bd0ef6 0x4dc415804f1e9a 0x3b400380dd044e)) (q (w 0x354239827d142a 0x3b648180d91122 0x396448386711889 0xe4c00088af1822) (w 0x4dc2548aab122a 0x15941848787000e 0x23845b1856b1666 0x3b427884010b72)))) (q (q (q (w 0x364448804f142a 0x20ac13e802b0776 0x37447f822701aa 0x186c5a1890c81db) (w 0xaf40008547120e 0x11b447083bd122a 0xd4c2008ab50eba 0x28e4555873707ae)) (q (w 0x224402788b103ca 0x9f401583bb01b2 0x20ac47f890f062e 0x3b450a86b101aa) (w 0x3741138007026e 0x354015840116c6 0x168a077c0d91122 0x374423384b5026e))) (q (q (w 0x1e6c33b815881eb 0x89c13e802b009e 0x11cc06e88ff062e 0x243c07780d91122) (w 0x37c06a882b01da 0xeec02780f5120e 0x135444884730056 0x3b448780ef1206)) (q (w 0x36400380d51056 0xd1206ac0dd044e 0x36667486e5078e 0x19ba06ec6a90551) (w 0x21407b40df8d4a 0x1a9415440ed8642 0x3d622b8d1c81df 0x406705830b1629))))) (q (q (q (q (w 0x22ca08cc62d0cfd 0x2eaa092c1a70356 0x1f0c55a80cb0c36 0x50a065c7c11026) (w 0xc645e08bfb06d6 0x37840084127863a 0xafa008c3af0756 0x250a09ccc03196e)) (q (w 0x232a0a2c703165a 0x33cc05781599dbe 0x10c417b8abe82bf 0x53c01f8a8082c3) (w 0x15145404163822a 0x45467385190a66 0x162c0be8d0a82d3 0xa7424088230612))) (q (q (w 0x3b6c6ef84050046 0x1ca443483dd113e 0x224c44a816914de 0x5ae0b1814b07fe) (w 0x144c0b580af0165 0x29bc0b1814b02d2 0x5a633d8c868297 0x2a040a58dd710ae)) (q (w 0x4540b1814d14de 0x58e0ca8bc88297 0x5ae41b882d1d66 0x245c0b1c1631391) (w 0x144c219416d926a 0x2d403485c916de 0x2d601885df15fa 0x10c40b8c3a91e09)))) (q (q (q (w 0xc405a85190a3a 0x27c408a85df047e 0x12046bc812882e7 0x74c03a84c482f7) (w 0x240af8cf300fe 0x74a0afc08103ea 0x57a0cec06b00ea 0x146429a81f50b76)) (q (w 0x35a20afc17b19ce 0x25f448f887b053a 0x29945478583126a 0x5ee34c81850e66) (w 0xf5c0b5877502d9 0x5ec0ce81d9044a 0x1ac03a84050046 0x142c09684670906))) (q (q (w 0x14d40a5873902be 0x4540b983ff0a32 0x1d605784c480d7 0x9c414c800107d5) (w 0x386c379843d06a6 0x1d441687750612 0x248c45a8917124a 0x338c011804b123e)) (q (w 0x10f40f3893482d7 0x5b60118095053a 0x34ac1eb88891341 0x8c0b6893b0eea) (w 0x5ee4de877b19c6 0x6541e182bb0cc9 0x5ec41e8837053a 0xdcc759873314ca)))))) (q (q (q (q (q (w 0x6fc0b58ce30046 0x27343d2416b80ea 0x1d40b584c502f7 0x5ea0b5cce30012) (w 0x338c00484c5015e 0x260c0de8a7e82f7 0x1a9428582970a7e 0x215c0b041a18096)) (q (w 0x5d40d08cfb0762 0x338c01180090d4a 0x1a643998a8f14ca 0x1464299816b02f6) (w 0xffc025806b19ce 0x45439c815f0a3a 0x1d4096814b02e6 0x1312035c17300d6))) (q (q (w 0x1ac240858b00da 0x2bcc21e406b82e6 0x1a9433289410f4a 0xe9449d40758096) (w 0x1f6425180831656 0x131c478867f1c46 0x1e94778855100ea 0x26f455a877b0166)) (q (w 0x8c04081e10e6e 0x101403680730356 0x1204289858b02fa 0x4b41ff804b0d52) (w 0x8947ac40758296 0x57c1ff869882bf 0x12a0b0c1e102fa 0x13d4321416b87fe)))) (q (q (q (w 0x22241fc86e10582 0x119c207815f0982 0x281c0b187b3037a 0x1514066898314fe) (w 0x14cc29a84310a16 0x3b8453f415f815e 0x5d6279858c82e7 0x14cc2a2866f02bd)) (q (w 0x339c0ba86a507fe 0x57e28e851902d6 0x1cec0b085450cdd 0x1a94299815f0f72) (w 0x5ac29a8ce702ea 0x7d4536415f8a32 0x312c113806682c3 0x1dec7b183d707ba))) (q (q (w 0x3acc772416b937a 0x28140b58a7e82eb 0x12c0b08a0902ea 0x339c58c885707fe) (w 0x58628c85330a6a 0x58c0b685531c2d 0x19945038f11132e 0x152c00986a51c52)) (q (w 0x1ccc39a8a8f0f5a 0x101402580231d66 0x10d41b9850b095a 0x1514679851f00ae) (w 0x14cc0af816107fe 0x1d467385190a3a 0xe40a7814b025a 0x19aa009c06b022a))))) (q (q (q (q (w 0x339c28c85330a8a 0x92c1248247029e 0x45403580390026 0x21fc071851a80eb) (w 0x92c12482470522 0x22dc76c80231a66 0x36641d883ff080a 0x8fc30788cb0412)) (q (w 0x215c2998c8681c7 0x27c403a80e31bae 0x1ac01c814f0026 0x92c33581150296) (w 0xe400982470492 0x1da2009c11500d6 0xdc05a406b828a 0x4c08a81530072))) (q (q (w 0xdc004817080eb 0x4c0a980310072 0x1d428c84310a3a 0x272c4a04013822a) (w 0x38e10288ba80eb 0x6ec00985310edd 0x54411085bc828b 0x5140098d37022a)) (q (w 0x4a0a2c013080e 0x29ec2a5414b880e 0x54e21a814f8b6a 0x2b220afc6bd1225) (w 0x4c05f8037016a 0x52c0a88d2f0072 0x11d428c40b5822a 0x14741d441618862)))) (q (q (q (w 0xdc01c80b508fe 0xde0a5811502a2 0x52408a84831b3d 0x52c0098037000e) (w 0x5463668a14816b 0x165c1c983dd04f1 0x544484886f11fa 0x6743568a4314d2)) (q (w 0x14d4299840303d6 0x2dd428e85190916 0x5840a58007028a 0x2d605a81150026) (w 0x1c05a84811b3d 0x4c08a80370292 0x2d62c580378296 0x52c26280311a25))) (q (q (w 0x7bc01b84c48293 0x36720a8c0b50026 0x2d40d881510072 0x2d60a58013022a) (w 0x93c64986531579 0x319475d83450852 0x41c11d82b10d26 0x54621787a50b8e)) (q (w 0x2ec26084c71679 0x245445985950c36 0x2fec14b8909121e 0x284c53486ad0066) (w 0x147428c853302a2 0x4c08a8039000e 0x2dd401b814b028a 0x2ec11f4039816a))))))) (q (q (q (q (q (q (w 0x4540a484c50062 0x4c01b80390186 0x13c35682a88027 0x4e0a580130063) (w 0x104a01bcc6905fd 0x70403e4039983e 0x1c6437f80d103c6 0x1d7c06782ec80fb)) (q (w 0x10ac38887d500fa 0x173c30f861d0f22 0x484293864f0ca2 0xb9c00e40b5861a) (w 0x34c118802501fe 0x313c17681e503c6 0x1fe43b0873b0e36 0xc345ab85b3016a))) (q (q (w 0x1d341bf825a816b 0x9407f82730dee 0x7940f180d30462 0x1d8439d871b05da) (w 0x9618680b50f92 0x55c03e8709008d 0x193c32882cd0502 0x34c0f28b570b66)) (q (w 0x1bfc52487ef01a2 0xc343af89df0e32 0x74384807c808f 0x7945ab85b302ae) (w 0x1f4a00ec6ff1492 0x24bc35e89fd06ee 0x108c3c187f70ca2 0x34a03ec4250842)))) (q (q (q (w 0xa6403e8719003a 0x108402382ed077a 0xc340128423000a 0xffc1bc8900800b) (w 0xa7448c892f13fa 0x1bfc3bd81e50c12 0x1d6c3af89df1622 0x251a00ec41f0836)) (q (w 0xffc48080258d5a 0x7450c8919008f 0x171c6348528803b 0x107420d861680fb) (w 0x2ee33d8432816b 0x824418808b1295 0x24bc44b8081040a 0x33e13183a88187))) (q (q (w 0x254a068c5c7061d 0x31d4219867b0d4a 0x3014159877904d2 0x171c2498947101e) (w 0x2f42069c0251202 0x31d41ff843308f6 0x171c249877904d2 0x35ba090c0251202)) (q (w 0x144c0908145890a 0x32d2069c5c701a6 0xa5c2dd895503ea 0x1a943f2895313a6) (w 0x107c20d829d0c12 0x2462090c8e7125e 0x24bc185812107fe 0x239c4a380251202))))) (q (q (q (q (w 0x13a2090c0d3129a 0x4844a78d911632 0x19fc4aa412181a6 0x1f4c3ed86190c36) (w 0x18243f2876105d2 0xc2c0238919053a 0x1084211841f0836 0x239c012892f084a)) (q (w 0x1b2a0a4c953129a 0x31145d483af0ce2 0x17b407d88af0286 0x5244a7835d168e) (w 0x1a944a98b330aca 0x9448080d30242 0x944808405128e 0x124c290823a81a7))) (q (q (w 0x24042e3847f0f4a 0x101c0614121804a 0x2dfc3f289d31ec6 0x24bc20f841b07be) (w 0x5264a780251202 0x2cc07584311885 0x7404780951062 0x225c06188e70616)) (q (w 0x5244aa8407080a 0xffc48c8121129a 0x24044978945007e 0x253c3528953004a) (w 0x186433f401d928e 0x2dfc30189550187 0x26d43ce8b11083e 0x106420d80d31296)))) (q (q (q (w 0x52628985ac8243 0x1de41348c750866 0x1dfc0ea847b090a 0x25342e3849317be) (w 0x1a944a9801d0242 0x253c0128901128e 0x942038900803b 0x52e35289468243)) (q (w 0x1a540abc07d070d 0x329428b8c4482c3 0x3bc442988af0ef2 0x152c4f08135098e) (w 0x252c497841d0a9a 0x29243ef87ad01a6 0x1e847038945007e 0x246414e86090fc6))) (q (q (w 0x251c0b0894d07fe 0x1014473841f003a 0x48444b841b0832 0x52c4a980251202) (w 0x2f5c47885b681a7 0x381c4a280d30d1e 0xa7430487e30f42 0x239c48c8161129a)) (q (w 0x52c4a9840507fe 0x106400e8121112e 0x94480841f0836 0x942028900803b) (w 0x486203889681a7 0x18243f187b7016a 0x246420f841b053a 0x240400e8949008e)))))) (q (q (q (q (q (w 0xd04349414b804a 0x120c23b87790866 0x1dfc55b8bdf03aa 0x239c0a5894d0b8e) (w 0x1a944a9803f01a6 0x25140128901128e 0x381c20288e681a7 0x252405a87b50f3e)) (q (w 0x34c0238919003a 0x94480841b0832 0x7601289010242 0x7600e86a9128d) (w 0x18da012c3dd0929 0x121c56081bb0cf6 0x7543138d410c62 0x1d9c1b283cf101a))) (q (q (w 0x1a44144865509ca 0x171c01a800b0012 0x1b1a004c3a904d2 0x1a4c396867507e2) (w 0x146434885c7085e 0x9a40058009008f 0x14542d640098752 0x6ec1f88637016b)) (q (w 0xa2411c84870986 0x3c023876681a7 0xbf43d28d4101a6 0x1a441d4840105f2) (w 0x11e00485c71a26 0xea42e3838b09c9 0x171c1c5869281a7 0x34c28c80470752)))) (q (q (q (w 0x1cf2069c00f008e 0x183412882d10dce 0x8e45e882b50682 0x99400485c707fe) (w 0x48606983a9008e 0x192c21986c10871 0x171c2f987bb0716 0x1a441d481210512)) (q (w 0xd0411c4121808e 0x14a4643414b8d26 0x4843d28d41090e 0x2402380d30296) (w 0x16e2004c5c70752 0x14a4023c43308aa 0x34e00485c71a82 0x14a433d87230d99))) (q (q (w 0x4862e380d31a82 0xec11c84830ead 0x191c1268dbb0bfa 0x2c645f4403b8b8e) (w 0x1e9431385150076 0x10bc0048d410a52 0x52e09085c701a6 0x353458c8b9b0885)) (q (w 0x246a085290c4e 0x18942e380d3085e 0x189c01d81210296 0x10bc0048d410f4a) (w 0x48609085c701a6 0x3c24384bb0e59 0x246a087a50242 0xfea090c5c701a6))))) (q (q (q (q (w 0x16e41e384bb16fa 0x18d433c86e519d2 0x34c34981211606 0x189c3d28d410a52) (w 0x3a2069c0090b8e 0x141c219853b0cf2 0x3a62dc8ce908aa 0x1dec1df8415122d)) (q (w 0x48639989bd14ca 0x114c0908e9d1d65 0x101c11384af152e 0x8ec0a883fb0562) (w 0x1b94279851507ae 0x19e43968ce9101e 0x16ec219860b03ea 0xf3c07484410876))) (q (q (w 0x183414a85c7065e 0xa5c31680d305aa 0x3a600486330a52 0x14a40748693008d) (w 0x11e00485c70c66 0x36a2074c1bb0d69 0x11c3458c15085a 0x2f2a090c5c70012)) (q (w 0x1a9c23c414b8876 0x1afc460415183ca 0x1cd44de88090ef6 0x178454b8df102a2) (w 0xac2af82290596 0xfec2028ced0812 0xf241e6854d03ea 0x13943418da307ae)))) (q (q (q (w 0x16e41ba8b0d0b7a 0x48469f86e70cfe 0x1dc074814b182a 0x171c023868b020e) (w 0x1d5a015c0d30012 0x36a432a868d0d82 0x16e401580090b8e 0x52c60a842d008f)) (q (w 0x41c00485c701d2 0x305425d85b880ef 0x41c03b84310daa 0x1cb203bc0090b8e) (w 0x1c1c58c85fb0b8e 0x171c21784310daa 0x34c03b860d0056 0x10cc252804681d3))) (q (q (w 0xad2023c0e900ee 0x324c18883ff001e 0x1b0c14182f11b46 0x31d422c87071ac6) (w 0xac00485c7085a 0x34c03b82d50c1a 0x4dc35b410781d2 0x16f40f681f5152e)) (q (w 0x93c3508be30ade 0x8c19483ff04d6 0xac14a825505f6 0x10cc2528c650882) (w 0x154404785c70d86 0x18340048107008e 0x2607480d300ee 0x48612785f50d41)))))))) (q (q (q (q (q (q (q (w 0x176c090886d1b75 0x11c63480090d86 0xb5407481070866 0x171c069802b00ee) (w 0x2740c981e28013 0x740978db68057 0x1de352804a808f 0x3c2c72b40d39282)) (q (w 0x250a074c80308fe 0x11ec21941078412 0x162c67581b68243 0x52e5b981e0825f) (w 0x214441781ff1129 0x19ec2ba41518bca 0x5ae1858a3882c7 0x269a0b6c1950295))) (q (q (w 0x2d2c5d2417188da 0x195a0bac6190dbe 0x200441f417b8cf6 0x1e8c24b41939a8e) (w 0x1a120d0c4d3033b 0x7456c41a99842 0x6f62368e9a836f 0x3a4c06d83790295)) (q (w 0x22940be86ab060e 0x6cc3148883124e 0x69c0d7893d03f6 0x23c26286d28297) (w 0x18242b185d708ce 0xe4c3f086ff0722 0xf0c06d87710ee6 0x20944cd8e930b86)))) (q (q (q (w 0x45c088817d060e 0x18a44418927114a 0x6bc49e81fb0366 0x8c0a5890f034e) (w 0x101472d40db82de 0x145c2c440db81b6 0x32a206dc16f01b6 0x1c0420a841304ee)) (q (w 0xc04570411193a6 0x52e203890e822f 0x35b44cd41b39ca6 0x2dc0f941bf92c2) (w 0x293465841c1843e 0x7a450241cb8b2a 0x28120e7c5bb0b7a 0x131c0df41d18116))) (q (q (w 0x1e7c4bf85bd0012 0x20fc04b8f3b0e6e 0x25841ff836f03a2 0x6cc45280db039e) (w 0x6fe729890f127a 0x8c59080950099 0x21844d283a7080a 0x6cc452836f107e)) (q (w 0xf7c0b8404d81b6 0x1034772417187ae 0x249c1b7804d02e2 0x7d40d988a501b6) (w 0x8a441f893d044e 0x1f42026c3ff037e 0x24f443083991c36 0x243c6f88229107e))))) (q (q (q (q (w 0x22940df8227009a 0x5c474d41cf8366 0x73c493836f0266 0x218449e804d121e) (w 0x229406d81bf044e 0x29b2026c16f0366 0x15bc5024171844e 0x10c14b89a6837f)) (q (w 0x25fc04081bf140a 0x13444181b301b6 0x2e620dfc16f12e2 0x243c09983d7037a) (w 0x92099c93d177a 0x29941d1839f0b8a 0x94c39987510536 0x18a44b882c9026a))) (q (q (w 0x4cc1b983ff124e 0x341449e80091336 0x264c07c81bf10c2 0x22940268bbd1106) (w 0x960b780db0366 0x13639785d50ec9 0x25c4099c2091c01 0xffc493804d134e)) (q (w 0x36c4bf83b10722 0x944c581b3114a 0x28140a3893d0682 0x6f6026839082df) (w 0x1cbc08a81bf9bc2 0x269c502855b05be 0x1c9c4de87bf115a 0x5bc43089710dfa)))) (q (q (q (w 0x25fc1a0893d0412 0x262c0d988a501b6 0x45672d8025804a 0x1bda0b7c01d15b9) (w 0x7437c41b3803a 0x74600e8c1c839f 0x1e3a0e9c01d0f19 0x7453e41d7803a)) (q (w 0x7a600e879083cf 0x1bb20f5c01d0855 0x7437841ef803a 0x7fe00e87fc83e3) (w 0x32fa105c01d0b4d 0x74638420d803a 0x84e00e8d948423 0x38da0bfc01d02fd))) (q (q (w 0x7471d4215803a 0x87600e8b16842f 0xe5210fc01d19a9 0x7402d4221803a) (w 0x89e00e855c80b7 0xaaa00cc01d0031 0x743fd4243803a 0x92600e82c4848f)) (q (w 0xf82125c01d0c45 0x7740c2401d803a 0x4a60ee8128830b 0x1b12101c20311b5) (w 0x13bc5ca424f83ba 0x2294314840d107e 0x1014011817d127a 0x7846b0808284cb)))))) (q (q (q (q (q (w 0x19fc76785b50a86 0x26f43b68a4902e6 0x382c45e877b0f06 0x20e02586a50046) (w 0x20c1eb86e70e05 0x24dc04a80048107 0x20c417893b112a 0x2cc26381bb1c46)) (q (w 0x15c3d284c10aa2 0x1b4039817d0902 0x144c0d5808104ca 0x101401183ff080e) (w 0x1447884c0800b 0x16289848100da 0x199453f81830819 0x2502041cc4b1502))) (q (q (w 0x162a132c6a50052 0x103449d426b8902 0xcb2139c8a3107a 0x101c13581ab000a) (w 0x7e2002c00f07fe 0x227a13bccf3084e 0x9e649b8839081a 0x16776889b0009)) (q (w 0x7d47238cef03f1 0xa2628982ac8503 0x243a146c0070d52 0x290c0198a451e12) (w 0x13bc00386ad051f 0x1426084c7051a 0x6c41408481017a 0x1a7a140c1b50356)))) (q (q (q (w 0x23c414485870d66 0x120405e84c10502 0x1ae435980448503 0x198c33f428d895a) (w 0x161c1468c43094a 0x2f426089b90502 0x140038a130902 0x1cc24080070156)) (q (w 0x2ae240858b000a 0x19fc415805911f9 0x2cc2a888f10376 0x8c50a86ad0512) (w 0x6c40da81ab0156 0x1403680070982 0x9ac03984810f4a 0x1600280070d52))) (q (q (w 0x8fc0028ed51d85 0x22aa02ccceb000a 0x213a039c991020e 0x2ae48d88930a02) (w 0x2f664c8d610181 0xf02060c46b1765 0x2182030c3bf00c2 0x824100898b1cd2)) (q (w 0x24f445281fb0936 0x6d659b893a820f 0x7ee72b847f00b1 0x224a100c5c70ecd) (w 0x752135c9170412 0x114413f42819b96 0x105420b8da106a6 0x155213fc77b0f7e))))) (q (q (q (q (w 0xc8c1f6428987ee 0x9146368a38851b 0x26f43bd8c8d183e 0xa8e0f287331026) (w 0x162a153c5c71925 0x135478642ab88fa 0x9ae1358920855b 0x7e60fb80cd03f1)) (q (w 0x8a0cfc19f08c5 0x38c00a42b18812 0x2e401140158f8e 0xa1c29a819e81c7) (w 0x1b24344419f8436 0xace7008000850f 0x274c39d87250031 0xb3c5d187c90322))) (q (q (w 0xad61ed84148033 0x1efc66586fb048d 0x26f418183050ef6 0x4d40538a311472) (w 0x171c0d442bb87be 0x23444c982ba8353 0xafe09a8799124e 0x2ea159c1dd0565)) (q (w 0xe0434740bb88ee 0x216042863d0fd2 0x1d32162c19b0045 0x276c4bc41b38366) (w 0xb2465989908593 0xb362f6838c8597 0x138a06dc0db0f99 0x21ba167c97d1ce6)))) (q (q (q (w 0x29a448488fd18fe 0x221a16ac04b0d5a 0x281c495898318fe 0x243a16bc04b0d4a) (w 0x23f4437890d0af6 0x69c63d42db9206 0x69e28b8341028e 0x26f439d87bf0339)) (q (w 0x20ac2698f4d012e 0x152452940978d5a 0x11cc26982dd8a86 0x25a173c1411056) (w 0x1ab4481847305ba 0xbbc0d282ec85e3 0x77472382d6834b 0x2b605689ac85db))) (q (q (w 0xfe420a810d1b85 0x43673083d707ee 0x267c57984691801 0xbce011892b032a) (w 0x1dec179810d0159 0x26f45328a8f1622 0x8c05383850e66 0x263c337892b080a)) (q (w 0x1a8c1f288291306 0x2852056c2ed03ba 0x1dc4cf410d880a 0x6a453f82ed9436) (w 0x8c04980ad095a 0x18844d641a9821a 0x29fc50380771282 0x43401181a9014e))))))) (q (q (q (q (q (q (w 0x37c15440ad815a 0x45a056c1dd015a 0x37e373865907ae 0x8a056c0ad1c51) (w 0x24c53f810d05da 0x43605687e70012 0x7d408bc39b04ed 0x38a405681dd021a)) (q (w 0x436168810a815b 0x372a0a0c1410095 0x18aa0d4cc2b0e42 0x17c461642d1815a) (w 0x171c7568e6085db 0xc8443142f3880a 0x18e44d8865d161a 0x1c620282ed00e2))) (q (q (w 0x20c17bc0cd1d39 0x312c57983dd02da 0x12c01181dd0d4a 0x29fc179840505ae) (w 0xa7413942f98fce 0x10cc44483d71a16 0x19b41f689b10602 0xbe41448c2b10c6)) (q (w 0x8c0ca80710876 0xbcc0ee8a7f080a 0x1992038c7e705a2 0x19e437283d7081a) (w 0x65403884f511e2 0xb4453f84050046 0x28540258a090fce 0xae4403828080e3)))) (q (q (q (w 0xa062e3800f0906 0x10cc21d85ef0d21 0xa0441083410d26 0x171c5d48c0d18d2) (w 0x5b417b8a068503 0x199453a83df0266 0x27e4504829d1bca 0x29fc02584050046)) (q (w 0x1f9c03882d10502 0x16fa038ce29142a 0x7740848edd0482 0x8242de8a068213) (w 0x77413b84f503ea 0x282405680710212 0xd8a038c0710552 0x1c450240ad8452))) (q (q (w 0x5b635e8ee48213 0x246c495892109a2 0x134413f865084ef 0x326c12186ae84ff) (w 0x3d8c1ed83d904fe 0x26f42c98ab50ef6 0x272463b8ba30e6e 0xa06268819506e6)) (q (w 0xa04025871505b9 0x25944c784d10503 0x9dc03b899711b2 0x3c9c0b64277942a) (w 0x9dc4c18979177e 0x5b608487e700e2 0x131c42f855f1101 0x267c35d83a707ba))))) (q (q (q (q (w 0x286c18589fd1c16 0x2ad43bd84050046 0x240848737137a 0x29fc1b987e702da) (w 0x4241c28ee48213 0x3794011410994fe 0x38a4084862a82db 0x18643134109942a)) (q (w 0xf641d08547052a 0x1dec7b189fd07b6 0x1cdc4de8ab50eba 0x19aa13bc30b06e6) (w 0x8940bb8dd91992 0x14a41598e9d135a 0x13f402582d70582 0x38c4096808f1086))) (q (q (w 0x8c13b8075141a 0x265c46c898f080a 0x1f9c0848a0514fe 0x42603b81dd00e2) (w 0xc2c0bbc3a113f9 0xf64202802315e6 0x1d743bd8f6307b6 0x265c1b98737137a)) (q (w 0x179c072428991b2 0x7437a82b989ba 0x342c0f783db07b2 0x138c09d830b0136) (w 0x12c0118af30a86 0x1d4506801f080a 0x265c46c898f0512 0x1c45028a7f032a)))) (q (q (q (w 0x7603b810903ba 0x2b4202816d1085 0xf7c1ee89ad110e 0x1014579401f87ae) (w 0x1dec3b683c300eb 0x267c00f80ad9ec6 0x281453f8077032a 0x1f9c038801d0012)) (q (w 0x760698a151c52 0x281c3328e690b09 0x77404082a90d4a 0x7e00e82050412) (w 0x2822038c209140d 0x7600e82a9003e 0x7e26485a10b65 0x1bec084c227048d))) (q (q (w 0x9fa0b6c01f073e 0x1e8c3f942098fde 0xc2c24c805b08ce 0x248c0ee8e8d044f) (w 0x162a13fc4d1116a 0x31d41348821090a 0x124c62c867d0866 0x12c35282c10b8e)) (q (w 0xa2650a87e7003a 0x23644d284d1044d 0x8c03b80a7132e 0xa243f385c7080a) (w 0x1dec15a8208844f 0x281c1138a148413 0xc1c2c742278c56 0xc3c5fc823b0a2e)))))) (q (q (q (q (q (w 0x143f385c70f4a 0x34c00e822708fe 0x144c2638312844f 0x29c6c885b90cfa) (w 0x55c20280230c56 0x55e00e82270fce 0x141c6ee853b1b5d 0x1ba422f86370e16)) (q (w 0x171c5ce85290b72 0xec1268dbc8477 0x9a41d48c751b76 0x124c5e88d5b08f6) (w 0x51401dc4050b8e 0x7411381570476 0x5163f385c703ba 0x19f428983070401))) (q (q (w 0x5160a28a1482af 0x110427887e70d8d 0x11fc0fd805909d6 0x51600e8227028a) (w 0x77408b407180e2 0x8ec01d411783ea 0x7e46bd8117142a 0x740ee814500e2)) (q (w 0x144c0dd403b8fce 0x1f9c01d89ef03f6 0x250201dc01d00e2 0xee0a2803b01de) (w 0x2b2038c1b304b5 0x2b6495818307ba 0xc2c10489df05d5 0x263c4d28af3014e)))) (q (q (q (w 0x8c46c89651256 0x158c533817281df 0x516495818307ba 0xc04302805b0fc9) (w 0xbb406f865f0c32 0x221c27481a90be2 0x8c57980a7028a 0x267c46c8997080a)) (q (w 0x12aa06fc5c312ca 0x17bc2748433010e 0x131c30c84670cb6 0x1f940ce8d9b0c12) (w 0xc0418181110f92 0x5145708665110e 0x8c57980a7163a 0x37c4d683df080a))) (q (q (w 0x267c4c7892b132e 0x170c025896506e6 0xec3f381dd0cde 0x30ac44340df803a) (w 0x19ac01180a7028a 0x6ce5d48777080a 0x16ac12181d70545 0x31a0ddc5430a9e)) (q (w 0x1c342338049142e 0x8dc335860901da 0x1bec11287cf0692 0x16c41238865042a) (w 0x131c26681bb0576 0x1f243f2819d003e 0x221c18183050222 0x29c332814515c2))))) (q (q (q (q (w 0xf7c0118af3163a 0x7740d989ad080a 0x267c49588d9132e 0x37c5d4896506e6) (w 0x19bc00e87e70096 0x37e01d898f03ba 0x19bc06f840501dd 0x349a06fc03b03ba)) (q (w 0x1dc427a84c10fc2 0x5140b98083011e 0x774443818307ba 0x2bcc011899f1256) (w 0x6a454e87ec8107 0x1420280830e0a 0x101404140ed8b86 0x23c3ee8ade81df))) (q (q (w 0x119c26182550c12 0x17bc1a384ed0bba 0x13d472241738876 0x1fb43bd8d2b0cca) (w 0xf7c077870515a2 0x267c49580ed135a 0x8c57985c3000a 0x3be01d801d080a)) (q (w 0x142498c0d0fd9 0x844237860883af 0x16c51287e50322 0x5342ac80e48323) (w 0x1104560803d098e 0x64201ecbb70bc2 0xf404780550c3a 0x5c5db85e102b6)))) (q (q (q (w 0xc2c38287ed1c9a 0x221c202802315e6 0x170c07789a5015a 0x37c256800503ae) (w 0x265c3f3801d0af2 0x24ac0ee866f11b2 0xb8c01d899f131e 0x4f40f2401780ee)) (q (w 0x8c417488d0807b 0x1de0d3815880ab 0xb621d84ed0059 0xf5c372867915cd) (w 0x5e00b80d2815b 0x102c18f8a9b16f1 0x98407a857681bf 0x6cc44381a90482))) (q (q (w 0x18ac35280a7028a 0xec2748d910096 0x1f9c00b84050046 0x51444340e5803a) (w 0x15dc35280a70482 0x13a46c8804b0c56 0x101401180e51b0a 0x743f380170076)) (q (w 0x3a740be8e5e81cb 0x51412c8a25110e 0x1a94053830b15e6 0x8c025862b140a) (w 0x7400b803b080a 0x32069c0d301ca 0x1b9c1fc81cd110a 0x15dc0d584a5002a))))))))) (q (q (q (q (q (q (q (q (w 0x1c8451a84f90866 0x7d42de8b4d0b76 0x40a006c0810e0a 0x29c1858d1b1762) (w 0xf7c202861b0046 0x18ac53f8a05133e 0x45c15486a514ea 0x34c3f384e9001a)) (q (w 0xec0ee801d002e 0x3606982a91412 0x12c35280ed03ad 0x7400687e70076) (w 0x30bc6958664802b 0x170c56880830ef6 0x267c0eb8af307be 0x12c3528a7514fe))) (q (q (w 0x54202802309e2 0x5c00e87e70076 0x560258a09001a 0x15dc21d8b931a71) (w 0x992041c171185e 0x78c39b875d034a 0x8e4338811d02fa 0x9541c7838b011e)) (q (w 0x34e40758e4511ea 0x1904116812b0876 0x11d45f0856d0866 0x10140118083025e) (w 0x230c29f85bd04da 0x12c00280170076 0x743f3800d03ba 0x1d45684083802a)))) (q (q (q (w 0xf7c7b185c30ef6 0x29fc502899f03ae 0x5402586a514ea 0x7401d800d0fce) (w 0x560258a090106 0x19943f684f31c89 0x1c1430782050d4a 0x1f9c02580150252)) (q (w 0x5c00e800d000a 0x2e4059400d942a 0x5c46778150802b 0x8a41ce401783ea) (w 0xee12481e2803b 0x259c4228eb11001 0x49c56740759322 0xce465b845b1782))) (q (q (w 0xc92041c5ed0dd2 0x57422d8aaf05ea 0xc7c65d8de88173 0x57422d828d0286) (w 0x17b437480d38bda 0x1ac5aa883481cb 0x18c46e640eb9572 0xdc2948c1517c6)) (q (w 0x17b400d85c710fa 0xa2c07a87f0806f 0x57422d8e830172 0x2e62f6876510ea) (w 0x35f4370845d1881 0x17b433b88750172 0x3be10785b681db 0x1df455c806b0ae1))))) (q (q (q (q (w 0xe4c1b4832b03b6 0x3d6317808d0d96 0x30dc0cd80eb0045 0x8bc07a82350286) (w 0x116c1808dc702ba 0x2e9c21888af0c32 0x15342f680ed006e 0x18bc36b40eb81de)) (q (w 0x199c1c8840a81eb 0x39646688c030207 0xed40cd8d650506 0x1d407580f50286) (w 0x322422d80ef0a9a 0xdc2f681dd02ba 0x1742075c00d01da 0x102c3c183b11492))) (q (q (w 0xe4c1808127082e 0xe2417841179782 0x45c208850516de 0x15f40768bc10096) (w 0xdc0ee80eb098e 0x249208bc00d1136 0x20b448f891b0082 0x10444e98301196a)) (q (w 0x1d44f084330f92 0x15f408b854d19ca 0x3b407584c71afa 0x3444d803703ba) (w 0x50c07d840a8083 0x57422d828d063e 0x104006889b03ba 0x3640058b5280eb)))) (q (q (q (w 0x2ddc2ad83610022 0x39a06cc5ed0d96 0x440a182d5011a 0x39e2f683210646) (w 0x2ae403588d71069 0x2e8c159856081d7 0x3ac0ec817d050e 0x101417080230c8a)) (q (w 0x36246ab8e7106e6 0x12c06c80e707a6 0x14e429886cb0a9a 0x327433d868f0ad2) (w 0xdc0208075098e 0x340ee85ed1136 0x1d634b84328083 0x3663b08e2d00b5))) (q (q (w 0xf7c2028f1f1ec5 0x256c4bc89911316 0xc5420b40e79242 0x45e700804a81d7) (w 0x231a093c7931235 0xb7c390887f075e 0x4ae02584e313fe 0xb7c43b872110fd)) (q (w 0x12c09ec4e30b2e 0x3c9c093812b09a2 0x26220a2c67717e6 0x262c1c28a1b04ee) (w 0x23244c3895b12f2 0x11b20adc3731242 0x3a340fe88711cd6 0x25fa0b8c1dd123e)))))) (q (q (q (q (q (w 0x1e7c330412b8256 0x29c39b8b890096 0x6542028023070a 0x66e1fb887e8323) (w 0x19dc5f981910279 0x26f416e8a2a827b 0x23144ac8209014e 0x4ac185804b027a)) (q (w 0x8c0ad814502e2 0x19dc3588bf3080a 0x4f6356804a8257 0x4f448441459aa6) (w 0x1524545863e827b 0x27845d186ad0f7e 0x65402582970a9a 0x4f40a28a6917b2))) (q (q (w 0x1882095c12b0f0a 0x269c20280230da6 0xd7c3be413d83ba 0x13444b383df1ec6) (w 0x5167938127027a 0x171c2238e670045 0xa944928c9b1e7a 0xac7948c8d07ce)) (q (w 0x1cec40e88131ec6 0x1f0411b89d30ec2 0x1e2c3a987c90f7e 0x43a186af0b66) (w 0x24b448d89270b2a 0x1ac40ee8923116a 0x2f720adc373001a 0xa020b8c4050e96)))) (q (q (q (w 0x5c44b3899911ba 0x34358815b027a 0x11445a88c5a827b 0x56e3ca81eb0892) (w 0x28c0f3822103c1 0x1d0c0ce85530a86 0x16cc00f859d02b6 0x2a2c55a8a4913c2)) (q (w 0x1e043c189d3137a 0x25fc1ef8f630ef6 0x23144bd8959130a 0x39c0a2813d123e) (w 0x226c09586b106e6 0x2e42073c00d0082 0x272425883790f62 0x13444d38155141a))) (q (q (w 0x5044e4413d832a 0x4f44b3819502aa 0x4f66a98f27024e 0xb1a075c39701d5) (w 0x7bc3eb82451a7a 0x5160c78c8d041a 0x31da01ec0a30079 0x3ac01e81450282)) (q (w 0x1cec55a88130056 0x1f243e187c113a6 0x249c47e85950b66 0x248c45a892d1236) (w 0xf608b89148057 0x29140e5837900c9 0x4f4358802b007a 0x10444d8a690256))))) (q (q (q (q (w 0x2422015c0e7001a 0x25e41648991040e 0x4ac073802b1242 0xae00680411136) (w 0xf60be81b90309 0x34202889b02c1 0x161c263884a8083 0x3940414065866e)) (q (w 0x10400685c90272 0xb7c5f981428107 0x2fea072c0fb0cee 0x131c19b40e78ce2) (w 0x3ae5fd80ef0ce2 0x16c41687c90341 0x22d449183011e6a 0x1ba45c280ea822f))) (q (q (w 0x13a408b845b1aae 0x8c746804b01ca 0x10404180fb080a 0x246c00681dd0bda) (w 0x17fc02d87f88083 0x9fc772405b8616 0x362041c91b0b8e 0x8c3e48e8d0616)) (q (w 0xa5c2a684051b42 0x45e48d892303ba 0x10140118e8d00b5 0x20c4928117125a) (w 0x10449381271136 0x340ee8923116a 0xec44140418056 0x266406c87f88077)))) (q (q (q (w 0x29c1858c270ca2 0x351c752803a80b7 0xee4c988d103ba 0x17aa041c4050d29) (w 0xea463a84330a26 0xa5c0418d5b04d2 0x75423d84850a52 0x171c5ef84930efe)) (q (w 0x36b41d88e588107 0x2fdc21980eb0ce2 0x8c053806509d2 0x20c2f680e5080a) (w 0x33940758cb880cb 0x101401180a700ca 0x59a032c08301ca 0x4bc0c9839100da))) (q (q (w 0xec4390804d0b16 0x21fc19386110942 0xb7c621837b0aea 0x20c0ee867f09d2) (w 0xa5c2a6867717e6 0x13600684050046 0x19dc026842d17c1 0xaaa026c00d0106)) (q (w 0x124063806d8356 0x218411280f701e6 0x131c26681bb057e 0x21c08887c9033a) (w 0x20fc18083050606 0xec1ef8b1d15c2 0x23444c989a71d26 0x123401180a703ba))))))) (q (q (q (q (q (q (w 0x173406c852a8077 0x16e268830b00b6 0x29c27484330076 0x12c1b984050046) (w 0x34032804d0106 0xee01580411136 0x67400f81bb0b61 0xc1418181110f92)) (q (w 0x269c74983df15c2 0x31e05388d11326 0x31c26882dd13c9 0x299c65440c7814e) (w 0x1dec060841303a2 0x8dc0888ad10fca 0x2b843e783050606 0x3a4c10b83df042a))) (q (q (w 0x23444c9899b134e 0x29c02d80c7014e 0xec22284050046 0x340418065009a) (w 0x10444d804b06e6 0xc047af403b8056 0x10cc2e1841115a2 0x32e2026c3df1806)) (q (w 0x10b46728b7901ce 0x8c14e84e9009a 0x257c072840512ce 0x1784080404d8106) (w 0x22fc1eb86191976 0x8c16f846d0cfe 0x16e33b8bf3080a 0xd4411b8061175d)))) (q (q (q (w 0x74c0ff87cf0f2e 0x1e242d0859d042a 0x2ad45248ea90db2 0x1e0c3b6881d1026) (w 0x3d8c3bd877d0f02 0x16c4b383df1cc6 0x257c4ae804d12c2 0x10444d80830076)) (q (w 0xac2bc800d0d62 0x1a0c0be880a8077 0x139432a8589065e 0x6dc121814e8083) (w 0x28c0c681df0422 0x2994637404d813a 0x1d4412187331936 0x327202dcba303c2))) (q (q (w 0xc0441c845b09d2 0x1b2414e8ae1163a 0x10144c8802307be 0x26244ad81dd01ca) (w 0x318457040618106 0x8c364830b053a 0x20c4c48677080a 0x82c1a88bc68183)) (q (w 0x14b426784cb03fe 0x10142ff8022818f 0x2ad459286d9018e 0x1df43c0876d1026) (w 0x3b3c1ef8f630ef6 0x1844c580c11322 0x1ac40ee80831312 0x256c4c389210af2))))) (q (q (q (q (w 0xac006803b1136 0x37c73f86b88077 0x186205811901da 0xf4a060c2e7012d) (w 0x17b418f8e7f0eae 0x3060608902818f 0x102c03080c70d5a 0x226c015803b03ba)) (q (w 0x5d2030c04b001a 0x11b433f83d7191e 0x1f243e189d3156a 0x31e14b854d1b42) (w 0x127c02d82d3026d 0x161c5bc817d024a 0x22c448581dd0b12 0x3c7436740df8602))) (q (q (w 0x2e7c3e485e113a6 0x13402d85431b42 0x168406f850b0ce2 0x186c0c088bd0b3a) (w 0x242c2e3803305b6 0x24541ef80c11162 0x150447e890f018e 0x3064818d530096)) (q (w 0x37e3b383070b11 0x594219847b0f75 0x55c06f85171ab6 0x2fda06fc25f1c7a) (w 0x2e7c10b85e1088a 0x16c09d8543039e 0x1684020850b009a 0x186c0c088bd0b3a)))) (q (q (q (w 0x22c448580df0066 0x243c063891507be 0x8c04e80a311fa 0x354c02585411402) (w 0x32a020c1dd1206 0x1f244e98cb10726 0x304019854d1b42 0x24541ef80410b8e)) (q (w 0x23f4481890f018e 0xac02580610d5a 0xae006889b0076 0x304a020c2631b99) (w 0x73c6b3404d8cf6 0x4c68684e480b7 0xeb434f89ee80c3 0x7c4389409d8952))) (q (q (w 0x16945fe40a38152 0x346412e40a98c36 0x1409740c18e5e 0x390409740c788fe) (w 0x2c1c13740cb800a 0x8a06fc0231bb6 0xb9406240e784ce 0x3ae17282b6818b)) (q (w 0x102a079c2e50649 0x184c01140f785ca 0x45e17286948223 0x344a08cc2e517a1) (w 0x10fc011412585ca 0x4ae1728de8824f 0x8a097c2e51b79 0xb9413741398f7a)))))) (q (q (q (q (q (w 0x4f61728c108277 0x8a0a0cdb10045 0xb94226414589f6 0x5561728328829f) (w 0x8a0adc2e50a11 0x2fe401141658706 0x586172816082cf 0xa9a0b8c2cd0045)) (q (w 0xb94081417585ca 0x34617280d08207 0x37a00ac0150045 0x1d4366402385ca) (w 0x339401640758be6 0x37e2ab8006805b 0x1620c0c3d708d9 0x1b4202cc47f01d2))) (q (q (w 0x2f8a03acca500ea 0x50a074c5f51946 0x32945e088fb0766 0x63e30c8546831b) (w 0x1eea0c8c0170669 0x10ca017c02f0176 0x356c05a886d0222 0x16409c8167028a)) (q (w 0x10ca05dc5c7156e 0x2d600780b502aa 0x10c4088c647025d 0xc441a2851904a2) (w 0x2adc05d80b50402 0x4be2e3878500b2 0x51624281b10b15 0x17cc0ba824d0221)))) (q (q (q (w 0x51408c847b0866 0x4462e3878502ae 0x151a02ac23300a9 0x123a08cc61b07ce) (w 0x12d2061c1810186 0x1c7c04c84d50c02 0x15346a2409984ae 0x105c3c18a49052e)) (q (w 0xb7c3908d54828b 0x2294061889882ab 0x14f20abc895113e 0x2cc33d85690a26) (w 0x64e0268bce82cf 0x6764d080991089 0x3020c9c56f0325 0x172060c72f19d2))) (q (q (w 0x56c31c828500ea 0x17b42ed814f0256 0x1d60738b1a80bb 0x34ca073c5a519c1) (w 0x1c14095c23f0472 0x1d62f68075000a 0xac40a7c00d1501 0x2ee3c280ba82b7)) (q (w 0x22ca0d0c4311759 0x27d42208d010f96 0x68614b80050342 0xfdc43188171b59) (w 0xa5c16f8be110de 0x241c271859708da 0x242447e804b0342 0x1d920d2c6770126))))) (q (q (q (q (w 0x5141c98747181e 0x694071882b062e 0x2ec484890f11fe 0x38e049815b1136) (w 0x1a742338c290ee1 0x144c0a485c30b0e 0x138414741458cf6 0x696049890f1056)) (q (w 0xacc48381450029 0x24541ef81a50096 0x243c47e88ff01c6 0x226c05d890d1212) (w 0x224200ac09302b6 0x24c00a80bb8562 0x24b4000891e802b 0x56772801481c7))) (q (q (w 0x24c0a2cee5009d 0x9f40044015802a 0x24c00a80d5018e 0x49c11640c78562) (w 0x19fc621856f0942 0x56e0148f61052e 0x49c2798e410b71 0x244021882b120e)) (q (w 0x12c44d815b122a 0x21bc448800d0306 0x23f447f801501aa 0xac404980c7121a) (w 0x7945058560802b 0x51477280148123 0x2adc01740158126 0xbe13e85c70272)))) (q (q (q (w 0x24c017800d0175 0x213409b8018805f 0x30ec65284c70726 0x19dc05c87650a9a) (w 0x23f447f84ad008a 0x1ea444d890b1162 0x3402581710c92 0x6600a80931122)) (q (w 0x241c2d2807510dd 0x6448a8c9119c2 0x226c47e88ff002a 0x660498891001a) (w 0x212c640856f02c9 0x3540e480b901de 0x5c400c890909e2 0x1924448800d0f52))) (q (q (w 0x226c0178093002a 0x158c423400d8562 0x514772800c802b 0x2dc1be400d8126) (w 0x6bc2c44019811e 0xbe00288b30a2e 0x13a03ac3e3029d 0x2e604980b7880e)) (q (w 0x3205dc42911e5 0x4cc02540c781ee 0x8f4188412792fe 0x1dfc05a81d50906) (w 0x171c0688bdf156e 0x31c01f800d1136 0x178c43940b580ea 0x12ca068c095105e)))))))) (q (q (q (q (q (w 0x56e0c88133802e 0x137426b8a5f06b5 0x15c0ca877b0bee 0x25f465a83df17ba) (w 0x26244d087f51ce6 0x2a4382887280af 0x250c713881d1022 0x124c28b85c30ab6)) (q (w 0xfc00288bb0682 0x19dc5f981548153 0x138c1598e811286 0x185405489350096) (w 0x245c49e893b126e 0x3405a80c700ea 0x4661a981188153 0x2dfc62484670afd))) (q (q (w 0x20b20aac7e51036 0x364125808f0166 0x24b4341867b02aa 0x145c2e1855b0cae) (w 0x1445b83410926 0x341858075007e 0x21d20aac923116a 0x175c2e983911816)) (q (w 0x1cbc57f843300d2 0x2aaa034c55b0026 0x23c1c983b11bf2 0x4c28a8069037a) (w 0xfc45b83410ab6 0x2a405a889b00ea 0xb7c43f4165818e 0x339c14b41718d02)))) (q (q (q (w 0x3c0d2c1710323 0x1d433b8bf302ca 0x12a0b2c89b018e 0x24840aa816501c6) (w 0x226c05a80c7124a 0x55600680a90616 0x5961a085170ab5 0x69e11f823d0c95)) (q (w 0x19dc01f800502ca 0x19dc5f981a482cb 0x1d4063889b02ca 0x27f44df8090834b) (w 0x1a41c983b1011e 0x156c0098515037a 0x69400783410096 0x1d4063800d02ca))) (q (q (w 0x55444d80a9016a 0x6a614888ca834b 0x1b6c2d287051101 0xf7c65a877d1026) (w 0x219a0d5c9891342 0xf7c0be811d0246 0x2894096813500d6 0x20e208ec25915c2)) (q (w 0x2cc41d8845043a 0xa7408e808f012a 0x195c341867b0356 0x6a41a085170096) (w 0xc2c03a803f000a 0x25ec10e40b3801a 0x54a08ec1951d62 0x219c26284c7026a))))) (q (q (q (w 0x8940788b951d4e 0x146429a806703b2 0x19e03f804b0a16 0x13bc261806f19fd) (w 0x1fe03a817b00df 0x1db43ae877b02ed 0x1fc19783c50ee2 0xf641ed884500ce)) (q (w 0x23c04a83d700d6 0x289468588dd1332 0xa74165811d1966 0x12b404980570352) (w 0x341858075007e 0x226c0aa81a50166 0x15e06380b50152 0x7a2033c2cf1311))) (q (q (w 0x164c2c882430572 0xf6c27181cf048a 0x28404d821f07b2 0x342c46e8999130a) (w 0xb2c08e8cb3144a 0x3e40258067053a 0x5540d280b300ae 0x3405a80c70616)) (w 0x2bc89b0152 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,5829734127279257632800),(1,282280554095039643588122443815),(2,14698537099),(3,1491030),(4,129207717544050),(6,13893058606),(8,1121509569329553580),(9,14161666199),(10,708148856186278416160097763342),(11,1013423726216323105),(12,747788326915214761268322197551),(13,136904969724018),(14,123709286490257),(15,12987070831176561827872),(17,6125881982251422794334598297149470),(18,8855261394934149546010),(19,1085468126852882577),(20,136904298848457),(21,67707446794700463486009375),(22,9298244509316563935414),(23,66196326395690015418892342),(24,1490977),(25,15704965226),(26,15167774855),(27,9187564045424800678002),(28,8296297847301297351307029624668192),(29,67707446794747742486003743),(30,623987673120000187162922573851),(31,136903090692231),(32,98967590592647),(33,5829734127279257419805),(34,1139547611097399374),(35,15089589791725851959306),(37,1523798),(38,1121513417552896114),(39,12214255649),(40,75263048690874751508447377),(41,1080987066475348001),(42,1360219033223684131),(43,594278926340670754100810612767),(44,9298240006267967594703),(45,4206303523861793161222),(46,9335174030110567612463),(47,9335174009766783688818),(48,8338860649461973041266),(49,75262421492581690646593590),(50,41377109984183320486060209918517182495),(51,5111746643766495661068124479029279),(52,2821383227736039758379822973852018785039499378),(53,138550948626493),(54,120410281844875),(55,954876930187968651),(56,16321974479982468995825670),(57,1135030262003892257),(58,2031802),(59,37222826182814656898420166364444377121),(60,1013396788047126561),(61,9887873682463994781706),(62,1085496717376872562),(64,10604478497),(65,1121525514529857650),(66,75264524380864901131935858),(68,896306371543924372040243961903),(69,136904298438801),(70,136904768463029),(72,708167594536608558545346224142),(73,55),(75,450653699208444753613661921302),(76,7464753769368126177029977337618449),(78,76171514199767062874284147),(81,193128923104871765245213884422),(84,594278926340670754097522278431),(85,5801279234161443785724697627803695),(86,1139543210298589245),(88,1121520014421336178),(90,129206509322398),(91,10670751777),(92,1302561),(93,76473745406943601054081170),(94,326709956585003488761982289980815722135566),(96,9335174021861546049650),(97,5132066158321991996705743103713312),(98,5829819724262903169071),(99,113811937214622),(101,616562149722123999006701109404),(102,15100747921),(103,1058454775425720434),(104,68009714593625623587160079),(105,9335174030110567825553),(106,123707273224246),(107,75262532168530987465097330),(108,1072086299564922611997035716622),(109,1080984316354281584),(110,942113),(111,100062068416537),(113,76170370253894173319446560),(114,1139547611097129074),(115,616566981956874061636870340637),(116,136904365949097),(117,1053936882281431087),(118,76473745654664671981076594),(119,1121528812863619186),(121,797231703320035375),(122,1121523862712033394),(123,102266796490799),(125,1121528810648805490),(128,34156139369243294849949728),(129,4969752433894334578095672135663663),(131,131951999451169),(132,8276094665860160089348510792810521),(133,539798683504857145659517665418),(134,4422025859583029519351496062369930),(135,1121523865665069209),(136,5050914273560595332128162867724335),(138,1080944732324888602),(139,9187564045424665706543),(140,61147023404446352143169496717835239458),(143,9335137988668561154249),(144,1058466323184050376),(146,1017922379651792943),(147,4868318102953192130102369280548895),(148,113809922727967),(149,1121528808165425286),(151,75264487766625771079516274),(153,9187491972433572274209),(155,100066162573335),(156,1121525511173849134),(157,747786512751717532398302511118),(158,76171514199766513588027439),(160,8892375602350840225838),(161,1121528810447405224),(162,3624255521),(164,1121520566727778418),(165,131952066560054),(167,16644522142),(168,86871620321313),(171,42041886280968200050169602117076254750),(172,8264852994036614610977),(173,9187491972435452084257),(174,136905372598445),(175,5030488226035647576346263380418592),(176,9187564045424867033135),(177,75264672184532410771374194),(178,9335174018014664646770),(179,616560335890402473626702037106),(180,9187582054325617811570),(181,279794096136885655473190256654),(182,3925101312742167678799194081404364583195639833),(183,264949393471234821048244518918),(184,9335174013065251586162),(185,596749668262791406232566882346),(186,8671014649823872565295),(191,15089589791726120427526),(192,139104931954749),(194,981886983817388059),(197,240187873635531824351873859613),(198,1121528812058017945),(199,7464513553994379795596193542012962),(200,9335174017465176965234),(201,75263934134594138058924146),(205,76473745420448901505458290),(206,500951145502357131265859124032465132855343),(207,7785242157768047206539),(208,42041886280971222844554698377973874742),(211,1098958582689349746),(218,1053944571681431595),(222,76473745397936951353589874),(223,626472923886319495829106376818),(224,7637668203529170501777),(227,539789010548616072404778049552),(228,1121528813467639922),(234,1058470170803470504),(244,1837523629186318408),(251,86871888822305),(255,36272091640008665385730100),(257,29319661219454987001913369),(265,18943669318712983088976300106284654626),(270,2535581007247792759326507889188896),(284,91819019944070),(286,98416089710726),(287,124804368777350),(290,14905419600110310195234),(293,1072086299564918101250582765585),(295,594273483849566670856806195226),(297,26296350451642499535708185),(300,14508844018487257410486286),(301,1324087979945549830),(309,1008908581716049953),(310,1139542662825287794),(313,579403696268572454282546380826),(316,554644895482819812788290191386),(317,34156139337730741036646417),(318,1491059),(326,132505111175313),(329,1490999),(331,139104932790386),(342,2292177231887023076820097089806350),(344,1302574),(345,4612122917624860639263),(353,11843296142911737389103),(354,1121528812326428718),(364,136902688039065),(367,139104932438130),(372,11142342363015744405542),(408,5111761502069281994995005567393822),(413,102816485367922),(414,136905372737696),(415,2312459641489936854962547059843086),(416,100617327632498),(417,842271545871089778),(418,837769598330101906),(422,5801279234161443803774831741747232),(428,12281446446),(430,1121528813467312242),(439,8855419042361449373723),(442,139103993348269),(450,86441553765684210439553055),(466,96718677764131256539545629),(485,123155906756641),(489,623997044324487255123463118962),(505,1139535512979595432),(506,9334903784441547784225),(518,19647258389713345988214801),(520,136905372573872),(549,1121528813467590829),(557,136905372598448),(562,9335174030111171772494),(566,139104932561010),(568,123709554925721),(585,1017933924591100018),(590,12322933991431280402446),(596,1121528814138679501),(604,123709286506641),(607,1085491219147604110),(625,29319845736439718850330655),(628,1053962723623813234),(639,1139544859902058653),(640,86441406191734919298015257),(646,297138556531216312811907350562),(647,76473745654661923537625202),(648,279803768244540444497489870862),(650,117112149532786),(651,120410684416114),(657,1121520016502128824),(658,7564079388915934544008),(667,1139544861378568360),(672,29319661219454985995280398),(680,1067469673812541582),(685,1139547609016713330),(689,10551803340134145040398),(697,34155069282443883503108113),(717,38884340724272059293728334676052140046),(724,91282754745888277596069930),(727,132506251944081),(738,282280554095039643588122443794),(739,15772442738),(740,15705333875),(741,981871590654828571),(753,123708950945937),(764,14508844018487257410486289),(767,111225787599529898595065903),(787,129758144053362),(788,1080966175620202557),(802,343043510197258061073494111458073199894560),(811,134154512908402),(819,134705409581170),(820,9335174021861143281778),(825,124808731189362),(827,139104933027954),(829,136905641074802),(830,120410818691186),(831,139104932954226),(835,4564076983260720467581598351704078),(839,1121528812863660146),(841,124259109585010),(845,75264524164657478226935837),(859,14206428078128464511811598),(862,36574175444396339576037408),(865,1099002568523808882),(873,8855364983772758269967),(881,911200040096166724809433808943),(896,3547451),(898,120407060537458),(903,3318029),(907,309519165923766780675810918429),(910,559615093345517799776568885302),(917,3416349),(924,86871620378763),(928,1121528814138826959),(930,827030387648830269847115128846),(932,3186983),(935,3350823),(936,19647258430245742634549270),(938,1080977166776803392),(940,1139547610761625714),(942,3481903),(944,3547439),(945,1139534962686836850),(946,1139547610493157490),(949,1139534963089514610),(950,3383611),(954,2398346971400487747601),(962,1139547610694467698),(975,3481935),(976,3514703),(979,500937519657846371587328445181204653269039),(981,120409073803378),(989,9187537018878160076914),(994,3023201),(997,1139547605325471858),(998,1080944184179867760),(1000,1531950),(1012,136905372442797),(1013,123709622419638),(1023,9298167939323516395550),(1026,67706339863979995392180257),(1030,98968060395688),(1033,3416445),(1035,136905573605529),(1036,37782916774041237999403034),(1038,3383659),(1043,1121528812259319953),(1061,9298244509318241714379),(1077,9335174021863693779058),(1082,1139547610493419634),(1084,1139547609419292786),(1092,139102516641906),(1094,18136064199188913963876366),(1095,15101263953),(1101,1523827),(1107,927827290380279867),(1111,136905372827856),(1113,819735405792378934),(1116,8634004010904221769771),(1118,34156139261156903793066016),(1123,1139547607271809138),(1129,123709756268701),(1130,13577312604387119996975),(1144,132505379938511),(1145,139104932561077),(1149,136903694557337),(1246,3383583),(1250,10588994084000791658528),(1255,76171514199766512648708300),(1257,3547457),(1263,3383599),(1264,12986944725439260139551),(1270,2629935),(1278,11806425149669892284448),(1280,7600878300365559554063),(1290,2031798),(1301,10551893420373096783894),(1304,86441406191725022686732313),(1308,19647258394216945615552526),(1313,1491008),(1314,16912924796),(1320,98967590625448),(1322,24181431311148993462222862),(1325,9335174030106943537182),(1330,3416379),(1332,14631223386),(1335,10604142622),(1339,12215107614),(1349,3383631),(1355,129203220398110),(1365,19647110820264355939139598),(1366,4612122915974116999197),(1370,3481969),(1379,9335110971468507898056),(1384,124829671031053787297439786),(1392,19647258394225192691040270),(1411,927828394320977935),(1413,32644945066126123295170586),(1416,3416427),(1422,23878683284360327426474001),(1425,1080943079768596527),(1426,14020088508102268911676),(1433,136904298930380),(1436,91281500151093737711550502),(1437,9298140877039728304144),(1440,136903694032953),(1443,132506252378321),(1456,6715263390866586460175),(1458,4612122915974116933661),(1469,11806479192865420607517),(1478,10551803340134145040406),(1479,1121531012557775031),(1491,9298244509318241714380),(1492,132506319249577),(1496,14697455643),(1498,9335174032310597722319),(1501,1630427866926506058),(1504,136905372663992),(1510,1085491219147604103),(1518,309514329630138468605683433504),(1519,136904365760681),(1520,1139544862251368652),(1528,851282596570955932),(1529,136905573720233),(1531,127558517113032),(1541,75263897389753368799813815),(1564,29319808829428677921341469),(1565,139104597450957),(1569,9335174029561348849864),(1570,130306826453197),(1571,8043708243427744768027),(1593,11806479192865420779552),(1594,15168250022),(1608,616566981956874075930924376096),(1614,132505379938449),(1615,117269494144196338226946082),(1616,10551929453568162258958),(1617,127558517203150),(1618,136903761952921),(1619,240186967199489069562191888409),(1625,37781330205425513064038426),(1626,11806479192865622065184),(1627,1121528813534781646),(1629,1139547610493149365),(1637,11806208973589042167833),(1639,819754099772031030),(1640,119310837670039),(1648,616566981956874076480680189984),(1657,123155906691105),(1669,19647258443765338347929626),(1682,19647258394225192691089440),(1686,120410080534685),(1689,136905372745894),(1690,10551929462364255281166),(1692,119310904795302),(1696,129207784546474),(1699,8855274911783164182555),(1701,927828388952268815),(1705,8855364996965891448886),(1712,8855491084563197567006),(1713,1085495068646342832),(1714,13289005225),(1722,2957607),(1729,8892141388778314014750),(1735,11585037196439035723823),(1739,13356510121307851415599),(1741,13355929156955920621615),(1746,139102785249468),(1750,123159866613912),(1762,13355924648408021327914),(1765,124806650757288),(1766,98967590600871),(1768,120410080764061),(1775,86869069873182),(1778,264946673867810079443064709137),(1785,8633913996085943459883),(1789,100065758928919),(1792,37782510941182860168790047),(1797,11806425149670160719904),(1800,1621361843598065703),(1802,23878056036510077672480790),(1805,2398328957001978265617),(1807,136904298463385),(1809,131951059410991),(1811,109412398870107956040917039),(1826,114363102011527),(1827,123155906789409),(1836,136905574195384),(1846,75263491412736369298186390),(1861,5801348568476083368658189708288032),(1862,7600896314764337471503),(1864,747786513489713412628992614414),(1865,8855491099955487432747),(1872,1139547611097473229),(1880,9298140900131283918875),(1883,9298212957725321977899),(1885,1058470170803527819),(1888,124257096310953),(1902,1008919576832491553),(1906,1499182),(1916,309519165923708233881460408337),(1918,114852565058373786924490781),(1929,1053965468711075873),(1930,1008926173902356513),(1931,8855256894083166642233),(1941,195614173428586314130256011281),(1943,11806425149670160793647),(1945,309519165923766780676683456544),(1956,10588940040805330313248),(1969,11806740428032691372064)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568061 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x23c037843117c1 0x379419f87cd107e 0x5941b7897f004a 0x31c01f80930cee) (w 0x266c493800d00ea 0x140934025816a 0xdbc08a407f924e 0x269c03f87cd01b6)) (q (w 0x226c02b898b004a 0x1d4063803f0152 0x19dc5f98170804b 0x27f44f6813a80af) (w 0x6f40348393011e 0x64400783410a2a 0x29bc0b280570026 0x228c10e830b1156))) (q (q (w 0x228444a88a5113e 0x31c03a80251126 0x2202007c00d016a 0x2d40068e8b0bc6) (w 0xb7c0df4025801e 0x21ac00981910236 0x1a6136816500ae 0x1c1432b80cb02d1)) (q (w 0x1d406383410a2e 0x1845c7839080ff 0x8fc0d3823d0472 0x31c01f800500fe) (w 0x1a4071406180ea 0x1d402580c7016a 0x1fe007889b00c2 0x24d419f804301a1)))) (q (q (q (w 0x34049893b1286 0x12c06380b500d2 0x3c44d806100ea 0x178c422409580fe) (w 0x26846858de500d6 0x3475889851d6e 0x25f402180248137 0x226c030804b016a)) (q (w 0x14b40ff4025801e 0x1b64248834b089e 0x17fc10981010c0e 0xa7430d8f331b1e) (w 0x204c55a8055004a 0x26f44ef876d103a 0x32d43bd877d0f02 0x1ac4049809b07be))) (q (q (w 0x1d406380b500d2 0x1fc007889b00c2 0x9600680950616 0x10c59185e31105) (w 0xdbc4bf89a71966 0x1fc04a80251d26 0x226c034804b00c2 0x3405a80c700ea)) (q (w 0x35d4708400f801e 0x9d4227802104b6 0x40445e8ae11a4a 0x1a44558d6107be) (w 0x228c185829d1136 0x3c4498895114a 0x31c03a86b10126 0x374007c00d016a))))) (q (q (q (q (w 0x2fcc27f819a804b 0xec433b846d00be 0xf2c00280768087 0x10cc043810a80bf) (w 0x51c0918e6d00a2 0xec467981f502b2 0xfc007805f0796 0x1ba028c0c700ea)) (q (w 0x33cc02880af009a 0x1d400783cb0762 0x113c0ff4051818e 0x3cbc36c85ff06ae) (w 0x166424889370dc6 0x186c40c8b0b0b2a 0x20443bd8771156a 0x18614e83c30eda))) (q (q (w 0x65402883d700a6 0x10c039805f1e2a 0xf2c1358f13004a 0x1d401f86b1001a) (w 0x31c0078129016a 0x5e0078129002e 0x4ec17480210145 0x206c0cc81970ec2)) (q (w 0x1ffc1eb8b2500c2 0x3c54021805100e6 0x33cc064802500be 0x1ac425683cb1c8e) (w 0x3c03a80c7007e 0x2254452830b1116 0x3405a88a3053a 0x225409980171126)))) (q (q (q (w 0x3e03a800f002e 0x119200bc08f0981 0x1baa012c4ad0952 0x18ec0ae87e9176a) (w 0x17246998bdf1b9a 0x1462f68cbb004a 0x22ba029c07d022d 0x19ec4e788f1188a)) (q (w 0x3941a085170cae 0x17e01f80050256 0x1d9408f85311815 0x17b4256804500ae) (w 0xacc48f405780be 0x1302030c921125a 0x2cec27a80699096 0xcfc2718de5011e))) (q (q (w 0x24c4a18991130a 0x1be0308067001a 0x1de49b8e011269 0x2164117803d194d) (w 0x14e426384f50a9a 0x273c5d3868f0ad2 0x17c02b897901f6 0x3444d8053018e)) (q (w 0x3c03a85ed0096 0x212c00b8ae0807b 0x17b420884e70602 0x32440ca8278802f) (w 0x5c5d3803d09ea 0xa74037807707be 0x17c02b806100ce 0x226c2f6804b00a6)))))) (q (q (q (q (q (w 0x1d4007800d018e 0x227464888aa807b 0x29bc54b805f00ae 0xf44498895113e) (w 0xf600780c700ea 0x12fc19e80e101e5 0x14442585c91d82 0x17b4225874108b6)) (q (w 0x13c403a800d018e 0x40a028c00f007a 0x9845f980c50e72 0xcf40708ba9075e) (w 0x2ccc25085510286 0x116c0e480fb021e 0x17b422580ef115e 0x34063803f00a2))) (q (q (w 0x3c01e84f100ea 0x21c04681da807b 0x39640c6814306e2 0x13d441385ed02ba) (w 0xf2c7238cf30762 0x7d403a800f018e 0x1d401e815b007a 0x1d444d812e801f)) (q (w 0xd1201ec00f080e 0x2fc459403f8176 0x156c0c880050342 0x24c03a800f007e) (w 0x2e005802e807f 0x21bc42680df1871 0x2f82017c21b0382 0x21bc10c82971b5a)))) (q (q (q (w 0xbc41584e10316 0x19dc487890903e6 0x4c089855a805f 0xbe01789068027) (w 0xf5c5888d970eb1 0x23c00c8ae10eb6 0x1f2c0058013005e 0x226c06085c3007e)) (q (w 0x2434185821d122a 0x242c484890f1be6 0x1d404988ff11fa 0x101c006803d001e) (w 0x9403a400b801e 0x324404e89068027 0x34009891500a6 0x24c47e88ff00ea))) (q (q (w 0x104c30c82c28027 0x39641c9867f015a 0x19dc06085c302e6 0x23f447f807504fa) (w 0x34049890d1be6 0x21bc0d1867c8033 0x5c2d28907139e 0xf7c13e8ce11922)) (q (w 0x4c6f98019122a 0x24c47f88fd1212 0x1d4005800f001a 0x2c203800e8017) (w 0x2f040b18e588017 0x9c401080708027 0x349410981870312 0x37cc4868d0b15c2))))) (q (q (q (q (w 0x21bc097830b07ba 0x23f4458890f01aa 0x2c006809311fe 0x3c203889b00ea) (w 0xcf40f68068801b 0x226c0e484331d42 0x3427885ed0e82 0x3c03a800b0052)) (q (w 0x2e049800f016e 0x23fc448802b1211 0x3b94006c00b0126 0x352c2a0804a801f) (w 0x5e49889370eaa 0x66005800f112a 0x3400c803b152d 0x5a00cc00b1136))) (q (q (w 0x3c006800b0076 0x22ac0ab88a8801b 0x228c268821d0d7a 0x225444c88a5113e) (w 0x3c00688931142 0x3600580191136 0x22e448d400f8562 0x229c68540178016)) (q (w 0x2c48d8c47002e 0x24c6a9815e8033 0x101c00640218016 0xa604988ff004b) (w 0x86012800f0042 0x2f744868111120d 0x354c0618915043a 0x24c47e890b1206)))) (q (q (q (w 0xc2c44d800d0016 0x101c010800f0052 0x34049814b001a 0x3c2038908801f) (w 0x71a006c093001a 0x11ec291400f9df2 0x5240ea80cd076e 0x171c09c80090036)) (q (w 0x70c03d81c48043 0xf0438785c501fa 0xe7c3958a65048a 0xa6c15087330746) (w 0x21341298b8d0ea2 0x22c4066804b1bf6 0x60c47f83dd1216 0x20ac47e80d510de))) (q (q (w 0x226c010890d0126 0xf740c185731056 0x354481889110de 0x2c04988ff11fa) (w 0x86772800d00ea 0x21bc1ee8f490ac5 0x23f406a88911402 0x96005809311fe)) (q (w 0x247c49281850d0d 0xa600588931d1a 0x26f4451838512f9 0x382c685877b053a) (w 0x2d04328402f8616 0xf63bd87ef13fa 0x21ca01fc0830011 0x225442881b504a6))))))) (q (q (q (q (q (q (w 0x29c00a4051922e 0x11b403540159462 0x41402d405787ae 0xa746c78d0b15a2) (w 0x4ec451809f014a 0xd340558055002a 0x1dec4de89df0eda 0x15c028830b1c16)) (q (w 0x12c005808b019a 0x1d40108025007e 0x295200ac89b001a 0x6d426a824f1762) (w 0x388c44a8931105e 0x3a42028c00b160e 0x277c54580230e8a 0x388c025803d137a))) (q (q (w 0x54028800b160e 0x1d4012889b007e 0x344478021001a 0x20cc09a85f88047) (w 0x5e005801710aa 0x1e8c3fc875d0131 0x20b449280d90e6e 0x2c58389230156)) (q (w 0x1e8c24e403d802e 0x28c442e881f01b2 0x11b40ce40559a6a 0x1dec7b18cb507ae) (w 0x26f455a875d0f3e 0x5c01e80550e6e 0x143200bc00b160e 0x2b844fe8ccb086e)))) (q (q (q (w 0x1fbc25b88d50ca2 0x135414e87a10ef6 0x208c451875f13be 0x222c44c88490276) (w 0x8c2b780171126 0x547118b0700a2 0xfc02586b10016 0x1d401080251136)) (q (w 0x8ac0c94015801a 0x352c2cd40238762 0x2c0498917112a 0x2ac2e5802e80a3) (w 0x15c705877b137a 0x2c04580230032 0x54028830b0096 0x3403a8025007e))) (q (q (w 0x9ca011c0211136 0x1ac014800f030a 0x14418580190662 0x2c14b86450046) (w 0x9444d803f0126 0x54010800d00ea 0xf44e28090801f 0x660058b070616)) (q (w 0x11c400c80bd1131 0x24c14b8645001e 0x54028830b0096 0x3403a8025007e) (w 0x840118b071136 0xab4451400f8016 0x224c44c889d1046 0x15bc00b800b160e))))) (q (q (q (q (w 0x1441858023001e 0x226c025803f002a 0x1d40068021004a 0x24c772890e801f) (w 0x22c6a34015801e 0xf7c58e888d107e 0xfc14b8e93134e 0x243c03a800d1136)) (q (w 0x2584493893d0126 0x3c00a86d3114a 0x18a46c740178016 0xc0c182808b0006) (w 0x96435b85a91996 0x266c532875d0ef6 0x1ccc39b89bd1d26 0x1aa409a8501007e))) (q (q (w 0x342b7804b10c2 0x264c049890f00ea 0x22944b08927127a 0x2c00780150da6) (w 0x3e44d80088007 0x16ea001c003002d 0x159425c40158446 0x1d40018015802a)) (q (w 0x37cc58e4017801a 0x23fc481882b0222 0xac400b800b0126 0x226c00188d300ae) (w 0xc203800d00ea 0x21bc6f98f2a8033 0x23f406a89031056 0x86005809311fe)))) (q (q (q (w 0x6400482b1080e 0xc006889b002e 0x53a006c0dd0007 0x1e200bc0030172) (w 0x387c0a840198116 0xc00b81f519e6 0x24c0a280028047 0x2944157810c804b)) (q (w 0x171c00d8d4117be 0x24c02781f50106 0x17742f087a68037 0x1d843f78b3904aa) (w 0x2c76e87e5103a 0x9ac789829d00e6 0x1b40ac40298006 0x2242e18f150926))) (q (q (w 0x13c22180291c4e 0x391c0058edd0126 0xc789807304d6 0x1fe438083c4805f) (w 0xc042c5864d02fa 0xd42f088050a4a 0x2c13581f517ee 0xcbc0248e47010e)) (q (w 0xf2c1d8814d0722 0xd6049804f04d2 0x366c36585d30051 0xec413585c30206) (w 0x186c049804f0796 0xc03981071e26 0xd436086c28053 0x1240bc802917ee)))))) (q (q (q (q (q (w 0x186c0178269029a 0x21c00d8f13053a 0x1cc16c804d0866 0xec4012800d0086) (w 0x2c1e58e4704d6 0x41c049804f03ea 0x640118003002e 0x2e400180170046)) (q (w 0xd6447f40038006 0x7c084400d8126 0xac01d8908802f 0x3400cc00b0126) (w 0x2c01b8050801b 0x24c447f80650006 0x24c44d800d0032 0x360a780030016))) (q (q (w 0x8b40a180fb01a9 0x17b40498141058a 0x3bc19e856f06ba 0x53c00181c9168e) (w 0x199c66883908033 0x50c72c82831aca 0x6407b80fb0022 0x2d1c6b180ef1946)) (q (w 0x3444d81c906ba 0xc0a785ed0016 0x3692008ca6f001b 0x296c43a815d0fd2) (w 0x324444e40198bda 0x140c64e889f09d2 0x2c744118d8308b6 0xa7400c88ab07be)))) (q (q (q (w 0x377c54b80fb1dca 0x224c44a88990022 0x2c049800d1122 0x374006c14f0006) (w 0xc19e8cf28023 0x9c0a1401b83ea 0xcf41e580fb010a 0x13c00d80110102)) (q (w 0x24c0a7800d03ea 0x584158400d8006 0xc006889b00ea 0x1224287819e8023) (w 0x34b42c480ed1876 0x1d4001800b0cee 0x6e00681a31136 0x162c4158c9d1095))) (q (q (w 0x24541ef8b1d09d2 0x446f985ed0036 0xc00681a30562 0x23f447f889b00ea) (w 0x24c0058903009e 0x6e158800c8023 0x226c001800b006d 0x604209401f80ea)) (q (w 0xe4c6e287e513a6 0x245402e87650b86 0x24346f985ed1922 0x44483801b003e) (w 0x23fc03a889b0006 0x2c481804f11fa 0x11b2005c0931212 0x226c16f876517e2))))) (q (q (q (q (w 0x4600180750bda 0xc00880e71229 0x13c47e88ff00ea 0x24c005886f1212) (w 0xac40b080208017 0x2c027889b002a 0x24c0018075001a 0x44007800a8023)) (q (w 0x6c2d78020801f 0x24c027800b001e 0x34203800d0006 0xa005c3bb0007) (w 0xfbc001400d8676 0x461a18002801f 0xa00ac1ad0005 0xffc001401b87aa))) (q (q (w 0x862018002803f 0xa011c3d10005 0x1c740014025878e 0xa63b58002804f) (w 0xa015c7ab0005 0x3aec001402f9ba2 0xde06b8002806b 0xa000c00b0001)) (q (w 0x1f44001400b87e6 0xf629b80028077 0xba001c3f50005 0xfa420a403f88ce) (w 0x23fc06a886f122a 0x7dc04581508087 0x29140008a688093 0xa5400d4001800e)))) (q (q (q (w 0x1360b782ee8097 0x13e18583e91179 0x23ca028c01f04f9 0x5b401c400f801e) (w 0x1efc00b8303060a 0xa7c17740398ef6 0x4c43a7804704b6 0x1d2412d804c808f)) (q (w 0x31ca026c305193e 0x1f244e9804d073e 0x4c41828047002e 0x26f40f18a2b01fe) (w 0xe44ef80a70072 0xd62418034802f 0x4f2023c5a50e2d 0x1e12026c03b00ba))) (q (q (w 0x15650a801f00a2 0x54400188890039 0x152001c0510102 0x1d54101401d803e) (w 0x15649b893110a2 0xc2c55586ad1401 0xe202bc137000e 0x243c6508aab137a)) (q (w 0x21844c988d1134e 0x15c369898b12c2 0x189a01cc137000e 0xaf41a98ab5031e) (w 0x28e439b8231052a 0x29c5158e1504b2 0x15e01d830b00a2 0x16e42a83991205)))))))) (q (q (q (q (q (q (w 0xe402d80571e2d 0x2a5c00e803b00aa 0xf2c0288137000e 0x7465b8116803b) (w 0x1442e3803b0d62 0x17cc090401d942a 0xe607481750f76 0x242e3803b0292)) (q (w 0x2600e8a1500a2 0x245406a8b7b10dd 0x2600f8008803b 0x231c02ac03d0cd1) (w 0xf406940578cee 0x15042638d53051a 0x28044818909012e 0x4dc50a86ad0cee))) (q (q (w 0xf2c01d8051000e 0xe8c14c816c807b 0x26f455582590f7e 0x213448481e5002e) (w 0x22c44858a011206 0x4dc52280330d5a 0xec004803d000e 0x2653b8a430796)) (q (w 0x11b448783d71c15 0xec14b87eb1d42 0xc04031401780a2 0x7402183a50726) (w 0x26f43bd8017148a 0x280406a81e510de 0x4dc5218a150d5a 0xc4004803b000e)))) (q (q (q (w 0x26010801f14ee 0x19dc61d8b33052d 0x104092401780a2 0xdd4563843b18ea) (w 0xec2e387630d26 0x33a00ec051003e 0xdd4008880d0882 0x171c00e8029006a)) (q (w 0x310a008c00900a2 0xa1443c8d391b5a 0x2400f8057076e 0x243a00ec051001e) (w 0x1ab45218a7702d6 0x12841eb8551011e 0xa5c59986e108da 0x1c33b801d04da))) (q (q (w 0xec028801f026e 0x7c50a80090022 0xa600f8a42803b 0x391400680370035) (w 0x209c27a83b70016 0xa470d86ad1056 0x1c00282df01d6 0x2400f803b00ba)) (q (w 0x14433b8e590726 0x11b4012855a8017 0x2c08f85750a62 0x4402280170032) (w 0x144256801f026e 0x7c50a8009003a 0x2c00183ca8017 0x2e2e380588007))))) (q (q (q (q (w 0x362ff87c513c1 0x39140138705047d 0x21bc415800d098e 0x37c30d8b6504f6) (w 0x242448689150616 0x7c049884d121e 0xec028800b000a 0xc00f8a4314ee)) (q (w 0x391441540118012 0xfa40278775098e 0x2454459886f0c36 0x1ab448780d5121a) (w 0x290c53b803b003e 0x1400580110056 0x7c09b80070006 0x7c00080510012))) (q (q (w 0x212c01740118006 0x20ac43784f5002f 0x242406f8e1b155a 0x1c3568a45109a) (w 0xb42f680130726 0x14400f803b00a6 0xac5e6812a8027 0x14c2f684f11096)) (q (w 0x6600280510076 0xa400c801314ed 0x7c0088003026e 0xc00f80010012) (w 0x2852001c01f142a 0x7c00183cb0092 0x2c01c40038042 0xec3c2814902c2)))) (q (q (q (w 0x285402885c7003e 0x1e140004009803e 0x7c50a80510012 0x152004c01f0062) (w 0x1440078677102e 0x30ec652400b8006 0xc02882970cee 0x19cc0118588801f)) (q (w 0xfc288401180a2 0x23c0b34013814e 0xec3ba8a391056 0x2d8200cc00300a2) (w 0x14401d808f02ce 0x1fe408c401b8006 0x6400d8aab01b2 0x22c435880131206))) (q (q (w 0x11c437830b1216 0x1f945dd40138076 0x391406c8467004e 0x20ac002801b005e) (w 0x3413d84c71aa6 0x11c43780130a86 0x2c18589150c36 0xec486890b121e)) (q (w 0x372a002c051000e 0xf4c11280850646 0x1442f680f5009a 0xf5c025400d8006) (w 0xec18487750bf2 0x278426380168027 0x92c3e480130a86 0x21bc00a800d1056)))))) (q (q (q (w 0x4400789150d36 0x22c4002804d0bda 0x1c01d88ff1216 0x1600482931212) (w 0x29dc002800b0001 0x7c018801f142a 0x1442b782968003 0x160008a150006)) (q (w 0x137c26d852d03d1 0x17fc77e817f0db2 0x1034487813f0c36 0xd743fc881b0eea) (w 0x2454667824b07d2 0x354486882b10de 0x290c35688b11216 0x2401d80cd000e))) (q (w 0x23ec02880b1000a 0x285400080030ade 0x8400f803114ee 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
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
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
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
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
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
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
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
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h59 h95 h96 h97 h107 h110 h114 h115 h125 h128
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u51 := (R u115 Z2594 115)
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568061 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3852,(R u1 Z8 1),(R u1 Z8 1)⟩,Z783,(R u127 (R u95 Z1594 95) 127),Z2710⟩,⟨⟨Z277,Z3956,Z277,Z277⟩,(R u18 Z986 18),Z1893,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R u1 Z420 1),Z4036,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1182,Z2056,Z3339⟩,⟨⟨Z620,Z4130,Z620,Z620⟩,(R Z1362 u31 31),(R (R Z2300 u47 47) u61 61),Z3617⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3896,(R u1 Z100 1),(R u1 Z100 1)⟩,Z810,(R u34 Z1714 34),Z2762⟩,⟨⟨Z317,Z3973,Z317,Z317⟩,Z1043,(R u98 Z1937 98),(R Z3017 u114 114)⟩,⟨⟨Z471,Z4056,Z471,Z471⟩,Z1224,(R u34 Z2119 34),Z3432⟩,⟨⟨Z647,Z4161,Z647,Z647⟩,Z1407,Z2343,Z3686⟩⟩,⟨⟨⟨Z146,Z3915,Z146,Z146⟩,(R u18 Z890 18),(R u115 Z1791 115),(R Z2800 u114 114)⟩,⟨⟨Z345,(R Z3995 u107 107),Z345,Z345⟩,(R u18 Z1083 18),(R (R Z2008 u111 111) u119 119),Z3111⟩,⟨⟨Z531,(R Z4077 u96 96),Z531,Z531⟩,Z1277,(R u59 Z2178 59),Z3491⟩,⟨Z680,(R (R Z1470 u31 31) u61 61),(R (R Z2487 u110 110) u128 128),Z3759⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3936,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u115 Z952 115),(R u98 Z1839 98),(R Z2911 u128 128)⟩,⟨⟨Z387,Z4017,Z387,Z387⟩,(R u82 Z1121 82),Z2031,(R (R (R Z3224 u110 110) u125 125) u128 128)⟩,⟨⟨Z594,Z4110,Z594,Z594⟩,(R u82 Z1319 82),Z2241,Z3543⟩,⟨(R (R Z747 u31 31) u47 47),Z1507,Z2647,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3860,(R u65 Z24 65),(R u65 Z24 65)⟩,Z787,(R u127 (R u95 Z1599 95) 127),(R (R Z2726 u55 55) u61 61)⟩,⟨⟨Z289,Z3960,Z289,Z289⟩,(R u82 Z1000 82),(R Z1901 u97 97),Z2989⟩,⟨⟨(R u65 Z434 65),Z4041,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1190,Z2063,Z3353⟩,⟨⟨Z626,Z4136,Z626,Z626⟩,(R u95 Z1372 95),(R (R (R Z2325 u110 110) u111 111) u125 125),Z3632⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3900,(R u65 Z115 65),(R u65 Z115 65)⟩,Z818,(R u34 Z1720 34),Z2778⟩,⟨⟨Z322,Z3979,Z322,Z322⟩,Z1053,(R u98 Z1950 98),(R u63 (R u59 Z3030 59) 63)⟩,⟨⟨(R Z509 u66 66),Z4062,(R Z509 u66 66),(R Z509 u66 66)⟩,(R Z1232 u96 96),(R u34 Z2131 34),Z3451⟩,⟨⟨Z652,Z4165,Z652,Z652⟩,Z1418,Z2435,Z3706⟩⟩,⟨⟨⟨Z172,Z3919,Z172,Z172⟩,(R u82 Z902 82),(R u34 Z1801 34),Z2859⟩,⟨⟨Z353,Z3999,Z353,Z353⟩,(R u18 Z1093 18),Z2013,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z543,Z4083,Z543,Z543⟩,Z1288,(R u59 Z2190 59),Z3498⟩,⟨Z700,(R u95 Z1475 95),(R (R Z2539 u97 97) u114 114),Z3764⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3940,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u115 Z963 115),Z1866,Z2922⟩,⟨⟨Z398,Z4022,Z398,Z398⟩,(R (R Z1151 u31 31) u55 55),Z2041,(R (R Z3228 u110 110) u125 125)⟩,⟨⟨Z601,(R Z4114 u107 107),Z601,Z601⟩,(R u82 Z1328 82),Z2265,Z3572⟩,⟨(R u95 Z753 95),Z1516,(R Z2670 u51 51),Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3873,(R u65 Z29 65),(R u65 Z29 65)⟩,Z793,(R (R Z1628 u31 31) u64 64),(R (R Z2748 u119 119) u125 125)⟩,⟨⟨Z302,Z3964,Z302,Z302⟩,(R u82 Z1012 82),(R u34 Z1910 34),Z2997⟩,⟨⟨(R u65 Z443 65),Z4047,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1197,Z2088,Z3380⟩,⟨⟨Z632,Z4140,Z632,Z632⟩,(R Z1391 u123 123),Z2330,Z3641⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3904,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 (R u1 Z833 1) 18),(R u98 Z1739 98),Z2783⟩,⟨⟨Z331,Z3983,Z331,Z331⟩,Z1065,Z1962,Z3071⟩,⟨⟨Z517,(R Z4067 u96 96),Z517,Z517⟩,Z1236,(R u98 Z2145 98),Z3460⟩,⟨Z659,Z1430,(R (R Z2458 u47 47) u64 64),Z3733⟩⟩,⟨⟨⟨Z185,(R Z3925 u96 96),Z185,Z185⟩,(R u82 Z910 82),(R u34 Z1813 34),(R (R Z2884 u55 55) u64 64)⟩,⟨⟨Z377,Z4009,Z377,Z377⟩,(R u82 Z1107 82),Z2019,(R (R Z3122 u123 123) u128 128)⟩,⟨⟨(R Z562 u107 107),Z4097,(R Z562 u107 107),(R Z562 u107 107)⟩,(R u18 Z1297 18),Z2227,Z3517⟩,⟨Z718,(R u95 Z1485 95),(R u34 (R u18 Z2561 18) 34),Z3774⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3945,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z972 18),Z1875,Z2946⟩,⟨⟨Z402,Z4026,Z402,Z402⟩,Z1156,Z2045,Z3319⟩,⟨⟨Z612,(R Z4120 u107 107),Z612,Z612⟩,(R u82 Z1334 82),Z2269,Z3594⟩,⟨(R u95 Z762 95),Z1534,(R u115 Z2680 115),Z3827⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3878,(R u1 Z89 1),(R u1 Z89 1)⟩,Z804,(R u34 (R u1 Z1663 1) 34),Z2753⟩,⟨⟨Z310,Z3969,Z310,Z310⟩,Z1027,(R u34 Z1922 34),Z3004⟩,⟨⟨(R u65 Z450 65),Z4051,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1212,(R (R Z2112 u97 97) u107 107),Z3397⟩,⟨⟨Z638,Z4151,Z638,Z638⟩,Z1400,Z2335,Z3670⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3909,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 (R u65 Z859 65) 82),Z1764,Z2793⟩,⟨⟨Z336,(R Z3987 u96 96),Z336,Z336⟩,Z1075,(R (R Z1984 u47 47) u55 55),(R u59 Z3079 59)⟩,⟨⟨Z524,(R Z4071 u96 96),Z524,Z524⟩,Z1265,(R u98 Z2158 98),Z3465⟩,⟨Z667,(R Z1442 u96 96),(R (R (R Z2482 u110 110) u111 111) u128 128),Z3741⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3930,(R u1 Z199 1),(R u1 Z199 1)⟩,Z934,(R u98 Z1828 98),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z383,Z4013,Z383,Z383⟩,(R u82 Z1114 82),Z2026,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z588,Z4104,Z588,Z588⟩,(R u18 Z1305 18),Z2233,Z3536⟩,⟨(R Z722 u110 110),Z1501,(R (R (R u115 Z2641 115) u119 119) u123 123),Z3800⟩⟩,⟨⟨⟨Z244,(R Z3950 u107 107),Z244,Z244⟩,(R u18 Z982 18),Z1882,(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z406,Z4032,Z406,Z406⟩,(R u95 Z1166 95),Z2052,Z3327⟩,⟨⟨Z616,Z4124,Z616,Z616⟩,(R u59 Z1351 59),Z2276,Z3613⟩,⟨Z779,Z1546,Z2690,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3854,(R u1 Z9 1),(R u1 Z9 1)⟩,Z784,(R u127 (R u95 Z1595 95) 127),(R (R Z2721 u55 55) u61 61)⟩,⟨⟨Z282,Z3957,Z282,Z282⟩,(R u82 Z997 82),Z1894,Z2965⟩,⟨⟨(R u1 Z421 1),Z4038,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1184,Z2057,Z3341⟩,⟨⟨Z621,Z4131,Z621,Z621⟩,(R u95 Z1368 95),(R (R Z2302 u47 47) u61 61),Z3618⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3897,(R u1 Z101 1),(R u1 Z101 1)⟩,Z812,(R u34 Z1715 34),Z2767⟩,⟨⟨Z318,Z3976,Z318,Z318⟩,Z1044,(R u98 Z1938 98),(R u63 (R u59 Z3019 59) 63)⟩,⟨⟨Z486,Z4057,Z486,Z486⟩,Z1227,(R u34 Z2122 34),Z3434⟩,⟨⟨Z648,Z4162,Z648,Z648⟩,Z1411,Z2344,Z3688⟩⟩,⟨⟨⟨Z161,Z3916,Z161,Z161⟩,(R u18 Z891 18),(R (R Z1794 u97 97) u107 107),(R Z2802 u114 114)⟩,⟨⟨Z346,(R Z3996 u107 107),Z346,Z346⟩,(R u18 Z1087 18),(R (R Z2009 u111 111) u119 119),Z3112⟩,⟨⟨Z536,(R Z4078 u96 96),Z536,Z536⟩,Z1280,(R u59 Z2180 59),Z3493⟩,⟨Z692,(R (R Z1471 u31 31) u61 61),Z2488,Z3761⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3937,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u115 Z953 115),(R u98 Z1841 98),Z2912⟩,⟨⟨Z389,Z4018,Z389,Z389⟩,Z1126,Z2033,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z595,Z4111,Z595,Z595⟩,(R u82 Z1322 82),Z2242,Z3553⟩,⟨(R (R Z748 u31 31) u47 47),Z1510,Z2664,Z3808⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3861,(R u65 Z25 65),(R u65 Z25 65)⟩,Z789,(R (R u95 Z1600 95) u96 96),Z2732⟩,⟨⟨Z293,Z3961,Z293,Z293⟩,(R u82 Z1007 82),(R Z1903 u97 97),Z2992⟩,⟨⟨(R u65 Z437 65),Z4042,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1191,Z2064,Z3372⟩,⟨⟨Z628,Z4137,Z628,Z628⟩,(R u95 Z1378 95),(R (R (R Z2326 u110 110) u111 111) u125 125),Z3633⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3901,(R u65 Z116 65),(R u65 Z116 65)⟩,Z821,(R u34 (R Z1729 u2 2) 34),Z2779⟩,⟨⟨Z328,Z3980,Z328,Z328⟩,Z1057,(R Z1955 u110 110),(R u63 (R u59 Z3031 59) 63)⟩,⟨⟨(R Z511 u66 66),Z4063,(R Z511 u66 66),(R Z511 u66 66)⟩,(R Z1233 u96 96),(R u34 Z2132 34),Z3452⟩,⟨⟨Z653,Z4166,Z653,Z653⟩,Z1424,Z2446,Z3716⟩⟩,⟨⟨⟨Z173,Z3922,Z173,Z173⟩,(R u82 Z903 82),(R u34 Z1803 34),(R (R Z2880 u55 55) u64 64)⟩,⟨⟨Z361,Z4000,Z361,Z361⟩,(R u18 Z1094 18),Z2014,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z544,Z4085,Z544,Z544⟩,(R u18 Z1290 18),(R Z2192 u47 47),Z3500⟩,⟨Z702,(R u95 Z1476 95),(R u34 (R u18 Z2551 18) 34),Z3765⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3941,(R u65 Z227 65),(R u65 Z227 65)⟩,Z964,Z1868,(R u59 Z2927 59)⟩,⟨⟨Z399,(R Z4023 u107 107),Z399,Z399⟩,(R (R Z1153 u31 31) u55 55),Z2042,(R (R Z3229 u110 110) u128 128)⟩,⟨⟨Z606,(R Z4115 u107 107),Z606,Z606⟩,(R u82 Z1329 82),Z2266,Z3582⟩,⟨(R u95 Z756 95),Z1525,(R Z2671 u51 51),Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3874,(R u65 Z31 65),(R u65 Z31 65)⟩,Z794,(R (R Z1629 u31 31) u64 64),(R Z2749 u119 119)⟩,⟨⟨Z305,Z3965,Z305,Z305⟩,Z1021,(R u34 Z1911 34),Z2998⟩,⟨⟨(R u65 Z446 65),Z4048,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1199,Z2096,Z3384⟩,⟨⟨Z633,Z4145,Z633,Z633⟩,Z1394,Z2331,Z3661⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3906,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 (R u1 Z836 1) 18),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2787⟩,⟨⟨Z332,Z3984,Z332,Z332⟩,Z1069,(R (R Z1979 u47 47) u55 55),(R u59 Z3073 59)⟩,⟨⟨Z518,(R (R Z4068 u96 96) u107 107),Z518,Z518⟩,Z1247,(R u98 Z2151 98),Z3462⟩,⟨Z663,Z1436,(R (R Z2459 u47 47) u64 64),Z3735⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3926,(R Z188 u66 66),(R Z188 u66 66)⟩,(R (R u82 (R Z916 u66 66) 82) u114 114),(R u34 Z1814 34),Z2897⟩,⟨⟨Z378,Z4010,Z378,Z378⟩,(R u82 Z1108 82),Z2020,Z3177⟩,⟨⟨(R Z564 u107 107),Z4099,(R Z564 u107 107),(R Z564 u107 107)⟩,(R u18 Z1299 18),Z2228,Z3519⟩,⟨(R Z719 u110 110),Z1490,(R u115 Z2623 115),Z3793⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z3946 u96 96),(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z973 18),Z1877,Z2947⟩,⟨⟨Z403,Z4029,Z403,Z403⟩,(R u95 Z1157 95),Z2046,Z3321⟩,⟨⟨Z613,(R Z4121 u107 107),Z613,Z613⟩,Z1341,(R Z2270 u107 107),Z3595⟩,⟨(R Z772 u111 111),Z1535,(R u115 Z2681 115),Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3879,(R u1 Z90 1),(R u1 Z90 1)⟩,Z805,(R u34 (R u1 Z1666 1) 34),Z2755⟩,⟨⟨Z314,(R Z3970 u107 107),Z314,Z314⟩,Z1032,(R u34 Z1923 34),Z3010⟩,⟨⟨(R u65 Z452 65),Z4053,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1214,(R (R Z2114 u97 97) u107 107),Z3399⟩,⟨⟨Z643,Z4158,Z643,Z643⟩,Z1401,Z2339,Z3680⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3910,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 (R u65 Z862 65) 82),(R u115 Z1778 115),Z2794⟩,⟨⟨Z341,(R Z3988 u96 96),Z341,Z341⟩,Z1076,Z1985,(R u59 Z3080 59)⟩,⟨⟨Z525,(R Z4074 u96 96),Z525,Z525⟩,Z1268,(R u98 Z2163 98),Z3467⟩,⟨Z668,Z1447,(R (R (R Z2484 u110 110) u111 111) u128 128),Z3745⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3931,(R u1 Z205 1),(R u1 Z205 1)⟩,(R Z941 u51 51),(R u98 Z1829 98),(R Z2908 u119 119)⟩,⟨⟨Z384,Z4014,Z384,Z384⟩,(R u82 Z1115 82),Z2027,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z590,Z4105,Z590,Z590⟩,(R u18 Z1306 18),Z2235,Z3538⟩,⟨(R Z723 u110 110),Z1502,(R (R (R u115 Z2642 115) u119 119) u123 123),Z3801⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3951,(R Z270 u2 2),(R Z270 u2 2)⟩,(R u18 Z983 18),Z1886,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨(R u1 Z411 1),Z4033,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1167,Z2053,Z3328⟩,⟨⟨Z617,Z4125,Z617,Z617⟩,(R u59 Z1356 59),Z2281,Z3614⟩,⟨Z780,(R Z1547 u96 96),Z2691,Z3847⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3856,(R u1 Z11 1),(R u1 Z11 1)⟩,Z785,(R u127 (R u95 Z1597 95) 127),(R (R Z2722 u55 55) u61 61)⟩,⟨⟨Z287,Z3958,Z287,Z287⟩,(R u82 Z998 82),Z1898,Z2966⟩,⟨⟨(R u1 Z423 1),(R Z4039 u107 107),(R u1 Z423 1),(R u1 Z423 1)⟩,Z1187,Z2059,Z3351⟩,⟨⟨Z622,Z4132,Z622,Z622⟩,Z1369,Z2320,Z3619⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3898,(R u1 Z102 1),(R u1 Z102 1)⟩,Z814,(R u34 Z1716 34),Z2768⟩,⟨⟨Z319,Z3977,Z319,Z319⟩,Z1048,(R u98 Z1943 98),(R u63 (R u59 Z3024 59) 63)⟩,⟨⟨Z497,Z4060,Z497,Z497⟩,(R Z1229 u96 96),(R u34 Z2125 34),Z3439⟩,⟨⟨Z650,Z4163,Z650,Z650⟩,Z1412,Z2345,Z3694⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3917,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u18 (R Z900 u2 2) 18),Z1799,(R Z2804 u114 114)⟩,⟨⟨Z347,Z3997,Z347,Z347⟩,(R u18 Z1088 18),(R (R Z2010 u111 111) u119 119),Z3113⟩,⟨⟨Z539,Z4079,Z539,Z539⟩,Z1282,(R u59 Z2184 59),Z3495⟩,⟨Z694,(R (R Z1473 u31 31) u61 61),(R Z2512 u51 51),Z3762⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3938,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u115 Z961 115),Z1850,(R u59 Z2914 59)⟩,⟨⟨Z392,(R Z4019 u96 96),Z392,Z392⟩,Z1129,Z2039,(R (R (R Z3226 u110 110) u125 125) u128 128)⟩,⟨⟨Z598,Z4112,Z598,Z598⟩,(R u82 Z1323 82),Z2261,Z3560⟩,⟨(R (R Z749 u31 31) u47 47),Z1513,Z2665,Z3809⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3866,(R u65 Z26 65),(R u65 Z26 65)⟩,Z791,Z1617,Z2736⟩,⟨⟨(R Z296 u66 66),Z3962,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z1009 82),Z1905,Z2994⟩,⟨⟨(R u65 Z440 65),Z4045,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1192,Z2065,Z3375⟩,⟨⟨Z630,Z4138,Z630,Z630⟩,(R u95 Z1379 95),(R (R Z2327 u110 110) u125 125),Z3635⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3902,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z824 u96 96),(R u98 Z1735 98),Z2781⟩,⟨⟨Z329,Z3981,Z329,Z329⟩,Z1058,Z1958,(R u63 (R u59 Z3037 59) 63)⟩,⟨⟨Z512,Z4064,Z512,Z512⟩,(R Z1234 u96 96),(R u34 Z2134 34),Z3456⟩,⟨⟨Z654,Z4167,Z654,Z654⟩,Z1428,Z2453,Z3719⟩⟩,⟨⟨⟨Z175,Z3923,Z175,Z175⟩,(R u82 Z906 82),(R u34 Z1810 34),(R (R Z2881 u55 55) u64 64)⟩,⟨⟨Z362,Z4003,Z362,Z362⟩,(R u18 Z1095 18),Z2016,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z546,Z4093,Z546,Z546⟩,(R u18 Z1293 18),Z2223,Z3505⟩,⟨Z703,Z1478,(R u34 (R u18 Z2557 18) 34),Z3767⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3943,(R u65 Z231 65),(R u65 Z231 65)⟩,Z970,Z1872,(R u59 Z2928 59)⟩,⟨⟨Z400,Z4024,Z400,Z400⟩,(R (R Z1154 u31 31) u55 55),Z2043,Z3317⟩,⟨⟨Z607,(R Z4116 u107 107),Z607,Z607⟩,(R u82 Z1331 82),Z2267,Z3589⟩,⟨(R u95 Z758 95),Z1532,(R u115 Z2678 115),Z3823⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3875,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z796,(R (R Z1630 u31 31) u64 64),(R (R Z2750 u119 119) u125 125)⟩,⟨⟨Z308,(R Z3966 u96 96),Z308,Z308⟩,Z1023,(R u34 Z1917 34),Z3001⟩,⟨⟨(R u65 Z447 65),Z4049,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1200,Z2100,Z3385⟩,⟨⟨Z634,Z4147,Z634,Z634⟩,Z1395,Z2332,Z3663⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3907 u107 107),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 (R u1 Z838 1) 18),Z1746,Z2788⟩,⟨⟨Z333,Z3985,Z333,Z333⟩,Z1070,(R (R Z1982 u47 47) u55 55),(R u59 Z3074 59)⟩,⟨⟨Z519,(R Z4069 u96 96),Z519,Z519⟩,Z1248,(R u98 Z2152 98),Z3463⟩,⟨Z664,Z1440,(R (R Z2460 u47 47) u64 64),Z3738⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3928,(R Z191 u66 66),(R Z191 u66 66)⟩,Z917,(R u98 Z1826 98),Z2901⟩,⟨⟨Z380,Z4011,Z380,Z380⟩,(R u82 Z1109 82),Z2021,Z3197⟩,⟨⟨Z565,Z4101,Z565,Z565⟩,(R u18 Z1302 18),Z2229,Z3521⟩,⟨(R Z720 u110 110),(R Z1498 u125 125),(R u115 Z2624 115),Z3794⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3947,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z974 18),Z1880,Z2948⟩,⟨⟨Z404,Z4030,Z404,Z404⟩,(R u95 Z1160 95),Z2047,Z3323⟩,⟨⟨Z614,(R Z4122 u107 107),Z614,Z614⟩,(R u59 Z1345 59),(R Z2271 u107 107),Z3596⟩,⟨Z777,Z1536,(R u115 Z2682 115),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3881,(R u1 Z91 1),(R u1 Z91 1)⟩,Z807,(R u34 (R u1 Z1668 1) 34),Z2756⟩,⟨⟨Z315,Z3971,Z315,Z315⟩,Z1038,(R u34 Z1924 34),(R Z3015 u114 114)⟩,⟨⟨Z455,(R Z4054 u107 107),Z455,Z455⟩,Z1215,(R (R Z2116 u97 97) u107 107),Z3424⟩,⟨⟨Z645,Z4159,Z645,Z645⟩,Z1404,Z2341,Z3682⟩⟩,⟨⟨⟨Z139,Z3913,Z139,Z139⟩,(R u82 (R u65 Z864 65) 82),Z1779,Z2795⟩,⟨⟨Z342,Z3991,Z342,Z342⟩,(R u18 Z1081 18),(R (R Z2005 u111 111) u119 119),(R u59 Z3081 59)⟩,⟨⟨Z529,(R Z4075 u96 96),Z529,Z529⟩,Z1271,(R Z2166 u110 110),Z3488⟩,⟨Z670,Z1455,(R (R (R Z2485 u110 110) u111 111) u128 128),Z3756⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3932,(R u1 Z206 1),(R u1 Z206 1)⟩,Z949,(R u98 Z1836 98),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z385,Z4015,Z385,Z385⟩,(R u82 Z1119 82),Z2028,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z591,Z4106,Z591,Z591⟩,(R u18 Z1308 18),Z2236,Z3540⟩,⟨Z724,Z1503,(R (R (R u115 Z2645 115) u119 119) u123 123),Z3803⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3952,(R Z272 u2 2),(R Z272 u2 2)⟩,(R u18 Z984 18),Z1887,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R u1 Z414 1),Z4034,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u95 Z1172 95),Z2054,Z3335⟩,⟨⟨Z618,Z4128,Z618,Z618⟩,(R u59 Z1357 59),(R (R Z2297 u47 47) u61 61),Z3615⟩,⟨Z781,(R Z1548 u96 96),(R Z2699 u114 114),Z3848⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3857,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z786,(R u127 (R u95 Z1598 95) 127),(R (R Z2724 u55 55) u61 61)⟩,⟨⟨Z288,Z3959,Z288,Z288⟩,(R u82 Z999 82),(R Z1900 u97 97),Z2978⟩,⟨⟨(R u1 Z424 1),Z4040,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1189,Z2060,Z3352⟩,⟨⟨Z624,Z4133,Z624,Z624⟩,Z1370,(R (R (R Z2323 u110 110) u111 111) u125 125),Z3620⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3899,(R u1 Z103 1),(R u1 Z103 1)⟩,Z816,(R u34 Z1719 34),Z2776⟩,⟨⟨Z320,Z3978,Z320,Z320⟩,Z1051,(R u98 Z1944 98),(R u63 (R u59 Z3025 59) 63)⟩,⟨⟨Z498,Z4061,Z498,Z498⟩,(R Z1230 u96 96),(R u34 Z2128 34),Z3446⟩,⟨⟨Z651,Z4164,Z651,Z651⟩,Z1413,Z2351,Z3703⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3918,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u82 Z901 82),(R u34 Z1800 34),(R Z2805 u114 114)⟩,⟨⟨Z352,Z3998,Z352,Z352⟩,(R u18 Z1089 18),Z2011,Z3117⟩,⟨⟨Z541,(R Z4081 u107 107),Z541,Z541⟩,Z1286,(R u59 Z2186 59),Z3496⟩,⟨Z695,(R u95 Z1474 95),(R u115 Z2525 115),Z3763⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3939,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u115 Z962 115),Z1852,(R u59 Z2916 59)⟩,⟨⟨Z395,Z4020,Z395,Z395⟩,Z1132,Z2040,(R (R (R Z3227 u110 110) u125 125) u128 128)⟩,⟨⟨Z600,Z4113,Z600,Z600⟩,(R u82 Z1325 82),Z2262,Z3561⟩,⟨(R (R Z750 u31 31) u47 47),Z1515,Z2666,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3868,(R u65 Z28 65),(R u65 Z28 65)⟩,Z792,(R Z1627 u31 31),(R (R Z2747 u119 119) u125 125)⟩,⟨⟨Z300,Z3963,Z300,Z300⟩,(R u82 Z1011 82),(R u34 Z1906 34),Z2995⟩,⟨⟨(R u65 Z441 65),Z4046,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1196,Z2077,Z3378⟩,⟨⟨Z631,Z4139,Z631,Z631⟩,(R u95 Z1384 95),(R (R Z2328 u111 111) u125 125),Z3639⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3903 u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z828 u96 96),(R u98 Z1736 98),Z2782⟩,⟨⟨Z330,Z3982,Z330,Z330⟩,Z1059,Z1959,(R u59 (R Z3042 u51 51) 59)⟩,⟨⟨Z513,(R Z4065 u96 96),Z513,Z513⟩,Z1235,(R u34 Z2137 34),Z3458⟩,⟨Z657,Z1429,(R (R Z2456 u47 47) u64 64),Z3724⟩⟩,⟨⟨⟨Z184,Z3924,Z184,Z184⟩,(R u82 Z907 82),(R u34 Z1811 34),(R (R Z2883 u55 55) u64 64)⟩,⟨⟨Z374,Z4008,Z374,Z374⟩,(R u82 Z1103 82),Z2017,(R Z3121 u123 123)⟩,⟨⟨(R Z560 u107 107),Z4095,(R Z560 u107 107),(R Z560 u107 107)⟩,(R u18 Z1296 18),Z2224,Z3506⟩,⟨Z705,(R u95 Z1484 95),(R u34 (R u18 Z2560 18) 34),Z3773⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3944,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z971 18),Z1874,Z2932⟩,⟨⟨Z401,Z4025,Z401,Z401⟩,(R (R Z1155 u31 31) u55 55),Z2044,Z3318⟩,⟨⟨Z608,(R Z4119 u107 107),Z608,Z608⟩,(R u82 Z1332 82),Z2268,Z3591⟩,⟨Z761,Z1533,(R u115 Z2679 115),Z3826⟩⟩⟩,⟨⟨⟨⟨Z88,Z3877,Z88,Z88⟩,Z797,(R (R Z1631 u31 31) u64 64),(R (R Z2752 u119 119) u125 125)⟩,⟨⟨Z309,Z3967,Z309,Z309⟩,Z1025,(R u34 Z1918 34),Z3003⟩,⟨⟨(R u65 Z449 65),(R Z4050 u96 96),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1202,Z2109,Z3395⟩,⟨⟨Z637,Z4149,Z637,Z637⟩,Z1399,Z2333,Z3665⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3908,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 (R u1 Z840 1) 18),Z1751,Z2789⟩,⟨⟨Z335,Z3986,Z335,Z335⟩,Z1072,(R (R Z1983 u47 47) u55 55),(R u59 Z3075 59)⟩,⟨⟨Z522,(R Z4070 u96 96),Z522,Z522⟩,Z1259,(R u98 Z2157 98),Z3464⟩,⟨Z665,(R Z1441 u96 96),(R Z2461 u64 64),Z3739⟩⟩,⟨⟨⟨Z194,(R Z3929 u107 107),Z194,Z194⟩,Z922,(R u98 Z1827 98),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z382,Z4012,Z382,Z382⟩,(R u82 Z1113 82),Z2025,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z574,(R Z4103 u107 107),Z574,Z574⟩,(R u18 Z1303 18),Z2230,Z3525⟩,⟨(R Z721 u110 110),Z1500,(R u115 Z2636 115),Z3799⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3949,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z981 18),Z1881,Z2958⟩,⟨⟨Z405,Z4031,Z405,Z405⟩,(R u95 Z1163 95),Z2051,Z3325⟩,⟨⟨Z615,(R Z4123 u107 107),Z615,Z615⟩,(R u59 Z1350 59),(R Z2273 u107 107),Z3602⟩,⟨Z778,Z1545,(R u115 Z2683 115),Z3831⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3895,(R u1 Z99 1),(R u1 Z99 1)⟩,Z808,(R u34 (R u1 Z1669 1) 34),Z2757⟩,⟨⟨Z316,Z3972,Z316,Z316⟩,Z1039,(R u98 Z1932 98),(R Z3016 u114 114)⟩,⟨⟨Z460,Z4055,Z460,Z460⟩,Z1218,Z2117,Z3427⟩,⟨⟨Z646,Z4160,Z646,Z646⟩,Z1406,Z2342,Z3684⟩⟩,⟨⟨⟨Z141,Z3914,Z141,Z141⟩,(R u82 (R u65 Z866 65) 82),(R u115 Z1782 115),Z2799⟩,⟨⟨Z344,Z3994,Z344,Z344⟩,(R u18 Z1082 18),(R Z2006 u111 111),(R Z3097 u64 64)⟩,⟨⟨Z530,(R Z4076 u96 96),Z530,Z530⟩,Z1274,(R u59 Z2173 59),Z3489⟩,⟨Z671,(R (R Z1469 u31 31) u61 61),(R (R Z2486 u111 111) u128 128),Z3758⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3935,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u115 Z950 115),(R u98 Z1837 98),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z386,Z4016,Z386,Z386⟩,(R u82 Z1120 82),Z2030,Z3221⟩,⟨⟨Z593,Z4109,Z593,Z593⟩,(R u82 Z1316 82),Z2240,Z3542⟩,⟨Z735,Z1504,(R (R (R u115 Z2646 115) u119 119) u123 123),Z3805⟩⟩,⟨⟨⟨Z275,Z3953,Z275,Z275⟩,(R u18 Z985 18),Z1892,(R Z2962 u123 123)⟩,⟨⟨(R u1 Z417 1),(R Z4035 u96 96),(R u1 Z417 1),(R u1 Z417 1)⟩,(R Z1178 u119 119),Z2055,Z3337⟩,⟨⟨Z619,Z4129,Z619,Z619⟩,(R u59 Z1361 59),(R (R Z2299 u47 47) u61 61),Z3616⟩,⟨Z782,(R u127 (R u95 Z1592 95) 127),Z2700,Z3849⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
