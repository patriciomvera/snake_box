import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 117661569302606) (lf 90119) (lf 90119)) (lf 127005338443943) (lf 113813078204559) (lf 3326251)) (node (lf 113811198697611) (lf 35737416622121) (lf 119311441649815) (lf 3457383)) (node (lf 100615985504407) (lf 35737953558581) (lf 1612345848116297766) (lf 128653061865496)) (node (lf 88521357582479) (lf 56630687899719) (lf 1693419988130267192) (lf 100067235512366))) (node (node (node (lf 4765048839) (lf 14362214486) (lf 4765048839) (lf 4765048839)) (lf 15637749927) (lf 62128917192721) (lf 3350935)) (node (lf 7674638256168252833928) (lf 92487031319405306755432466) (lf 103972048106303450790821912) (lf 3539313)) (node (lf 119307280507029) (lf 1531963) (lf 108807751488355205353373736) (lf 10469900316)) (node (lf 53328528793617) (lf 5973286983) (lf 1810621) (lf 12214337590))) (node (node (node (lf 13624270987) (lf 16241279072) (lf 13624270987) (lf 13624270987)) (lf 129205167055019) (lf 117661972979858) (lf 3293511)) (node (lf 12013723795) (lf 7852171315) (lf 53332555816989) (lf 3383707)) (node (lf 50029859659795) (lf 1548349) (lf 129207784521898) (lf 126454441230366)) (node (lf 88521290514576) (lf 1663051) (lf 3547567) (lf 117660227125306))) (node (node (node (lf 25840603750411) (lf 15704391786) (lf 25840603750411) (lf 25840603750411)) (lf 15906250925) (lf 14832836821) (lf 3539287)) (node (lf 17044108140551) (lf 31339772698647) (lf 106994141370980030466244642) (lf 9664593936)) (node (lf 51131384569877) (lf 1441187618913452064) (lf 134706483716307) (lf 13825761358)) (node (lf 1417385) (lf 7315628109) (lf 3440927) (lf 1876032)))) (node (node (node (node (lf 9518817198302440800262) (lf 15369617486) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1035923583082487970) (lf 113813011087502) (lf 3506479)) (node (lf 927837190414786698) (lf 62125695688721) (lf 118761685926038) (lf 3228009)) (node (lf 118208171532435) (lf 66524816023607) (lf 127558852821190) (lf 86871887822876)) (node (lf 87971601793174) (lf 98530627489893313900199942) (lf 942187) (lf 113261375242286))) (node (node (node (lf 2885787659) (lf 827482) (lf 2885787659) (lf 2885787659)) (lf 12416524425) (lf 114912858284177) (lf 3473729)) (node (lf 3422724115) (lf 133603213615283) (lf 119311240331416) (lf 3342709)) (node (lf 7969714099905612644488) (lf 3959840811) (lf 1925227) (lf 10940039198)) (node (lf 35736342732817) (lf 5436416009) (lf 3162371) (lf 12214550582))) (node (node (node (lf 1155085) (lf 15704342629) (lf 1155085) (lf 1155085)) (lf 8633859947400709554314) (lf 6241820755) (lf 3359055)) (node (lf 14161436819) (lf 7852236853) (lf 14832803997) (lf 10939924496)) (node (lf 85232590957988797898440714) (lf 35738221977629) (lf 15906726061) (lf 10604183582)) (node (lf 417827) (lf 99740291233316286277107722) (lf 3522833) (lf 15369453626))) (node (node (node (lf 43432789794823) (lf 983152) (lf 43432789794823) (lf 43432789794823)) (lf 1360113478899417126) (lf 14832803989) (lf 3375457)) (node (lf 30238650327059) (lf 1396146124410372118) (lf 1089999767986790562) (lf 86871619387416)) (node (lf 121508719763613) (lf 614467) (lf 134156727894226) (lf 1335386)) (node (lf 1876141) (lf 13758980237) (lf 3178789) (lf 16241279040)))) (node (node (node (node (lf 10872832138) (lf 133054732320846) (lf 10872832138) (lf 10872832138)) (lf 3288670247) (lf 62128917192783) (lf 3309875)) (node (lf 82209907429036952849072140) (lf 62126769446929) (lf 66526426882133) (lf 3309933)) (node (lf 963857191877664914) (lf 66524816023593) (lf 1908841) (lf 102265050841116)) (node (lf 1318945) (lf 127007486189767) (lf 876603) (lf 11677769774))) (node (node (node (lf 5033287691) (lf 917594) (lf 5033287691) (lf 5033287691)) (lf 32438747504683) (lf 47834460741651) (lf 3178821)) (node (lf 3422773267) (lf 133602945163411) (lf 6241869851) (lf 3449251)) (node (lf 7969822190145161560200) (lf 103916399648923) (lf 7181262891) (lf 10603724830)) (node (lf 53328528744465) (lf 15638012103) (lf 3285391) (lf 126456051843126))) (node (node (node (lf 112711552868493) (lf 16241279077) (lf 112711552868493) (lf 112711552868493)) (lf 4094042157) (lf 5973385237) (lf 3539279)) (node (lf 86321931657363) (lf 12148170901) (lf 53332555800609) (lf 9664200720)) (node (lf 102814874558611) (lf 12685107381) (lf 1657386792527921200) (lf 12215148598)) (node (lf 1466531) (lf 129206509461643) (lf 3375385) (lf 133053390143546))) (node (node (lf 87420906365067) (lf 792729753094504590) (lf 48934106587207) (lf 3514795)) (node (lf 47830836371463) (lf 100617327796375) (lf 958565) (lf 102264782405656)) (node (lf 8117414157133615939724) (lf 11953940565911115726914) (lf 2007157) (lf 15704342563)) (node (lf 30239724216359) (lf 8707854109071898132620) (lf 3309861) (lf 737347)))) (node (node (node (node (lf 2617368583) (lf 14362124374) (lf 2617368583) (lf 2617368583)) (lf 7046897705) (lf 62127843418129) (lf 3473719)) (node (lf 7674566190327676371080) (lf 97318323159184) (lf 66526426882073) (lf 3441009)) (node (lf 31338296188951) (lf 101717040857256) (lf 66528037642313) (lf 10469720092)) (node (lf 18144022437905) (lf 126457663258823) (lf 2007261) (lf 11677859886))) (node (node (node (lf 11476770955) (lf 1876064) (lf 11476770955) (lf 11476770955)) (lf 102815948431499) (lf 133605092925651) (lf 3342661)) (node (lf 10403094675) (lf 8929061900174174208146) (lf 12765561280206010400794) (lf 3187075)) (node (lf 32437673631771) (lf 103366643826842) (lf 129207851638955) (lf 10603937822)) (node (lf 88521357631633) (lf 14027399305) (lf 3350935) (lf 12214796342))) (node (node (node (lf 25839664226315) (lf 128658296356966) (lf 25839664226315) (lf 25839664226315)) (lf 12684992683) (lf 14564368595) (lf 3359063)) (node (lf 954862087519248530) (lf 16443187381) (lf 1585320401323032608) (lf 9664413712)) (node (lf 711654513434574986) (lf 12685058205) (lf 7852679267) (lf 1335360)) (node (lf 10773348927599370633250) (lf 7315497035) (lf 3244315) (lf 14362001472))) (node (node (lf 113810124972175) (lf 96218677297294) (lf 1540279456911376406) (lf 3309923)) (node (lf 84023517546404981246148614) (lf 828762948696850582) (lf 2007269) (lf 117657945423896)) (node (lf 1288047087694594070) (lf 125358554317000) (lf 16443662517) (lf 16241279011)) (node (lf 88858040197222780681601030) (lf 1504246261309030414) (lf 3309863) (lf 15704342595))))) (node (node (node (node (node (lf 155655) (lf 13825163342) (lf 155655) (lf 155655)) (lf 127005875314855) (lf 114363102478534) (lf 3359023)) (node (lf 113811198828687) (lf 62125695688745) (lf 118211661586583) (lf 3506535)) (node (lf 118208171548823) (lf 66524279136309) (lf 1612345848116068390) (lf 10201464856)) (node (lf 87421577519247) (lf 56630687948871) (lf 1693419988130136120) (lf 102266258800686))) (node (node (node (lf 92919001391241) (lf 133055269191766) (lf 92919001391241) (lf 92919001391241)) (lf 12416589993) (lf 101553310987325458780586000) (lf 3375425)) (node (lf 1204243) (lf 102816619602099) (lf 119311441764505) (lf 3178869)) (node (lf 119307817394325) (lf 4094124083) (lf 128108608430249) (lf 133051376877596)) (node (lf 53330676293663) (lf 7047028807) (lf 16443613405) (lf 12214362166))) (node (node (node (lf 11476885643) (lf 983136) (lf 11476885643) (lf 11476885643)) (lf 129204361715851) (lf 133055135768722) (lf 3162443)) (node (lf 14161207443) (lf 4094107701) (lf 51133398229021) (lf 83572547584016)) (node (lf 32437673615371) (lf 35738222026805) (lf 1941613) (lf 128653464518686)) (node (lf 88521156264080) (lf 50033081294923) (lf 3383707) (lf 12482986042))) (node (node (node (lf 43432789794827) (lf 133056611369066) (lf 43432789794827) (lf 43432789794827)) (lf 15906349229) (lf 16443449557) (lf 3211609)) (node (lf 30238650343447) (lf 1396146674501828646) (lf 133606435250403) (lf 133050571571216)) (node (lf 85837127663781805736280084) (lf 1441187618913386528) (lf 134706483716275) (lf 14362001443)) (node (lf 1482921) (lf 14027432139) (lf 3473695) (lf 15435874368)))) (node (node (node (node (lf 1204363) (lf 126457662455886) (lf 1204363) (lf 1204363)) (lf 1035927981128999074) (lf 1712209) (lf 3522863)) (node (lf 927837191354310794) (lf 62126769446957) (lf 118761685827734) (lf 3342697)) (node (lf 118209782145171) (lf 66524279136297) (lf 127558852821158) (lf 10940022812)) (node (lf 87971601793166) (lf 98531217785703672605851654) (lf 942171) (lf 117659421818926))) (node (node (node (lf 5033271307) (lf 1876058) (lf 5033271307) (lf 5033271307)) (lf 15637881001) (lf 114912656949392) (lf 3506497)) (node (lf 1812127763) (lf 133602810945683) (lf 6241869907) (lf 3252619)) (node (lf 7969822190145161576596) (lf 3959840795) (lf 7315742819) (lf 95668115193886)) (node (lf 53328528777233) (lf 7047159881) (lf 3187075) (lf 12214599734))) (node (node (node (lf 86321394720907) (lf 15705350250) (lf 86321394720907) (lf 86321394720907)) (lf 1417261) (lf 7852433491) (lf 3440975)) (node (lf 7748434236364146507923) (lf 7852171285) (lf 14832738461) (lf 95667175669776)) (node (lf 87421711769747) (lf 35738221912093) (lf 1067481769849749676) (lf 11677319203)) (node (lf 811043) (lf 129206509478091) (lf 3293461) (lf 126456320278586))) (node (node (node (lf 43433863536647) (lf 16241328242) (lf 43433863536647) (lf 43433863536647)) (lf 1360113478899417102) (lf 16443416725) (lf 3440993)) (node (lf 47830836371475) (lf 101717107957927) (lf 827491) (lf 10939990040)) (node (lf 121506572181645) (lf 680003) (lf 134156727894194) (lf 786467)) (node (lf 1876149) (lf 14832771277) (lf 3195173) (lf 983104)))) (node (node (node (node (lf 1006706695) (lf 13825409102) (lf 1006706695) (lf 1006706695)) (lf 3825541159) (lf 53331750412305) (lf 3326259)) (node (lf 82209907429036952849072136) (lf 97318524526737) (lf 66526963769431) (lf 3342701)) (node (lf 963870386017198226) (lf 66524816023577) (lf 66528037642343) (lf 10469507100)) (node (lf 18144022470681) (lf 127008023060679) (lf 745531) (lf 15369355310))) (node (node (node (lf 2885902347) (lf 16241279066) (lf 2885902347) (lf 2885902347)) (lf 90068884532266470469812234) (lf 63228026216531) (lf 3195205)) (node (lf 5570256915) (lf 133603213598867) (lf 6107586635) (lf 3473785)) (node (lf 1269787) (lf 103916399583387) (lf 130307900334283) (lf 10603749406)) (node (lf 53330676293657) (lf 13490512009) (lf 3293443) (lf 128655075131446))) (node (node (node (lf 918828891648401546) (lf 16242221170) (lf 918828891648401546) (lf 918828891648401546)) (lf 3288702989) (lf 7852499029) (lf 3178833)) (node (lf 99516339658901) (lf 16443154611) (lf 53332287299617) (lf 9664225296)) (node (lf 102814874558603) (lf 103916399599773) (lf 1657386792527724592) (lf 12482723875)) (node (lf 1859747) (lf 113263389532298) (lf 3424537) (lf 12483231802))) (node (node (lf 96216999387275) (lf 96768768688294) (lf 1540279456911474758) (lf 3539297)) (node (lf 47832447049751) (lf 828762948696850582) (lf 1876195) (lf 10201071640)) (node (lf 8117414155484147122316) (lf 1679561) (lf 66528306159701) (lf 15704809578)) (node (lf 30239724199943) (lf 1695823) (lf 3326245) (lf 786499)))) (node (node (node (node (lf 4764852231) (lf 15369683030) (lf 4764852231) (lf 4764852231)) (lf 11879653543) (lf 62128917192777) (lf 3506487)) (node (lf 7674638247921714299016) (lf 1466419) (lf 66526963769429) (lf 3457393)) (node (lf 48930482233367) (lf 101717040857240) (lf 66528037642281) (lf 10469769244)) (node (lf 35736342749209) (lf 126458200129735) (lf 2007229) (lf 133052584837166))) (node (node (node (lf 13624254603) (lf 15435874400) (lf 13624254603) (lf 13624254603)) (lf 129205167038635) (lf 118211795902611) (lf 3162439)) (node (lf 12013707411) (lf 1482805) (lf 1810525) (lf 3219847)) (node (lf 50029859676187) (lf 103366643761306) (lf 129758144512202) (lf 10603986974)) (node (lf 88521357598865) (lf 15638143177) (lf 3449251) (lf 12482773050))) (node (node (node (lf 25840603766799) (lf 15435956326) (lf 25840603766799) (lf 25840603766799)) (lf 11611234445) (lf 14832804051) (lf 3424599)) (node (lf 954862087519273109) (lf 12685058197) (lf 1585320401054597152) (lf 9664462864)) (node (lf 1286173) (lf 12684992669) (lf 7852679251) (lf 548899)) (node (lf 1384611) (lf 6241787981) (lf 3391773) (lf 737344))) (node (node (lf 113811198713999) (lf 1450033) (lf 1540278906820018198) (lf 3342691)) (node (lf 87421443301523) (lf 101167352037526) (lf 1892455) (lf 10201284632)) (node (lf 1288047087694594062) (lf 1630279) (lf 1103514964915290292) (lf 16241680498)) (node (lf 88859811084653856798556166) (lf 1504245711217672206) (lf 3162411) (lf 917571))))) (node (node (node (node (node (lf 548875) (lf 13825212494) (lf 548875) (lf 548875)) (lf 127005875364007) (lf 114363102478478) (lf 3440943)) (node (lf 783713206245908618) (lf 35737416622097) (lf 118761685926086) (lf 3539303)) (node (lf 118209782161559) (lf 35737953558569) (lf 1612345298024710182) (lf 133051108442136)) (node (lf 720663361889681550) (lf 47834057990151) (lf 1693419987324829752) (lf 11677466670))) (node (node (node (lf 110511187435657) (lf 14362280022) (lf 110511187435657) (lf 110511187435657)) (lf 11879653513) (lf 101553901283135817486237712) (lf 3408193)) (node (lf 1543675923) (lf 133602945179827) (lf 119311441666201) (lf 3277173)) (node (lf 119309428072601) (lf 4094124075) (lf 128108541542568) (lf 10469965852)) (node (lf 35736342732825) (lf 5973352521) (lf 16443613373) (lf 113261912113206))) (node (node (node (lf 13624369291) (lf 15435874405) (lf 13624369291) (lf 13624369291)) (lf 129205167022219) (lf 1744981) (lf 3244363)) (node (lf 12013756563) (lf 3825639445) (lf 53332555767837) (lf 85771570872336)) (node (lf 50029859659787) (lf 35738222026797) (lf 13429720636300764741676) (lf 10604118046)) (node (lf 319523) (lf 58829979639883) (lf 3211535) (lf 12483035194))) (node (node (node (lf 43433863536651) (lf 15704457322) (lf 43433863536651) (lf 43433863536651)) (lf 1433647) (lf 14564368533) (lf 3539291)) (node (lf 47830836387863) (lf 1396146674501828630) (lf 1053968771944571042) (lf 9664659472)) (node (lf 85837127663781805736280076) (lf 1441187618644951072) (lf 134706483585203) (lf 14362632278)) (node (lf 1876137) (lf 14832738507) (lf 3490079) (lf 15704342592)))) (node (node (node (node (lf 1335435) (lf 128656685744206) (lf 1335435) (lf 1335435)) (lf 1035927981531652258) (lf 62127843434573) (lf 3162419)) (node (lf 1187857) (lf 35737416572945) (lf 118211594469526) (lf 3178861)) (node (lf 118209782210711) (lf 66524279136281) (lf 127558852591782) (lf 95667980976156)) (node (lf 87971601760398) (lf 98531217821732469624815622) (lf 942139) (lf 11677679662))) (node (node (node (lf 1812062219) (lf 15435874394) (lf 1812062219) (lf 1812062219)) (lf 15637749897) (lf 1728595) (lf 3522881)) (node (lf 3422740499) (lf 102816619585683) (lf 6241869899) (lf 3375481)) (node (lf 7969822186296669536392) (lf 3959775259) (lf 7315742795) (lf 100066161770526)) (node (lf 53330676293661) (lf 14027399367) (lf 3195139) (lf 12214640694))) (node (node (node (lf 95118293082253) (lf 917605) (lf 95118293082253) (lf 95118293082253)) (lf 4094009387) (lf 6241853525) (lf 3457359)) (node (lf 1220629) (lf 12416622771) (lf 121510263619740) (lf 100065222246416)) (node (lf 87421711769739) (lf 11658617006051033448476) (lf 62129454063665) (lf 11678277678)) (node (lf 1368227) (lf 113813212455051) (lf 3211543) (lf 128655343566906))) (node (node (lf 43433863667727) (lf 1360113478899384334) (lf 9003002018649834406036) (lf 3473761)) (node (lf 47832446984211) (lf 101717107957911) (lf 860261) (lf 95667712540696)) (node (lf 8117288054694580748428) (lf 811075) (lf 134156727763122) (lf 1335392)) (node (lf 1026919682631073954) (lf 15906513101) (lf 3227941) (lf 13825065027)))) (node (node (node (node (lf 2617319431) (lf 14362034262) (lf 2617319431) (lf 2617319431)) (lf 3825606697) (lf 62127843434513) (lf 3359031)) (node (lf 88520417992841) (lf 97318524493969) (lf 53332287348761) (lf 3285391)) (node (lf 963870386419851410) (lf 101717107974297) (lf 62129454243913) (lf 113260167282716)) (node (lf 35736342749213) (lf 127008023109831) (lf 1702423338423107642) (lf 126455514972206))) (node (node (node (lf 5033517067) (lf 983130) (lf 5033517067) (lf 5033517067)) (lf 102816082665643) (lf 50033618214931) (lf 3227973)) (node (lf 5570453523) (lf 6863008549520194945170) (lf 6107586587) (lf 3506553)) (node (lf 17044376608787) (lf 102816351084699) (lf 130307900334251) (lf 113260301500446)) (node (lf 53330676293649) (lf 14564335817) (lf 3318163) (lf 12214730806))) (node (node (node (lf 918828892453707914) (lf 983141) (lf 918828892453707914) (lf 918828892453707914)) (lf 7315267629) (lf 6241820693) (lf 3244369)) (node (lf 117108525703317) (lf 12685090997) (lf 1585320401323098192) (lf 113259361976336)) (node (lf 102815008776339) (lf 12685107373) (lf 1657386792259289136) (lf 12483584058)) (node (lf 434217) (lf 128656552321162) (lf 3490073) (lf 548928))) (node (node (lf 113809185431691) (lf 96768768688270) (lf 12617969311018801217558) (lf 3162467)) (node (lf 47832446984199) (lf 101167352135846) (lf 1908965) (lf 10201096216)) (node (lf 8117414157133615890572) (lf 1745097) (lf 13724904574675183108148) (lf 917539)) (node (lf 56628540203047) (lf 1504246261309063238) (lf 3162407) (lf 827459)))) (node (node (node (node (lf 2617434119) (lf 126458199326806) (lf 2617434119) (lf 2617434119)) (lf 12416524455) (lf 53331750363153) (lf 3522871)) (node (lf 7674638256168252850316) (lf 32439284424723) (lf 66526963769417) (lf 3482023)) (node (lf 84628054252200188107210772) (lf 101717040758936) (lf 108807456308923179341512744) (lf 126454307012636)) (node (lf 53328528793625) (lf 1646665) (lf 1941725) (lf 11677925422))) (node (node (node (lf 10403045515) (lf 15704342624) (lf 10403045515) (lf 10403045515)) (lf 129204227498123) (lf 133604958691475) (lf 3211591)) (node (lf 14161191059) (lf 3825639475) (lf 53332555817045) (lf 3342715)) (node (lf 50031738724379) (lf 846779546229620890) (lf 129758144512170) (lf 10604027934)) (node (lf 88521223381137) (lf 15638012041) (lf 3482023) (lf 12482797626))) (node (node (node (lf 43432789811215) (lf 133056342933606) (lf 43432789811215) (lf 43432789811215)) (lf 15906218155) (lf 16443416787) (lf 3473751)) (node (lf 1237015) (lf 16443220149) (lf 1859683) (lf 126453501706256)) (node (lf 51129237069845) (lf 35738222010417) (lf 7852679219) (lf 1335363)) (node (lf 1417379) (lf 7315529805) (lf 3359007) (lf 786496))) (node (node (lf 96217938911371) (lf 35737416622125) (lf 119311441748167) (lf 3359079)) (node (lf 100615582834835) (lf 100617260679318) (lf 57731273252903) (lf 10201333784)) (node (lf 1288047087694561294) (lf 47834058006599) (lf 66527500640313) (lf 983075)) (node (lf 88859811120682653817520134) (lf 114912858300615) (lf 3244331) (lf 16241279043))))) (node (node (node (node (node (lf 548883) (lf 13825253454) (lf 548883) (lf 548883)) (lf 819750800968704162) (lf 114363102445710) (lf 3457327)) (node (lf 927828394321764490) (lf 62126769446959) (lf 972895731106496662) (lf 3211625)) (node (lf 100615985488019) (lf 35737953558553) (lf 127008828350631) (lf 10201530392)) (node (lf 720663361889681550) (lf 56630151012359) (lf 13872496542763149099064) (lf 11677491246))) (node (node (node (lf 1138699) (lf 786522) (lf 1138699) (lf 1138699)) (lf 15637815465) (lf 114912858316945) (lf 3440961)) (node (lf 1812111379) (lf 102816485367955) (lf 119311374647496) (lf 3309941)) (node (lf 6789122479188201341064) (lf 4094124059) (lf 128108407095464) (lf 10603487262)) (node (lf 53328528777241) (lf 7047094345) (lf 134156258083004) (lf 117659958689846))) (node (node (node (lf 13624500363) (lf 15436914790) (lf 13624500363) (lf 13624500363)) (lf 6862972516324592599178) (lf 5973385299) (lf 3342667)) (node (lf 14161240211) (lf 7852204085) (lf 53332555702301) (lf 86871082516496)) (node (lf 50031738740763) (lf 35738222026781) (lf 15906726093) (lf 133051511095326)) (node (lf 352291) (lf 50033081278475) (lf 3457297) (lf 12483076154))) (node (node (node (lf 25840603750407) (lf 16241279088) (lf 25840603750407) (lf 25840603750407)) (lf 26941189316623) (lf 16443482325) (lf 3318163)) (node (lf 47832447000599) (lf 1396146674501730326) (lf 1089997568963535010) (lf 85772107743256)) (node (lf 103914654638229) (lf 581699) (lf 133605898215603) (lf 737315)) (node (lf 1482925) (lf 15906480331) (lf 3522847) (lf 917568)))) (node (node (node (node (lf 1335443) (lf 13825343566) (lf 1335443) (lf 1335443)) (lf 1384489) (lf 53331750412361) (lf 3277107)) (node (lf 44532435656719) (lf 62126769446953) (lf 1777753) (lf 3244397)) (node (lf 819742003801809042) (lf 66524816023605) (lf 127008761233574) (lf 100066027552796)) (node (lf 87421510402190) (lf 118211393167559) (lf 876635) (lf 11677728814))) (node (node (node (lf 2885804043) (lf 15704342618) (lf 2885804043) (lf 2885804043)) (lf 1400875) (lf 50033618231379) (lf 3547567)) (node (lf 5570224147) (lf 133603213631667) (lf 51133398212635) (lf 3424633)) (node (lf 7969822190145161576584) (lf 103916399648939) (lf 7315742763) (lf 102265185058846)) (node (lf 35736342700049) (lf 14564270279) (lf 3227907) (lf 15369420854))) (node (node (node (lf 112710479126669) (lf 1876080) (lf 112710479126669) (lf 112710479126669)) (lf 7315234859) (lf 7852466261) (lf 3490127)) (node (lf 10182981059645553156114) (lf 12685058227) (lf 53332555800657) (lf 102264245534736)) (node (lf 102815008792731) (lf 103916399665309) (lf 1657386792527921232) (lf 12214255651)) (node (lf 1400995) (lf 129206375243915) (lf 3277079) (lf 12483166266))) (node (node (lf 81605370651179753903570950) (lf 1360112928808026126) (lf 1761367) (lf 3490145)) (node (lf 30238650327047) (lf 101717107859607) (lf 893029) (lf 100065759117336)) (node (lf 8117414157133615939732) (lf 696397) (lf 133605831098546) (lf 15436374118)) (node (lf 1368103) (lf 15906611405) (lf 3260709) (lf 14362001475)))) (node (node (node (node (lf 1543626759) (lf 14362083414) (lf 1543626759) (lf 1543626759)) (lf 7046832169) (lf 62128917192781) (lf 3424567)) (node (lf 6493974569610265067656) (lf 97318457409704) (lf 66526426882121) (lf 3375473)) (node (lf 1253401) (lf 101717107875993) (lf 66527500755017) (lf 117658213859356)) (node (lf 53328528793629) (lf 117661570236615) (lf 2007277) (lf 128654538260526))) (node (node (node (lf 10403029131) (lf 827488) (lf 10403029131) (lf 10403029131)) (lf 129204361732267) (lf 102158438020455122562727954) (lf 3293509)) (node (lf 10134659219) (lf 8929043885775664726162) (lf 6107521051) (lf 3539321)) (node (lf 17044376608779) (lf 103366643826858) (lf 130307900137643) (lf 117658348077086)) (node (lf 88521357631641) (lf 15638077641) (lf 3326211) (lf 133053121708086))) (node (node (node (lf 1171471) (lf 1876088) (lf 1171471) (lf 1171471)) (lf 7315365933) (lf 7852433429) (lf 3342675)) (node (lf 954862087250813074) (lf 12416622741) (lf 1585320401323098144) (lf 117657408552976)) (node (lf 102815008776331) (lf 12685107357) (lf 1990771) (lf 524323)) (node (lf 434221) (lf 1679437) (lf 3522841) (lf 13825065024))) (node (node (lf 96217938927759) (lf 96768768655502) (lf 1540279456911474710) (lf 3228003)) (node (lf 84022336846697872777953286) (lf 101167352135830) (lf 1941733) (lf 113259898847256)) (node (lf 1302559) (lf 1745101) (lf 16443662549) (lf 1335408)) (node (lf 56628003266567) (lf 1504246261309063182) (lf 3211559) (lf 15435874371)))) (node (node (node (node (lf 4764917767) (lf 128657222615126) (lf 4764917767) (lf 4764917767)) (lf 11342766217) (lf 62127843385361) (lf 3277117)) (node (lf 7674638256168252850312) (lf 63225610002451) (lf 66526963769369) (lf 3506545)) (node (lf 84628054252200188107210760) (lf 101716906541208) (lf 108807751456828358694338600) (lf 128653330300956)) (node (lf 35736342749201) (lf 5436416071) (lf 1941693) (lf 102266795671606))) (node (node (node (lf 11476787339) (lf 917600) (lf 11476787339) (lf 11476787339)) (lf 102816082649227) (lf 133605092909203) (lf 3260743)) (node (lf 10403111059) (lf 4094074931) (lf 53332555817037) (lf 3416479)) (node (lf 32437673615379) (lf 102816283967642) (lf 129758144315562) (lf 15369224222)) (node (lf 88521290514584) (lf 8560262142083443769480) (lf 3514795) (lf 113262180548666))) (node (node (node (lf 43433863553039) (lf 15436021862) (lf 43433863553039) (lf 43433863553039)) (lf 12685025453) (lf 14295916693) (lf 3490135)) (node (lf 17044108140563) (lf 1499191) (lf 106993846205060452603936802) (lf 128652524994576)) (node (lf 51131384569883) (lf 1441187618913452080) (lf 7718199347) (lf 13825064995)) (node (lf 1482915) (lf 5436448781) (lf 3408159) (lf 827456))) (node (node (lf 113810124955787) (lf 62125695688749) (lf 119311441748119) (lf 3424615)) (node (lf 118207768879251) (lf 1515577) (lf 1612345848116297798) (lf 126454038577176)) (node (lf 1288046537603203086) (lf 56630151028807) (lf 1693419988130267224) (lf 1335416)) (node (lf 100617059377319) (lf 114912858300559) (lf 3309867) (lf 983107))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e12436c4ef0a89 0x1b42437c2890522 0x21c643786cb050e 0x153c2aa82550a89) (w 0x21d620883f490e7 0x21ce2a784ef10e5 0x41417b85650911 0x124c38187b51042)) (q (w 0xbfc1898309091e 0x21a43f385810afe 0x72c28048778ae2 0xed41bc4879838a) (w 0x102420383cb10f7 0x10241d6840490fb 0x22061bd84fe90ff 0x1214441c43f0021))) (q (q (w 0xf441e58379071e 0x221e4388554910b 0x1a6c34084ff10b6 0x222e27f885e9113) (w 0x1b74446c05b04d5 0x19f427f87410f2a 0x155434b85c30c06 0x21dc41f488f90e2)) (q (w 0x22242de86b3111e 0x2226360867c90ef 0xd9428288918c46 0x15f40d181f5050a) (w 0x1ed43a287990dc2 0x224e434885b107e 0x188c44ac6c10bb9 0xd9444cc179112f)))) (q (q (q (w 0x1d043e581a3028e 0x226e2be8513105a 0x227633f86b10c09 0x1e740fa850504d2) (w 0x20ea44fc85f0f72 0x21c444f85131136 0x109c43b88939126 0x90c12284050816)) (q (w 0x3fc0818011007e 0x8bc1ca837b020a 0x122406e84dd0a7e 0xde41e5853b0ac2) (w 0x165c27c8577071e 0x109c0e14877891e 0x35c202818b02e6 0xfc0218039021e))) (q (q (w 0x109c44941c38016 0xce4123825b07e2 0x70c0088109017e 0x210a449c0dd045e) (w 0x1bfa44dc83b0a26 0x228e28988a1893e 0xd8a452c6c10c45 0xd1c453c179112e)) (q (w 0x1f4c39281a3028e 0x226c45188350e92 0x127c38148a990e2 0x22a2455c869107e) (w 0xe42028173084e 0x4401f8043048a 0x224c085810d01ae 0xf2c29d84dd0a7e))))) (q (q (q (q (w 0x5e206bc8ab01ba 0x1f4c0d18893828e 0x212454c8350e92 0x102c44748ad807e) (w 0x22ac11788ad080a 0x4240e18010911f 0x2fc19c41c3821a 0x1440088247115f)) (q (w 0x109c20283f1007e 0x14ec26e80d7111e 0x1461e5853f0386 0x1ec06bc4270809) (w 0x16042de86b2911f 0x13fc18488b18d02 0x22ce41d88430f56 0xd94316c5c10c59))) (q (q (w 0xc241488685116b 0x1bbc36184ff0346 0x22de24f86ff0dd2 0x22a433f86b10bc1) (w 0x222e45988b71116 0x228642f88a11075 0x17941b285bf0c55 0x68c18382911167)) (q (w 0x1d2438386e51152 0x222c44d85130f72 0x44085888f1142 0x70c02882430482) (w 0x122406e88771156 0x14ec26e85610ac6 0xe3c1bc83cb0a7e 0x15c427c837b072a)))) (q (q (q (w 0x15dc2cd85990b2e 0xce2028c48f0af2 0x1ac435748778266 0x160445bc6271117) (w 0x1abc35886989173 0x4245ec5551177 0x158429d88bf87a2 0x123c0288485087e)) (q (w 0x51c3e240518b2e 0xce40cd81791183 0x4408480bf0e76 0x230e06e83d1104e) (w 0x158424283b50951 0x15dc2cb853b0806 0x160c2e086b6918b 0x4406088c30bce))) (q (q (w 0x230e1e883130ae2 0x1232463c4e30a11 0x1bf42cd88c31106 0x23141e8884300a2) (w 0xf2c01f853e9187 0x21f407f83790022 0x2326242848d094a 0x2214465c4a506f1)) (q (w 0x23242b0853b0796 0x23262bb859709f2 0x1ab4466c6c10c05 0x1bb4289857f04d6) (w 0x144c3ca48cf8dfe 0x180c357826b0b0e 0x188c31385c30b76 0x233c0d9831306ca)))))) (q (q (q (q (q (w 0x233e44a86ac8b0f 0x19aa468c58302fa 0x235635788d38d62 0x23662c188d789b6) (w 0x1ed43a283090346 0x68c26d48db90d2 0x144c148855491bb 0x1a6446e87410d8e)) (q (w 0x144c2bf48df8cd6 0x23141e8888291c3 0x30400848839192 0xf44441848d0ade) (w 0x19a2441c8c9118a 0x23960be88e3912a 0x1d040d988e791ba 0xa1c39548e98dfe))) (q (q (w 0x237c46e855500f6 0x1abc2dd866b0d32 0x1f4a46fc51311c2 0x23b641a88eb8b26) (w 0xc242c148ef91c2 0x1ab447788690f6a 0x68c0be85dd0b86 0x23c62c9872e91df)) (q (w 0x23be47788f38e72 0x234247ac6c10d59 0x1bfc3a081b30626 0x42408588ef10be) (w 0x21f406e80570022 0x14e4242848d066e 0x220c27185610ac6 0x232446288c307a2)))) (q (q (q (w 0x15dc2cd857109f2 0x1b04334488380a2 0x231647188dc9187 0x1ab2454c7491152) (w 0x238427f88c99112 0x164c3e748d18a26 0x23b247bc83111df 0x164c3e548f991a2)) (q (w 0x23e447ec82d11f7 0x108436e48f991ee 0xdec47c48ff90b6 0x199c2f848f9872a) (w 0xdc4480c1d90c6e 0x13742b888f89207 0xde41e585970a76 0xd9247cc4f9071e))) (q (q (w 0x68c482c583116e 0x1e543a08309050e 0x241e42d885f0f62 0x1414484c5bd0d01) (w 0x1e642c181f50d66 0x227a485c8d10612 0x227e434879d050e 0x242e468890b0f69)) (q (w 0x440aa8907113e 0x23e419c8241048a 0xe541bd859b0ae2 0x14ec26e853f045e) (w 0x13e41c783790796 0x87417b489f8b2e 0x4408588f985fa 0x243611d824503da))))) (q (q (q (q (w 0x8740f682370411 0x5e2487c2fd05ee 0x1d140d98147118a 0x231641887030f9e) (w 0x1d04474805b0db9 0x22a446288d10f2a 0x90c202840b084e 0x70c0858011007e)) (q (w 0x243448780dd020a 0xdec2cd8571113e 0x14ec26e853f072a 0xde41e585990b2e) (w 0x20ea0e1c4f9071e 0x70c41f884311a2 0xf2c29d84dd0ac6 0xdec1ca838f06f2))) (q (q (w 0x15c427c80511106 0x1462bc85770b2e 0x70e0e781d30a79 0xacc441c5930f81) (w 0x7d4120878a913f 0x220a454c7a7056a 0xac400848c5855e 0x8840f68237040e)) (q (w 0x23a61c8850f0a12 0x243606383391105 0xd94452c8a50c05 0x2432488c28704de) (w 0x15dc2cd84410aca 0x165c0e18051102a 0x23d647a8614921b 0x22a418482e30b02)))) (q (q (q (w 0x227c462829b0f4e 0x15bc474881d0a26 0xf2c40a8379121a 0x13e429d853d07a2) (w 0x20942bc85770ae2 0x165c0e180511042 0x5e40a387c0913f 0x16ec29f85e1048a)) (q (w 0x4433f81a307a2 0x37408085010e6e 0x1be417a82f703de 0x23842c0849f05fe) (w 0x42454c5130386 0x231629c8409007e 0xdec46283371105 0x1ab42e1867d09fe))) (q (q (w 0x144c26e81c31152 0x1f0412083369107 0x14040fa85930f16 0x160435685c30cfa) (w 0x233c0bc48a98612 0x1f040a388c58b02 0xce439b81b30626 0x3f405f81070df2)) (q (w 0x22c428048cf81ba 0xbdc0f782ff1163 0x1e9c44188cf05fa 0x207428988151152) (w 0x227c26e84e30ac6 0x14441288171042 0x165c0e1859b0ae2 0x220e110852680a3))))))) (q (q (q (q (q (q (w 0x143c2848403076e 0x10c008489f872a 0x164c3e683370672 0x1dcc2cd856f087e) (w 0x237a454c051103e 0xed425481030816 0x12342048403091e 0x4143d948cf890a)) (q (w 0x127c18484890e02 0x144c4708581091e 0x1d0c0d184d6921b 0xdc403c849b097a) (w 0x108420d84050dbe 0x18c434688730816 0x13fc27086750b56 0x16ec33e866b0d32))) (q (q (w 0x243435686af0b86 0xdec1c7837907ae 0x15c44548565119e 0x1fe43b885770aae) (w 0x2194289883d1092 0x13e440f889f10b2 0x144417805110c2 0x227e020801090e7)) (q (w 0x101c43dc3e310f5 0x121424680c1113e 0x233e2c987cc9153 0xde41e680110566) (w 0x15bc41788a9071e 0x207c3b9857709f2 0x42454c87300a2 0x244e1bc890d879a)))) (q (q (q (w 0x1a5a486c7731219 0xce446749158d82 0x20bc48683d5008a 0x21cc454843f0aca) (w 0x21ce028881f0b36 0x3fc254837307a9 0x21ec2038041113e 0x239a44fc48d090a)) (q (w 0x40c36f8743036a 0xed41bc84a9084e 0x102420180570816 0x123424780dd113e) (w 0x13942b08395090a 0x1dcc41e881f10e6 0x1462bb84f900a2 0x7bc102826d0f2d))) (q (q (w 0xc2428887b30a1a 0x23842c1857f10b2 0x170c2dd86030d5e 0xa4426d86690cd6) (w 0x10a41bc4873836a 0x21cc36f889f884e 0x102420180570816 0x762454c57109f2)) (q (w 0x80c2f881ed0496 0x1ecc31b82fb0b6a 0xc24187851906e2 0x37442c821905fe) (w 0x23842c1857f085e 0x1964357847308f2 0x19a433585c30b76 0x109c36f81b509b6))))) (q (q (q (q (w 0x102c1d6837907ae 0x1dcc3b8857109f2 0xdec24988490ff2 0xe441f883788497) (w 0x238404888590092 0x16ec2de86af0b8e 0xa4426d866b0cda 0x1262b884f9036a)) (q (w 0x19640bd84b508e5 0x19a42e183f18bba 0x1e43a181a311ba 0xdec24980490dbe) (w 0xac417b404980ae 0x1ecc2e3c0fd0b6b 0xbfc18983090e02 0x170c311836511cf))) (q (q (w 0x4414381a307e2 0x1e403a87970e86 0x12421086df00f6 0xdec125840500ae) (w 0x16642cb882f1152 0x21843b985790aee 0x14441e88650926 0x4406881748093)) (q (w 0x6f41bc83cd07d2 0x1b7c38f83910e02 0x108426088590626 0x136c26b88e10b06) (w 0x15c427c86690d5a 0x16d43d941758ee6 0xbf2125c2ff0612 0xfc6158856f0a0e)))) (q (q (q (w 0x16ec33584ab09ad 0x4412585830d5e 0x21641c88379079a 0x16ac33a84e111a2) (w 0x106c20b83710c62 0x1dc42ab857109f2 0xdec42487f90ee6 0x92c1c88912879b)) (q (w 0x1abc470858310b2 0xf3426d866b0b76 0x11cc23c842f01ba 0x13e40ba85c30cb2) (w 0x15dc2cd85990ae2 0x219424988610ee6 0xdec0248051107a 0x52c022801082eb))) (q (q (w 0x6b43a1871f0316 0x20bc0ba81910346 0x12441e87730802 0x20bc19d88ce82eb) (w 0xf521e6c045008e 0x37412545b587c6 0x1774357817d0b06 0x19a433585c30b76)) (q (w 0x1e43a181a311ba 0x92e02b88730dbe 0xa1c0d188e71209 0x1ec03c87970e86) (w 0x101c12584210dbe 0x5d41e680110b6a 0x1dcc2cd85710092 0x20f4432849310c2)))))) (q (q (q (q (q (w 0x21fc1cd404980a2 0xfc27181758812 0x92e1e8853f0a76 0x179a1e6c46f0022) (w 0x22a60bd88738b82 0x1a3a467c4410add 0x15142f6868f8d56 0x1a3c31a48e783b2)) (q (w 0x9e2347c3710a8a 0x7d413449058482 0x108445e88e0921b 0xbda45ec5130522) (w 0x233434b4913855e 0x70c1e68050922f 0x1c321e6c0490b2e 0xd941b0815f050e))) (q (q (w 0x173c21280f702f6 0x18fc2d585b10ca6 0x7c1c583db0c76 0x11cc23b84d706ce) (w 0xd9200fc49309b6 0x20fc3c780f7850e 0x20c42608720884b 0x7c26b84210b9f)) (q (w 0x19ac212849309b6 0x16ec2ee86590c4e 0x160435686af0b86 0x21a4488879c803f) (w 0x45c0948191003e 0xb7c17b82ff063e 0x96c02b820702e6 0x31c0f68407046e)))) (q (q (q (w 0x7bc21680c3017a 0x8841db83bd0776 0x1424287856f0a22 0xde41ce839111d2) (w 0x13ec271853b0796 0x16641f9857109f2 0x70c2bc85770b36 0x28c2cb846f0496)) (q (w 0x15c0ba401f845e 0x3f42b785870a72 0x13e4158890f0186 0x1c72125c22f0ae2) (w 0x6b43e5818b02a2 0xd9402b85930322 0x16ec301862704d6 0x160c35686af0b86))) (q (q (w 0x92c3d889070612 0x15e42b88795050e 0x216c11785970386 0x92e416883b10be) (w 0x96e07e82b1121d 0x124c125824111f5 0x11bc42f883b105a 0x96c3d4424b803e)) (q (w 0xce437844258df6 0xac448780fd017e 0x21f41d784a68b0f 0xa1c135812d00ae) (w 0x1e0405c80bf0046 0x8ec120833903da 0x1e7c36686ef0566 0x170c30185930b0e))))) (q (q (q (q (w 0x15c445e88e10d5a 0x109411785770b36 0x13e42bc85970386 0x1ed412d87028b0f) (w 0x124c18983090b0e 0x70c237857909f2 0xbfc125801f0b2e 0x2fc19c88ea84b7)) (q (w 0x161e41a82b1121e 0x178a31fc5931069 0x5e4329c6070d3a 0x1d2413481ad01e6) (w 0x55414381f50e4a 0xce43ce813302a2 0x8bc31f87d30482 0xacc476487d90d2))) (q (q (w 0x161e2c387b910fa 0x15e42cd84f904b6 0x92c00f85970386 0x102c46f88da84b7) (w 0x242a43ec4090806 0x137429c887d06f6 0x2fc0aa856f121e 0xacc1208339018e)) (q (w 0x15e42cd857109f2 0x224a43ec5970386 0x1c82449c1a301e6 0x39421248db868e) (w 0xd84193817901e6 0x10962c987390346 0x11cc03d837b080d 0x102c14384ab0f06)))) (q (q (q (w 0x68c46e836509ae 0x10943e186cf0e5e 0x101c1bd8472884b 0x135c20588df8956) (w 0x2fc0c548e989b6 0x23a40c888eb831a 0x23a63e186cf00f2 0x6e41b083470e31)) (q (w 0x1b6403c88eb0322 0x22f421288e90b26 0x189c335887d11ee 0x170c2dd85dd0cb2) (w 0x124c2c186ad0d5e 0x15c427c825b0b0e 0x165c0e185790b36 0xce2125c24b003e))) (q (q (w 0x1f1212dc2b302aa 0x166c12d84258b26 0xc2407988c48b0f 0x1c6c48781950f56) (w 0xce40998151017e 0x1cec2c987c50566 0x210c44d88270b0e 0x15c427c824b107e)) (q (w 0x165c0e185790b36 0x904397401f803e 0x10a4203424b8e56 0xdec367858780f2) (w 0x1f3c24988d1117a 0x21f63e287cb0fa6 0xdec2c985870db1 0x20b22c3c8d1117a)))))))) (q (q (q (q (q (q (q (w 0x124c2c388c58b26 0xd922c3c5710c7e 0x164c41848e98c4e 0x209a2c3c58711f7) (w 0x21f42c389078b26 0x165c29e84dd0ae2 0xbda2c3c59b066e 0x1bfc3d8887d81fa)) (q (w 0x160c17f83130612 0xa1c135490b91c2 0x1ec0bd878d065a 0x10a40d1840700ae) (w 0xdec2c986d90e72 0x180c46288bd11a2 0x242c35685c30bba 0x23a231fc63f0926))) (q (q (w 0x1abc13a85bb04f6 0xbfc10e85830412 0x37402b82fd05ee 0x224c0bc817b0f6a) (w 0x224e0a381a30926 0xc24381887d0f69 0x1ab42c182ff0626 0x124c44985dd0b86)) (q (w 0x18fc43488310e8a 0x12c40bd463f920e 0x19ac02b84d710fb 0x16ec21484070bba) (w 0x1abc367837b0b86 0x15fc45e88d10d5a 0x1cbc28984930346 0x1f2c3e987c30f9e)))) (q (q (q (w 0xde42c3863f0f8a 0x138c2b183cb066e 0x7c29e853f09ba 0x166c2b884f9079a) (w 0x165c0e180510aee 0x164c3dd401f8092 0x15bc06383390093 0xacc0244051919e)) (q (w 0x166c02880110387 0x14ec1e887db0eb2 0x11bc2bb87e50b2e 0x70c2b74051803e) (w 0x1443ec8011087e 0x1d642cb853b07a2 0x14600f87e50fb6 0x70e29c83370091))) (q (q (w 0x70e0e1889f0805 0x21bc398808304ed 0x136c2aa81a104f6 0x7bc0e186d10842) (w 0x19f433586990a02 0x1abc1bd85c30b76 0x13e447088d10d5a 0x70e28984dd0ae2)) (q (w 0x14fc00882450091 0x1bcc244888501fe 0x123c249849f0fb2 0x15842b187e30386) (w 0x1d643ed805109c6 0x1f743f287e70fd6 0x166c2cb84f9003e 0x16443e1401f8aee))))) (q (q (q (q (w 0x51c0bd40498b1e 0x143411582f480a3 0x144c44341c38406 0x68c0cf86da879b) (w 0x13040db87168b0f 0x124c24f88150df2 0x17760c884db09b2 0xd9426d857d0aa9)) (q (w 0x15f631186690d2e 0x18fe0e882b30021 0x221640a83951059 0x63a306c6b90c19) (w 0xc241714887821a 0xa0c28d85509127 0xeb41da848a8507 0x22f648a867c8a37))) (q (q (w 0x22ec2a848c58a9e 0x9d4020853e919f 0x23a6329817a91a3 0xd840bd834110ed) (w 0x170c2de86230bc6 0x5f2301c6030c0e 0x21ea485c19d01c6 0x1aac31a487b88b2)) (q (w 0x243e102850a8c6b 0xd8c488c89702f9 0x246e1ab83389233 0x1cac3c581030311) (w 0x40408187a6923b 0x20c0c5491f8312 0x248e3b280109243 0x24963c080830f49)))) (q (q (q (w 0x1e043a8807d0021 0x24a6338866e924f 0x24b626c892b8c56 0x193a497c69d0c99) (w 0x24c6304864f8ce2 0x136230bc5bb0c2d 0x1da4008493391c6 0x1f0c0a881530ed3)) (q (w 0x24b64968362926b 0x423acc7590021 0x1d54008476d8eda 0x24de1ca84028eab) (w 0x200a465c4a31195 0x200a49cc78d0106 0x181a49dc76900fe 0x18a413686078b7a))) (q (q (w 0x24fe3608614927b 0x248a4a0c8f505cd 0x22dc2c149438206 0x251e49f8622928b) (w 0x16fc30d494985ce 0x25362f282e71297 0x17844a7c6b10cb5 0x19624a9c47912a3)) (q (w 0x255e35689558d82 0x1a824acc6170bc1 0xba24adc5550b82 0x9b24a5c5e51296) (w 0x1d44008495d8c0a 0x17062e0860a92bf 0x20924b0c94f0c95 0x258e3ec87a70612)))))) (q (q (q (q (q (w 0x1ee24b2c20505f9 0x259e3d587a70926 0x17924b4c9550cd1 0xc2442145bf8b7e) (w 0x62a4b5c7ab0fba 0x424b6c15700fe 0x16c4307496f82ae 0x7b22d8c5ef0542)) (q (w 0xdc24b8c81b0eca 0x16e42f949738c62 0xb1448045b983b2 0xf413c42c586e2) (w 0xcdc06282eb0022 0x62a2f9c2350676 0x3ec0c4490180fa 0x25ba4bbc15512eb))) (q (q (w 0x13e42b547658eca 0xcda4bcc4f312df 0x19a24bdc3390086 0x424bec26d119a) (w 0x1d463cf875112ee 0x1d624bfc92b06c5 0x74417e498180fe 0x5543b44983839a)) (q (w 0x904139498582ae 0x262603e818e930f 0x26043eb498b82ae 0x2636120853e9303) (w 0x14f24c7c083031d 0x24f41b1499189c6 0x265636086489327 0x26661fc89978cd2)))) (q (q (q (w 0x101a4cdc4e30add 0x19fc281499d871e 0x268649785e2933f 0x19722ddc5bb133d) (w 0x104042499f9212 0x5f24d1c4070806 0x164c41749a592a6 0x192a3e6c0490f9a)) (q (w 0x81428649a78d62 0x26ae10282789353 0x140a4d6c23f04f1 0x22cc0be49af8a26) (w 0x26ce3a680109363 0x424c1c9830021 0x8fc13a47618ec2 0x5f24dbc081136b))) (q (q (w 0x12224dcc26d0ca6 0x82221dc4a30876 0xab417b4209839a 0x16f434d49bb81fa) (w 0x11429f84e8937b 0x1e2c249879c937f 0x153c45d85849383 0xc740f1831a9387)) (q (w 0xc7614283648637 0x16d620385b50811 0x271601c803f012d 0x271e08181b70311) (w 0x27260f081e70631 0x1ea44e5c1f51059 0x273e14d8336939b 0x52c0c449d1845e))))) (q (q (q (q (w 0x2756205840693a7 0x275e16682d50671 0x17a44ecc6b90b51 0x16024edc1d90012) (w 0x15cc2c149dd8a22 0x1cbc03c86ce8ae7 0x127c2c149df8f7e 0x278e311836293c3)) (q (w 0x279613588a506c5 0x16a62d585a90011 0x16ae2e1861505c9 0x170e17388f50b09) (w 0x1c1a47ac34106c1 0x1e124f3c3070612 0x160a4f4c7810612 0xc344f049eb861a))) (q (q (w 0x27b60fa850493c3 0x139e0e984f309cd 0x15024f7c5bd0c31 0x14f24f8c043008a) (w 0x15024f9c22f0a86 0x224a4fac03f0082 0xd924fbc365128e 0x144c2c249f98612)) (q (w 0x245648a864893f7 0x16f634d85bd0c51 0xc2439849fd86ca 0x2806231857a93ff) (w 0xd84501c94705c9 0x96412f8274940b 0x282610d8274940f 0x424f7c9ef0d01)))) (q (q (q (w 0x245c1354a0b81f6 0x190e35c8642922f 0x28363cc82850dc1 0x2832507c265050e) (w 0x255434b4a0d90e2 0x284e18687ea9423 0x123424483af0731 0x285e1c7848a942b)) (q (w 0x102250cc6b10cfd 0x25042c04a1b872a 0x287623083789283 0x287e1f5851b0912) (w 0xc7a43dc87b0915 0x116c1bc4a2183c2 0x289624c85829447 0xb9a513c93f0d2d))) (q (q (w 0x9e2514c50313de 0x245c2a94a2b8486 0x182e4ad860a922f 0xbdc4adc21d0411) (w 0x314517c2fd145b 0x42518c1070312 0x185c17246eb8dd6 0x28d634c85549467)) (q (w 0xdc400489d90c61 0x76e0ed801093b3 0x15aa51bc0710315 0xabc17e4a3989ba) (w 0x28f6157833e9477 0xe5a272c4f309c9 0x25fc26b4a3f875e 0x290621084da92ff))))))) (q (q (q (q (q (q (w 0x135a521c6710d3d 0x251c1b24a45892a 0x16c3664a4785ca 0x762525c7811493) (w 0xb042ae85b18b62 0x5e44a88476949b 0x5e447184d6949f 0x294e157856e94a3)) (q (w 0x5f252ac4e30ad1 0x15ea52bc2e512b2 0xd8252cc2d30aca 0x25a426d4945928a) (w 0x18d432a4a5b88f2 0x2762211c42306e2 0xcda31ac435085e 0x136a32ac2d305ba))) (q (q (w 0x297e0bd8a5d91c6 0x144c24f88d70b09 0x29860dc88ea91af 0x15b2531c3950919) (w 0x282413c4a65803e 0x11401e84049413 0x2994157878294cf 0x14ea534c58f0b26)) (q (w 0x632535c3cb0a8e 0x29be03c8a6d8376 0xf34521ca430cdd 0x1b2c21081b51482) (w 0x1140ba4a718f0a 0x6ec537818b1416 0xabc2b54a0b80f2 0x1e40a7818a94e7)))) (q (q (q (w 0x29d60c881a30e56 0x61253bc5930f05 0xfd20c2c0710376 0x1e1253cc4db132e) (w 0x11ea53dc6cb036a 0x178c32e817f096a 0x1c3253ec64d0d3a 0xce43c14a7f8982)) (q (w 0x2a0e4ac82e49503 0x6b43c24a8582f2 0x196c46984d6950f 0x5e425a84768cb7) (w 0x18bc36085e70cb2 0x3cc2f3c6730cd2 0x5e2544c4db11a7 0x10442a74a8b94ba))) (q (q (w 0x3cc4a98178951b 0x13fc289879892a7 0x28f2548c683151f 0x103c26d4a93848a) (w 0x2a5e1578a76952b 0x86c1044a998ada 0x19e427084fe9537 0x2a7e2bb8568953b)) (q (w 0xd5c38645338a66 0x135a551c4c11543 0x6f402a48d391a6 0xdc2552c09b013e) (w 0x4ac37646398c72 0x1bb2553c1190322 0x15dc54c4aa9820a 0x13fc46485849533))))) (q (q (q (q (w 0x2aae3ca87990a26 0x63a30ac8c30c29 0xdec55548c380fe 0x1022556c30d091a) (w 0x440878aaf80fe 0x1bb455680c10902 0x1e043a6848f0946 0x15dc2b484dd0ada)) (q (w 0xdec4f48aaa8903 0x15c0be4aad890a 0x153c20584d3080a 0x19f42f286c10d2e) (w 0x144c54884ff0ce2 0x1cac3ca85430f32 0x2ab424f86ed0206 0x1214244837b01ba))) (q (q (w 0x15dc2b484dd0902 0x12063c68a990f3a 0x1e3a2f2c8c509fd 0x18fc53b44818902) (w 0x1b2c0d08a88918b 0x102c39588c500ea 0x231403c842a918b 0x2a5c4e0878b0f02)) (q (w 0x10242bb83770ada 0x1612462c39b0806 0x23143c74a89861a 0x270a240c78d0902) (w 0xc343cc85130822 0x2a5c37685430f02 0x128c3c7856d0f3a 0x1e54242848f08c6)))) (q (q (q (w 0x144c20885e4918b 0x197e338865e8bcb 0x15a426e85e50f31 0x270e2a183830aee) (w 0x1e2a548c2450c7d 0x23143c7879d1386 0x1e3424087890732 0x30445f44818f2a)) (q (w 0x231624284890732 0x153a240c5330901 0x1e6428988e11176 0x6440c545338f2a) (w 0x1876317861c9177 0x14ce3cc84110a65 0x270e2a78a4309a9 0x2a7a54bc61d05d1))) (q (q (w 0x12062408a9989c6 0x1caa556c3990909 0x100a558c6cb00f2 0x238c0bd4ab38736) (w 0x51c21081a109b2 0x1fc03a872b0d96 0x1d3420280570022 0x10442a948e38f06)) (q (w 0x2ade2a38378956b 0x91a240c7930902 0x11ca55cc03f1522 0x10441c1854f1422) (w 0xbfc06e8aa69577 0x19b42c2847709b6 0x1a6c34e86b30cba 0x1e24559840b0a9e)))))) (q (q (q (q (q (w 0x11643c589c11576 0x151c1bc843908be 0x1e4c3cc879d0a26 0x1e54240842d0a86) (w 0x22fc3c44aa78f1e 0x1e744e085131576 0x10b42a1874d0f32 0xde421c878b087a)) (q (w 0x1e54240879307ce 0x5e2553c78f154e 0x1ae43184abd81e6 0x1a9a318c3710cea) (w 0xdc42ba86370cce 0x2b0628984fe957f 0xad2561c2030a15 0x2ada562c2031522))) (q (q (w 0xf441cb4ac78f26 0x149c2a085090022 0x81a564c1e104ba 0x149c0f6850b054a) (w 0x138c562850a9597 0x19a426a4ac583c6 0x196447186c10816 0x143c1bd84731522)) (q (w 0x1d345658ac50442 0x138c2a087990f26 0x2b361cb850891c7 0x1e2420889c30a22) (w 0x2b3c45f88e2959f 0x1e2c3cc842d0a86 0x2b2422e856b1382 0x1204563843d0872)))) (q (q (q (w 0x1d343c98aa709c6 0x19a40c884da91c7 0xe4360840b02da 0x4432c84050086) (w 0x143c1bd84731572 0x138c2a08ac50442 0x22fe2718acb117e 0xdec34e865d08e5)) (q (w 0x8842a7850f0d36 0x104456685110a4e 0x130438688bf0f12 0x27042b58ac911c6) (w 0x117c22e845b0f16 0x1d34563843d0872 0x120421685430f26 0x12063cc8aa709c6))) (q (q (w 0x1a6e28488830a1d 0x12063c784810f19 0x220e29f824514ed 0x2a7245fc3cb1565) (w 0x18d42d985150cce 0xf1c21a80170012 0x21d41fc847308f2 0x1b0434186490cb2)) (q (w 0x135433786690ce2 0x135232cc4110706 0xdc2337c47912d2 0x2a4453246378c6e) (w 0x238e29f8a770a52 0x1e4c1bc84810796 0x13542568874953b 0x1b0435886690c96))))) (q (q (q (q (w 0x2a9e208867d0cfe 0x1ac451ac2551469 0x14cc34686af0a8a 0x19d42b886b90afe) (w 0x1e1c26e84e10ad2 0x14a42ab87910e96 0x1e6420887950a26 0x144c55384fe8a67)) (q (w 0x1e122a2c7990f2a 0x14fa346c66911ba 0xf3c44146af848a 0xdec24680ff0022) (w 0x123c25485330a8a 0x1e3c54e8789155a 0xde41eb84810e9a 0x29c2441c79d0f26))) (q (q (w 0x1e541e58ab3084e 0xe0c2998544953b 0x1e544e08a9d0f12 0x1e343ce879907ae) (w 0x1e34441878f0f16 0x1a3a299c79306f2 0x127424d888384aa 0x1a5c346854f0aaa)) (q (w 0x1a3628987910f0e 0x2a760d181b51561 0x127c24480ff0dd9 0x52c0084ab1891e) (w 0x2474395870d029a 0x1d340c881a3035a 0x2a843c1491d88de 0xfda550c1470276)))) (q (q (q (w 0x2ae626c8ab3895a 0x193434e85e302f5 0x26664cc84da8c9b 0xb9253aca750e19) (w 0x3542364ac581e6 0x1b2c53786ec958f 0x11e4210811901ba 0x19a432e84d509ae)) (q (w 0x19f434086c10d3a 0x1e642898aab09fe 0x68c46941198f2a 0x1e541c185448cfb) (w 0x19f453487808a8b 0x235a33ec7850f1e 0x1bb420583130366 0x1e4505837b080e))) (q (q (w 0x1d3433e872b0232 0x1e3c53887850f16 0x29da08cc7950f32 0x46425d85a71546) (w 0x1e3c4e085450f12 0x1e74240856909ba 0x11c1e941198f16 0x4622a2c53d0a76)) (q (w 0x1e5208cc5330aee 0xc4c554467d951e 0x238a340c78513d2 0x12043a68aad118a) (w 0x14cc2bb856d0232 0x161445b83608d3b 0xd0418981b3118b 0x118446585a70dda))))))))) (q (q (q (q (q (q (q (q (w 0x1e14289869d091e 0x4642bb87990f1e 0x14cc1bb84810f26 0x19fa08cc7950f3a) (w 0x19f443a8533934e 0x4643c6467f8f32 0x1a7620585548233 0x91a469c38310e9)) (q (w 0x15fa471c32f04b2 0x1e7456689c10a22 0x282e1ca8484934f 0x29fa534ca990231) (w 0x31405d84d502e6 0x1ab44d380111562 0x21d432486c10cd2 0x1d343ce869b06f6))) (q (q (w 0x1e243cc84110f26 0x15bc47185690ae2 0xf2c1f4878d0e9a 0x1e3c534837907ca) (w 0x14ec02383c10f26 0x120408c899109c6 0xfa64ab84728233 0xd92324c37b07f1)) (q (w 0x1141e946c1860e 0x13923a6c53f067e 0x74415c44e583a6 0x81e0e682068573) (w 0x15ea106c1cd0419 0x74c274457b89f2 0xade0e882b689d3 0x922123c1cf048d)))) (q (q (q (w 0x7341054249839e 0xad60e882b48417 0x14922a5c4f70a95 0x13d4293452589ea) (w 0x238e27c8a008a4f 0x14724d3c4f914b1 0x13c42ba451d89da 0xe361b3838c8aeb)) (q (w 0x8ca1e4c3690791 0x13b428f4233838e 0x148627685208a3f 0x7e2150c1c90541) (w 0xdac21b41f9838a 0x7f60e281fc886f 0xe2a0fdc1c503f5 0xd9c1c4438b86ce))) (q (q (w 0x137e0e584de8713 0x10ea270c1cb09c1 0x1f4515443b81fe 0x28ae2788a4c9403) (w 0x18d24dfc1d3137d 0x7742f9463586d6 0x16ce2d980088be7 0x222dbc5b70011)) (q (w 0x16bc00445ad8b5a 0x16be2f481d88013 0x7622f4c5eb03b1 0x17bc0ec45eb8bda) (w 0x7662f881d88bdb 0x16521b8c63306e1 0x1afc2ed45958d7a 0x174e35885d28bb7))))) (q (q (q (q (w 0x17222eac6710ba9 0x18bc2eb45c98c5e 0x17be35c86748baf 0x17d22f8c6b90c75) (w 0x1ae42fd45f58d72 0x16b635d85ac8bf7 0xdc22f4c6bb0bd1 0x1aac33b43718d76)) (q (w 0x18ce35586888c5f 0x17aa004c6ab0011 0x1a542f645eb8d56 0x172e33385ca8bdb) (w 0x16ca31dc6670c81 0x199c31b45b38cce 0x180631086008c6f 0x16da309c6210c25))) (q (q (w 0x73400845b78c42 0x77e0ef8010839b 0x420e9c1d30021 0x74400841cf839e) (w 0x7760ee801083a3 0x42310c75d0021 0x1dbc00846418e52 0x19c63bd80108ccf)) (q (w 0x4233ac7770021 0x1dfc00846778e16 0x1a563b980108d13 0x7b2008c6c90021) (w 0x3c0f6400d801a 0x7b61b684de801f 0x7b226fc36d09c1 0x13ac26f41ed89d6)))) (q (q (q (w 0x138627984e889bf 0x28aa274c45d134d 0x10c4df46ab8392 0x125c24886368d63) (w 0xfa61f488e08d73 0x1aee3cb858f0f19 0x28ba35ec00d03a1 0x96412446bf8186)) (q (w 0x31c364c33f0672 0x18b41b1470b8016 0x1d762de85528e53 0x16cc308476f86c6) (w 0x160c4ab84768c23 0x1dde09d8abc8ee7 0x1dee2b5845d0add 0x101c201804107a9))) (q (q (w 0x269e2c787968eff 0x1a6a4dfc14f0671 0x41c0e94a2b86f6 0x29664de8552949b) (w 0x3242204a69882a 0x29c62db867a94df 0x161253fc03f0491 0x26ca547c365116e)) (q (w 0x15b254cc00d001e 0x19341fb4aa9885a 0x28e614d8a388c9b 0x1dca555c42d08ed) (w 0x162c3c6477381ce 0x24541fa4ac98f36 0x150c29d49158a9e 0x2b360bc872a9597)))))) (q (q (q (q (q (w 0x1dca567c69b0f29 0x1a1c28e4773861a 0xe0c567451d8bd2 0x1552343c79306f6) (w 0x1afa567c3650b7a 0x1e4c54c46bf8192 0x2b460d6897e9533 0x12044c882451365)) (q (w 0xe32569c119087e 0x7bc2854ad58036 0x40c2444ad78a22 0x1324265837895b3) (w 0x15dc21c8ac695b7 0x2b760d98360958f 0x24760d9891d0dd9 0xfd256fc3730a89))) (q (q (w 0x1e1256ac3f715aa 0x138c29d491d923a 0xdcc515887495c3 0x138c29d85450782) (w 0xb1c2ba4ae387e6 0x10e42b44ae58b0a 0x2b942bf4ae78aee 0x2ba62bc856a95cb)) (q (w 0xfd401880170b6d 0x10dc32b8aeb87f2 0x2be2398479015e 0xfe41fa80310791) (w 0x3740818acc95db 0x15541f08882959b 0x1a2a441c5130a9e 0x24ac26b468b8b72)))) (q (q (q (w 0x1212578c36115df 0x4641c988c70776 0x2bb4575864695e7 0x2bae169857a8c8f) (w 0x231a2adc55b08ed 0x11cc2a7837b0a22 0x19a43368955137a 0x143c1d8850a95eb)) (q (w 0x2be60798a0495ef 0x1512568c34715a1 0xdcc27185690b2e 0x23545724afb8232) (w 0x162c255842f09aa 0x169c55184d4885f 0x253c2b885430cd6 0x10bc23983e91576))) (q (q (w 0x13fc26f85ef0d46 0x1e541c18513154e 0xfcc3cc841115f6 0x162c3cd85930f06) (w 0xfa63c6858f0f2e 0x19ac1fa84ad09a9 0x11cc32e894f125e 0x165c064856a885f)) (q (w 0xdcc1ba85450882 0x1e6c1f984e30d0e 0x10bc2c787970b16 0xfa421687990822) (w 0x1e2c4e0878d0f3a 0x1a1c1c187948d0f 0x10b43cc8411085e 0x27043c5879d07d2))))) (q (q (q (q (w 0x168c2b443e98f1a 0x234a2d1c4e315c6 0x168c3ca86590786 0x104426a8669132a) (w 0x1e1c3c887930f32 0x1e6c4e0878b0e96 0x1e342c787970b16 0x15122d1c3e90976)) (q (w 0x19662718ae107ca 0x1e5432c854315e9 0x104426a842f0706 0xfcc2d1842d0f32) (w 0x162c3cd89c10f16 0x12ec3c6858f0f2e 0xb3c15b43e987d2 0x2b922d1c33b085f))) (q (q (w 0x1a4c354886d06de 0x95410a82c70b72 0x222c2aa88e10b0a 0x270c336866b137a) (w 0x5e212ac51309aa 0x14ac33f42c79266 0x1e4412a89c30a5a 0x1e5428984110e96)) (q (w 0x222c572452b8f32 0x220c31b86990d4e 0x144c12a84bf097a 0x137c1e186308d0f) (w 0x104428985e5122a 0x13741e0867e8bcb 0x17942a185450a7e 0x12144d9837b048a)))) (q (q (q (w 0x1a1c247849b1562 0xe743ca87990822 0x1e4408c8af306e6 0x1e341f9874b0f0e) (w 0x1aba33fc79b0f2e 0x28d21e7c9b3079e 0x19f633e886d1432 0x1e4c24083cf06f1)) (q (w 0xfa433f843f0872 0x1e6c2c787970f3a 0x1e342c987830b16 0x15e4154856a879f) (w 0x148c2a48a990d27 0x138c1c988c70a8a 0x134456646af86e6 0xd5c0b844d18962))) (q (q (w 0x1c3436581530096 0x13640c88a870342 0x1a7c439892909a2 0x1e0c2a1854f0d42) (w 0x1346081872b0b26 0x1d363a685670a89 0x122c4d9824509a2 0x163c3cb85930f06)) (q (w 0x1e342c5879b087e 0x134624f86ed091e 0x26cc2a182450e99 0x126c268837b0bca) (w 0x1abc3ca85130d0e 0x10441e78373073a 0x1e4433f843f0f32 0x1e741f9874b0f0e))))))) (q (q (q (q (q (q (w 0x1e6c2c9878307d2 0x1e342c787970b16 0x65c44a8acc873b 0x40c395868d0276) (w 0x127c386848b0dda 0x9541eb84cb091e 0x2b4c21c879506f2 0x1d2c3c887930232)) (q (w 0x12ec3cd87970f3a 0x54c19d43cf8f32 0x26cc33fc24509a3 0x9542478485087e) (w 0x1abc266879506ae 0x1e441e7837306ea 0x12ec3c6879d0e96 0x9563cd87970f32))) (q (q (w 0x19e434884df0cf9 0x126c1eb85e50c6e 0x14ac1bc8513093a 0x46456984390f2a) (w 0x1e743c387910f26 0x163c3cb85930f06 0x1e64208858b0f36 0x17961ab867e879f)) (q (w 0x17944d9843f1561 0xdd435784cd0a56 0x9541bd83cf06e6 0x1e741f987990822) (w 0x163c3cb85930f06 0xfa43c6858b0f36 0xbda12ac39d0976 0x2c220439d818a)))) (q (q (q (w 0xe0c23943cf87a6 0x14ae064870a87d3 0xbd212ac2550f1d 0x190c4b9467d855e) (w 0x81c285468795da 0xbec16682b88d1b 0x15c32442b985fa 0x7ea348c18f0916)) (q (w 0x31415b46af8bee 0x2b2a385c3370676 0xab417e474b8782 0x1e5e49584da8e9b) (w 0x5e2436ca4309b1 0x374246491581c6 0x28d615783389387 0x15aa318c63109bd))) (q (q (w 0x16ba537c56914de 0x62a543c4df0bde 0x1e1254cc0790372 0xf2c1bc4a9d953a) (w 0x2a9e12e82469547 0x101a558c0751365 0xb7419c4a9d953a 0x2b2e52185529577)) (q (w 0x1504566c03f0809 0x2b8e4d98ad387a2 0x18f246ac8d509ad 0xdd42664af586e2) (w 0xa2c14785b895f7 0x1cac099817a95fb 0x2c06079817c95ff 0xde2581c38f0231))))) (q (q (q (q (w 0xe444d98119087a 0xedc57141198f26 0x2bcc463869b087e 0x1aec1ca879309c6) (w 0x9543c48ac9076f 0xdd4515847295c7 0x7c2b48a6f085a 0x1e243c9866912aa)) (q (w 0x138c294878b04aa 0xddc08c869a9457 0x2bce271879306ea 0x46424083cb0a75) (w 0x102c5698a9d0722 0x138c51584d709aa 0x1e344d382550f12 0x466564878f15c6))) (q (q (w 0xbfc4f486811225 0x222c2c985850f06 0x247426b46818cd6 0x1e643ca85130d02) (w 0x374555491d8f1a 0x27a415782f714ca 0x164c2c2878305fe 0x19ac4aa888b0b1e)) (q (w 0x27a612a87890cd2 0x29dc3c281ad14e9 0x135421086cb1457 0x9543c489e909ae) (w 0x1e2c3cc87950a26 0x1e7408c878d123a 0x101208ccac90f1e 0x2ac44d9891d87a2)))) (q (q (q (w 0x10fc08584889367 0x10844d986ca94eb 0x2c0c2424a778816 0x26ce21489b2953b) (w 0x9543c483b71381 0x35e1e580d6876f 0x1e4c4d98ab106f2 0xf340da886c8f27)) (q (w 0x29dc3c287930d96 0x1e2454e8439087e 0x841c4479384aa 0x1e4c35d486d8a02) (w 0x1e744e083b70f2a 0x1e3c3cc8119091e 0xf2c20141199592 0x1aee21f8488876f))) (q (q (w 0x19ca3c9c373117d 0xddc25348bf916a 0x1140c544a786e6 0xe3c3bf49b38812) (w 0x29de159833e9383 0x1a9a511c3e51445 0x51c5404a9d8c6e 0x136a540c1331542)) (q (w 0x2c0e2a78aab9486 0x2752582c49309b5 0xab454049d586f6 0x14448587830f02) (w 0x30c505405182f6 0x298a3c1c3950916 0x5ba540c0c7017e 0x1bb455080d1037a)))))) (q (q (q (q (q (w 0x1e4395805102f6 0x1274441405180ae 0xeec34d44cf899e 0x2bfc02846ed8a12) (w 0x14602b8ab100f2 0x13fa1f6c3ed06f1 0x1a5c44484ff90da 0x127424984cf09be)) (q (w 0x2b82267c58f0a26 0xdd4579848107a2 0x14a4271801f14de 0x9543c48ae3134e) (w 0x2202240c78d1592 0x1442c7840709be 0x1adc35688731112 0x18dc2f786a715ca))) (q (q (w 0x102c20d86cb12e6 0x1e4434084db1482 0x12ec12a87890f0e 0x12f425f8ac90aae) (w 0x4643c684c10e1a 0x12043ca85130f1e 0x133a340c79d0f32 0x12744b985ef0be2)) (q (w 0x237a267c4bd097e 0x1ab4439895500a2 0x18dc3538ae50d6e 0x2904205841b0d96) (w 0x1a043c589e909b6 0x12043ca8513099e 0x1304386879d0f32 0x1e443c684bf097a)))) (q (q (q (w 0x1e3c12a87890f0e 0x2b242ab81190976 0x466521855480a3 0x11da240c4211482) (w 0x28ac02844cf8866 0x29ec12a87890f1e 0x1463c7878d00a2 0x9561c7843f0909)) (q (w 0x622340c63f0671 0x38c52b46cb820e 0x1e2630e82e68e1b 0x1e462108acb1481) (w 0x14023cac1010319 0x138c34d486d89ba 0x220606181cc8d37 0x29840c5814d12bd))) (q (q (w 0x269e038895e91bf 0x1cb437788df01f6 0x68c0d986cd0e1e 0x27a60c881b5035a) (w 0xf0c1e3863508ed 0xfdc1be83850f52 0x19a44ca895507f2 0xdf63d6874f09b6)) (q (w 0x12541be84110f69 0x42407d87a70dde 0x1e403887a512be 0xdf64f480dd00ae) (w 0x28ae3cf85930f51 0xcec3cf4a4382ae 0x29ee192834114c3 0x2a8626083570e1d))))) (q (q (q (q (w 0xa1c3c0892704e9 0x2a844bf4ab184f6 0x914558833b0682 0x163c2c987b30f3e) (w 0x257c52187a90f6a 0x2ac611f833a9543 0xb12521ca4312bd 0x85412983df08a2)) (q (w 0x274a10ac16502c6 0x237c038895f13d2 0x68c366870f0e5a 0x94e0c881b5035a) (w 0x94c23789671541 0x237e14287a0858b 0x22400582c50f55 0xb16046826507e6))) (q (q (w 0x9ac1b1822f14f5 0x15f433988cd0c5a 0x259c3da84211482 0x237c23780570f72) (w 0x28aa4e9c7ab04a6 0x257c4e989e982aa 0xb1616287a500fe 0xd041a3822f14c1)) (q (w 0x18b42e0836304d6 0x1c3c24a84db0ce6 0x6240dd81b90dde 0xa1c129837d0822) (w 0x1c44af89e90f6a 0x1b3402b80790f4a 0x29da162c7ab058a 0xdf63d987b70482)))) (q (q (q (w 0xc4412b802b13b5 0xd8c0488385061e 0x17241fc83f706ca 0x15f433989950c5a) (w 0xa4412984db0f22 0x1ee43da87ab0842 0x28c3d6874f0f46 0x249c237805712ce)) (q (w 0x1e0403b86cd124a 0x1c3a015c7a1058a 0x6440d581890296 0xe1618987b8858b) (w 0x95c18882c303b1 0xd8c1b285530b66 0x18b44de80350042 0x9ac13683f907ee))) (q (q (w 0x23344ca86730cda 0x1e94208857d09b6 0xa1c3d6874f0f46 0xa400a89da806b) (w 0x24404983110586 0x1724127836306ca 0x19cc135826d0c5a 0x15f43c88a41119a)) (q (w 0x1e43668421050e 0x1ed43d08253006a 0x1eb43a787a30f72 0x1ea200ac0a300ae) (w 0xa621f87b70b16 0x1e9c084848f0912 0x563d580150056 0x1a4401ac1030ddd)))))))) (q (q (q (q (q (q (q (w 0x2a844ca848f093e 0x94c3dc87b50afa 0x237c01e802b0f4e 0x1eac03f87a50826) (w 0x544af80710d9a 0xdec4cc40158f42 0x246244848d091e 0x242049c241067d)) (q (w 0x15c20982c50052 0x42403b86cd124a 0x1e9c00a8781124e 0xd200ac7ab0056) (w 0xa63dc8967093e 0x290a015c4e30a81 0x91419f403593d2 0x94e2c787a88123))) (q (q (w 0x162c3db42c58f66 0x1ea406080c314ca 0x94c3d9891d12be 0x94e00a8035031e) (w 0x42437784950f4d 0x10cc3d445c981f6 0x160c2b8856d0f6e 0x222c18988df88ee)) (q (w 0x19ac37787a712aa 0x30c06081090cd2 0xa455084db01f6 0x374129840b0f72) (w 0xd40c58191031e 0x94e3d587a1002a 0x19ac4aa888b11bd 0xc4c20884db0cd2)))) (q (q (q (w 0x64406e87b90f6a 0x94c3d287a10316 0x1eac2e480c10186 0x4243d380fb0dde) (w 0x94e00a8035031e 0x6440c780291541 0x94c3d580150316 0x2bc200ac7a1006a)) (q (w 0x9aa014c49f0626 0x50c2db4035914a 0x5142d94253827e 0xf2c44745c98282) (w 0xcec167833e911f 0x3c006895e91bf 0x11642b449258f5e 0x90419d445988c6))) (q (q (w 0x26662718458924f 0x9e24e9c0810811 0x26924f4ca090416 0x80428549a581ca) (w 0x14f41f383d29487 0x22442804a618a82 0x265e4cb83f69123 0xce253dca9d15c9)) (q (w 0x1ec13b4a9d8566 0xa1c2898a8e9543 0x16144648502951f 0x2b2610082729193) (w 0x2b2e19d80c5066d 0x15d2571c13b02f5 0x2b9616086a78d4e 0x10341fa83d90a9d))))) (q (q (q (q (w 0x222434b86830c9e 0x10360f7826c87b3 0x2bc624288810915 0x143c28881ef0b85) (w 0x3040e84af38a12 0x27be4f7850495ff 0xd92305c60b04d9 0xb4c15a49499292)) (q (w 0x101a583c56f0ad2 0x9344ed487b90f6 0x2c2e10282fa9613 0x2c360e781cd04f1) (w 0x26ca4a4c3071291 0x4243b449b380fe 0x143c1108206961f 0x6cc37d4b118a12))) (q (q (w 0x2c56143883e9627 0x14ea58bc1f504d9 0x622553c541154e 0x4243754b198212) (w 0x2c761ca850e9637 0x2c4258fc39306f1 0x17ec2d74b21872a 0xd9c57a83889647)) (q (w 0x1b0614386c095eb 0xe5450d887b14c5 0x2c96452826890f7 0x2c9e311893f05c5) (w 0x2792594c3930915 0x146c4e04b2b8682 0x41c49149c186e6 0x2cbe0058112965b)))) (q (q (q (w 0x15b2598c1f51075 0x7bc1344b338186 0x2cde07d8768966b 0x150259cc22f1595) (w 0x1b1a1f3c53d07ce 0x1b5259dc05f00da 0x2cf659d873500b6 0x2c0a59fc38307f1)) (q (w 0x2cc43d54b038822 0x10444cb84da9663 0x2d060798476932f 0x2d0e14381f51291) (w 0x1f7439881a10da1 0x2d1e07189b0968b 0xfda5a4c0f314ad 0x16ec3254b4b8822))) (q (q (w 0x2d361c188d30b77 0x2d3e3eb806d0e61 0x2d46429800d0ce1 0x9d4139803d0399) (w 0x2d560ab833a96a7 0x2d5e19d8acb16a5 0x19025acc45b0885 0x1cfc007873f001a)) (q (w 0x17ce1aa85f296b7 0x1f84006800f0eb1 0x3ec0aa818e96bb 0x2d8603e81de96bf) (w 0x160a5b1c07d0eb1 0x55c3ac4b6591aa 0xbac18c4b6782aa 0xe5a175c21d059a)))))) (q (q (q (q (q (w 0x138c287431995ee 0x1f8c1c187d896d3 0x2db6271850a96d7 0x9ca5b7c2d5066d) (w 0x14025b8c223043a 0xd543854b739112 0x2dde2a4853c96eb 0x281c19d4b79846e)) (q (w 0xb345b74b7b846a 0x88c10e827096df 0x104c210880e84e3 0x55c0aa876c8827) (w 0x5540e74b7d8f8a 0x1bea5c0c04316ff 0x1c425c1c835093e 0xfda5c2c7c50982))) (q (q (w 0x52c58c43c5878a 0x2e2621f8a14970f 0x4258cc1551631 0xcea5c5c07700fa) (w 0x2e360ab818b007e 0x133a5c7caff0671 0x2e345c744cf8cb6 0x2e361a883368cb7)) (q (w 0x298205cc0b9024d 0x43c2444a618482 0x2e4611f81ce971f 0x9d413980730399) (w 0x2c9c1af4b939722 0x14f4023853a972b 0x2e6620884d8972f 0xa1c5cdc5130aa1)))) (q (q (q (w 0x11cc4b083f4973b 0x1d1c2c5873892c3 0x1ce42c78742973f 0x1d1c2c487429743) (w 0x8ac1dd85269747 0xeec1d788c6974b 0xf2c2a38ae08777 0x150454888f0974f)) (q (w 0x10f439c864107a2 0x1a3221ec4e30ef6 0x23c60f082370a4e 0x2e9c1bc843d153d) (w 0x10f6271873f0722 0x2a7e023863f11e5 0xe5a5d3c43f0c81 0x2a7c2b78ba715be))) (q (q (w 0x10f42718537008e 0x24c6498826c8a6f 0x26c59d887107f6 0xf4c1e089f50076) (w 0x2d6c10d82010e56 0x15bc16985490e8a 0x2bdc0f783cf0ad2 0xdd41d683930766)) (q (w 0x14f421e873506f6 0xb4e271853707ce 0xb4c1bc8ae7072d 0x138c39f853707ce) (w 0x138c57342d3887a 0xb4c570873f156e 0x26a1cbc43d072e 0x9bc1348b3d04f6))))) (q (q (q (q (w 0xfe420a8744879f 0x14de04d86c71676 0x1a3454fc2a515d1 0x193c29b821b16b6) (w 0xe439583cf0c12 0x1cd41bd89f50486 0x15041178ae104ba 0xecc1d883ad05a6)) (q (w 0xe5c57b81ef087a 0x12643b9403989c6 0x2f409686e9075b 0xacc2b7842d1102) (w 0x80c100872d154e 0x9742bc8b5b043a 0x15c4271854115c2 0x1cdc01c864114de))) (q (q (w 0xebc1c983b315ee 0x1d24169839706ea 0x2a7c5ad403989c6 0x884121823d1622) (w 0xe446384e30a1e 0x15ac0648640817b 0x2f427185790ad2 0x2d6c11d88f2817b)) (q (w 0x138c2878221017a 0x23ca05ec039118e 0x2d6c2bc856b0552 0x231c28782210a92) (w 0x138c05e853d0072 0x1ee424c86ee8073 0x124c24c86fc817b 0x1c1c24a8842847b)))) (q (q (q (w 0x127c37c42d3847a 0x127c3744397902e 0xb4c1cb88248763 0x1c1424a88408767) (w 0x10f601f8272879f 0x9da29bc24311a1 0xe43a3443d887a 0x89c11082768073)) (q (w 0x55c0aa89828443 0x2452395c10d110e 0x1f44da47738326 0xcec11f8afe91a3) (w 0x1c44a149158672 0x250e4bb818b0312 0x161c36381b50e75 0x1ed420887a48b0f))) (q (q (w 0x292c21387a494df 0x1e92213c78100da 0x104426d478180da 0xd1c0d6892c9497) (w 0x2a9e0638b58925b 0x2d1256fc10d1659 0x8f41cb45878b0e 0xe5e00786bc847b)) (q (w 0x1ac235ec55d15c9 0x128c56346b189e6 0x6cc0144ac78992 0x2b961c185028053) (w 0x1b2a596c4f70a89 0x69c3894b3b8296 0x2d160218b52967b 0x2d662858af70a4d))))))) (q (q (q (q (q (w 0x2e9e083839d0d95 0x91a5d4c1010311 0x2eae29e853b008e 0x18d228fc68b0a3d) (w 0x105440246358702 0x144c435468b8db6 0x3c5864bad90ba 0x340078688975f)) (q (w 0xc642874bb190ae 0xe76083839c8633 0x2d5a5d9c3d102e9 0x23542c24bb58482) (w 0x117622e8488976f 0x74a5dcc0bf02b1 0x2eee279800d001e 0x7325dec2a3072d))) (q (q (w 0x187a5dfc00d001e 0x1140ac461f8bda 0x1e9a5e0cacb0676 0x144c2c040bd817a) (w 0x4dc09a85b69787 0x2f1e4d584e6978b 0xcda5e4c2951779 0x45c18f4bcb855e)) (q (w 0x2f3e01e8640979b 0x122424683af1439 0xcfc01e8a06943b 0xab419b4a07866e) (w 0x2f4e4fa890497a3 0x2ef25eac10b05ed 0x2f5e17b82fb0406 0x170a057c383015d)))) (q (q (q (w 0x2f66186849901ce 0x2f6e5b78b711775 0xce25eecaff05e9 0x2aec5394bdf86a2) (w 0x3c00686949577 0x8d45654be19096 0x2f9600781ce97c7 0x2024007800d0ec1)) (q (w 0x202c0fa87a497cf 0x227644e826c97d3 0x4e60a381390e31 0x2fae07980e30df1) (w 0x1da2514c1f51451 0x2fb633b876d0982 0x2fbe006800f0ed9 0x4f609e81470e11))) (q (q (w 0x2fac37780e50f4d 0x2fc607186fe97d7 0x6660cc819d0db5 0x2fba5f9c49f09a9) (w 0x3c3334bef9072 0x2d42423c847001a 0x7d442f4b51801e 0xf6c4ec4bf58f72)) (q (w 0x841cf80b30892 0x11e423b84d709b6 0x1f1c3a987c10926 0x1b447240b38f7a) (w 0x1b41fd44499732 0x2fde07982e691cb 0x27f614389fd1739 0x6544fe8a090f1d))))) (q (q (q (q (w 0x1c6c4b58bef0e76 0x2f2c1548157007a 0x152419b833b0cfe 0x20fc29f85430b3e) (w 0x20f442082450fba 0x209c2c7858b1086 0x2fba5fcc9070f8a 0x9d413c8b7b0436)) (q (w 0x2fee19f833b059e 0x1eac4b581f51729 0x2e5c41e4bfd8fba 0x2ffe42084e70b12) (w 0xabc41f828717f9 0x1e3c2cf87dd17fe 0xcfc1a0829b17f6 0x11402080470676))) (q (q (w 0x241c3e284fb17f2 0x241c3e2863f17f3 0x24c063876c97f7 0x7d4448835e97fb) (w 0x13945fe878f050e 0x2fec2b5856d09ba 0x144c3ee8bf909f6 0x25ac3d58843107e)) (q (w 0x241c3e2859b0682 0x7d4592835e9123 0x8bc120878f050e 0x139c2c4883d0a7a) (w 0xd042cf88911082 0x1f7448387c509f6 0x22464b587ab107e 0x28642c085590a01)))) (q (q (w 0x27cc2a84bfb9116 0x2fec302869904d2 0x21042738589107a 0xa1c421851309f6) (w 0x20f24f9c83f0fba 0x150c29784dd0a7a 0x26f448485510a02 0xcdc14d82e30c32)) (w 0x144c48387c5045e 0xa1c448896b1086 0x1eac0fa883f0fba 0xa5f)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,14647012050793696149510),(6,1026919682631073931),(7,1026919682631073939),(8,80274013634576),(10,12215115830),(15,134706483552362),(20,4464548965583463874585),(21,1094503917571096746),(26,1445681871819456526),(28,1058472916629209118),(36,1523819),(40,1425454),(72,1058448728715903115),(73,1058448728716075162),(87,3813882065134531181969828853543102339344777250),(89,3925396696779959231771891221510423148052529162),(92,55616491358518594042486920),(94,963870386016690230),(107,1058459725644046478),(123,11806425149669892284448),(140,1589832797848731696),(156,85765866643483),(158,711654509138894875),(186,1035945575932575886),(194,5866758253904959512715),(204,79167052046361),(225,1040440377856114857),(230,11208376458),(231,11476811914),(232,12013682826),(233,15234908298),(236,14905419600110310195234),(237,11342594186),(238,11611029642),(239,12147900554),(246,194620672491619),(252,10846928735012546469894),(253,10847144907794660253702),(254,10847144912192706764806),(259,100067236446375),(260,126455515512999),(261,126456052383911),(262,126456052433063),(266,212523165492200682788326650029407069528578917757329434),(272,128104850071694),(281,10994736881380184383498),(286,117657945710681),(291,837765199746654346),(292,1053937981860438154),(293,8670739917045080899614),(297,123615100291544634567647238),(298,8966090515553747280019),(301,1094478076094701715),(312,833262149740863630),(321,13577348635934796931113),(336,11289920815357093109778),(346,837769598330101906),(347,1089971177462849682),(348,8929061901822569136274),(354,15704965174),(355,29319845686869884500394006),(361,10201276503),(373,12416606375),(396,1040455773099507878),(397,12416630936),(398,11806208971939372072977),(440,14499591248083033849922),(446,463044587274578749402435633206),(450,819690870134980633),(452,12027664488512367419398),(453,12027736546106405347334),(454,12027736550504451858438),(459,1026919683100868776),(462,828762947421692051),(470,4464634531228745654297),(472,5829855740962542395422),(473,14362542169),(475,1058460275534569670),(477,1094503917571219657),(482,12322906976431257542670),(484,12175328519691929477130),(486,111227595520068409375907920),(487,1089954680358510679),(492,13245271208861257801798),(499,129207784546474),(500,12618036865563303231567),(502,1067478470241165512),(504,73450766883216111613165715),(518,1360178899908419598),(521,113256207884305),(529,2028478670243140771177216585777168),(530,12483035227),(531,63173938059685388611739663),(535,1089975025887764626),(539,12470512453668838203410),(541,118211795427475),(542,96768768655499),(548,279803768724178316658479456278),(556,133605831155925),(558,1103500670391722134),(576,34155991763778151360233489),(595,14564376781),(615,284755528881373903497283764246),(616,846779545692643467),(623,194621209395299),(624,16242262243),(626,15705358563),(627,16242229475),(628,16443400371),(639,886463599420017561080559157320),(653,118211527385238),(654,2271889873848535090615370251567138),(655,2434149150677748454006948261855266),(656,13282196226605859799080),(658,15638249640),(659,15638003880),(661,1053958323832209555),(663,819711763473096747),(665,2941263),(667,1062978716488294539),(674,1062978719843991756),(677,130307833036972),(685,12618099930801560543254),(697,13872496542212319518776),(698,1675403390463148084),(701,134706416484532),(702,1020099166546597742856454406176),(707,10604380193),(714,1837531327244222522),(721,73146911988722182323912850),(724,14351864145614343323654),(725,1860017436120989718),(726,14499438098204019736582),(727,14315123789751604543522),(728,2312442300355490579888528234397714),(729,14942159955973048975366),(730,1053956125546889354),(731,15089733908562725388294),(732,15089887040847405711394),(733,1508763056686546982),(734,3023169),(735,3514655),(736,3547439),(737,36573843362457421347078166),(739,1094475876802961555),(740,122407096840658888262115334),(741,3318037),(743,85769423954013),(745,3449113),(746,3514649),(747,3547417),(749,3416349),(750,106393368057717874364260432),(754,129205166907531),(755,106691061284777037918363670),(756,14499591230488700059682),(757,14647165183078376472610),(758,14794739135668052885538),(759,3187043),(760,3187015),(761,842274847426207917),(762,3186983),(765,3186987),(768,3350827),(769,750248187656341085507639566350),(771,3481903),(773,34155991687194967395319822),(774,3186995),(776,11326598117525976858630),(777,3350835),(778,2892087),(779,3449143),(782,3547447),(783,11695686131284848214050),(784,9799024707),(790,3547457),(791,3252579),(792,282282369181081207639739269186),(793,3252585),(794,17115838912022541379696567684838801414),(795,14942313105852063088706),(796,15052993570294320398402),(797,3318087),(799,133603213598858),(800,86871217618974),(801,3187019),(803,454634856302932895936409607748017654521874),(804,1504311682318065678),(806,24181431311140196295327758),(807,3514703),(809,2482463),(810,134702725243050),(812,8966180598543021744334),(813,6936818032816711483543),(815,3514711),(819,126453636218982),(823,29319845722928921377816598),(824,133050705985650),(826,9799024752),(827,85771705991196),(830,1094477526137757862),(831,1058449279075721355),(832,1094478076094660746),(835,454634856505781752285016908601761049657410),(836,9799024760),(837,927820695659610193),(838,8560329705972183711912),(839,269902968788159846498022473772),(840,827009236169709322316370542671),(841,133605830910133),(842,128652659474538),(845,8966176092744169619654),(846,1657439569421598768),(851,1819518578539003956),(853,4316799350066922192914),(855,14462706746241732370438),(856,1090000867430719627),(860,122408203798455938494070850),(861,1094493471136465043),(862,222109201236019),(863,1035943925054292115),(864,96718234826095207838384153),(868,8633918497494601515146),(869,824246703410593939),(885,83572682735640),(886,1040456873416532166),(901,8929070911221921120426),(902,16926990841650492131713038),(916,1950094376806252576),(917,968376736504078478),(933,129207783759947),(934,842273746773524627),(936,55012028466725677158580278),(938,102264380407866),(940,9799024704),(942,1445717610041311280),(944,113259496685646),(946,7896048724099583852630),(948,9799024730),(950,9799024736),(951,34156139261156903793066016),(953,10551785325185745502233),(955,86441553801710807428620317),(957,133605831123122),(959,1053956675907190982),(960,7600878243190485016591),(961,1040450275608486035),(964,1950089428668301334),(968,34156139337730741036646417),(969,8671005660219488985293),(970,824246703410585742),(971,1445708812606111776),(998,1917114),(1059,1035926881885814886),(1078,1612413468148555814),(1079,95665095319569),(1080,95667176218673),(1081,3547423),(1082,12322934001327489499206),(1083,103366643826715),(1084,196819561537571),(1085,8523422700980246069390),(1086,10551956494957135781902),(1087,113813011112078),(1088,116009685147786),(1089,500915750973232424705161973518060919259202),(1090,932354531118497878),(1091,968374535870169230),(1092,3383655),(1093,3449209),(1094,11142049619144025038865),(1095,1058459725644292241),(1096,103916063481952),(1097,11437526296992653131814),(1098,3383583),(1099,2629919),(1100,1445673074652561430),(1101,126451421356128),(1102,1616818657659502606),(1103,1026937277300465809),(1104,126454038577241),(1105,69518842983037269615321177),(1106,2629935),(1107,19647258394216945615585302),(1108,1950076232918056974),(1109,10201464921),(1110,783720354011021455),(1111,846779546229465235),(1112,36574286156398625823326246),(1113,1292568830941724704),(1114,1950094376537817120),(1115,3088705),(1116,1445722008624889912),(1117,87421510336545),(1118,3023207),(1119,1589806406348177440),(1120,837722313356206107),(1121,932332544376094859),(1122,36573843362462369485094944),(1123,1094503917638443206),(1124,36573843430029008950460454),(1125,1026940026482163865),(1126,3383599),(1127,1697919189174255664),(1128,842269899086880907),(1129,100949475365906288218857546),(1130,1697910392007360544),(1131,299615645461932312132019552281),(1132,36574286124865180886564896),(1133,702623118883528763),(1134,12986944725439260139551),(1135,102816485294234),(1136,13872496542763753201752),(1137,134706416525492),(1138,12322780866295170981919),(1139,269902968788123804504984715298),(1140,1364608281359892494),(1141,87971601735822),(1142,1523832),(1143,12483166299),(1144,71032915316044996990574763),(1145,12483543070),(1146,1441255788969918496),(1147,1523824),(1148,100617260703894),(1149,917563),(1150,15436562534),(1151,1035907085978312785),(1152,788217906391629963),(1153,2028448957264014187371642338213922),(1154,1058448728514674830),(1155,786491),(1156,3481959),(1157,10551974489564368805902),(1158,11142297321521979711530),(1159,1044962122311065775),(1160,1445673074652528654),(1161,1094477526137757846),(1162,846779546028163223),(1163,34156139261147557071765518),(1164,19647258394216945615552526),(1165,102816283861146),(1166,1058460275534053515),(1167,5903674260600472125494),(1168,932341340871843994),(1169,117657543196758),(1170,819754099772031030),(1171,1058449279075868826),(1172,3514721),(1173,2892097),(1174,29319845686888028321480733),(1175,3481935),(1176,1508732266602610702),(1177,1292586425543950368),(1178,86322065391674),(1179,1040449725382910154),(1180,716150961873731630),(1181,716152614698041422),(1182,1445681871819423758),(1183,3383607),(1184,36574286156372784414244886),(1185,56523185741244514390122582),(1186,36574286084320138514333728),(1187,2629943),(1188,19647073926779507122053142),(1189,1292563332980850710),(1190,1292563883072208918),(1191,3449175),(1192,2810143),(1193,26599578080272879938953242),(1194,3383639),(1195,3088727),(1196,2547999),(1197,126456253759655),(1198,1891538234929102862),(1199,100065357152310),(1200,26599578134329822517215302),(1201,117659958689849),(1202,1040432131183337622),(1203,117659958714422),(1204,2892119),(1205,12214599737),(1206,932347937941610635),(1207,133606032556210),(1208,963869287847886934),(1209,14315123807345938333762),(1210,720663361889706131),(1211,842261101920067731),(1212,16309330098),(1213,103366643826827),(1214,1589797059895279630),(1215,29319845722916825407553568),(1216,716152614697943104),(1217,100615381467274),(1218,102815008776282),(1219,1058448728581857446),(1220,788217356300238987),(1221,842269348257251467),(1222,1062978718233223343),(1223,932341340804694166),(1224,1094504467595583658),(1225,19647258394225192422604814),(1226,3383631),(1227,34155733468823776722681870),(1228,1094503917571219669),(1229,1094503917571162290),(1230,968388282987126926),(1231,2941271),(1232,2744607),(1233,7674777888649368551568),(1234,26599578080260235488075790),(1235,6715330995445109481526),(1236,1044962120432017583),(1237,1040432130981970062),(1238,842269348726947979),(1239,13208413754460270542886),(1240,19647110820264355939139598),(1241,932353985255563403),(1242,842269899086741643),(1243,932347939015483531),(1244,14508844000472858901004302),(1245,842274297670213779),(1246,3481969),(1247,846779546229530781),(1248,1053960524197863574),(1249,118211594469399),(1250,6494024117452704669832),(1251,968361341596418201),(1252,12416630957),(1253,1035877396009836583),(1254,1035927975893524519),(1255,103366643761203),(1256,103366642786347),(1257,932356186829086859),(1258,113808983597127),(1259,102816753819802),(1260,2028448957264014187361744988487686),(1261,2028404384168011861222355525255174),(1262,1693481561117065272),(1263,6862832853051513225232),(1264,13872496542762679066649),(1265,1855518784631472160),(1266,19647258394225192691040270),(1267,83567246254135),(1268,1035927981598785678),(1269,13872496542762075086873),(1270,13208332681418425950255),(1271,1400676115538296870),(1272,129207784136843),(1273,8928688055217358757926),(1274,129207784038539),(1275,299601136617913825975664427040),(1276,11806461178466844147744),(1277,13872496541113814548536),(1278,299615645646426766220542205984),(1279,711635265403674654),(1280,1058442130840871051),(1281,1445686270402904086),(1282,19647258430258388293386262),(1283,6899884020519922909323),(1284,96218677321870),(1285,1040450275608510671),(1286,95667175825457),(1287,79169199677487),(1288,3023191),(1289,35188197744665),(1290,1035946125889749142),(1291,972895730905194646),(1292,3449191),(1293,1040449725315760270),(1294,8412710711340798935190),(1295,8412710711340798976150),(1296,101716906582168),(1297,1026942225236975816),(1298,13872496542762007986201),(1299,3023159),(1300,31435871654542306642878486),(1301,12483739702),(1302,8486326530506415726742),(1303,1035928531555958934),(1304,8486326528306452881555),(1305,1896046233139953686),(1306,1094478076094898330),(1307,720663361889640587),(1308,134156726853683),(1309,1094477526070509718),(1310,1094477526070542490),(1311,119311374598343),(1312,12987016787981636993041),(1313,1044962122311000233),(1314,12986944727638752886809),(1315,19647110851799450076315670),(1316,6715263390866586460175),(1317,12987016787981637378080),(1318,1022417731398590602),(1319,26599578134303431016529942),(1320,29319845722898681519357974),(1321,1094498968359362743),(1322,1099011915513651410),(1323,16926990841650492131688462),(1324,1914091971287842864),(1325,29319698144468883111936022),(1326,1292586425275514912),(1327,29319698112917294823981070),(1328,8670987641421523443850),(1329,1040449725517127830),(1330,1094490172064940138),(1331,114363102093451),(1332,15680241428789941633041),(1333,129207784562893),(1334,716156463458951310),(1335,927841585306673206),(1336,13097485548602093813766),(1337,1099011914909311159),(1338,1094493471136735379),(1339,1094477525197996179),(1340,29319698112943136233275424),(1341,62476170255734852596722090179832643650),(1342,101250895091998261088796686),(1343,1053937981860438159),(1344,1040449725315375251),(1345,1292563883072307222),(1346,16926990841650492131721238),(1347,282282369181081190045405478946),(1348,13872496536165005320217),(1349,29319698112917294823981078),(1350,13577312604388730871887),(1351,299615645461891771489036132384),(1352,1094503914618118315),(1353,8966176068551893532811),(1354,12986944725439193096224),(1355,1950088878576943126),(1356,932332544577454225),(1357,126455716888743),(1358,1094478076094660755),(1359,133605830877365),(1360,932341891634348177),(1361,8670996651920655474888),(1362,4219246330294658315468693994291336),(1363,133055739748507),(1364,134156727500883),(1365,1661881594719895584),(1366,8486475169637500305608),(1367,932356186828955787),(1368,846779546028163211),(1369,12322843926036474355726),(1370,13577312604388260962352),(1371,1067482319605629128),(1372,871610736541923756916582121486),(1373,73450582312183786861117594),(1374,10551929453568162258970),(1375,289712427268365160154757873716),(1376,13208413754460270772294),(1377,1044962122311065769),(1378,11437373169657520209951),(1379,1094492921246490777),(1380,1040428282691272873),(1381,103366643761299),(1382,936862535503929483),(1383,34155991687204313848217632),(1384,29319845722916825340444701),(1385,1058470171206344843),(1386,827042477460455760500823244872),(1387,127008760471591),(1388,972895731106177177),(1389,125359158263965),(1390,11806353092076122865689),(1391,824246153117778006),(1392,1094504467595583690),(1393,10551947455322220896270),(1394,13208337187767973437478),(1395,133605831139541),(1396,133605830860978),(1397,134706416484531),(1398,827043686533867342118183862342),(1399,1445708812874612768),(1400,972895730300936330),(1401,571996609764109550677930729494),(1402,247614002861602096447494873094),(1403,127008761258150),(1404,215421214094086426220741001247),(1405,121509726724252),(1406,123616834470152191827386402),(1407,12013723786),(1408,10551929453568162258958),(1409,34156139369260888915304480),(1410,12987052816778589241376),(1411,8966135548799832473746),(1412,16616688737389691836617105506075492358),(1413,1040432681274695830),(1414,96217066487946),(1415,968361341193633882),(1416,1040455772025569454),(1417,684600475714592801),(1418,52780920610863),(1419,11142297321521979711502),(1420,968376734960574611),(1421,7932816107608877383704),(1422,1040455773166624934),(1423,8523422700980582056135),(1424,8523413693780991590574),(1425,11031603344631304355874),(1426,1445681871819456550),(1427,1445686270402904102),(1428,1040450275608436886),(1429,57124143269719434202447886),(1430,1058471821681737932),(1431,963870386017198219),(1432,1035927976296177703),(1433,1099011911687790739),(1434,1360178899908419626),(1435,716156463526002778),(1436,103366643572779),(1437,824246703410618515),(1438,702614872478982169),(1439,12322888959833724805134),(1440,12617969311018801094687),(1441,279805581116675472230868787222),(1442,792729752087707787),(1443,160949132097932079029763121166),(1444,26296202859679909463449614),(1445,12322934001327489499150),(1446,279805884750272098667825020966),(1447,927828388952268815),(1448,8929251051358054056050),(1449,792729753094414482),(1450,846779545692659851),(1451,846779546095444138),(1452,127008760987814),(1453,810742502202261534),(1454,98967590600768),(1455,842260551761551502),(1456,815247750492995727),(1457,788217355763310656),(1458,36574286124867380446691360),(1459,102815008776256),(1460,1094503917571063974),(1461,1035945567341568064),(1462,1094503917638443174),(1463,102816753819818),(1464,101716571013289),(1465,1860043827621675046),(1466,8929066404873380405418),(1467,129207784284330),(1468,129207784300717),(1469,842269349196808334),(1470,87421577068602),(1471,842267149234036874),(1472,102815814115483),(1473,83569394008153),(1474,837755298839748666),(1475,968361891486474387),(1476,8966153565948462940307),(1477,788217355763310608),(1478,102816485359786),(1479,65289927304997658451706002),(1480,102816082649234),(1481,842269899086774417),(1482,19647258430258388293517350),(1483,129758144512139),(1484,12987016787981905813536),(1485,13577348635934797389872),(1486,111225640025577860217970735),(1487,16241639454),(1488,15704768542),(1489,133056611729438),(1490,15638143161),(1491,828762947488833683),(1492,824246703410593945),(1493,8707921672960638042284),(1494,1089997561312190569),(1495,68915413334124902462111882),(1496,98967590600824),(1497,8671005660219421343883),(1498,1058449279075877039),(1499,36573843403009611417452576),(1500,711654513434615946),(1501,124806650757288),(1502,8412557571359201657000),(1503,1026919682631073959),(1504,7490224873471770607772),(1505,13872496542763753201720),(1506,123615100178952994481725446),(1507,8929246549407895470222),(1508,564557181948514961897437888657),(1509,1094478076094898346),(1510,101716906541081),(1511,711653963074756638),(1512,846779546565165203),(1513,8670987630975357599883),(1514,968375087236792467),(1515,69823878640316744065187990),(1516,4464580488031405129753),(1517,8375664084311025746090),(1518,828762947891421322),(1519,102816485359770),(1520,1053941280395296874),(1521,846779546028318867),(1522,8412526040113959207050),(1523,927840490828922958),(1524,8486430115490425069607),(1525,963870386016215063),(1526,85771705991261),(1527,98967590600800),(1528,8486186877128538316823),(1529,12987052816778924785689),(1530,1035927977906790439),(1531,11437373169657520111647),(1532,9328975968),(1533,127243907144476697014239270)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x224c28085711471 0x222c30b8a190b02 0x14bc13486051473 0x1f7414381f513e6) (w 0x1eac421883f0a26 0x163c413452f92d6 0x1db25fec83d13e7 0x1e3c5fe82411596)) (q (w 0x241c3e288910a5e 0x8745f7452f97f2 0xd441aa82fd05ee 0x9040498acb017e) (w 0x1db415689f3107a 0xecc0cd8a8e9123 0x2dde11d8b7693e7 0xbfc18989bb0df9))) (q (q (w 0x2a3c0cd873a97ff 0xbdc37e83b3020e 0x22443c789bb17aa 0x1db45ff82ad107e) (w 0x210c3ee852f17f2 0x1cea600c9070f8a 0x1bf4083810b13e6 0x30044ad874d01fa)) (q (w 0x22443c7876d17fe 0x210c3ee883f0a5e 0x2fe448387c509f6 0x224611d8bca8a5f) (w 0xd824f9c28706c5 0xba25fcc3070336 0x2ccc17b429d853a 0x2bfc5994bff8562)))) (q (q (q (w 0x300607f81ce9667 0x26c2601c06d1371 0x1aa2602c28500b6 0x21c43f34c078c26) (w 0x88c14b4a0f941e 0x26411282969813 0xabc2b64099813a 0x29cc29a8bca813b)) (q (w 0xc1c50186c0852f 0x28860f38a209817 0x240a606c5931029 0x2e743ec4c0f841e) (w 0x28c44c14c119042 0x304e080818d00e2 0xb9a56ec31315b9 0x188c150893f015a))) (q (q (w 0xd7a5cac35f172a 0x18c245bc585116e 0x16042aa8559082e 0x189c314888b137a) (w 0x18c624e849b06be 0x90426f858d0f81 0x150c31b853d0cf2 0x26f42aa8551082e)) (q (w 0x137440c87ef0c52 0x5344914c15903e 0x1c5c48f8ba7182f 0x6440d181ad0e6e) (w 0x258c60a8c1986c6 0xecc31882ff0612 0x20643f7849b093a 0x20844128513102e))))) (q (q (q (q (w 0x2ffc22284409837 0x105c4118a7b0ad2 0x15542b885590836 0x18a444589bd11c2) (w 0x137440c87ef0c4e 0x205c41288210a26 0xc4c37c8c19088b 0x22dc17f830912c6)) (q (w 0x209441085131836 0x305c0c54c19902e 0x1b5c38b807711d6 0x68c0da81ad0e6e) (w 0xd145434c1b8322 0x1144914a878b1a 0x26ec2a08c1d8676 0xc3c54387c10482))) (q (q (w 0xd9417f831112c6 0x12741d98c151836 0x13743b188190936 0x30641a08817103e) (w 0x305641088250a26 0x161417f844512c5 0x208428986271116 0x15245e44445904a)) (q (w 0x90429e8b57066e 0x258c1878a870f82 0x12041b286d70622 0xd0460a84451836) (w 0x206c40c88171832 0x144c40f84dd0ec6 0x1b5a5e4c8251042 0x68c0da87371826)))) (q (q (q (w 0x196e32d81889827 0x18c445b4c15829e 0x22de2c588148c63 0x105c31b867909be) (w 0x144c40c87ef0aaa 0x304a60cc49d0936 0x26f460c4c138322 0xd8c222c629088a)) (q (w 0x258c18986f91826 0x20643f788170c62 0x2094410851309f6 0x233c2c04c199792) (w 0x20842228824919f 0x5c5384445902e 0xb9c26f802f015a 0x2fec134826d1126))) (q (q (w 0x1a8434c85c10c3a 0x23ac491401783ea 0x150c4008b9700f2 0x5c2aa8b9d0822) (w 0x1cdc36b8c130f4e 0x6cc0d181b50df2 0x205c22283650322 0x13ec26e87630fde)) (q (w 0x20944108513103e 0x248a00bcbc90f16 0x208a222c9bb172e 0x165c53988b7916e) (w 0x2a1c3e0844514e3 0x258c189830f0df2 0x306400b82ff0622 0x209426e87631032)))))) (q (q (q (q (q (w 0x220c26c4017903e 0x137c33c8637082e 0x160424d849d0ab2 0x222c4de89290b0a) (w 0xd8431386290c56 0x167c5ab45598a26 0x1562543c2410a7a 0x19ec2dc830f0686)) (q (w 0x2a1c3e0858d09be 0xa3c3c588171836 0x5c13d82870516 0x13743b188190fde) (w 0x1f64410881f104a 0xd942698584802f 0x2bf657e86a88ab3 0x305438b4bc98aea))) (q (q (w 0x6440d181ad0e6e 0x2fee1af83650682 0x294c2cd897b1101 0x19f453982af1226) (w 0x2fea60cc2ff12c6 0x20522dec5510b7a 0x5e00b8c1f8b1e 0x250e38b814f1285)) (q (w 0x6440d181ad0e6e 0x2b7656e83610df2 0x1102610c02f0465 0x304c37c4c238d7e) (w 0x9b2609c1b31836 0x2a52610c2691842 0x150c5cb4a95893a 0x2cec60b891e984b)))) (q (q (q (w 0x250c36b491f8f4e 0x6d40d686f90e6e 0x250e0c881b30346 0x247e39b891f0e2d) (w 0x9a4135801903f9 0x309e60687c0982f 0x307248fc91f0df1 0x150429e859f1596)) (q (w 0xa5a60ec4dd0482 0x14f43d3859f0b2e 0x75c1178823172a 0x205461082690b16) (w 0x18c4288850b03de 0x207426e88190fde 0x18041908825102e 0x5c0f6867b0c26))) (q (q (w 0x207c60e878b119a 0x2d6214bc821184e 0x30842dc81ef041e 0x277428546138c02) (w 0x308430981ef0592 0x2b5c13446018c02 0x180412b824d0b7a 0xd94313888b052e)) (q (w 0x207426e87631032 0x205c4a18321104a 0x1e2c00b81ed0cf6 0x2084613881f183a) (w 0x306445b4017919a 0x5e61384dd002e 0x2b4c0f6c9bb1245 0x258c18988010df2))))) (q (q (q (q (w 0x2fec205841105fe 0x137400b86230afa 0x309c4a188251042 0x1e2a00bc81f102e) (w 0x5c13d8287150e 0x309c41084dd103e 0x6cc48f4017983e 0xa5e0c881a3035a)) (q (w 0x1806285822116b1 0x184e18583030b71 0x144457f8c250aa1 0x8ac28582fb05ea) (w 0x1f62318c50b16b2 0x8fc5034017802e 0x10f45ee8b0a923f 0x2d64113822b140f))) (q (q (w 0x309a487c90f040a 0x2a1e2a1853d0482 0x9c5e983450165 0x1cdc49185e902f2) (w 0x30406e81010bee 0xbd417d86f903f2 0xc4c188802103de 0x2b0428082c305fe)) (q (w 0x2224494836306ca 0x1a7c316887312aa 0x2a1c2a886a10d2e 0x99400b87631032) (w 0x306c412851305be 0x2ce487881d102e 0x29cc5fd85711171 0x16243e088231832)))) (q (q (q (w 0x205c059881f0b22 0x2094487881d0a26 0x2a1c40f40b38fb2 0x162c3bd882283f3) (w 0xb8c1bc88150536 0x142453581ef0722 0x104440e88010a16 0x15442a985110a26)) (q (w 0x24fc40d881f03f2 0xd9431489bd0c46 0x258c60f88171836 0x1f6405987a7104a) (w 0xc4c22286f88167 0x54419c41f985fe 0x294c2bb8c22888b 0x7bc411863114e6))) (q (q (w 0x8bc40a82690b16 0x30343e088cd0a7a 0x1f0453886318f16 0xd8c31489bd181a) (w 0x2a1e40b82df052e 0x7bc0fa8b591039 0x8bc123826903c2 0x2b5e3c5853d172e)) (q (w 0x32434681e30569 0x15ac2b4881d0a22 0x150c2cb8c110aa2 0x1f042c6882315ae) (w 0x2b5e3d388250f16 0x10845358aa50dad 0x155440083b30816 0xdec28888750b0a))))))) (q (q (q (q (q (q (w 0x143c2858227045a 0x7d402b881d16b2 0xf04134826b03de 0x2e5c29d822f0476) (w 0x233441288170a7a 0x2ce4491450f932a 0x20040f78ad304d2 0x144420584110a16)) (q (w 0x1544552c553103a 0x143c2a1859f1822 0x18a444589bd15ae 0x1e9c4b1835f0c4e) (w 0x209440b87d9150e 0x2a1e059878b119a 0x1a8431681f917f5 0x29c441288170c62))) (q (q (w 0xde20fccc0d0f82 0x27f4552463195ee 0x26f428785430b7a 0x2fec31386291116) (w 0x1e9c4b18c271286 0x2334543834103f2 0x205c059878b0fb2 0x7b461341f9904a)) (q (w 0xc4c40086f915a6 0xd94205841105fe 0x205c16f82970afa 0x27a0f6c623104a) (w 0x200410d821f00f2 0x102c208850b0d1a 0x15442a9881d0a22 0x209440b878b1822)))) (q (q (q (w 0x16f60a589748a1f 0x143c2a18b971246 0x1b5c39b87170df2 0x6d40d181ad0366) (w 0x7b44b180f70322 0x1f640fc86230d2e 0x207c40b80b30f16 0x16bc2fa8c168167)) (q (w 0x144c0fa850083db 0x307c05941f9903a 0x143e2c887c08167 0xab43a680bf0125) (w 0x1c5e482808103a6 0x15241138bbd066d 0xdec4c689a90b3e 0x10445a583f90782))) (q (q (w 0x1c5c13980571002 0x205c40d82051356 0x2f6c33e47178482 0x2f2c280835503de) (w 0x1c5c40e84e70a26 0x209460687c10482 0x207c4448995002e 0x104457a47178f16)) (q (w 0x84227849d082e 0x14042c085850aaa 0x138c40e85131582 0x18a444589bd116e) (w 0x258c60d83650c4e 0x1e2c38b8817104a 0x2cc3ec80171032 0x7e2010c81f1112))))) (q (q (q (q (w 0xd544bd41f989c6 0xc5418b81d3001a 0xbfc54783b301fa 0x1f041578a3b0cfa) (w 0x144c28081ef181a 0xa5c45b84e3103a 0x222400b881b05be 0xa5e4128817103e)) (q (w 0xa5c3d381f9116d 0x1f6400b8021104a 0x8640f88890166 0xc5418b85f312e1) (w 0x8fc59981d283f3 0x28842c18bdb0ae2 0x189c44581f9047a 0x28ec33e82ff06ca))) (q (q (w 0x2cc27284e1040a 0x205c3ec8943104a 0x8660f802083f3 0x8f60e980bf0d91) (w 0x304c1b1834511cd 0x15644b1830f0622 0x144c2aa8551082e 0x163441184e3103a)) (q (w 0x2cc3ec87631032 0x8435686970c46 0xa5e40f8825102e 0x74c2acc0751239) (w 0x200436b89bb0be7 0x102c20884210df2 0x15f417f89630626 0xa5c3e0894317f6)))) (q (q (q (w 0x2cc3ec8817104a 0xa5e40f80210c46 0x25ec11e450f8a1e 0xd0448981f9055e) (w 0x2fec1b182ff12c6 0x1f6440b850f1286 0x14a427080210c46 0x62a010c0b3052e)) (q (w 0x2a8440040b380ee 0x2b04280837f03de 0x7ea00bc513002e 0x1a3a0fcc5af0bea) (w 0x90c13a423d87c2 0x8f21bfc9f5052f 0x16142a784d90936 0x222c4de8929002e))) (q (q (w 0x189c314862b1112 0x144c40c87ef0c46 0x104440e896315ba 0x25c4400820103fe) (w 0xd041aa835100f6 0x9045ab827304ea 0x205c60d8c0d0f82 0x1e2c145827b104a)) (q (w 0x8414886d7050e 0x5e60f881f0fb2 0x9d2010c0731369 0x5c41044e18102) (w 0x143e0a68a36802f 0x14fa0a1c1430b51 0x1dec22045f58796 0x19a45cc468f8ade)))))) (q (q (q (q (q (w 0x3bc2d446d7912a 0x1d8e2b889dc8e2f 0x1e2e44a832b02f1 0x5e42f083231465) (w 0x1e2e3c582e48f4f 0x235a40cc4c11259 0xe8c29049138822 0x50a1d1c5010a0a)) (q (w 0x3a438b413f827e 0x148624e84d48287 0x1c5e03380610b65 0x18c627185770c61) (w 0x9aa39bcbeb0e6d 0x138c18c492d8ca6 0xdc433184a09287 0x233420682fa86e3))) (q (q (w 0xd8c48c862301ba 0x12861028a06881b 0x2b0a331c0fd1245 0x138c54f49638456) (w 0x18c62a3863092e3 0x16042c2844f0ae9 0xb3c16a82f492eb 0x26a61848360859f)) (q (w 0x27e2308c6110541 0x277657789b5850a 0xcec33983410e51 0x8fc268472989b6) (w 0x25664ac8bf689a3 0x52600485d90291 0x17660be865304dd 0x5ea329c05b1371)))) (q (q (q (w 0xdac23d49f9912e 0x9040284a0786ce 0x29c613b80509467 0x9ec02b81ef04ce) (w 0x7240588610950f 0x2a8614683648c23 0x2a0e0798a831579 0x293a1a6c61f0699)) (q (w 0x204504461f8956 0x2a9602d8918949f 0x2a92561c0230259 0x124c26b4aa5850a) (w 0x1b5420886e095af 0x4ec52844138826 0x1084249886894a3 0x172256ec4d909ae))) (q (q (w 0x124c41a4aef80ce 0xc1c0738a0495eb 0x280e0738a029673 0x2e5611a829304e9) (w 0x1cb25fdc0e71815 0xe1437747818f02 0x284c379438593ce 0x1d9c0a449e793ce)) (q (w 0x2fac07386e89427 0x1b40be4c0d88de 0x2f960068be49823 0x304e41785891065) (w 0x17d260bc58b0fd1 0x340ac45f58a8e 0x163c4314c19801e 0x2a8c29d4c1b8b16))))) (q (q (q (q (w 0x306c33f86709547 0x151c29f4c1d8b16 0x2a8e55b8aa2983f 0x19a2609cc1b1825) (w 0x305c3ed4b7396e6 0x308e1608610982f 0x1c7a528c4c114a1 0x163c41e4c298b1e)) (q (w 0x30b6301826e9857 0x30be19b897b0491 0x2d42618c58910cd 0x162c4184b5190a6) (w 0x162c4084c3390ce 0x162c3ed4c359006 0x200c2c7880c986f 0x30e62c787e4901b))) (q (q (w 0x13044bf4c3b8fb6 0x30fe2c586e2987b 0x310637283090d99 0x310e1b18361050a) (w 0x2ad2622ca590bc5 0x16244304ab5850e 0x31260e682f4988f 0x1032625c5890fc9)) (q (w 0x1624425440d850e 0x313e1438b4e989b 0x314620881191731 0x12ec0b94c53850e) (w 0x315e01e815898ab 0x3166390813b1061 0x2e6462dc92b01ed 0x2ace3288ab298bb)))) (q (q (q (w 0x21f6559887310f9 0x218262fc5431889 0xcfa630c8310b1e 0x18e2631cbe51832) (w 0x1c62632c4c7098a 0x163c3fc4c299852 0xd242dc4c678fe2 0x3192634c3610c72)) (q (w 0x30fc36c4c6b8b6e 0x10962128826987f 0x140a636c5930db1 0x24c459f4503913a) (w 0x2d4355489d83ea 0x1eec2c987da9263 0x13c4276857e98df 0x31c617f82fa8aff))) (q (q (w 0x31ce136836503de 0x31d640a80f30f51 0x13624a3c94717ed 0x12c430f41198232) (w 0x31de5ef8c628c3f 0x251e0d1894706c9 0x179e2f3861f09ad 0x5c230fc40b058d)) (q (w 0x162c338404d809a 0x2ef45ef4c798ed2 0xe5c6314c7b801a 0x1f242c9882a98c7) (w 0x1da42c987548f93 0x31fe0a3879e98fb 0x132027c04f02d9 0xd640b7404d86b6)))))))) (q (q (q (q (q (q (q (w 0x74462440d381a6 0xd6e10f82fa86b3 0x2aca624c1a30bcd 0x173407c4c819152) (w 0x1116156844481f3 0x1b122e6c0dd1231 0x1902641c1ad036a 0x103c2904c8581fa)) (q (w 0x27464e888928a43 0x2be4ca8955015d 0x1612572c1f515c9 0x2d6a643c3090926) (w 0x2e621a7c353069e 0x20d2495c3631256 0xc244094c898612 0x5340c24c8b8f4a))) (q (q (w 0x340078674830b 0x1d9c3f88902991b 0x1fec4814c8f9052 0x822481c775109a) (w 0xd6c0974c91843e 0x324e10f812e86b7 0x11e264ac29b05d1 0x1c4a31ac4770c6a)) (q (w 0x13043894c97832e 0x326e0a987589933 0x1f2c3e78bc30fa5 0x13044998ae29787) (w 0x32762c788349267 0x163c4164c9f90ca 0xe5c3474ca190b2 0x1e7c2c887b29947)))) (q (q (q (w 0x1efc036872e8f67 0x329e2088932994b 0x245e1178543122d 0x32a619c897b02b1) (w 0x1f462c585930fa1 0x32ae0d1819d0de5 0x1f443e1858d1065 0x68c0d986e8995b)) (q (w 0x1bec2c986f0995f 0x208462488309963 0x1bec2c587049893 0x39424a85e69967) (w 0x3c5dd8ca28bcf 0x3c00687689947 0x32de072881c996b 0x2972646c84f1919))) (q (q (w 0xe0c42d4a5d8822 0x1bdc24f88129973 0x329e0368ca69977 0x1f4a65ac82b1969) (w 0x144c3f14cbd893e 0x32f665e86f0997f 0x136465d84111155 0x6c43744cc189ae)) (q (w 0x6743614cc38342 0x1b62363ccc30d8e 0x9b2661c80300be 0x20c436c8cc30512) (w 0x1c0c0d38720998b 0x33262f387da998f 0x332e43085910f9d 0x74a666c3770951))))) (q (q (q (q (w 0x1b44cb4ccf8216 0x142627a8508932f 0x1502668c3950915 0x294438a4cd3848a) (w 0x33562e784111006 0x335e38e8a511059 0x33663df85931005 0x21a441a8ca70e49)) (q (w 0xebc2544ca79026 0x1c8a1d7c489091a 0x1f0a66dc83314a2 0xefc1bc4b85970a) (w 0x238c22e857a99bb 0x15ee09d87c288bb 0x144c21082890aa9 0x337e144848091c7))) (q (q (w 0x80c670c2270a15 0x23a6474826a99c7 0x204a672c5930e31 0x283a673c6e500be) (w 0x60c5e74a0f84ca 0x2c6e0818b1a8307 0x30325e7c1b70b79 0x6e42874c0d85be)) (q (w 0x22be06088ae8a1f 0x147a55dc2a31575 0x13bc11e451f89da 0x18c627c8630847b) (w 0x1f42509c7f11425 0x67c55247d1983a 0x30160cf8c04954b 0x60a2bfc57f14f5)))) (q (q (q (w 0x65c5284183817e 0x24ce0cb893294a3 0x1b1253dc107039d 0x2f9260ec6d90982) (w 0x144c240425d84ba 0x31b436744818512 0x33a6287876c98db 0x1fba675c0c30add)) (q (w 0x12643804ced940e 0x7fc4c34cef903e 0x33c615681d0930f 0x1f12679c20516b1) (w 0x18da3e0c7c10926 0x2edc3e2441f883e 0x106420f46378fa6 0x2084249883e8833))) (q (q (w 0x1f043e9441f90d2 0x33d62608834976f 0x73a5eac2ad17a9 0x33de19c897b017e) (w 0x2b020d0c1a11481 0x2fc48a4cf986f6 0x8d45f249158222 0x21b6436856a99f7)) (q (w 0xa5a29bc5430a6d 0x118c1d74cfd80e6 0x29d4158810b0ada 0xc4c5474463887e) (w 0x1d6433a86eb19ff 0x32bc3984d018cce 0x6c43684d039956 0x9a4627826e8363)))))) (q (q (q (q (q (w 0x34160aa86ca989f 0x222c07b8cbf0b09 0x136c339866b0c5a 0x2d8c0da8b8a997f) (w 0x34260d986ea9a0f 0x341c0c5815716ce 0x340c6828d030322 0x6cc3784d058322)) (q (w 0x28b451d4d0b8f76 0x6e43654a2d855e 0xab40858a2e9a1b 0x404683818c9a1f) (w 0x256c3a64d118322 0x25da689c0fd1376 0x25dc6884d158376 0x346608289829a2f))) (q (q (w 0x29b268bc1911a2d 0x1d45d94d1b80ee 0x2a4c272868e9a3b 0xcec1aa8c7a9a3f) (w 0x133e26084ce9a43 0xd5c26884450eb1 0x348e68b8d04888b 0x30640ff82710cf9)) (q (w 0xcfc1a88355007a 0x3066157823f1796 0x349648a859b1665 0x1f643f484cf0fb5) (w 0x347e1578d1e9a4f 0x1d6428787131a4e 0x3745b38107021a 0x1fa45498c3a9a53)))) (q (q (q (w 0x29443ed4c37986e 0x30dc695c1530e26 0x374379849f0eb2 0x33243ec4c378e62) (w 0x34a43988c370216 0x1f8c2898cdf0da2 0x30de02886f3093e 0x30dc664ca2d182d)) (q (w 0x2d9c1ab865a986f 0x6440d38d030e26 0x260261bc6f3186e 0x26543ec8d130d22) (w 0x337c34b848f0926 0x6ec368842111c6 0x2d9c0808ba9031e 0x312a694c7e30a26))) (q (q (w 0x1c4c1ab8c4b8cfe 0x34ac68f87e91a4e 0x37408280fd0eb2 0x14469487311992) (w 0x2b0e18b8ac29a4f 0x31ee690823918f5 0x124c3ec81051991 0x312c3f44cc99a4e)) (q (w 0xce415682af03a2 0x1cc40cb871306ae 0x326a625c1911752 0x1cc40cb871302a2) (w 0x3324625819796ce 0xc4c3614c37986e 0x312e2898a8f19be 0x1bfc47f8313197d))))) (q (q (q (q (w 0x133c37d4c9b9896 0x347a37cc6f90e0a 0x1be43734cc98016 0x20b237cca8f0626) (w 0x217440e871d099e 0x326c2878cc90df2 0x326a267c0dd021a 0x144267818f00e2)) (q (w 0xc4c60244cf986e 0x312c37f86dd0e82 0x15f444a817c8df3 0x2076143841100da) (w 0x2944157891b0dcd 0xc4c37486fb1966 0x315248dc0dd151e 0x135c1ab804b019a))) (q (q (w 0x174c4948cd7023a 0xc4c07b86270c56 0x1be448d86ff0e82 0x150c2d340cd81ba) (w 0x2a3c1898cb28df3 0x162456988589237 0x32fc20584111016 0x246c37f885d0626)) (q (w 0x133c0668a2d09ce 0x1cd2066cc3700a2 0x26402a879319aa 0x102c06e8107037e) (w 0xc7c114809e80ab 0x63c17981bf1812 0x7bc205841100aa 0x2334494826909b6)))) (q (q (q (w 0x2794311862b00ae 0xd5c64d836312fe 0xce411d822f0682 0x343c364833f17be) (w 0xa1c0668d01055a 0x1bea02ac051186e 0x26637486e714a2 0xc4c5478cd70e81)) (q (w 0x162c42e40998132 0xc4c54780cd905a 0x26406e8a2d1966 0x133e028815702a6) (w 0xc4c5478cb70e81 0x55451680991966 0x340468780bf02a2 0x30dc0288055099e))) (q (q (w 0x2a4c2c7870080ab 0x26624f8b831966 0x2f2c44a834113c5 0x4cc02181791966) (w 0x37408686e90132 0x2661d9849f050e 0x133e1fc89950af9 0x32ca3c9c41100da)) (q (w 0x1bac04c8a2d093e 0x15424f83b31a1e 0x305202acc3700a2 0x340c373809986ae) (w 0x1540c881ad0366 0x104c3944055986e 0x2caa394c07f007e 0xcfc19c891b845e))))))) (q (q (q (q (q (q (w 0x199c240801093c7 0x15c39489e3055a 0x4045d4818f0376 0x304a240c051050e) (w 0x3324394c33b048a 0x15c5d988029657 0xd0448c858b1826 0x20741438cdb1656)) (q (w 0x12040828cc9173e 0x14461b80dd00aa 0xd5c33f8c128903 0x1540828cc90902) (w 0x26f46128b9c8903 0xd041b18c130c52 0x14406682870e52 0x30dc2408a2d09ce))) (q (q (w 0x73c57f833e8903 0xab463c4b2b81fa 0x344c5f64c258672 0x30941a0835712fe) (w 0x2cac5168051050e 0xce415681ce9657 0x344c1ac4c258676 0x2caa62aca8f05fe)) (q (w 0x120602a8c370902 0x304c2c58ad31005 0x207466d8a8b0816 0x1cd2595c4e7173e) (w 0x24a40bc84db0822 0x2ecc311862b112a 0x1a3c1a084e506c6 0x41459582af1796)))) (q (q (q (w 0x2cae005828701ba 0x139c02285411825 0x10c5958a2d0086 0x1440ab8153007a) (w 0x12040998055186e 0x31e6157868e9657 0x5643b483570fa2 0x41408080fd03a6)) (q (w 0x28b462a80cc8fa3 0x120459580510fa2 0x22da240c055186e 0x30d23e8c1051992) (w 0x1554205841115a6 0x304c3148513137a 0x1ca41a08363019a 0xa1c3e88a2d09ce))) (q (q (w 0x124c02a8051186e 0x31c407b47298902 0x2cae62688528fa3 0xc5c1ad8ac30381) (w 0x198e082866286b7 0x188c17988cd1669 0x8bc5f28363062e 0x2f7c40d834106aa)) (q (w 0xab46878c25067e 0xa1c39486631306 0x124c02a8051186e 0x41400b47298902) (w 0x82463889fc9037 0x117c2d3835b0a86 0xcc42218aa709d2 0x33445b8a2f0912))))) (q (q (q (q (w 0x55c0a9881b145a 0x22da066c0510016 0x198c51689831a1e 0x123c2498729019a) (w 0x33602a8c370902 0x309412282af1745 0x1c241ab833b0672 0x6b40c880551752)) (q (w 0x15661b80cd0346 0x8260ab81530e11 0x19da1adc1011909 0x1902221c155029e) (w 0x824221870902a2 0x3340d681a300aa 0x33246194055986e 0xd5c33f8c60819b))) (q (q (w 0x1d144188a510e42 0x33606e80cd021a 0x334240ca2d1865 0x1d12066c0551156) (w 0x414080841f1892 0x33424087e701ba 0x173c01440cd80aa 0x13a659283628053)) (q (w 0xa438180fd0901 0x19d4612834106ae 0xa602a87e7019a 0x29444558105083d) (w 0x20c46198a2d01ba 0x55c0a987450e42 0x19d405f8480819b 0xa602a8029019a)))) (q (q (q (w 0x15654783131961 0x15465e85931705 0xa40288c6f11fa 0x31b468e87cc819b) (w 0x337c479881d19b2 0x31bc24988fd0a26 0x3340808105184e 0x336014805101ba)) (q (w 0x1206625849f1961 0x136c331c31318b5 0x120624088a10dfe 0xf34350862d0fa1) (w 0x206438e43cd80a2 0x6dc1e687cb105a 0x233413681ef0902 0x15c0288c6f0afa))) (q (q (w 0x1c403f841310e2 0x15521e6c189031e 0x156466c44819556 0x1f34240840b0822) (w 0x144c1438cdf18da 0x10842ac8c6c8cef 0x2ada394c7cd0816 0x2b0426e853b09ee)) (q (w 0xe3c394857d1112 0x1f463e6837b07a2 0x10e43e8879319b1 0x122c1bd8cad11e6) (w 0x123c2498c270912 0x23f43c9c2870cee 0x3341e6805118de 0x28dc36140cd8052)))))) (q (q (q (q (q (w 0x68c0d988f31752 0xf360c88c6f036a 0x3320d8c1b10de5 0x31ba066c029079a) (w 0x29d44c143cd8052 0x123c2498c2715be 0x31b40dd8ba89033 0x32b440c8cdf00aa)) (q (w 0x1c5c13640558a26 0xd2c33981d90b82 0x2e1438884d712fe 0x20663a987bd0f8e) (w 0x206e06881bd024d 0x13a42628231191d 0x164c38c834715a2 0x7bc648881b1032))) (q (q (w 0x28c15880fd05f2 0x32b46368cb118fa 0x106c118c05111e6 0xc4c188830f082e) (w 0x2a3c66f848105fe 0x14402a8513050e 0x32b453a8c7c80ab 0x1542478493184e)) (q (w 0xf34066802911fa 0x23cc3658c7c80ab 0x19041ad818885f3 0x68c17c435b8dd6) (w 0x3341e680550322 0x69c37940558052 0x5340c687130202 0x1cc2066c03d0322)))) (q (q (q (w 0x17c26741a7992e 0x6ec66c8c6d0826 0x63421c837b0fa2 0x4143c984890916) (w 0x124c24f8c271962 0x32b447e8677091e 0x31bc028803d050e 0x309a1e6c02900aa)) (q (w 0x133e24784930912 0xc44187839d0461 0x105c20d82ff0626 0x133c66f8481151e) (w 0x23f405f80c70a26 0xf34028828718fa 0x8c6014805518de 0x6340a681010dcd))) (q (q (w 0x31f21cec8f3007a 0x6cc1ce88f31462 0x8c40c881ad0346 0x156014805518de) (w 0xa602a802911ed 0x156189891319b1 0x14f40ff84f718f5 0x304c118c23f17a6)) (q (w 0x8fc19f82af09ce 0xb2457e8974879b 0xbfc2c0836106ca 0x13ac15c82fb0aae) (w 0x21e44d78ac103de 0x1ca466c42b98a26 0x9ec29b44cf8822 0x26f4275c5550a9e))))) (q (q (q (q (w 0x144c26784db0cda 0xae229bc7cd11fa 0x1a6431688891116 0xdec27586a10d2e) (w 0x32c428981050916 0x2c3e688fd099e 0x123c249849f184e 0xf3463782b98a6e)) (q (w 0x10e42b643cd8052 0x304c2738540899f 0x1140ab81531832 0x1f8463784eb8086) (w 0x15045398c1a8a6f 0x13ac27984f91056 0x14da275c043008a 0xa41e684eb0572))) (q (q (w 0xf3668c86ea8573 0x14de12082ad067d 0x1da42c58c790ce1 0x73c19f467783a6) (w 0x77c5e646eb83a2 0xf361e6835903b6 0x2f92375c6eb18f9 0x30c27c874d03fe)) (q (w 0x304c394ca5314e6 0xcfc5ef84e506aa 0x1e4e1568537184a 0x30c6588a6500a9) (w 0x32b4158804901fa 0x222400f886c80ab 0x16141c186ad19b2 0xbdc0f782ff1192)))) (q (q (q (w 0xac4637805505fa 0x124c2898cad0092 0x2c0c3a58a7880ab 0x309a3a5c4110706) (w 0x2caa02ac79300aa 0xd540ff8be50e52 0x1d3419f8bdf09ca 0x42c1568537184a)) (q (w 0x10fc5328a148f27 0x42c65680490562 0x1ca442e47d18f26 0x139442c83550b12) (w 0x14dc612833f17be 0x1f4402a88fd055a 0x15615c80290dd6 0x15aa2c4cc990fb5))) (q (q (w 0x1d2c3b0801f03a2 0x16442c686950ce2 0x248c33b84930eaa 0x74c3338513079a) (w 0x7fc5b882f28b1b 0xd441aa84f7001e 0x304c1208acb0a7a 0x166c56542f389ce)) (q (w 0x294c04e84e50482 0x31c05f80c505e6 0xbfc26e88b085e7 0xbdc2b7857103de) (w 0x144c656856d05fa 0x31c179867791fa 0x1542c680c5017e 0x1c2202ac0290572))))))))) (q (q (q (q (q (q (q (q (w 0x69e0d381ad0346 0x111426881a306b5 0x345c08b81a706ae 0x1cd215cc1911a0a) (w 0x1d021adc7d70346 0x3092222c7e30346 0x54c0d3458d86ae 0x1b9a375cd051a2e)) (q (w 0x3340a681ad0366 0x1902066c00b1a22 0x65c0a8874b8346 0x1d2c3ac47d1834e) (w 0x1b2c4808c7c8e97 0x1d646888d089033 0x2fc0638676903b 0x33440e8677818a))) (q (q (w 0x3360c88d231032 0x206663781a311e5 0x31ba15cc00b0572 0x163417c881d8346) (w 0xae60d381910572 0x644375881d0739 0x19dc3a542f982b6 0x45c15c82f90fa2)) (q (w 0x1540668d03034e 0x8c462340cd8052 0xcfc15784e710ce 0x30c2118c8f7047e) (w 0xcfc27288610e52 0xab429b835106aa 0x8c447b8675184a 0x19d2118c0cd0052)))) (q (q (q (w 0x8c447b84eb05e6 0x221a014c0cd0052 0x332443540cd80fa 0x20d42c9858b0fa6) (w 0xa1c1d98c3c8463 0xd043ce8d130e4a 0x1f4c61285370b1a 0x1a2441a8c9f0b26)) (q (w 0xa43f588690462 0x1f4c549886a8463 0x20d464f85930b16 0x23b43c98d0e8573) (w 0xa411882b90d12 0xae62cf853e8463 0xbe60aa81570d11 0x54c5d98ca70f39))) (q (q (w 0xe7664f803d09d6 0xe7434482f31a25 0x1d2441285e70e0e 0xa441a823105f2) (w 0x10c15c8336873b 0x21ac1578c9f008a 0x343a2c6c8350b16 0xe742c6868905e6)) (q (w 0xa447680290462 0x2cec28786888463 0x68c39286e50e92 0x8c40c881ad036a) (w 0x2b32014c0290fd6 0x8c04d4231808e 0xbce1888aa08137 0x1b221cecab11849))))) (q (q (q (q (w 0x2dac3eb458d83a2 0x1bae13d8b528cef 0x1ca6022803d02e9 0x1e4e06280c70add) (w 0x1b0e0da81b30d85 0x65c0ab81ad0885 0x69c0a987d0832f 0x1c4c0d586d08887)) (q (w 0x68c3f041ab9906 0x66c37b473f8e7e 0x9e41118cfa8f3b 0x20c586427784ee) (w 0x207611f833e8fa3 0x15ba267c577099d 0xc7a436c2b1087e 0x7441ac82fd0202))) (q (q (w 0x21c60ef81db039a 0x21e607b82871279 0x2472284c5090dd9 0x74c58e46ed80fe) (w 0x22c61ca878315e2 0x1cda480c291159d 0xf444584737981a 0x7d44494923926e)) (q (w 0x28c60818d1a93fb 0x27f63da89fd10b5 0x63a528c1090d75 0x76c5ac4a75965e) (w 0x1e62550c1d3039a 0x55c33a479993fa 0x8fc4f44aa782aa 0x2ac64fa818a9557)))) (q (q (q (w 0x122a55bc9e70f41 0x2b360868ac38732 0x1b1c37e81990e75 0xd6e1ad88048333) (w 0x1b1e41e81a30fc9 0x1b5256fc1a30fb5 0x2bf640287d7036a 0x2c0e36c81b50fb5)) (q (w 0x1d0a56fcadf0e71 0x65438c4b258d8e 0x64c3984b2b8e72 0x1b9a0c9c7130de6) (w 0x2c4c3ed4b358336 0x6140a587549627 0x6d408186cf0312 0x2cee3dd81911a16))) (q (q (w 0x212a5b5c30d15e5 0x22625d1c82b0b1e 0x2cb25e6cbf901c6 0x6bc36d4b2d89e6) (w 0x1db2361c6c30dfa 0x2b7c4134bdf8366 0x1bdc0ce8cc097f3 0x2cd2606c8050e6a)) (q (w 0x23ac5864b35832a 0x20c2475c0770a1e 0x1b5260dc8030822 0x1b563eb8735033e) (w 0x13cc0f284f50d19 0x1c6c0ca873a89eb 0x1f320d3c1a70fba 0x25340bc4c378642)))))) (q (q (q (q (q (w 0x34407f8128987b 0x31262ce8658988f 0x138c1f78ae70999 0xdcc57d4c4b8cb2) (w 0x24a45cc883095f7 0xd1c18483610c56 0x20d43ed87190f52 0x12ec56685931006)) (q (w 0x241c61b8c4b15f6 0xb1c06e8ac2989b 0x1ce409c88310822 0x2bec62685931006) (w 0x241c61b84bb1896 0x13e415a856a989b 0x2b3456d81eb09e6 0x272460480a0959b))) (q (q (w 0x23aa050c12f02d6 0x14437d8c6d036e 0x314462e88d70522 0xc2441884110a26) (w 0x164c66c8a2b106a 0x312401488fd18de 0x241c61b83210976 0x10443a2416b989a)) (q (w 0xc3c2d74c098e6a 0xb1c193813f06c2 0xdec1c3848b01ba 0x150c2a284dd1582) (w 0x26f4147828b0a9e 0x19b4628862d1112 0x2e6428986730cd2 0x20b439c88310822)))) (q (q (q (w 0x1d9c40188350fb6 0x12ec2c987f11052 0x31340b58c490996 0x1c6209fcc37120e) (w 0x164c0b5c7db035a 0x2b321c3c907027e 0x13dc39f865914a2 0xa1c1af454f95b6)) (q (w 0x146c0508128959b 0x40c01288eb0052 0x164c5898b0315be 0x241c1c3854f1892) (w 0x4fc0c88c370642 0x1b0c0d887dc8143 0x138c1c98b10827f 0xe1e46d87e68363))) (q (q (w 0x1ea40828b0b00a9 0x18b41b082ff0612 0x135c143867300a2 0x20c40d6834715a2) (w 0x20d43ed88270e32 0x12ec57d84a90b26 0x12a60508461091e 0x235c41683bb0f99)) (q (w 0x104458986fb0626 0x209c4188adb1196 0x20ac40188350fb6 0xc8425484cb0b26) (w 0xe141b240a18142 0x1ba40d287088953 0x23a20c9c193166a 0x7d4366451b845e))))) (q (q (q (q (w 0x1344340454f8dba 0x1b0e31f86c88d03 0x28d40218151039d 0x2cec39747099796) (w 0x236e3dd87c50346 0x74a475c14f138d 0x73c19b49c782a2 0x1344340863f02a2)) (q (w 0x271e0a989c68d03 0x2b460a981510ec1 0xd8413d834116ad 0xfbc1f2898c966b) (w 0x116c2308aac87df 0x28e61848a3888c3 0x119e22d84670139 0x63c0e78169115d))) (q (q (w 0x1ed20b4c14f0316 0x31a2556c85b03ea 0xa3c24d849d0c5a 0x314431b86730516) (w 0xf5c3e785131732 0x1f1c3df87530976 0x1c440d687d30f7a 0x28462587cb0f8a)) (q (w 0x18dc23084cc8c6f 0xc243e68afb1896 0x2843e9879f0f76 0x2f0c164834c8c6f) (w 0x18b444583611677 0x19cc335828b051e 0x1f3c2898b9918a2 0x12ec62487cb11b6)))) (q (q (q (w 0x1f343e387bf0ea6 0x1e7c3dd83090f8a 0x18dc0ad80a10fa6 0x236e2c788588c6f) (w 0x189a4a6c94d1821 0x317441e4bc38ba6 0x3136184858f10c2 0xd9413d88d10d29)) (q (w 0x20f45cc86730c5a 0x168412d858f10c2 0xc2425d8c4d00a2 0x1c7c0d6883c989b) (w 0x2c32626cc4d0b1e 0x9ec14888d11716 0x18b41b285a104b6 0x136462e86730f1a))) (q (q (w 0x20c44138411035a 0x327c1848c4d0e32 0x18dc4068c3b0976 0xa3c1a485ae91a3) (w 0x50c1b283610516 0x24cc33980630c5a 0x4ec2088b99058e 0x212438f874310c2)) (q (w 0xc24615858f0ee2 0x319c0d38c39193e 0x224c543817a9717 0x28c54e82a10266) (w 0x16bc11f860d039e 0xa3c1a0834916ae 0xd941b0827b0516 0x19cc31688730c3a))))))) (q (q (q (q (q (q (w 0xc2462e8b990f1a 0x1f6c39c8831104e 0x20a43b38719106a 0x20345c581a70aae) (w 0x18dc05084bb11a2 0x126c4ec478d858a 0x135c0358065015a 0x9b444982e70a2e)) (q (w 0x233449f8a391252 0xd9431186270c56 0x1f9228bc30903ea 0x23462c7871f035a) (w 0x2fa407b8a390c4d 0x2a1e40585130f4a 0x182a5abc5131471 0x1b44507841500be))) (q (q (w 0x2a1c4074b8b8fce 0x240a543c8131916 0x135c29083490936 0x1486313866b06c2) (w 0x2b0c24786ab0b05 0x27f417380dd015a 0x9f4290888b0c2e 0xc240fa85170502)) (q (w 0x1fec390885b107e 0x12ec434884d0eea 0x28e228bca8707ae 0x20ec44d862703ea) (w 0x14861848c5d01ee 0x1d22536c10314d9 0x15c6738a6d194e 0x279c33985c104da)))) (q (q (q (w 0x210c5fa8c5d1732 0x12ec28b82870a42 0x145e5438afb0142 0x1ec43da851318a5) (w 0x145c3dc8c2b8f56 0x2cd41b24517950e 0x1c840d6883e966b 0x314e2898c50989b)) (q (w 0x73a28bc4bb0a2d 0x145c0c881a71632 0x14fc12283ef00a2 0x2bec23084cd07ca) (w 0x18dc3c6859d1896 0x123c58d8ac28a2f 0x24a462784d517e6 0x140434286830b82))) (q (q (w 0x1f9c0fa85130822 0x1f8c3f587a10fba 0x91426e85170fae 0x14fc29d8051045e) (w 0x118426683e507de 0x312c31b84bb0b3a 0x3182230cafb0f1a 0x1c0228bc30918ba)) (q (w 0x1bea3c6c85911ae 0x1e342c7882d11ae 0x327c5fe8c610822 0x1484630478d93ce) (w 0x27bc4fe48598976 0xcf433c829b09be 0x9c12281530b66 0x1294245867506f6))))) (q (q (q (q (w 0x3a450e8703087e 0x253406e80e301de 0x1fec42d874503ea 0x12ec18485210eea) (w 0x25f2290c5290aae 0x1d241438b9900da 0x19e6434884317ea 0x148633c85211855)) (q (w 0x279e5fe81a31741 0x27be42181a30e91 0x27f63d581a30e59 0xa1c0368b5712b9) (w 0x20ec41f873b03ea 0x327c28b880c92bb 0x12ec340805117fa 0xb142ce865906ae))) (q (q (w 0x167423086370cb2 0x14442c86788a2f 0x20343c688eb0d02 0x18dc23083570a2e) (w 0x285233cc2c50976 0x5a419c81810ace 0x2a1c290814f182a 0x2b6c29f898d00a2)) (q (w 0x19fc596854507a6 0x132c25d85170cf2 0x1674230863706ae 0x167432c89e682d3) (w 0x18dc1ab8191182a 0x1d2a0c0c46102d2 0x340c2528025188e 0x2b6c4c6805112ba)))) (q (q (q (w 0x279c33f8b2d07a6 0x161c4f789fd0302 0x5a40c88c1506b6 0x18dc1ab84cb0b3a) (w 0x1a040d8416988c2 0x26320c0c7db1872 0x132c268859d07a6 0x13745b941b186ae)) (q (w 0x1f9c2a28b990a26 0x6c402881f50b3a 0x12ec0c087e31872 0x1f6c31b83570996) (w 0x1f743d087eb0fae 0x11840b487e115b6 0x163c33f87e48303 0x12940128c470eb2))) (q (q (w 0x64460a85871a06 0x1f6c3ee8adb0302 0x18dc1ab81690fc2 0x163c37d416988c2) (w 0x198c60641818e02 0x1f5c409880f0dee 0x28d40218bca8363 0x333c21f898288c3)) (q (w 0x16644bd8a73013a 0x5a43e682af0b42 0x14861a085cc8a2f 0x5a43e28c490051) (w 0x27ca050c0a10a2e 0x434516459d912e 0x1b41a089188b9b 0x20fc39d8461050e)))))) (q (q (q (q (q (w 0x37401483cd0fba 0x14423181b1145a 0x41451641b18b9a 0xfbc2e681a70362) (w 0x119c25d8c4b099a 0x6c60b480a10a2e 0x6c41e6c3570e11 0x73a050c1690142)) (q (w 0x1a120b4c2fd0216 0x1cdc39641b1952e 0x254423d446397d6 0x145e3c4866088cf) (w 0x5b22e6c05d02f9 0xf433846378096 0x19660c68189018e 0x142331c4bd0479))) (q (q (w 0xbfc13d86798942 0x19fe1b189f306c2 0x154a39bc075080d 0x19a434b84d907c2) (w 0x1b41fc43e1882e 0x1e364d08b4a8f13 0x7b242cc92d02f9 0x2c088492d8696)) (q (w 0x254652e8c108223 0x27624aec21304d1 0x47222ac455014e 0x2c224f3c0f71786) (w 0x2ac019801d0426 0x5f40bd826d04d6 0x84e16188730b82 0x2ac00e80330b6d)))) (q (q (q (w 0x30440bd826d04d6 0x2ae0368895119a 0x147a35fc6bf1429 0x25740f6451f8432) (w 0xd94109836283db 0x170463942138c5a 0x52c338495d8c5a 0x6d437181850312)) (q (w 0x6cc38281ad0e46 0x6160d187470322 0x321a50ec0710ce1 0x143c3384a5d8a22) (w 0x1c8c371818501f6 0x6b40da87470e0a 0x19c20c2c1a30366 0x28740c64a8781f6))) (q (q (w 0x6160c287e8943b 0x2102048c1570121 0x2c5a24185830a 0x14e0dc8052952f) (w 0x5ba561caeb0b4d 0x1e5a029c17300a6 0x1794656416f8822 0x130441941739826)) (q (w 0x3dc315892909ae 0x6ec39187050626 0x1e40c2818d0372 0xb2c20b8abe8bcb) (w 0x136c26b851908a6 0x222c49485850b06 0x3dc4f386270c56 0x55c65642cb8626))))) (q (q (q (q (w 0x1c140dd8a870316 0x21442f280dd0596 0x1e6c03c81850ffa 0x4045d38a1c8bcb) (w 0xc4c3db87050376 0x18b407b82ff0612 0x204420884db0ce6 0x1e6c43581850bca)) (q (w 0x15c32484868bcb 0x40c0dd818d0cb2 0x614208857d132a 0x1e45364487850e) (w 0x1c1424388110c93 0x123c249849f1046 0x121e3cd886b0bca 0x8bc47484b71065))) (q (q (w 0x61429688630a7e 0x1652296c5430782 0x5ec29884b7065a 0x170443980ab04d6) (w 0x14b42a986a10d2e 0xfdc0c287790ffa 0x2ad41a086f88157 0x19b431689bd06c6)) (q (w 0x104414384db0ce6 0x15d460382a08a5b 0x1b8c0dc87228a63 0x24a426b8a410982) (w 0xab43db86c10c56 0x219c1438cad13c6 0x6243f48833030a 0x208c084818f00ae)))) (q (q (q (w 0x3244f18cac8b2b 0x123c4338489050e 0x4240c780570b2a 0x16563f481851046) (w 0x208a2f2c28710cd 0x196624784931246 0xbd237cc2891119 0x2e323cbc1ff19e2)) (q (w 0x1e6e4298b51177a 0x742446c95508ed 0x2fc19f49238102 0x136c3ee4a1d855a) (w 0x2bae4848ac0950f 0x8fc5bd8a090019 0x2bee08487589413 0x5fa584c31505ed))) (q (q (w 0x345d74b2d88ce 0x1bcc07387a0968b 0xe161c28ab696af 0x31ea55bc90500a1) (w 0x66c4a44b7382ae 0x66c5e64b8d81c6 0x2ebe64587d6974f 0x5ea5e1c5431319)) (q (w 0x153426d48b39166 0x188c334858506ca 0x2f362f088951116 0x244206cc46901b1) (w 0x8d45ca8b3500ae 0x244611d8aca88d3 0xa1c07b806d0069 0x2fae0638440972b)))))))) (q (q (q (q (q (q (w 0x2fce1008ce11591 0x62a603c20b04e5 0x1d965af81bb0eca 0x16c2606c42109b1) (w 0x90459a4c2b857e 0x31264948c0c9873 0x101a28ec2170a39 0x3bc5e24c4b80f2)) (q (w 0x2faa627c17b02fa 0x27ec3d8445b88b6 0x162c1be4beb8f72 0x191a1bec7a90b1e) (w 0x2bc239836f0862 0x164c2c8899512aa 0x2be1c184db0cd2 0x20fc1b7c1a30fcd))) (q (q (w 0x191e58580288863 0x81456584eb0ce9 0x90463044eb873a 0xd5464644eb89d6) (w 0x13ae0ff84eb06a2 0x31560a881530ce9 0x2c2c2738bd318c1 0x3232585c4eb1476)) (q (w 0xb541398b7104be 0x2c2c11f84eb17a7 0x9e401e839c9617 0xe76275823f1616) (w 0xbf41ce82ad0ce9 0xc5c646439d89d6 0x2a9c40e44eb862a 0x41e1ce81070cea)))) (q (q (q (w 0x8fc138803d067d 0x88c4c38c6084e3 0x8fc5b7481d991a 0x5a453d89149617) (w 0x207416a8b0b16de 0x13ac1ce82ed05de 0x207644c836089d7 0x13ac11a8bd3066d)) (q (w 0x13ae1ce82ef05da 0x9ec3f38195114d 0x4cc3a2834116a6 0x41c19f8c550e42) (w 0x41e1ce8a1d01ba 0x1f9c3a2819f1231 0x1cc13d807d0dc2 0x9e41398cf100ae))) (q (q (w 0x3741a0810705e2 0xf46784107873a 0xcec178c2f104f2 0x41e1ce8107066e) (w 0x81444084e514a5 0x229e11f82410cfa 0x21841ce84eb1862 0x19d2083c1070482)) (q (w 0x2cac3ed439d8216 0x1f4c18487ba89d7 0x1fac0ca8724922b 0x20c40a387ce9617) (w 0x21ac18480f697a7 0x1f723f4c7b70fd2 0x9142d14c319956 0xa1c13445a38122))))) (q (q (q (q (w 0xed61da842a98b7 0x196442e8bad09fd 0x17bc249886309be 0x1ff424d89730be2) (w 0x204420b83a510a2 0x10ae205886b0822 0x11e423d8447086d 0xf441218540886f)) (q (w 0x23a419389e4888f 0x17be4fc836289ff 0x1b427f8325065a 0x1084622817a865b) (w 0xa1c19644ff80b6 0xfe41d08c64865b 0x196620884d909b6 0x17c0c581b9187d))) (q (q (w 0x1a842e0826b00ae 0x249c0288287156a 0x53c1ab833b045e 0x305c6098c330a86) (w 0x6dc5c14811995a 0x20c458187910cb6 0x305c50685430db2 0x53c1ab8c13124e)) (q (w 0xf3c2ca867090bb 0x196c3c881b70e0a 0x162c0c286e310ce 0x30d454c8a0d10ba) (w 0x150c609892700a2 0x32b40a78357182e 0x11ac02943cf9022 0x14e56185a706ee)))) (q (q (q (w 0xe142548a03116d 0x32415683af002a 0x28340e7829b115e 0x6e40db8c171966) (w 0x14c264865b0322 0xf3c60989270476 0xd5c0a7833b0672 0x162c65a4053995a)) (q (w 0x84c33943af96a2 0xf3e03682871732 0x26540bd84b71695 0x2e64339866910e6) (w 0x30d4036858b10ce 0x16561838b468993 0x1c162a983c11785 0x1b410986510155))) (q (q (w 0x61442887fd0ef2 0x9d410d89048157 0x167c29e48118482 0xd546318ac909ce) (w 0x9044298bb506ae 0x21760bb8cad1826 0xd5c0b987970e15 0x1b8c21089330e46)) (q (w 0x2d445b8829510ce 0x304c12088411066 0x1ac40e84863995a 0x2f8c130833b066e) (w 0x2174431835516f2 0x9866568c130482 0x4cc13d83091165 0xcec5da886b0f6e)))))) (q (q (q (q (q (w 0x78c0f383510f36 0x32b4609824104c2 0x27da130c8410346 0x1edc14d86b18612) (w 0xd443cd833710d6 0x204442081a303ce 0x7bc120827504f6 0x304c1308057120a)) (q (w 0x2f1c5ba485d995a 0x204442e8b4516f2 0x904429826100ae 0x21c2130ccad1826) (w 0xd545ba8be316e6 0x214e120885303c2 0x219c13d84c11255 0xd041ab8ac90e46))) (q (q (w 0x29840da8acb09ce 0x20c37181db186a 0x20cc408807700fa 0x32b460982411082) (w 0x32b442983ae90bb 0x55c33848539826 0x214c1a8833b1596 0x904130874710ba)) (q (w 0x18aa130cc13195a 0x3dc26086e31892 0xc243918185090e 0x1e6c19d87b7029e) (w 0x98402888411066 0x219c1a881e703c6 0x24b20c2ccad10d6 0xd8c4da82f311c6)))) (q (q (q (w 0x19cc336862d137a 0x14c39184c1181a 0x6d4210857d119a 0x1d1c42887790dc6) (w 0x8bc122848700a7 0xaec433886b030a 0x21044198c13195a 0x1d1c13080510bca)) (q (w 0x9842438840830b 0x154c33184d88577 0x18ac28c89bd1252 0xc3c07b8acf0c52) (w 0x14c0da842103ae 0x14a443582bb0dc6 0x179442088330ffa 0x8bc3a3826100a2))) (q (q (w 0x219c6098cad048a 0x108415d86e280a7 0x2b2c0ab83588577 0xd0417f870b0676) (w 0x19cc316836306ca 0x1d1c13080510bca 0x6160c28053195a 0x219c3a382bb1081)) (q (w 0xd5c0a7833a8577 0x61415d84d885e7 0xbcc39184c1035a 0x20cc656874700a6) (w 0x154c43340539082 0x32b45e0853f0a86 0x26f41b183411826 0x1364339866d0c5a))))) (q (q (q (q (w 0x13040ad81770bca 0x68c419826100a2 0x27620c2c84100a6 0x19c1ef8451014a) (w 0x5e40b2816300c2 0xe9444a85db15c6 0xd8c4bf86230c4a 0x29609d84c10346)) (q (w 0xcec5658a670ce1 0x61420580a50682 0x1de465684c10992 0x179441988510ffa) (w 0x14c0d1826100a2 0x2b2c33840a59082 0x1c8c0b98cad06ae 0x10ac43340a5814a))) (q (q (w 0x16dc05181ce82c7 0x23a431c806100ce 0x1ff43bc84b1097a 0x1442f2883310a2) (w 0x8bc02981a304c2 0x304c65680a5048a 0x2104433841b082e 0x7bc5ee82fa8147)) (q (w 0xd943f4826905fe 0x135a0b2c62d0b82 0x19cc34281630146 0x14c0d18c130a52) (w 0x1442f281651082 0x210402981a304c2 0x32b40528245045e 0x208a051c8671826)))) (q (q (q (w 0x123c2498bad1162 0x19cc35084db0aaa 0x2ac4358c3502ca 0x68c13080510bca) (w 0x914117884100a6 0x219c6098cad014a 0x73a029cc170146 0xbcc38c40a3848a)) (q (w 0x2960cf81a90e72 0x1b645fc89850165 0x904029858b014a 0x305c0c88cad1826) (w 0x2b242738a608157 0x90414a807b00e6 0x1c141fb40b39022 0xf43b44163882a))) (q (q (w 0x167c4938acb02cb 0x26545a583c1131a 0x305c12084110afa 0x20c46568c130156) (w 0x14c2c58835104e 0x232c3c1417380ae 0x2dc43cb84e718ea 0x167c48c83af0a7a)) (q (w 0x2b2c1a0835106aa 0x17d40408b9f0ed2 0x15c0b98c351272 0x305c12082651056) (w 0x304c029858b0156 0x173995a 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(4,14647012050793696149510),(6,1026919682631073931),(7,1026919682631073939),(8,80274013634576),(10,12215115830),(11,1753174),(15,134706483552362),(16,842269899086766219),(20,15436537953),(21,1094503917571096746),(26,1445681871819456526),(28,1058472916629209118),(36,1523819),(38,8117346603139205382289),(39,66498483964537087903039633),(40,1425454),(41,1982578),(42,8486326499166240120864),(72,1058448728715944075),(73,1058448728716075162),(76,102815075917981),(77,62870636635067122243977356),(78,1099011913835569335),(80,133605495595214),(81,129205167022226),(82,6899847944986410885137),(85,16241778721),(87,1271282688770091462077457424766480533688680471),(89,8929282580403937681553),(92,55616491358518594042486920),(94,963870386016690230),(102,7932924206644854997131),(105,8117382631936224346265),(107,1058459725644046478),(108,995394484165582994),(123,11806425149669892284448),(124,118477903405421912725274630),(131,102816619552880),(136,963857191877664907),(140,34155991763780352531103776),(156,85765866643483),(158,711654509138894875),(159,10201727009),(161,117570471175457090184601610),(164,1825580289944514897476308764278790),(177,61151262712802092014561812261497872398),(178,85221950218330),(180,7932924208294927843466),(181,85768417263649),(183,11843318655411645177888),(185,1089967327359918128),(186,1035945575932575886),(192,15704719384),(193,85222285762590),(201,86871888822305),(203,842260551895359521),(204,86871620321313),(208,12987016787981636984849),(211,10604478497),(213,85771571437601),(216,1616822506151526422),(225,1040440377856114857),(230,11208376458),(231,11476811914),(232,12013682826),(233,15234908298),(236,14905419600110310195234),(237,11342594186),(238,11611029642),(239,12147900554),(246,411078048925822023393198867443441444667426),(252,2069053383298060412922936460328966),(253,10847144907794660253702),(254,10847144912192706764806),(259,100067236446375),(260,842258351797813276),(261,126456052383911),(262,126456052433063),(265,71946493676246668789299004826024402958),(266,212523165492200682788326650029407069528578917757329434),(272,128104850071694),(280,114363102224523),(281,10994736881380184383498),(286,32947139713123221101887532),(291,837765199746654346),(292,1053937981860438154),(293,8670739917045080899614),(297,123615100291544634567647238),(298,8966090515553747280019),(301,1094478076094701715),(302,1067478468093370536),(312,6899915547366716153995),(315,68915671633582329186009230),(321,13577348635934796931113),(331,1058442681200525451),(334,11437247068317056942099),(336,11289920815357093109778),(346,837769598330101906),(347,1089971177462849682),(348,129206173802666),(354,15704965174),(355,29319845686869884500394006),(357,1349350272047792569611518550783156927389179926),(359,103916131229862),(361,10201276503),(373,12416606375),(376,56524034381555443589931159),(377,102815747006621),(380,102815008776312),(396,1040455773099507878),(397,12416630936),(398,11806208971939372072977),(406,34155069282443334821085215),(422,247606446115881701997610811420),(423,6973711525362110013470),(429,113260301500449),(439,61579160985631),(440,2434136767347830231678982132613144),(446,6899902034917157134390),(447,1058470169058599051),(450,12215058489),(451,85769423659067),(452,12027664488512367419398),(453,12027736546106405347334),(454,12027736550504451858438),(459,1026919683100868776),(462,968374535333167216),(465,891425031574052344718489354278),(470,4464634531228745654297),(471,133052987965608),(472,5829855740962542395422),(473,14362542169),(474,119311039037584),(475,1058460275534569670),(477,1094503917571219657),(482,12322906976431257542670),(484,12175328519691929477130),(486,133603213631645),(487,153824247165833033334017361607349995044895),(492,13245271208861257801798),(496,15200626076826045120544),(499,129207784546474),(500,12618036865563303231567),(502,1067478470241165512),(503,1058467422225785007),(504,73450766883216111613165715),(518,3732416487280838558271582056472590),(521,113259362132049),(524,122407908650548009959440401),(527,14362214489),(529,2028478670243140771177216585777168),(530,1523808),(531,63173938059685388611739663),(535,1089975025887764626),(536,7516463135),(539,846853145309220564801958363154),(541,118211795427475),(542,96768768655499),(545,842260002139545633),(546,1035914782559707169),(547,1058470171138973835),(548,279803768724178316658479456278),(554,16617236399593237087901235419493253126),(556,133605831155925),(557,121510397894811),(558,1103514964042612886),(560,1094478076094898315),(561,963870386419859479),(563,1292580927314640918),(564,3793243927188003799253202512371734),(576,34155991763778153507848224),(592,1040432681274704047),(595,14564376781),(596,11806735945873540644896),(615,133605092925618),(616,846779546028187787),(623,194621209395299),(624,932341891634380939),(626,15705358563),(627,16242229475),(628,19647258394225192691089440),(629,86871888314401),(634,127008962429102),(639,2292179709579346624818027962777617),(641,31435871654537908059422734),(644,127008761389254),(647,87421711687819),(651,1544765462204956694),(653,51683349887643250088689678),(654,2271889873848535090615370587144226),(655,297137347494716231541116469282),(656,57127316186261854995341326),(658,15638249640),(659,15638003880),(661,1053958323832209555),(662,4949452671064026619587861047271456),(663,843872),(664,35365286459710967164330002),(665,2941263),(667,8670811988390866796691),(674,1062978719843991756),(677,130307833036972),(679,8486322008206566809616),(684,1058460275534078091),(685,12618099930801560543254),(697,13872496542212319518776),(698,1675403390463148084),(701,837701418608730139),(702,1020099166546597742856454406176),(703,7626485626920758319577906935300162),(707,10604380193),(708,85768417288256),(710,8633918495294236016778),(714,19647073926776208520060942),(718,10588940040805330313248),(721,599234010305928438636254216331),(724,14351864145614343323654),(725,1860017436120989718),(726,14499438098204019736582),(727,14315123789751604543522),(728,2312442300355490579888528234397714),(729,14942159955973048975366),(730,1053956125546889354),(731,15089733908562725388294),(732,15089887040847405711394),(733,1508763056686546982),(734,720663362091032723),(735,3514655),(736,3547439),(737,36573843362457421347078166),(739,1094475876802961555),(740,122407096840658888262115334),(741,3318037),(742,10551893412126692392977),(743,85769423954013),(745,3449113),(746,3514649),(747,3547417),(748,14206428078128464511811598),(749,3416349),(750,106393368057717874364260432),(755,3579078225696647274521),(756,14499591230488700059682),(757,14647165183078376472610),(758,14794739135668052885538),(759,19647258394216945615585294),(760,3187015),(761,8670992146122004381841),(762,129206509478058),(765,3186987),(768,1040455770481934478),(769,750248187656341085507639566350),(771,3481903),(773,34155991687194967395319822),(774,3186995),(776,282270278373146871828672757766),(777,123617129618052973334986786),(778,2892087),(779,3449143),(782,3547447),(783,63169953157563434016129046),(784,9799024707),(790,3547457),(791,3252579),(792,9039999101135031689382),(793,3252585),(794,465523393786755840861655188370248951742470),(795,66496823744058005491163275),(797,3318087),(799,133603213598858),(800,86871217618974),(801,3187019),(803,828762948495392865),(804,968387730009694353),(806,24181431311140196295327758),(807,3514703),(809,14508844000472858901004305),(810,134702725243050),(812,555399315621390720965896058916492802236430),(813,846779545021571226),(815,3514711),(819,126453636218982),(823,29319845722928921377816598),(826,9799024752),(827,1035945575864393792),(828,1040432681274703918),(830,1094477526137757862),(831,96722588789153246367678496),(832,1094478076094832797),(835,454634856505781752285016908601761049657410),(836,9799024760),(837,927820695659610193),(838,8560329705972183711912),(839,1094498968627724434),(840,827009236169709322316370542671),(841,133605830910133),(842,128652659474538),(845,8966176092744169619654),(846,1657439569421598768),(851,1819518578539003956),(853,4316799350066922192914),(855,14462706746241732370438),(856,36572404367797585294180384),(860,122408203798455938494070850),(861,1094493471136465043),(862,222109201236019),(863,69521167655635012883234963),(864,96718234826095207838384153),(865,8966171564951662182538),(867,128649974259743),(868,8633918497494601515146),(869,824246703410593939),(874,927828394321231905),(875,10588940058399664103456),(885,788223403681267761),(886,1058460275534192779),(892,11142342353119804121105),(900,1094478076094898333),(901,8929070911221921120426),(902,16926990841650492131713038),(907,122406174417886809864421391),(916,1035945575932190859),(917,968376736504078478),(923,936862535235281035),(927,125904685375521),(933,711649014735183905),(934,842273746773524627),(936,55012028466725677158580278),(938,102264380407866),(940,9799024704),(942,1445717610041311280),(944,113259496685646),(945,1693488165703065656),(946,64684431147822691342467158),(948,9799024730),(950,9799024736),(951,34156139261156903793066016),(953,10551785325185745502233),(955,86441553801710807428620317),(957,133605831123122),(959,1053956675907190982),(960,7600878300365559554063),(964,12322785372643577421855),(965,1022632166377712273343293677590),(966,10588940058398791647246),(968,34156139337730741036646417),(969,133605830647955),(970,824246703410585742),(971,6899911046515867852938),(972,767592344306962147308412084274),(974,7600743148397011410975),(979,151046518514938761147261861910),(985,128655344189494),(992,963872582959571002),(996,1876154),(998,1917114),(1000,932341340804628618),(1030,15705161806),(1032,1058448728514699406),(1036,102265185378337),(1037,55616380669045303061651592),(1038,19647258430245742634549270),(1059,1035926881885814886),(1068,14508844018487257410486286),(1078,1094498968694874259),(1079,95665095319569),(1080,100615985447050),(1081,3547423),(1082,12322934001327489499206),(1083,103366643826715),(1084,34154552733070276633559054),(1085,8523422700980246069390),(1086,28110882973792946496987150),(1087,113813011112078),(1088,116009685147786),(1089,500915750973232424705161973518060919259202),(1090,932354531118497878),(1091,968374535870169230),(1092,3383655),(1093,3449209),(1094,1860035030454779926),(1095,1058459725644292241),(1096,8966176069101918019757),(1097,11437526296992653131814),(1098,3383583),(1099,2629919),(1100,1445673074652561430),(1101,126451421356128),(1102,255041945181199821217651351566),(1103,1026937277300465809),(1104,126454038577241),(1105,69518842983037269615321177),(1106,2629935),(1107,73449143452635238231269527),(1108,1950076232918056974),(1109,10201464921),(1110,783720354011021455),(1111,103366643605651),(1112,1040450275608486026),(1113,19647110820264355939172366),(1114,1950094376537817120),(1116,1445722008624889912),(1117,87421510336545),(1118,3023207),(1119,1589806406348177440),(1120,837722313356206107),(1121,932332544376094859),(1122,36573843362462369485094944),(1123,1094503917638443206),(1124,36573843430029008950460454),(1125,1026940026482163865),(1126,3383599),(1127,36574286196933771651383344),(1128,1053928081221967905),(1129,100949475365906288218857546),(1130,1697910392007360544),(1131,299615645461932312132019552281),(1132,36574286124865180886564896),(1133,128658296324187),(1134,12986944725439260139551),(1135,102816485294234),(1136,13872496542763753201752),(1137,111225640025575111036100625),(1138,12322780866295170981919),(1139,269902968788123804504984715298),(1140,14508844018487257410519054),(1141,968376734893449369),(1142,1523832),(1143,12483166299),(1144,71032915316044996990574763),(1145,12483543070),(1146,1441255788969918496),(1147,1523824),(1148,100617260703894),(1149,917563),(1150,15436562534),(1151,1035907085978312785),(1152,34155991687204313848086545),(1153,33853022344527157685223464),(1154,1058448728514674830),(1155,786491),(1156,3481959),(1157,10551974489564368805902),(1158,11142297321521979711530),(1159,127008761110703),(1160,1058449279075852435),(1161,299615645461932311582263738393),(1162,102258474164279),(1163,71635164107590728847581198),(1164,19647258394216945615552526),(1165,57128054056024804384047118),(1166,1058460275534053515),(1167,842270998598623371),(1168,932341340871843994),(1169,932343540901625999),(1170,819754099772031030),(1171,1058449279075868826),(1172,3514721),(1175,3481935),(1176,4316911943906366947368),(1177,3579078221848289452046),(1178,86322065391674),(1179,1040449725382910154),(1180,716150961873731630),(1181,716152614698041422),(1182,1445681871819423758),(1183,3383607),(1184,36574286156372784414244886),(1185,8966176092743230144678),(1186,36574286084320138514333728),(1187,240186664156269352916145717279),(1188,19647073926779507122053142),(1189,1292563332980850710),(1190,195611453197918226425913270294),(1191,3449175),(1192,279803768576604364068803043350),(1193,26599578080272879938953242),(1194,3383639),(1195,3088727),(1196,10588822942266880737311),(1197,126456253759655),(1198,1072111387911702669827462397966),(1199,100065357152310),(1200,26599578134329822517215302),(1201,1040455771153162409),(1202,1040432131183337622),(1203,117659958714422),(1204,2892119),(1205,12214599737),(1206,932347937941610635),(1207,133606032556210),(1208,1094503917570941109),(1209,14315123807345938333762),(1210,113652751966364216383176756),(1211,842261101920067731),(1212,16309330098),(1213,103366643826827),(1214,1589797059895279630),(1215,29319845722916825407553568),(1216,716152614697943104),(1217,100615381467274),(1218,102815008776282),(1219,8670811988390934077609),(1220,788217356300238987),(1221,842269348257251467),(1222,1062978718233223343),(1223,932341340804694166),(1224,1094504467595583658),(1225,19647258394225192422604814),(1226,3383631),(1227,279803768576604378913216659487),(1228,1094503917571219669),(1229,1094503917571162290),(1230,968388282987126926),(1231,2941271),(1232,2744607),(1233,7674777888649368551568),(1234,26599578080260235488075790),(1235,6715330995445109481526),(1236,11806461178467179749408),(1237,1040432130981970062),(1238,842269348726947979),(1239,13208413754460270542886),(1240,19647110820264355939139598),(1241,932353985255563403),(1242,96718529974000387191210001),(1243,932347939015483531),(1244,14508844000472858901004302),(1245,842274297670213779),(1246,3481969),(1247,846779546229530781),(1248,1053960524197863574),(1249,118211594469399),(1250,6494024117452704669832),(1251,124807120396443),(1252,12416630957),(1253,1035877396009836583),(1254,1035927975893524519),(1255,103366643761203),(1256,767579650770084912868771586086),(1257,932356186829086859),(1258,113808983597127),(1259,102816753819802),(1261,2028404384168011861222355525255174),(1262,2454411750218014255928607238258705),(1263,6862832853051513225232),(1264,13872496542762679066649),(1265,463043377573595008880301309966),(1266,19647258394225192691040270),(1267,2292130182306663800595177550299156),(1268,1035927981598785678),(1269,13872496542762075086873),(1270,13208332681418425950255),(1271,86869472190497),(1272,129207784136843),(1273,11806425149670160719904),(1274,129207784038539),(1276,1445673074652561422),(1277,13872496541113814548536),(1278,819741997962543137),(1279,711635265403674654),(1280,1058442130840871051),(1282,19647258430258388293386262),(1283,188022327369750),(1284,68915671611061580860604555),(1285,1040450275608510671),(1286,95667175825457),(1287,9664077871),(1288,3023191),(1289,27202970889757340920266758),(1290,1035946125889749142),(1291,972895730905194646),(1292,3449191),(1293,1040449725315760270),(1294,842273747041968275),(1295,8412710711340798976150),(1296,12416557208),(1297,1026942225236975816),(1298,13872496542762007986201),(1299,3023159),(1300,31435871654542306642878486),(1301,12483739702),(1302,8966153550553756844182),(1303,1035928531555958934),(1304,968370137823649937),(1305,129205167022126),(1306,1094478076094898330),(1307,720663361889640587),(1308,1042418959786412277015595376678),(1309,1094477526070509718),(1310,1094477526070542490),(1311,119311374598343),(1312,12987016787981636993041),(1313,1044962122311000233),(1314,12986944727638752886809),(1315,19647110851799450076315670),(1316,6715263390866586460175),(1317,12987016787981637378080),(1318,1022417731398590602),(1319,932341341543014539),(1320,1094493471136538771),(1321,1094498968359362743),(1322,1099011915513651410),(1323,16926990841650492131688462),(1324,1914091971287842864),(1325,29319698144468883111936022),(1326,113647623771502378138214455),(1327,29319698112917294823981070),(1328,8670987641421523443850),(1329,1040449725517127830),(1330,1094490172064940138),(1331,114363102093451),(1332,15680241428789941633041),(1333,129207784562893),(1334,968361341327909006),(1335,927841585306673206),(1336,96768164479022),(1337,1099011914909311159),(1338,64684246680382504472526987),(1339,1094477525197996179),(1340,29319698112943136233275424),(1341,824252750724522122),(1342,101250895091998261088796686),(1343,1053937981860438159),(1344,1040449725315375251),(1345,26296202859679909463449626),(1346,16926990841650492131721238),(1347,1585315452715270176),(1348,13872496536165005320217),(1349,29319698112917294823981078),(1350,13577312604388730871887),(1351,299615645461891771489036132384),(1352,1094503914618118315),(1353,8966176068551893532811),(1354,12987052816778052313120),(1355,96768768565387),(1357,126455716888743),(1358,1094478076094660755),(1359,133605830877365),(1360,15503343754),(1361,8670996659617572446408),(1362,2398346971400487747601),(1363,102815008776304),(1364,134156727500883),(1365,8486344547104015368331),(1366,1035927977369919527),(1367,932356186828955787),(1368,8670987616130876784779),(1369,15938405764483546472462),(1370,111225344855148633803726895),(1371,1058448727910498350),(1372,871610736541923756916582121486),(1373,8966135536155247419546),(1374,10551929453568162258970),(1375,289712427268365160154757873716),(1376,13208413754460270772294),(1378,11437373169657520209951),(1379,1094492921246490777),(1380,1040428282691272873),(1381,103366643761299),(1382,11806425149670160793647),(1383,34155991687204313848217632),(1384,927844338112880718),(1385,1058470171206344843),(1386,827042477460455760500823244872),(1387,12987052816778924843040),(1388,972895731106177177),(1389,125359158263965),(1390,12986944727638752886801),(1391,86867928891425),(1392,1094504467595583690),(1393,10551947455322220896270),(1394,108202698242195238399959087),(1395,133605831139541),(1396,133605830860978),(1397,15680277460337350688838),(1398,827043686533867342118183862342),(1399,1002758937318736161087940681743),(1400,972895730300936330),(1401,571996609764109550677930729494),(1402,53332354474071),(1403,127008761258150),(1404,215421214094086426220741001247),(1405,968361341193633856),(1406,113259361976353),(1407,12013723786),(1408,10551929453568162258958),(1410,12987052816778589241376),(1411,8966135548799832473746),(1412,824258249557745814),(1413,85769960300575),(1414,96217066487946),(1415,968361341193633882),(1416,1040455772025569454),(1417,83569394008097),(1418,52780920610863),(1419,11142297321521979711502),(1420,968376734960574611),(1421,968361341193633816),(1422,1040455773166624934),(1423,8523422700980582056135),(1424,8523413693780991590574),(1425,11031603344631304355874),(1426,128653464518689),(1427,1445686270402904102),(1428,1040450275608436886),(1429,711654509071835169),(1430,26297162157915291007500302),(1431,963870386017198219),(1432,1035927976296177703),(1433,1099011909875818634),(1434,96720965439677298989531168),(1435,716156463526002778),(1436,26296534923593984359268377),(1437,511822898926746058105587992600947309428764),(1438,702614872478982169),(1439,12322888959833724805134),(1440,12617969311018801094687),(1441,279805581116675472230868787222),(1442,8412526041763293757582),(1444,26296202859679909463449614),(1445,12322934001327489499150),(1446,279805884750272098667825020966),(1447,927828388952268815),(1449,792729753094414482),(1450,846779545692659851),(1451,819738700904136727),(1452,127008760987814),(1453,810742502202261534),(1454,98967590600768),(1455,842260551761551502),(1456,815247750492995727),(1457,788217355763310656),(1458,36574286124867380446691360),(1459,102815008776256),(1460,1094503917571063974),(1461,571996609764109550677863374870),(1462,1094503917638443174),(1463,102816753819818),(1464,101716571013289),(1467,129207784399021),(1468,129207784300717),(1469,842269349196808334),(1470,87421577068602),(1471,842267149234036874),(1472,102815814115483),(1473,83569394008153),(1474,102265051127866),(1475,968361891486474387),(1476,8966153565948462940307),(1477,5313130711024602046502),(1478,2398324453952576544793),(1479,65289927304997658451706002),(1480,102816082649234),(1481,842269899086774417),(1482,279798327561762288056119066655),(1483,129758144512139),(1484,12987016787981905813536),(1485,13577348635934797389872),(1486,111225640025577860217970735),(1487,16241639454),(1488,15704768542),(1489,1917157),(1490,15638143161),(1491,2398346975798534291481),(1492,824246703410593945),(1493,8707921672960638042284),(1495,113261912113209),(1496,98967590600824),(1497,8671005660219421343883),(1498,1058449279075877039),(1499,117660227149882),(1500,711654513434615946),(1501,124806650757288),(1502,8412557571359201657000),(1503,1026919682631073959),(1506,123615100178952994481725446),(1508,2373324208112046637570627813646370),(1509,1094478076094898346),(1510,710614156725252678529719926816),(1511,87421711753363),(1512,846779546565165203),(1513,102262097829915),(1514,968376736571383955),(1515,69823878640316744065187990),(1516,4464580488031405129753),(1517,8375664084311025746090),(1519,657601416260755481),(1520,1053941280395296874),(1521,846779546028318867),(1522,1026919682631098536),(1523,927840490828922958),(1524,8486430115490425069607),(1525,113647513365766309310562358),(1526,85771705991261),(1527,98967590600800),(1528,8486186877128538316823),(1529,1040455770481967273),(1530,1035927977906790439),(1531,11437373169657520111647),(1532,10603937825),(1533,279800745413397015364444094489),(1534,1917024),(1535,1099011912090706067),(1536,968367938397724810),(1537,23878056036510077672480790),(1538,2398328957001978265617),(1539,8486322025807343861928),(1540,927828391167139870),(1541,279794095952431733781381193750),(1542,12987016787981905428497),(1543,3427974836415235819003942357270562),(1544,10551893420373096783894),(1545,1982698),(1546,846779545021571229),(1547,1982528),(1548,601707774764319385980985639051),(1549,113256207958097),(1550,702640713217318928),(1551,129206375235754),(1552,747805852612901954708832616486),(1553,289712426013869455805281026054),(1554,846779546565034122),(1555,14362820694),(1556,15704752156),(1557,2312442301262406305528384630046738),(1558,31074314831330990329219108196030078990),(1559,8633923006042299809964),(1560,83567178948639),(1562,16242032718),(1563,1916987),(1564,96722736381154319414001696),(1565,1916992),(1566,16926990787607296603275286),(1568,819734301381173264),(1569,96720780832567248749453344),(1571,65289927079803932852248712),(1573,936862535235395729),(1574,85769423691809),(1575,8296213649545309759541139105619982),(1576,34155991763780352463994912),(1577,299615645461932318730632953888),(1578,102814874558576),(1579,711654513434574991),(1580,85769423413275),(1581,11142342363015744405542),(1582,279803768724178326555694850080),(1583,1292663392767180848),(1584,1917040),(1585,68915671611059932532818076),(1587,1916995),(1589,16617317571321613030285861654378921990),(1590,12483428368),(1591,1523776),(1594,963870381855465495),(1595,564557181764015991014007472282),(1597,8412557571358463312011),(1598,12483444874),(1599,6863008500583537827867),(1600,230284353321311817703318831118),(1603,113643491624268673533354039),(1604,49482385793079),(1608,126455515504777),(1609,65288783422209257534333078),(1610,1396214294466838550),(1614,983147),(1615,1917048),(1616,15705358438),(1617,8966144558197707735208),(1618,7600896314764337471503),(1620,6936818042712249041042),(1622,1982650),(1623,711652310518341665),(1624,12483493912),(1625,16241590296),(1626,98967590600794),(1628,1035889492785487943),(1629,927825092632322126),(1630,837753100084912186),(1632,12987435652984156684320),(1633,927820694115704847),(1634,11142761241214684880934),(1635,702645112270495777),(1637,15704998000),(1638,119310770569368),(1640,1040450275608486038),(1641,1058470170803527819),(1644,13825949774),(1646,574473094970082798742581854344),(1649,1040455771018895529),(1650,10469466140),(1652,716158662213771360),(1653,1094498966211584147),(1654,188030850195478),(1655,8634040080387332194393),(1656,102816619585674),(1657,1040455771018879144),(1658,65977207988253),(1659,846779546229629079),(1660,13208765039629923311714),(1662,1058442681200550027),(1663,299615645461891771488432029721),(1664,569498362639491115160361623584),(1665,86871619936289),(1667,6457076578413041164321),(1669,837753100084658209),(1670,6752224489640446550161),(1671,8486470650642897944723),(1674,842260551761551505),(1677,788217356233130129),(1682,4929155428547909194838865291141258)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x32b41a88355075d 0x1ea41788646830b 0xcdc14d82eb0d62 0x24140f78185124e) (w 0x305c12081731022 0x209c6568c130156 0x2ae029858b106a 0x2ed436c80b30309)) (q (w 0x20c4055827b0522 0x14c2c58cad182e 0xa4441840ab9826 0x61460b80b30db2) (w 0x14c2c5827b176a 0x58a0b9ccad1826 0x18a44de8623132a 0x4cc29b87a882c7))) (q (q (w 0x2e7c3b4817b0b2a 0x99461a89390102 0x6bc408805702e6 0x32b460980b30db2) (w 0x2ac65980530b16 0x5cc3118163112a 0x2cc36c881100ae 0x162c4188cad1826)) (q (w 0x2dc43cb416380a6 0x249c01e870b0482 0x6bc0b183630682 0x78c40880b30db2) (w 0x304c12080530b16 0x5cc0558cb3195a 0x14c2c581648167 0x2cc0c28acb124e)))) (q (q (q (w 0x58e6568c130482 0x2ef410284e716f1 0x1c640d28364835f 0x1ce449f82f30c46) (w 0x1ea41838b8d05c6 0x58c48281ef035e 0x2cc0c283370536 0x904029858b1056)) (q (w 0x2ac6598cad1826 0x315a055cc1702e6 0x66c38640b3818a 0x31d4531882c82c7) (w 0x1ea443c8a5703ea 0x2e7c0458bf902e7 0x305c02b80ab00a2 0x6220d7c0530b16))) (q (q (w 0x10842ee42618322 0x18ac36c8ad91252 0xc6c1b281bb024a 0x9840c48827106a) (w 0x3044188287035e 0xadc00580c50192 0x305c02880530b16 0x2ac16682ff0536)) (q (w 0x150c3508552824b 0x1b6429f895d082a 0x914038804104c2 0xa1c438893b130a) (w 0x15c05580511826 0x14c2c58cad182e 0xab4029858b1062 0xade09282ed195a))))) (q (q (q (q (w 0x7f4119824f1739 0xcc2d985f90bfe 0x2254466817b04d6 0x188c35080e101be) (w 0x3dc43c895d1362 0x83c41a8831050e 0xbfc3b387f10a52 0x32cc18f819b05be)) (q (w 0x14c2c583211826 0x305c02b80ab00a2 0x4941768cad059a 0x3da06fc2b7173e) (w 0x4cc4138adf13f2 0xebc11d833b1062 0x2e7c06f8317030a 0xbfc1668125056e))) (q (q (w 0x14c2c58c13195a 0x305c02b80ab00a2 0x2cac206883081bf 0x59419d834106ae) (w 0x2ac02880530b16 0x32b41568c1700ae 0x28a070cb9f01be 0x304c0708125855a)) (q (w 0x29a431440e1995a 0xa142a183631062 0x1b6429f8341014a 0x261403880410676) (w 0x304c65687691276 0x2ac02880530b16 0xab409280e1182e 0x264a052cc13195a)))) (q (q (q (w 0xa1c0b9891905c2 0x49c65940e18f52 0x58a092c1910336 0x59419d4163860e) (w 0x14c2c58cad085e 0x2540954165814a 0xc240d74095825a 0x3240608831106a)) (q (w 0xa6c60b81650016 0x14c2c580a50f52 0x108453185dc82cb 0x209c36c80891062) (w 0x5ce0058d1512ee 0x30d4418852d104d 0x122453185a1091e 0x32cc59c881508ba))) (q (q (w 0xb8c0fa882d02e6 0x188c315893f1252 0x14441a830906c2 0x2943d4829b182e) (w 0x30413080c9054e 0x14c2c580ab018a 0x32b40b28acb0682 0x6be4c2833a82e7)) (q (w 0x32b40b28173085e 0x596029858b014a 0x32b40b280a31825 0x188c64480f682e7) (w 0x144143826b119a 0x2943d48c1700ae 0x5cc0608261045e 0x2ac6568165066a)))))) (q (q (q (q (q (w 0x162c41880530b16 0x57c26b417380a6 0x38410988e90ce6 0x1c644138831050e) (w 0x8c24781251036 0x3c456808b012a 0xa9c06480c10176 0x1d9c3f888291056)) (q (w 0x8bc06f80ab00a2 0x32b40b2823b048a 0x2e7c0b18cb31826 0x162c05287a902e6) (w 0x15c60b829b00a6 0x32b40b28245039e 0x162c5fc408b9826 0x4cc28d409580a6))) (q (q (w 0x32b4052c9e3066e 0xa1c5cf808b00ae 0x2540558051182e 0x5ec09989e281bf) (w 0xd044f98623112a 0x32b4143809501be 0x305c02b80ab00a2 0x162c4188b9f0116)) (q (w 0x16740bd409580a6 0x278c05281330682 0xa144f140a5850e 0x55468a82610db2) (w 0x162c59b876900a2 0x305c02b80ab00a6 0x304c04a808b0122 0x2c4c41340df995a)))) (q (q (q (w 0x4961ab89be81c3 0x278a0afc9850671 0x3844188287130a 0x305c045809501be) (w 0x14c2c58cad00ae 0x20c2045c0ab00a2 0xf0429f85430aa6 0x14c2c58c1307ee)) (q (w 0x37e1438830812b 0x32b4029858b1309 0x5ce59b818e82cb 0xc1c2ae8a251069) (w 0x29ec40a87a91672 0x222c2c5818f161e 0x20c414383630c4e 0xcfc0b98cb301c2))) (q (q (w 0x162c609809102ca 0x22c055805100a6 0x5966568c170682 0xc4c24c855b1449) (w 0x10bc4438815106a 0x22c0c780dd0182 0x222c31189550662 0x32cc07083630c4e)) (q (w 0x1440b280df0682 0x305c029858b0156 0x4042d140c1995a 0x3040b98b5f031e) (w 0x162c60981650662 0x306656808b00a6 0x1da406fc24516a9 0x22c5af8c130182))))) (q (q (q (q (w 0x596029858b195a 0x5ce18b83151969 0x162c0af83351849 0x304c06080df00a6) (w 0x2f443b4415f995a 0x37c029858b02be 0x57e6568c130182 0x162c06081af1959)) (q (w 0x37c55041af80a6 0x9866098cad0182 0xa9e2ae855f0759 0x305c36088a518b5) (w 0xadc0c8818c856f 0x98441681f51062 0x32cc04580ab00a2 0x8bc0af87a902ca))) (q (q (w 0x6be029858b035e 0x162c60582a71069 0x2ac0288831182e 0x57c3d481651966) (w 0x6bc587881501ba 0x32b460980c101be 0x3820afc0530b16 0x3860b280530b16)) (q (w 0x57c0aa88af031d 0x304656808b01c2 0x194435080948183 0x20a403684110426) (w 0x14c2c587670fe2 0x3045cf80ab00a2 0x3dc4184095982e 0x162c60b80ab00a2)))) (q (q (q (w 0x24fc3118bf900a6 0x1440fa80c105ce 0x1ea460b83090156 0xc72070c0530b16) (w 0x57e142805b127a 0x2a3a0b2c5131061 0x2fe42458831091e 0xc2407080dd18ea)) (q (w 0x2e7c0558051106a 0x162c3d48c170182 0x15742c140e180a6 0x30d20d7cac50926) (w 0x22c2058411080e 0x986029858b104e 0x93c28681ef18b5 0x113424e823d0a22))) (q (q (w 0x136446e85530aaa 0x23344de892904c2 0x3dc31186290c56 0x209c41a8adf0612) (w 0x14c2c587f10a52 0xa1c60980c1173e 0x1ea40558051182e 0x14c2c580e1105a)) (q (w 0x386029858b1062 0x26bc3428bf91169 0xa1c070837b0612 0x304055805103ea) (w 0x162c3d48c171062 0x162c416883500a6 0x10443c442a780a6 0x222c0d78885186a))))))) (q (q (q (q (q (q (w 0x188c313893f132a 0x20d456f830906ca 0x1ea40608b9f104e 0x20c414380e106f6) (w 0x14460b80530b16 0x38615384fb0156 0x1da20d7c6a10aa9 0x2912153c2030e9a)) (q (w 0x29c509892902ba 0x5e4315806100ce 0x2f341b289b113ce 0x1254143819b0626) (w 0x30d42ac8768814f 0x68420584110db2 0x84c156867311ba 0x1fc44148c13014a))) (q (q (w 0x32b40708b9f0ece 0x14460b8831050e 0x124c0608adf0156 0x14c2c58827106a) (w 0x614488817282bb 0x304c3b482a71376 0x32b407080530b16 0x15240b98bd6830b)) (q (w 0x61412283d10a7e 0x3844158c13195a 0x1b461a80530b16 0x3045cf80ab00a2) (w 0x162c41380e10052 0xdec52d417380a6 0xf4448e84090816 0x5cc06e80fd0ed2)))) (q (q (q (w 0x2b7c070808b1826 0x162c41388350926 0x5740368c3500a6 0x3045cf80ab00a2) (w 0x32cc07280a682bb 0x144656832102ba 0x305c0608b9f0156 0x162c41a88271062)) (q (w 0x221461a40a780a6 0x24a446e841104c2 0x127c67f83650c56 0xa1c41a8b9f0626) (w 0x2ac0288c171062 0x162c060882715be 0x152072c0a700a6 0xcbc2d3405590f6))) (q (q (w 0xf3c04a85430976 0x117402a8c35156a 0x29410982a30d42 0x394659810502e6) (w 0xa1c56f80a7102a 0x3844188827106a 0x22c0608b9f182e 0x1fc43b380ab00a2)) (q (w 0x14c2c5882b1052 0x119c5804053995a 0xabc029405581e6 0x1cec0cd8c308117) (w 0x239204acd030dfa 0x18da053cc111342 0x6440d3858702a6 0x30603687408157))))) (q (q (q (q (w 0x20fa070c73f1071 0x14f2072c4130d16 0xa94584415d8482 0x3dc0bc874482e7) (w 0x2ee20c2c62d10e6 0x147a0d0c965123e 0x275c5f24261874e 0x39c23c42a3843a)) (q (w 0x632153c495054b 0xab60418921017e 0x10e02189ab0e51 0xade20483e3080d) (w 0xcfa15dc52f1075 0xbf2118c23114ce 0xabc5998bff0546 0x31c51a8a3d04b2))) (q (q (w 0x9dc61742cd813a 0x15ac2bc859b1442 0xa44024277855e 0xb541aa8bbe85c3) (w 0x138c295876108c2 0x8744048a73013a 0xbae17782af12ca 0x8ec44882631321)) (q (w 0xbac16c8bbf101a 0xb86404821d05c2 0xbae50e8259115d 0x8e413189911019) (w 0xbdc175876108c2 0x195211cc2af05c2 0x8e45f382dd19ee 0x80c15782e105ee)))) (q (q (q (w 0xd541a88be68473 0x80c04e888108c2 0xabc17082f70472 0xd8c37580508473) (w 0x5e444a862313e6 0x55c38a8735032a 0xcfc3b0813315a2 0x3743eb82af143a)) (q (w 0x27140c586d484c7 0x1cd216ec191007e 0x1d8453d85c70f3a 0x2a6c14384e905ba) (w 0xccc45380511922 0x203c1a08263045e 0xb8417b81ef0fae 0x1d8211cc239055e))) (q (q (w 0x8e4176c97b115e 0x8e615782e105ee 0x66c170c4991289 0x42c39a85711002) (w 0x20243b08a7b059a 0xabc17683410fae 0x172440142ef9026 0x1d7c3f6873502f2)) (q (w 0x126423c42f181ba 0x17e4178810d1002 0x22544aa81fd06f6 0x279400c84fb0386) (w 0xa1c27484e50c46 0xb74028827713e6 0xbbc1388245007e 0x88c11486f71026)))))) (q (q (q (q (q (w 0x9645f3820f062e 0xb54131822f0666 0x37417f82ed0682 0x1f5c11c8a3b0cfa) (w 0xabc16f8809101e 0x19a433f8a868387 0x11d433089550c5a 0xb4c2cd809d085a)) (q (w 0x139450d80170682 0x37418f81e504ee 0x7f633e8461059e 0x2eec293850b0735) (w 0x318211cc317020a 0x22ec088426383fa 0x9dc2728a1b04c6 0xdec11c831f03ca))) (q (q (w 0xfc023840910fe 0x102c1998259048a 0xb3c33e82af0462 0x1304163411188c2) (w 0x1cc43ed87130fba 0xd5411c81fc84c7 0xa1c2a985430a7e 0xdec022887f059e)) (q (w 0x54c13181850d42 0x55c06e813308c2 0xcfc01e827900a2 0x61633e82ff055e) (w 0x6141b088990e89 0xf420481a704c6 0x4cc0a98157008a 0x19f417f8111067e)))) (q (q (q (w 0x8c420584610682 0x1362088c0dd055e 0x14458a89f30b9e 0x102c1b1827b152e) (w 0x13620c2c6690c46 0x18ac494873b0982 0x9ec54b805083fb 0x1ce40fe836313e6)) (q (w 0x22540bc87450412 0x11841a081a7030a 0x55c0a981330816 0x6140d38262830b) (w 0x102c099815302ae 0x61606e82af0462 0x5d4272848314a5 0x13e45df41758812))) (q (q (w 0x80c283856b1576 0xfc023840902ea 0x61451e8a9304b2 0x44623082af0222) (w 0xa8c0bacbbb12dd 0x8741578a3d04b2 0x166c2b5418585aa 0x256a104c2af03fb)) (q (w 0x8242838bbb123e 0x614022803d0812 0xbf417b821d05aa 0x44615784610222) (w 0x8c60e9859b0599 0x1cc211cc4f30222 0x69c0bd874510f2 0x15c13786090b7e))))) (q (q (q (q (w 0x28b428385b505fe 0x2244099822f00a2 0x2f2c3848be304b6 0xb645dd8239146a) (w 0x44427981d3059a 0xbf417b821d03de 0x1e4c0e64239855e 0xbf411c8209146a)) (q (w 0x73a11cc111055e 0x8c2131cbcb115e 0x8e4131820909e6 0x28d2088c1c30222) (w 0xabc17b82fd030a 0x70e45c80f6830b 0x292104c49311c1 0x55c34840a580da))) (q (q (w 0x8e659380f68463 0xbd2138c06d0425 0x229c17b42778116 0x29cc16681d2859f) (w 0x2f2c61782cf05b2 0x79c4258c1308c2 0x33bc23b41e786a2 0x4ec0bc42cd903e)) (q (w 0xb34395882f0e86 0xd84311889512aa 0x1c041ab871f034a 0x219433e82ff062e) (w 0x9645f083410406 0x304c199818501ba 0x7f2167c42d0fca 0xb3c60981fd89ca)))) (q (q (q (w 0xb3e12c8a7f03ce 0x304c167859b0139 0x1d0c0ab8694859f 0xd84311889502f2) (w 0x28ec0d280dd143a 0xbfc18b821d0e02 0xb666098a3d0266 0xb6433e820303f9)) (q (w 0xd5c3f28be10e3e 0x79c60982cf06aa 0xd545f042cf8682 0x79c609867d03fe) (w 0x54c60c42d9859e 0x2f6a16ecc1302ae 0x5440aa84e50342 0xb7434a8c130f26))) (q (q (w 0xb3c425833305b2 0x27421682cc8343 0x2514311857112aa 0x1c040cd8cef06c2) (w 0x1d0c0b487e510ca 0x29ec17f82a3062e 0x8d411f88a717c2 0x6840c28a3d01ba)) (q (w 0x212c6098341059e 0x98c51d416983ce 0x79c11a8be103fe 0x304c0b48bcb08c2) (w 0x79e23082628343 0x1b1c30142a39826 0x1f94088806d04de 0x28ec0f782ff045e)))))))) (q (q (q (q (q (q (q (w 0x6840288bcb0546 0x1d0a0d0cc1302d2 0x118451a81a116fe 0x68660981691796) (w 0x11840d0826305ed 0x9220b4cc1302d2 0x74c1028a1d05d6 0x304c4408a5309ca)) (q (w 0x65403685d88343 0xccc2798c7a832b 0x80c0d08c1303ce 0x2aec27c8be48493) (w 0x19f410182490ad6 0xbdc0f382590666 0x221c34742499826 0x1ce40ca811084c7))) (q (q (w 0x98c1ab87190fb6 0xfc028824909ca 0x163c1178333047e 0x79c06e81ef02d2) (w 0x19f417b81a10016 0x4140df41959826 0x139436c868f012e 0x86c10f8203154a)) (q (w 0x306400687db00a2 0x1ce4415835106aa 0x261449a803d006e 0x6840058195147a) (w 0xbdc06e81e70682 0x163c1908c130cfa 0x13ac40e403782d2 0xd0404bc7390fb6)))) (q (q (q (w 0x4cc1908985126a 0x163c6098bcb147a 0x37401b82ff02d2 0x68627b825c832b) (w 0x8fc0e7810b1a49 0x1b62124c1951826 0x30141118229138a 0x1b2439c8cb50fb6)) (q (w 0x163c0df824900a2 0xb5406e82ff02d2 0x65412c8333006e 0x6fe60981e706ae) (w 0xb820bac17517c9 0x6043ed8835034a 0xd042b88719102a 0x2234311422986ae))) (q (q (w 0x20d40d283610932 0x1c6440a81810fb6 0x434114809d085a 0x5a42c78357037e) (w 0xc5c1a080dd05fe 0x79c16a825902ea 0x27601b8c13032a 0x32d20cac06d1859)) (q (w 0x6fe5e58b6f06aa 0xbfc02881950221 0x6fc117873903de 0x27401b8a3b043a) (w 0x5a42c787db1826 0x5d42728ae8832b 0x28ec10e8235040a 0x5d601b8c13013a))))) (q (q (q (q (w 0x1f6c0ca81a3104d 0x8740df81750e72 0x163c01b809d1476 0x6fa0bacc1302d2) (w 0x61410e81751702 0x163c01b809d1476 0xde3e68c1302d2 0x2c9204ec8d102d5)) (q (w 0x2740928adf0b1e 0x2cca0b4c7cd17fa 0x52c686416b8016 0x656536876482eb) (w 0x14720afc19f02bd 0xf402141bf89da 0x8a60ce85e68087 0xf3a124c1571411))) (q (q (w 0xa2427f425d8346 0xa8e24f82ca84c7 0x1afa13ac24104e9 0x1f412442cb8216) (w 0x16c14285ee8493 0x11dc4988582859b 0x160c00c8c22859f 0xb560168bf7158a)) (q (w 0x15b205bc0b70229 0x39c1be42d98b36 0x304c2b6842d08ee 0x73c64f8499006e) (w 0x2514311857112aa 0x327c24c8c3b06c2 0x8fc1a081690302 0xce401b8385067e)))) (q (q (q (w 0x115c054853085bb 0x27ac08e82e50582 0x175c24c80e7061a 0x255435686610c3a) (w 0x1a542c7898485c3 0xbb60aa815705d7 0xb72177c58f0d29 0x1b0463042dd85da)) (q (w 0x15c42c186b70c5a 0x11dc61d842d0ada 0x327c24c830d05c2 0xc840b48c130aae) (w 0xb1407382dd00a2 0x177216ec181006e 0xd8431589290826 0xd0461d8bfd0612))) (q (q (w 0x5a419c8189131e 0x327c01b82c508de 0xbaa178c2dd1a36 0xa4463042eb82aa) (w 0x135c339862d06ca 0x163c38f86df0982 0xdc162830902d2 0x152c2d342f5993e)) (q (w 0x15b4220845b06ee 0x107460742fb9826 0xd2c1a484c5098e 0x25145b288d917ca) (w 0x1b6417d85710af2 0x1d9c3f888290e32 0x124c18482f51056 0x5541998bfd1876)))))) (q (q (q (q (q (w 0x11bc0b48d1b05e2 0xdc16282dd024a 0x4966098235193e 0x49407d82ef166d) (w 0xcfa092c2dd047e 0x496092823585da 0x25542b88aa908ed 0xc242498623128a)) (q (w 0x6ec5fe8c9f1886 0x30ec0c7818b01ba 0xd041aa833314fe 0xdc16281691826) (w 0x49616e812500a2 0x8d409282ed0671 0x1fe42c887bc824b 0x49609287cc846b))) (q (q (w 0xb760fa851317b1 0xbb61aa83511775 0x1cb2177c78d02f9 0xafc0df42f193fe) (w 0x16042c183610756 0x9f4143888b0c46 0x2d242f08895038a 0x1b4608894d1362)) (q (w 0xe0c0fd42f581e6 0x7545fb847b0bf2 0x184449f89550b66 0x281431181c90162) (w 0x4cc19c834106c2 0x2c0455e802d00d2 0x2c607983211822 0x11ea0e4c4fd0715)))) (q (q (q (w 0x18420e4c1c9016a 0x2b141a4802d0032 0xd845808abd17ee 0x75631688730c3a) (w 0x25d415080030391 0x16bc31d86a90c1a 0xafc1a581d90b72 0x2b141b083650422)) (q (w 0x225430b862317ee 0x72618480f30bc2 0xd2c17dc211059d 0x7241b08365092e) (w 0x225433086b70c46 0x1ddc0ea8a83187a 0xbf607983090276 0xafc12882110699))) (q (q (w 0x2254311836106ca 0x3cc5418c3d157a 0x1c7c128c35710ee 0x304c2ab82fd057f) (w 0xc243e6832102d2 0x327c61d8037058a 0x21243b881251742 0xafa17ec58f0ff2)) (q (w 0xc243e6832102d2 0x4945d08c9f1876 0x21243b88037058a 0x10d425c42bf8b1e) (w 0x1ae415084c30786 0x17b40ec82cf0c1e 0xd941a4834b0422 0x199435b862306c2))))) (q (q (q (q (w 0x2a0c61e88950cc2 0xafc09d877703aa 0x1dc442487f905fa 0x5a460985570b1e) (w 0x30ec18487cd0642 0x4945d080f3193e 0x7ea15fc037058a 0x2d423d838305ea)) (q (w 0x12442ba82a10006 0xb3c354860f0bee 0x8442dc85ed0bd2 0xd2c44a862306ca) (w 0x2a0c61e8abd0692 0x20a43b380f3012e 0x75435b866102b6 0x2ff217ac3090fe2))) (q (q (w 0x3cc16782fd8926 0x1fc40ea86b70cc2 0x304c2ab83210612 0x1a41a489da862b) (w 0xc2418a8a57140a 0x20a43f8876701e6 0x1442348c76862b 0x83c14682810db2)) (q (w 0x30ec18487cd02d2 0x4945d080f3193e 0xafc4158037058a 0x22540348b00851b) (w 0xd8450286230c22 0x4dc07981d70696 0x2c4238843683af 0x225449f865705aa)))) (q (q (q (w 0xd940348623178a 0x1adc33080f31362 0x4d4190830903aa 0x2c414683148163) (w 0x4cc09a813703ae 0x304c2ab815b05ea 0xc243e6832102d2 0x327c61d8037058a)) (q (w 0x1fc43b381251742 0x94438c40b1857e 0xc840b480b1026b 0x327c61d83090f9a) (w 0xdc16281251742 0x2c615f88290ece 0x1f3419081690269 0x2e8464f8c3b0612))) (q (q (w 0x1d9c01b82c5024a 0x1b2209ac2bf1052 0xb5209bc33f008e 0xd84311893f05fa) (w 0x75435b83390682 0xc2415f87f1026a 0x30ec01b82c5193e 0x1f3419081251742)) (q (w 0x4cc609855702d2 0xd841a582ce83af 0x7241468623092e 0x2c044d88b49112a) (w 0x1d9c079813303ae 0x19840ad80b11052 0x1fc409a81d50d6e 0xb1464f8309057e))))))) (q (q (q (q (q (q (w 0x4945d08c3b006e 0x155c0b487cd0642 0xbec1b241d79826 0x22540e48623092e) (w 0x2a0c61e8abd0696 0x198435b81d7012e 0x2c409a815b03aa 0xafc3b387f11052)) (q (w 0x30ec1848ba101e6 0x1f341908c9f058a 0x304c2ab8037024a 0x135c5fe409782d2) (w 0x16e4354857508a6 0x1ab42c28583042e 0xd9460985570cd2 0x10fc65440b182d2))) (q (q (w 0x13ec272856f0f9a 0x17dc171826703f6 0x5c2ab85e90b62 0x3182092cc13012e) (w 0x3a40778125051e 0x225449f817902f6 0xd041a4834b0162 0x56c0b4836106ca)) (q (w 0x1fc463540b182ee 0x2ff426b8a950982 0x139443d880d00c6 0x3bc02b85710ad6) (w 0x5ec2c180dd01d2 0x2254445892902f2 0x2c431186270c56 0x25c00b897902d2)))) (q (q (q (w 0x163c41440b19826 0x30dc16280b11092 0xc0fd40b1806e 0x6fc2d885f701ee) (w 0x85c1a4834b0bd2 0xd841b284ed0756 0x185c311858105ca 0x30f42f088951116)) (q (w 0x374244400382f2 0x15c427284fb0006 0x5a42ab856d0ade 0xb146098097002e) (w 0x123c3e68321006e 0x141c4d641258162 0x4d621f848b161a 0x247c63182211485))) (q (q (w 0x14409a8ae9161a 0x15c43d880d00da 0x5a40bc817b01ba 0x10fc3e6817712f2) (w 0x4d604b80171826 0x17a407b86af05c5 0xeac10b81bf0b62 0x160407480ef09da)) (q (w 0xd2c1a483650006 0x3a4150400386c2 0x17b41088c3d1126 0x15d435186a50c1a) (w 0xd2c00184f1089e 0x188c1b083650692 0x178444a888b0c2e 0x304c2ab84fb026a))))) (q (q (q (q (w 0xdc162815b02d2 0x2c424787cd0642 0x144c6304003824a 0xd0465440b18b02) (w 0x4d63e6817702b6 0xd84313888b0161 0x15c46508169026a 0x10fc60984e50ad6)) (q (w 0x25c00b8003024a 0x163c3b340039826 0xb12001c0030ee2 0x74a058c0370612) (w 0x15b42cd897b04b6 0x10fc4bd81d2824b 0x25c00b87cd024a 0x127c29641359826))) (q (q (w 0x1024081880d0302 0x4dc0288a7f031e 0x74c0ab8249067e 0x158421f8bfd18c2) (w 0x1f340b48979024a 0x4de6098097002e 0x20340e984110461 0x4dc241839508fa)) (q (w 0x16841b08623132a 0x4d41a0835506a2 0x31845fe8125087e 0x2c4609816909ca) (w 0x4963e68097002e 0x166c19b897b039d 0x15bc21f856b0f9a 0x49404b80171826)))) (q (q (q (w 0xe05880031742 0xd5c2b789c70671 0xce2058c7cd1826 0x2c421f869502a6) (w 0xd5c6098097002e 0xc614858f0f9a 0x2c449a83388163 0x1f341908c2906ae)) (q (w 0xe64f8c3b0006 0x2c643f83ed0809 0x4d63e688770005 0x15ac05281251741) (w 0x5a42cd8c61193e 0x1f3409a8c3b1826 0x7f2052c051101a 0x29fc02380a51436))) (q (q (w 0xd546098097002e 0x4cc19f87cd026a 0x4cc36487cd0006 0x1962052c7cd0006) (w 0x18ac4948623132a 0x73c21f82d8824b 0x4d4052833f047e 0x304c04b80170f9a)) (q (w 0x1f32001c0030266 0x15ea01bc037055e 0x16ec59f40a58272 0x342c3e241358706) (w 0x29844fa8810826f 0x6fe222883a82d3 0x72637d80e30f51 0x75637883130fa5)))))) (q (q (q (q (q (w 0x1efa0ebc3570d01 0x7ee39a8803028e 0x15ba0fec237180d 0x21a110c43f0566) (w 0xaf430840878016 0x8de21887448463 0x1d22128c9ef0fd5 0x24543cf426785e2)) (q (w 0x1f9c1848868851b 0xc4c46b42a18f6a 0x1bcc48987e6857f 0x1f743eb87e30fd6) (w 0xfdc5a5868a859f 0xb660de8c4685ab 0x19f2178c8cb188d 0x7fe0ff89870446))) (q (q (w 0x1bdc4098cbb19fd 0x203a111c80b101e 0x244a17ac74500da 0x3fc06542fb861a) (w 0x7d458e8ca085fb 0x374502431583de 0x7d446d89cc862f 0xc7e1848a048637)) (q (w 0xd041ab8c3b013a 0xc15782c50536 0x30ea1a8c7cd00a6 0x30545d043598612) (w 0x1e240c8809d06fb 0x1a5c316899506ca 0x169c2a18ab50d42 0x104461d82870f9a)))) (q (q (q (w 0x1e2434887388717 0x188c62e89950982 0xd5c1af809d1852 0xdec1c583410662) (w 0xc24244848b0aca 0x14c00182af058a 0x30ec1438c9f0f9a 0xe2e6308bfd0822)) (q (w 0x64404e81a306f9 0xb9449f857d06fb 0x10441c580dd06a2 0xb141848bfd0536) (w 0x1f340298003055e 0x318461d8287193e 0x30ec1be87cc86a3 0x13942b38a0a86fb))) (q (q (w 0x2741ab837c8717 0xe2c18a409d8f9a 0xa6c1a88239101a 0xb1461d830918c2) (w 0x2ff404e8c9f055e 0xd4602987cd0006 0x18fa1bec92304f1 0xacc1be83ad847e)) (q (w 0xebe02987cd0006 0x13b43f88c4f0249 0x188c5678933112a 0x2cd45d0827b00ae) (w 0x92421e8c2904f2 0x10440e881d7047e 0x7bc0e283af101a 0xc246308ba30566))))) (q (q (q (q (w 0x327c15782c51876 0xc1548bfd013a 0xd4402880530f9a 0x188c1d68b34824b) (w 0x1440928893127e 0x327c184809d06a2 0xabc162829b1876 0x2ff43e680530006)) (q (w 0x9ec4db863e824b 0x30ec04e8c9f0d62 0xc15782c50536 0x14c0508bfd0f9a) (w 0xba430a84d886a3 0x27043bf80dd0816 0xb1414d8379071e 0x2b9c25d8ba3055e))) (q (q (w 0x27409280a10716 0x14c3e6800317fa 0x2b8c14286d8875b 0x186c30385bf04da) (w 0xbfc09542858c32 0xa1417482e301ba 0x2e840e081630302 0x36402b807f00ea)) (q (w 0xf9426584051852 0x2740e883ad07d6 0xaa4159829b1876 0x1f3400182af058a) (w 0x14402980a117fa 0x14206cc12506a2 0x3640f78315075e 0xb1409280a10716)))) (q (q (q (w 0x1f340298003055e 0x188c06e85aa81b3 0x13942b380f714c6 0x318464f83150612) (w 0xb1414d83af00a2 0x27461d81ef055e 0x14c3e6800317fa 0x7428981f8824b)) (q (w 0x1614108828b0592 0x3dc1b2836105ca 0x18b430e888b09e2 0xc24339866b11b2) (w 0x318464f84111496 0x30ec04e8125101a 0xc15782c50536 0x123c5fe87cd00a6))) (q (q (w 0xb1200ec1c501b2 0x14c00182af0636 0x15342c241258f9a 0x24fc49486ad09b6) (w 0x224c35883090c36 0x30ec04e8c61193e 0x2ff406c848f003a 0x14c14d82af058a)) (q (w 0x14fa00ec0030f9a 0xfc437817d18be 0x1cc4368858713a6 0x2604205889f0eb2) (w 0x1f84204840300ae 0x121421f84390fce 0x3663eb848b01ba 0x4ae29d81a10a81))))))))) (q (q (q (q (q (q (q (q (w 0x6861fc8533135d 0x1b6a0e0ccb9101d 0x6ac38d87dd0352 0x1f9c20887d68353) (w 0x7e620887ce8357 0x4da0d8c1b10a01 0x31bc65881b3120e 0x340078c7c826f)) (q (w 0xa16575865c8423 0xc56407889d10b5 0x10444058b9b1025 0x25a41f4431b8aa6) (w 0x22f456043519496 0xc4c3a4438b9736 0xe9410a43ad8dd2 0xa4c14a8b5a842b))) (q (q (w 0x64e1ab8192874b 0xe940c98bb51741 0x29dc0c180b8875f 0x92c5b88b9300a6) (w 0xe940c8826504ea 0x2e8401188f30642 0x2e60f188f3075e 0x19020c1c2a900a5)) (q (w 0xc84132824b1596 0x69c1a784d11742 0x3cc51440b98172 0x2f45f5424b8706) (w 0x17c144889c817b 0x327c09286b0869f 0x4a2092c29b058a 0xcda094c12f05ae)))) (q (q (q (w 0x14a059c33b0166 0x4f438842d78ada 0x2f2c029413d8276 0x4e409e87c2874b) (w 0x4f614d80028273 0x1ea21d7c55700a5 0x12cc02a43c398fe 0x1a6c33b405587f6)) (q (w 0x204402843cf86f6 0x101c02088b087bf 0x85426b43e3926e 0xf960d68842842b) (w 0xa14ec0ed0539 0x1222154cc130552 0x2bda1f4c4390946 0x138c1c983bb15e2))) (q (q (w 0x1bf40d686f287d7 0x69438d43f98dce 0x10361d48454834b 0x230a209c0ff0eb1) (w 0x12dc596441d94ce 0x10be21087e68857 0x1f9a218c63f0125 0x1fac1c289410a26)) (q (w 0x31bc218805103ea 0x42c2b685710f42 0x1f8c06e841315fe 0x307a209c759087e) (w 0x1a142e0826f045e 0x7d4235850506f2 0x144065856d09ba 0x10c431f82210f42))))) (q (q (q (q (w 0x10041f98c6f0222 0x123450a837b071e 0x15c3ac843f0826 0x283a200c7e30fc2) (w 0x159c19f441380ea 0x1c40bf8730886f 0x10dc50a8a0f01ba 0x104c3eb83fb096e)) (q (w 0x1704439864f04da 0x137428286850d06 0x100401f87db00ae 0x10040fa89f50fc6) (w 0x249a209c7e30f42 0x1444c684378b3e 0x104e20080410826 0xfc29f803d086d))) (q (q (w 0x297a21bcc6f0082 0x123c3ee8587085e 0x20c03d86d10e62 0x2fc0998b890912) (w 0x10dc3ac8401018e 0xdec209442f80ae 0x123c3dd80d90222 0x283c1318791028e)) (q (w 0x10bc02887db0fce 0x150c3ee85870da2 0x22b4020803d0a7e 0xfcc398842f010a) (w 0x3142948a6481b3 0x1d42008759018e 0x245c2a040d981b2 0xf444e941478a76)))) (q (q (q (w 0xde2131c8b1072a 0x169a1ddc9990776 0x4440294401803e 0x1d12209c3f30223) (w 0x14a02dc6e100b6 0x2da40294037806e 0x10de67f86fc885f 0x100629485490801)) (q (w 0x1f2221ec2870901 0x13cc27c805314e6 0x31c0618184888b 0xabe1578a530d1e) (w 0x2594228c0290849 0x1002229c4130562 0x28bc271856b0b32 0x114c12382590006))) (q (q (w 0x73c02984130562 0x3e47c800e848f 0x138c12cc41308a1 0x104c63e82b10006) (w 0x2a7c2a4800e8803 0x25e400184010a7a 0x104c1238c7d0562 0x4b4658400f80a6)) (q (w 0x2db4239822d0932 0x117c101896312aa 0x309c5d98697085a 0x2b9c22c85530ad2) (w 0x2c4205837b0aee 0x23dc1438ad30812 0x14ec09580510a86 0x23b454f844713ea)))))) (q (q (q (q (q (w 0x14c20987c918de 0x3e007803707a2 0x14c00784e308a1 0x11ea007c413006e) (w 0xa1c21685511422 0x144461380510ad2 0x2c74250837b0c62 0x258c6718b6916da)) (q (w 0x138c4b882110406 0x1f24637800f01ba 0x23dc2a4854300a6 0x104c2288413006e) (w 0x31f457f8cea8163 0x9642718ae107a2 0x104c02980370162 0x204555400f801e))) (q (q (w 0x4ae03e80508163 0xcea096c16b0d75 0x2644015859f008a 0x8ac5ac416b80a6) (w 0x8b4293422b8a16 0xa41054247877a 0xfc42464259843e 0x5bc07b42b1887e)) (q (w 0x534038818682df 0x2c442418b06829b 0x5360dc814c877b 0x210a1f8c0dd031d) (w 0x10063d586fd17b2 0x3032209c3571795 0x11e2223c28912fa 0x239a229c3830926)))) (q (q (q (w 0xc34173445987ba 0xa9624c82a4861b 0xe3456a80010791 0x25cc34385f10c86) (w 0x2a5424d84c71106 0x26f449484db09b2 0x188c314862b132a 0x275426d40018822)) (q (w 0x22544a7866908f2 0xe541f1438d8bc2 0xf8e52880528793 0x181419f86171929) (w 0xf4400e445b84da 0x12f425f897288bb 0x64404c813688cf 0xfe61fc86fd195e))) (q (q (w 0x227c1bc838f1895 0x11ae1fc86f288d3 0x176366805d0f49 0x1b6c41f834f1009) (w 0x3943c7883b0f56 0x20fc289840088e3 0x10064218b311076 0x11ce5208c1d09ad)) (q (w 0x11d6302894f0c69 0x1ed4370805f0629 0x15bc029431587e6 0xc5618a880e88fb) (w 0x274a1a7c415069d 0x2a041ca8689008a 0x14c2c78a64890f 0x126606280c7106a))))) (q (q (q (q (w 0x1286029899b0005 0x10cc05a834b0b61 0x11ec1b183050602 0x253c31187eb05d2) (w 0x30f42f088950c2e 0x7bc1bd80f3157a 0x1c9413c84090f72 0x10c4128b0b106a)) (q (w 0x1d240a98081008a 0x215417c8689090e 0x9ec19081330efa 0x444058404396a6) (w 0x10e021868907e6 0x126405aca7700a5 0x121e52786890867 0x2ec412f84e103b9))) (q (q (w 0x10cc24388df0676 0x97c219804284bf 0x150c4c68c9e8087 0x21a40cf84150ede) (w 0x10413d86e50fd6 0x204c13c827300e6 0x1d2419d83410086 0x1ce42b88df0492)) (q (w 0x28542b38169193d 0x17320b4c04301ba 0x5a4412425f9296 0x204c0cf825f01e6) (w 0x9243a4833f0536 0x7bc3dc885711be 0x82c10d80210dca 0x1fac0218073147a)))) (q (q (q (w 0x1ce1aa8bb08043 0x14c19f80210c7d 0x237c039833a8043 0xa540c18bb080e7) (w 0x21945da83370526 0xe0c02a4169993a 0x2e242f18825125e 0x139c41a87b902f6)) (q (w 0x261c02b80bf10be 0xa5440886891592 0x10c409816905da 0x1d2458581330482) (w 0x1ce120807280ab 0x89c0b4cb6d00a5 0x1cc0108ac90402 0x31434440738482))) (q (q (w 0x17ba105c073007a 0x2d4c13d87eb033e 0x10c02b8749010e 0xcdc1a080730266) (w 0x21e37282410416 0x1a240a8805514c1 0x904021803d010e 0x10e64f807305f2)) (q (w 0x2c001863f1825 0x1ce5c4805280ab 0x1e4c2b5859b1539 0x24c02840878566) (w 0x82e4c88052833f 0x14a12fc3b10e91 0x15e402942798556 0xec62b580528557))))))) (q (q (q (q (q (q (w 0x14a219c56900a5 0x18fc029448789c6 0x128e2b180528933 0x14a25cc56700a5) (w 0x15dc02944c38ac2 0x7e00f8052898b 0x14a21cc43900a5 0xacc029443f887e)) (q (w 0x96e12d80528567 0x14a263ca9100a5 0x28ec02944c99526 0x134653280528997) (w 0x14a270cae700a5 0x2b1c02944e3918e 0x13ae3bd805289cf 0x14a278cae100a5))) (q (q (w 0x2a74029425584aa 0x13f6574805289f3 0x14a27fcb0700a5 0x25c402945078d26) (w 0x146654f80528a17 0x14a28dc68f00a5 0x18c4029402b8056 0x149e52a80528a3b)) (q (w 0x14a295c86d00a5 0x306402944cf899e 0x28605080528a5b 0x14a230c46100a5) (w 0x1b0c029452f9472 0x14ce51e80528a63 0x14a29bcca300a5 0x79c0294185830a)))) (q (q (q (w 0x14ee4bc805283cf 0x14a0ebc1d700a5 0x28b402942218442 0xf3e1e780528a97) (w 0x14a1e6c3cd00a5 0x104c02941ff83fe 0xfae1f580528827 0x14a158c2b100a5)) (q (w 0xef402943bb8776 0x4b60968052877b 0x14a218c43100a5 0xabc02943e987d2) (w 0x36606c8052855f 0x14a2a6c94300a5 0x5cc0294087810e 0x5ce62086d080a7))) (q (q (w 0x155e515830911d9 0x1f3a2adc24f1219 0x52c0d44387870e 0x6340c480790297) (w 0x33d4421455d8322 0x13e45c8833a8abf 0x1f4453082ea8ac3 0x158e0ab815503a6)) (q (w 0x11940b382db01b5 0x10fc24480cb0246 0x42458c82b309f2 0x158c218801c8197) (w 0x740b589e881b7 0x36c066807d047e 0x90c4f440cd8ac6 0x2bd441340db80fa))))) (q (q (q (q (w 0x154c13085508247 0x9860d983f882cf 0x333216dc41114f1 0x27f43d0446586e6) (w 0x31416b4563802a 0x1fac1f287248acb 0x10940da8c6c87cb 0x6b43e2456798de)) (q (w 0x13522b4c7bb0e22 0x2c7c58844d5882e 0x2e1c28787588ad7 0x6960d981a48adb) (w 0x11ac0d28b3d0fb9 0x81c5b08296834b 0x14ca14bc1df03c6 0xac61d456f96ce))) (q (q (w 0x15d63ac803f0082 0x285425c81471875 0x1f6422d80dd067e 0x15d43f1834f03ea) (w 0x283c20a856f0f42 0x1c4020803f0da2 0x1e141f9875916ce 0x51e02b8b631302)) (q (w 0x95c10c82c30699 0x2ad407b89f3087a 0x26f4339862d0822 0x1db21a6ca4b0cda) (w 0x1d6203ec07d1a0e 0x46008876d036a 0xc6630080830631 0x3821a7c24f0465)))) (q (q (q (w 0xcbc19a81910cb6 0x7d442b853d0d62 0xa6c0288847050e 0x14ec0ae87af09ea) (w 0x13dc27987c9088a 0x7a40f581e516ba 0x1db2070cba3109e 0x161c03a815d8e96)) (q (w 0x7a64ab858483cb 0x5b601d804502d9 0x4520f5ca0d06c5 0xefa20ac00f0186) (w 0x76c1bc80250a4a 0xf2439b83b7021e 0x11fc00780c3113e 0x38420a84390906))) (q (q (w 0x14941ff8cdc804b 0x76c0e9854107ce 0x2ab21dbc0e1039e 0x5f44dc85e314b2) (w 0x182a0f2c05703ca 0x1d143a481f50a26 0x15c0f2872d0e82 0x1442058543141e)) (q (w 0x20401f84030a7e 0xfe21c83b707a2 0x79613184871621 0xf441dc83ed0a7d) (w 0x38404289a3115a 0x14f42cb83b0810b 0x2040e781d315fe 0x21401f40818186)))))) (q (q (q (q (q (w 0x10e406180dd0102 0x11fc24181e5004a 0xec2012c00f082a 0xf440e98aff003e) (w 0x120c06180250812 0x1052012c4150a52 0x44a012c025003a 0x14201fc00f0186)) (q (w 0x1f444af86671686 0x19d457d88b11636 0x9400780c301ba 0x1102040c45d08fe) (w 0x20401f408586ee 0x76c0ef8536807f 0x40c06183d103ba 0x2060708025007e))) (q (q (w 0xcec64f8341063d 0xb143e68c3b0536 0x11400780dd0006 0x40c04283d5008e) (w 0x2040618025007e 0x120c23d8016807f 0x20621680dd06f6 0xa6c1728359193d)) (q (w 0x187406e8003058a 0x21600780810cc2 0xad40f1820716b1 0x73c12184eb19a6) (w 0x214089c02b090e 0x120c22083750736 0x21601f800f0186 0x74c57f85410005)))) (q (q (q (w 0x77601f80c3039e 0x9401f8085155d 0x65c19f403f83ba 0x202042cc7d0eda) (w 0x21401f41dd8cbe 0x9406181cf15fe 0x288c22f816c810b 0x4fc0d2842908d2)) (q (w 0x120c2048407056e 0xfc0c8800f165e 0x384012808500fe 0x77e0c889b282db) (w 0xff4089896d0f99 0x11041ba81df0736 0x40c04281910186 0x3c01f802502da))) (q (q (w 0x30c533818a8187 0x644012808500fe 0x3841bc4025807e 0x1fe07088ca807f) (w 0x32042c0e1143d 0x38456d400d81c2 0x44e07083968187 0x2d120b6c0e117c9)) (q (w 0x38412441df81c2 0x81e070889e83cb 0x2efa121c0e11545 0x384108424981c2) (w 0x98e07083ce8423 0x14b218fc0e10775 0x384178435981c2 0xdde070856a85e3))))) (q (q (q (q (w 0xc32070c0e108d1 0x103408f430d81ce 0x1fc21bcc3db023a 0x3cc67643978b1e) (w 0x94668439b8fde 0x164c3f843b79416 0x37416343b98f7a 0x164c3de4085810a)) (q (w 0xeee4e78892858f 0x2b34486834113a1 0x1a1431685c10c3a 0xdb41b381f51582) (w 0xefe18487fb050e 0x16bc28882c9119d 0x1fd40f781f102d2 0x27a0f8c7fb0eb6))) (q (q (w 0x5a4346821b043e 0x102c04785110da6 0x15c4de85530aa2 0xb7c1dd826d0c32) (w 0x64424387fb050e 0xefc3fb820b0a86 0xa0c61542c98f0e 0x233430b869705c6)) (q (w 0x17ec0f882c90c0a 0x93410582330a86 0x143ad87f5045e 0x1fec1438321000e) (w 0x1fe41df87f70612 0x324a002c3410f0e 0x5a434686f5043a 0x160c288848f0236)))) (q (q (q (w 0xa6c1d885710b02 0xb7c17382e301ba 0x185c4458191090e 0x161426987f2800f) (w 0x7bc0b485110aaa 0x23344458697000e 0x1bd20f8c7fb0c0a 0xa6c09782e50236)) (q (w 0x123c29383b10102 0x253c2c085850ae2 0x644243888b0c2e 0x23c04f86d28103) (w 0x20434c85550816 0x8ac2888247044e 0x15c217816916b2 0x7c4134826b03de))) (q (q (w 0xc243fd8287000a 0x1ffc1df87f7090e 0x160c887f90f0e 0x8ac28882470101) (w 0x1c0f7842f02d2 0xa1c002835f0c4e 0x1fdc24383090ff6 0x1fe43c387ff077e)) (q (w 0x3241228aa0800b 0x150c29383b10416 0x1fec2c085510ae2 0xcda003c4870ffe) (w 0xa6c10583b10b4a 0x7bc62d82e3045e 0x26f4003851102d2 0x18a4466893f1116)))))))) (q (q (q (q (q (w 0x141b286230c4e 0xc241df87f7090e 0x1fec3ea82870ffe 0xebc3c383970ff2) (w 0x121c59040058772 0x2c41108620800f 0x8d4272800505be 0x23e06384d08103)) (q (w 0x2c421886210932 0xee4294800505be 0x9044f440818102 0x1ef42c787f90237) (w 0x20c16f87f10b26 0x2b043ff41f1800a 0xe6c32e8909046b 0xd9c04081f10e66))) (q (q (w 0x2063fd87f706da 0x8d20f8c1a71871 0x1fcc43a864b1432 0x1fdc1b6836906ce) (w 0x20604087ed0ff6 0x8d632788750fe5 0x2ddc5f9824916b1 0x9a624382410a0e)) (q (w 0x20463380050772 0x258424987fe800b 0xdac1b483670822 0x3c3f640818fde) (w 0x12ec20580848507 0xd640538786810b 0x188439983570326 0x414085810d03ce)))) (q (q (q (w 0x143d1836906ce 0x4443d140a781ba 0xa14503410b800a 0x1ffc1b683670fee) (w 0x121c01b41938fde 0x29c1578193050b 0x143d180dd0216 0xac40e940a78ff6)) (q (w 0xbdc10e82ed08c2 0x1182085c4cb0116 0x1464310824906aa 0xbdc10e810b0442) (w 0x1e8c05384cb0116 0x8d434140a7800a 0xd9c05387f71582 0x1fec3ff836d06d2))) (q (q (w 0x29c04087f2814f 0x143d182830ff6 0xfa002c7f1058e 0x5140bd40818796) (w 0x2532085c063014f 0x1420c9c19b060e 0x3045f442358236 0x2dec46f81de8183)) (q (w 0x28a0efc2411022 0xd41b240a397aa 0x14d4270803e806b 0x1cc0e742838a8e) (w 0x1ed415082e701ba 0xbd413786050c2e 0x100a158caad045e 0x283c158838f040e))))) (q (q (q (q (w 0x73a158c37509e2 0xb2624482c7887e 0xd661b9807f1802 0x10fc246838f00e5) (w 0x1d141588b8c86bf 0x2ab43f3835f0212 0x343c29c85350f6a 0xfac12080510442)) (q (w 0xac612283590e06 0x73a0c9c1930fcd 0x28a158c2450562 0x26a41b087b505fe) (w 0x69c57188950c46 0x904028874505ea 0x73a051c7210fce 0xd5c19980a30196))) (q (q (w 0x73a199c2450682 0x21a4199824504b6 0x126c5b2425b9062 0x23a4207890306ba) (w 0x316449983490696 0x8bc39085cf0146 0xfc1eb8571101e 0xaac0b6820f098a)) (q (w 0x14417a823b0b4e 0x96c3a281a30482 0x20c44348333107e 0xac414180a10fce) (w 0x8c16c81ce8147 0x1ada16cc48f1156 0x2d942c184b11152 0x8bc01a8a0f05b2)))) (q (w 0x1f9c41f81a310d2 0xd41e682a0806b 0x96c3a282f50146 0x169c2b882ab02da) (w 0x91405088690666 0x20c412080510476 0x1ac2b10506 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,3579434319807250371930050466904268140743753757),(1,1917106),(2,67),(3,8671010164368804855982),(4,14647012050793696149510),(6,98967590600843),(7,1695927),(8,80274013634593),(10,12215115830),(11,1753174),(14,1917143),(15,16443367530),(16,8486344543255389225080),(18,14161666199),(20,15436537953),(21,129208120066218),(26,8670938101825622335600),(27,1917111),(28,1058472916629209118),(31,14228750536),(33,102816082419832),(36,1523819),(38,8117346603139205382289),(39,66498483964537087903039633),(40,1425454),(41,100617461899414),(42,15705006227),(45,711647913478316047),(46,7600878292668978028559),(57,1035946125620854931),(62,788217355763310625),(63,119311441690777),(64,1058462474557808840),(66,547234484875516184432147161114),(67,15168135315),(69,12550856883),(71,932342989803642986),(72,1058448728715944075),(73,1058448728716075162),(74,10604445729),(75,15704932439),(76,102815075917981),(77,62870636635067122243977356),(78,15704268833),(80,14832820430),(82,837755294678491163),(83,10551947455322220773387),(85,8117409652433872838689),(87,1271282688770091462077457424766480533688680471),(88,8486434621845811880075),(89,6936818038314202529935),(90,102815746965651),(91,963870386419851413),(92,6899870500373311791134),(94,931000430673260010152024014902),(96,569514684466311547505743290383),(97,14832697501),(101,968376734893424787),(102,118210050777247),(105,8117382631936224346265),(107,1058459725644046478),(108,71032878373021100350234688),(109,8671005642625087955083),(111,1058449279075737739),(112,7933054828629254725777),(114,13825605713),(123,11806425149669892284448),(124,118477903405421912725274630),(131,102816619552880),(133,10551947481160811274251),(136,12550856782),(137,98968060395688),(140,34155991763780352531103776),(141,8671005645374336917646),(145,6040526935),(146,579425458335606832731261362208),(148,7969808679346279465096),(149,87420772114478),(150,134154915864723),(154,31435871731116696058249230),(155,12483493921),(156,837756402578743323),(158,1916979),(159,10201727009),(161,117570471175457090184601610),(163,6899798436182070534208),(164,1825580289944514897476308764278790),(165,716157562769244193),(166,716158662482206859),(174,86871217618977),(175,2398328957002448101393),(177,2398324455051618361358),(178,66527500755034),(179,61146921975065661993044060364001869858),(180,129208187412646),(181,1058472918575825035),(183,279803768576604373966018437152),(185,100065222270992),(186,824246153520504977),(192,15704719384),(193,12550840499),(194,102816619380886),(201,277322447114216108686942871574),(202,6899798440030495686742),(203,842260551895359521),(204,86871620321313),(207,1058448728715903022),(208,299615645461855750389538013198),(210,10470228001),(211,10604478497),(212,10470162465),(213,113256207884352),(215,1945617168411000880),(216,31435871780642546117820438),(223,126454441230369),(224,1035941171509780551),(225,299616552525263421529146122272),(228,819738701105192983),(230,11208376458),(231,11476811914),(232,12013682826),(233,15234908298),(234,837753097937174585),(235,12550791325),(236,14905419600110310195234),(237,11342594186),(238,235859405758615),(239,1058448728514576526),(242,842272098110136459),(243,103366643867799),(244,1544801199621603384),(245,11806699912678475268128),(246,411078048925822023393198867443441444667426),(248,792352656434416235773503742008),(252,837722862441324602),(253,927843788423544859),(254,71032878224385271357874344),(255,1058448729051619497),(259,116562259992721),(260,113643491678320666228826199),(261,129758144553130),(262,126456052433063),(264,102266662387880),(265,71946493676246668789299004826024402958),(266,263423613855556575829800482028499307750227404151562266),(272,124259243876499),(273,569514683359232170312969084960),(276,436899197472727065),(277,127008761127078),(280,282270278373169389826809610246),(281,10994736881380184383498),(282,8671005645374336647214),(283,10604118049),(284,279794095989347741577211330592),(286,32947139713123221101887532),(289,1058470171474780360),(291,1908873),(292,98967590600871),(293,257522661221303457866307723295),(296,10604183585),(297,123615100291544634567647238),(298,972895730905194643),(300,126455045496929),(302,18777373921610477701906416211834716191),(303,711652310518538270),(304,83569393803297),(305,8670933598226866561088),(307,100066161795102),(308,129208119943343),(312,71946493708433412669367604883407241247),(314,1058448728581857422),(315,102816686727334),(316,12148170899),(321,1067482318733115563),(322,15504007351),(326,102266795671609),(331,71031107332450595076563090),(334,11437373171306787553299),(336,12214730809),(337,164715609380834053906844411840907626881046),(338,12618117929805699014681),(339,12618009843414642122777),(340,15705006261),(341,2007221),(342,932341340871843987),(343,124259176767671),(344,8670938099076843266160),(345,12550824083),(346,837769598330101906),(347,113813212414094),(348,129206173802666),(349,1884256),(351,299615645461932312132623532057),(354,15704965174),(355,118211661357194),(356,972895728488857738),(357,8486470661088258408595),(358,19647258389713345988214801),(359,8486430098996811202592),(361,10201276503),(362,100952906644960378473758734),(363,16376283314),(365,34155733468823776722993184),(366,36574175471421784959868953),(368,849263441162063704976221536281),(373,1053945127813472394),(374,124807254859944),(375,279803768244540444497489870862),(376,64987289796530653948436616),(377,102815747006621),(378,927828392173494287),(380,102815008776312),(381,299615645461932311582196629529),(382,64987511238522682488291475),(390,11437526309087280939033),(394,4665464295147507733390974425366575),(395,45639348037428601246072864),(396,8523413693229088161951),(397,111229661834623443360555056),(398,11806208971939372072977),(399,129208120189132),(406,34155069282443334821085215),(422,153824247165823129813666153551805991354396),(423,10994750418568285085706),(424,279805582297415733729571758112),(429,113260301500449),(439,61579160985631),(440,2434136767347830231678982132613144),(443,69823804979456633365512366),(444,209530010150096005081521412084636491548285924710367238),(446,7637758287067730985106),(447,1058470169058599051),(450,12215058489),(451,102265051283517),(452,12027664488512367419398),(453,36574175493948582075613232),(454,710640149700285549333606301718),(462,968374535333167216),(465,891425031574052344718489354278),(466,103366643867818),(470,711652308370792478),(471,115),(472,16376414386),(473,14362542169),(474,119311039037584),(475,127008090284239),(478,571996610391591634844800704658),(481,837769589873172507),(482,12322906976431257542670),(492,13245271208861257801798),(495,1058448728111824942),(496,15200626076826045120544),(497,118761685508243),(498,10469965857),(499,129207784546474),(500,118211795427478),(503,1058467422225785007),(504,87421510336535),(508,83567246057496),(512,8486322012607902048303),(521,102816619511965),(524,122407908650548009959440401),(526,936862532618076299),(527,14362214489),(529,2028478670243140771177216585777168),(530,1523808),(531,63173938059685388611739663),(533,225331384312119664761597247502),(536,1058448728514576522),(537,16376414418),(539,3083225875400515832252913238269984),(540,14430150867),(541,118211795427475),(542,279805884528870633537433624608),(543,14430134419),(545,842260002139545633),(547,279803768724034196522601160718),(548,279803768724178316658479456278),(552,15436562615),(553,103367622153040725921095702),(554,16617236399593237087901235419493253126),(556,269902968788146322503121567778),(560,103366643867787),(561,963870386419859479),(562,14564303000),(563,117269494288334069109948482),(565,10200817688),(568,69520835506150345238380631),(569,106391228158818840012849184),(570,412439344547089440561368749610893110755334),(574,15168323762),(576,34155991763778153507848224),(579,15772475619),(588,12550824074),(592,15503868082),(593,16443531443),(595,14564376781),(596,11806735945873540644896),(604,15235440819),(609,16443531475),(610,2007253),(611,129205167087787),(612,1058448729051447435),(613,102816619479190),(615,14430150834),(616,115462613909610),(618,12987016787981905887309),(623,194621209395299),(624,15168364757),(625,129208187412678),(627,118211795460249),(628,19647258394225192691089440),(629,15168348338),(632,129758144553162),(636,103366643630227),(638,15168086194),(639,1017928976990388370),(641,31435871654537908059422734),(643,15168135349),(644,127008761389254),(645,129208119910581),(647,87421711687819),(651,1544765462204956694),(653,124259176693906),(654,1103512216606138534),(655,297137347494716231541116469282),(656,57127316186261854995341326),(659,134156191064274),(661,124259243843731),(663,127243907094936548807204902),(664,1053945128820097162),(665,102816619511962),(674,1062978719843991756),(677,1035930730914758806),(678,1058472920388059302),(679,8486322008206566809616),(683,102266795728953),(684,1058460275534078091),(685,91277921235013572783104045),(686,932332544107634721),(687,8053825565),(688,103366643802266),(689,12214255649),(690,134154512720019),(691,12483428385),(692,102265050841121),(694,7932820615057198161984),(697,13872496542212319518776),(702,1020099166546597742856454406176),(703,7626485626920758319577906935300162),(707,10604380193),(708,85768417288256),(710,8633918495294236016778),(724,14351864145614343323654),(726,14499438098204019736582),(727,14315123789751604543522),(728,2312442300355490579888528234397714),(731,15089733908562725388294),(734,720663362091032723),(735,3514655),(736,3547439),(737,36573843362457421347078166),(741,3318037),(743,85769423954013),(745,3449113),(746,3514649),(747,3547417),(749,3416349),(757,14647165183078376472610),(761,8670992146122004381841),(762,129206509478058),(771,3481903),(773,34155991687194967395319822),(776,282270278373146871828672757766),(777,123617129618052973334986786),(778,2892087),(779,3449143),(782,3547447),(783,63169953157563434016129046),(790,3547457),(791,3252579),(793,3252585),(794,465523393786755840861655188370248951742470),(804,968387730009694353),(806,24181431311140196295327758),(807,3514703),(809,14508844000472858901004305),(819,126453636218982),(823,29319845722928921377816598),(826,9799024752),(827,1035945575864393792),(828,1040432681274703918),(836,9799024760),(838,8560329705972183711912),(846,1657439569421598768),(851,1819518578539003956),(853,4316799350066922192914),(862,222109201236019),(869,824246703410593939),(875,10588940058399664103456),(886,1058460275534192779),(892,11142342353119804121105),(902,16926990841650492131713038),(907,122406174417886809864421391),(936,55012028466725677158580278),(938,102264380407866),(942,1445717610041311280),(944,113259496685646),(945,1693488165703065656),(950,9799024736),(953,10551785325185745502233),(960,7600878300365559554063),(965,1022632166377712273343293677590),(970,824246703410585742),(972,767592344306962147308412084274),(979,151046518514938761147261861910),(985,128655344189494),(992,963872582959571002),(998,1917114),(1000,932341340804628618),(1030,15705161806),(1036,102265185378337),(1038,19647258430245742634549270),(1068,14508844018487257410486286),(1080,100615985447050),(1081,3547423),(1084,34154552733070276633559054),(1086,28110882973792946496987150),(1089,500915750973232424705161973518060919259202),(1092,3383655),(1093,3449209),(1095,1058459725644292241),(1097,11437526296992653131814),(1098,3383583),(1099,2629919),(1101,126451421356128),(1102,255041945181199821217651351566),(1104,126454038577241),(1105,69518842983037269615321177),(1109,10201464921),(1113,19647110820264355939172366),(1119,1589806406348177440),(1120,837722313356206107),(1122,36573843362462369485094944),(1124,36573843430029008950460454),(1126,3383599),(1129,100949475365906288218857546),(1130,1697910392007360544),(1131,299615645461932312132019552281),(1137,111225640025575111036100625),(1138,12322780866295170981919),(1140,14508844018487257410519054),(1141,968376734893449369),(1142,1523832),(1143,12483166299),(1144,71032915316044996990574763),(1145,12483543070),(1146,1441255788969918496),(1147,1523824),(1149,917563),(1150,15436562534),(1151,1035907085978312785),(1152,34155991687204313848086545),(1154,1058448728514674830),(1156,3481959),(1157,10551974489564368805902),(1158,11142297321521979711530),(1159,127008761110703),(1161,299615645461932311582263738393),(1164,19647258394216945615552526),(1165,57128054056024804384047118),(1170,819754099772031030),(1172,3514721),(1175,3481935),(1177,3579078221848289452046),(1183,3383607),(1187,240186664156269352916145717279),(1188,19647073926779507122053142),(1191,3449175),(1192,279803768576604364068803043350),(1193,26599578080272879938953242),(1194,3383639),(1195,3088727),(1196,10588822942266880737311),(1198,1072111387911702669827462397966),(1199,100065357152310),(1203,117659958714422),(1205,12214599737),(1206,932347937941610635),(1209,14315123807345938333762),(1211,842261101920067731),(1213,103366643826827),(1215,29319845722916825407553568),(1217,100615381467274),(1220,788217356300238987),(1221,842269348257251467),(1222,1062978718233223343),(1223,932341340804694166),(1226,3383631),(1227,279803768576604378913216659487),(1230,968388282987126926),(1231,2941271),(1234,26599578080260235488075790),(1235,6715330995445109481526),(1236,11806461178467179749408),(1239,13208413754460270542886),(1240,19647110820264355939139598),(1242,96718529974000387191210001),(1244,14508844000472858901004302),(1246,3481969),(1249,118211594469399),(1252,12416630957),(1253,1035877396009836583),(1254,1035927975893524519),(1262,2454411750218014255928607238258705),(1263,6862832853051513225232),(1264,13872496542762679066649),(1270,13208332681418425950255),(1272,129207784136843),(1273,11806425149670160719904),(1274,129207784038539),(1277,13872496541113814548536),(1280,1058442130840871051),(1282,19647258430258388293386262),(1287,9664077871),(1290,1035946125889749142),(1291,972895730905194646),(1292,3449191),(1299,3023159),(1300,31435871654542306642878486),(1301,12483739702),(1303,1035928531555958934),(1304,968370137823649937),(1305,129205167022126),(1307,720663361889640587),(1311,119311374598343),(1313,1044962122311000233),(1315,19647110851799450076315670),(1316,6715263390866586460175),(1317,12987016787981637378080),(1318,1022417731398590602),(1323,16926990841650492131688462),(1325,29319698144468883111936022),(1326,113647623771502378138214455),(1327,29319698112917294823981070),(1328,8670987641421523443850),(1333,129207784562893),(1334,968361341327909006),(1335,927841585306673206),(1336,96768164479022),(1338,64684246680382504472526987),(1342,101250895091998261088796686),(1345,26296202859679909463449626),(1346,16926990841650492131721238),(1348,13872496536165005320217),(1349,29319698112917294823981078),(1350,13577312604388730871887),(1351,299615645461891771489036132384),(1360,15503343754),(1363,102815008776304),(1366,1035927977369919527),(1368,8670987616130876784779),(1369,15938405764483546472462),(1371,1058448727910498350),(1372,871610736541923756916582121486),(1374,10551929453568162258970),(1375,289712427268365160154757873716),(1380,1040428282691272873),(1382,11806425149670160793647),(1383,34155991687204313848217632),(1387,12987052816778924843040),(1390,12986944727638752886801),(1393,10551947455322220896270),(1394,108202698242195238399959087),(1398,827043686533867342118183862342),(1399,1002758937318736161087940681743),(1401,571996609764109550677930729494),(1404,215421214094086426220741001247),(1406,113259361976353),(1408,10551929453568162258958),(1410,12987052816778589241376),(1414,96217066487946),(1415,968361341193633882),(1416,1040455772025569454),(1419,11142297321521979711502),(1420,968376734960574611),(1425,11031603344631304355874),(1428,1040450275608436886),(1431,963870386017198219),(1432,1035927976296177703),(1435,716156463526002778),(1437,511822898926746058105587992600947309428764),(1440,12617969311018801094687),(1446,279805884750272098667825020966),(1447,927828388952268815),(1451,819738700904136727),(1452,127008760987814),(1454,98967590600768),(1455,842260551761551502),(1458,36574286124867380446691360),(1459,102815008776256),(1461,571996609764109550677863374870),(1464,101716571013289),(1467,129207784399021),(1468,129207784300717),(1470,87421577068602),(1473,83569394008153),(1474,102265051127866),(1475,968361891486474387),(1477,5313130711024602046502),(1478,2398324453952576544793),(1479,65289927304997658451706002),(1480,102816082649234),(1482,279798327561762288056119066655),(1483,129758144512139),(1484,12987016787981905813536),(1485,13577348635934797389872),(1486,111225640025577860217970735),(1488,15704768542),(1490,15638143161),(1491,2398346975798534291481),(1492,824246703410593945),(1493,8707921672960638042284),(1495,113261912113209),(1498,1058449279075877039),(1499,117660227149882),(1508,2373324208112046637570627813646370),(1510,710614156725252678529719926816),(1511,87421711753363),(1513,102262097829915),(1516,4464580488031405129753),(1519,657601416260755481),(1524,8486430115490425069607),(1525,113647513365766309310562358),(1526,85771705991261),(1527,98967590600800),(1528,8486186877128538316823),(1530,1035927977906790439),(1531,11437373169657520111647),(1532,10603937825),(1533,279800745413397015364444094489),(1534,1917024),(1536,968367938397724810),(1537,23878056036510077672480790),(1538,2398328957001978265617),(1540,927828391167139870),(1541,279794095952431733781381193750),(1542,12987016787981905428497),(1544,10551893420373096783894),(1549,113256207958097),(1552,747805852612901954708832616486),(1555,14362820694),(1564,96722736381154319414001696),(1565,1916992),(1574,85769423691809),(1576,34155991763780352463994912),(1577,299615645461932318730632953888),(1578,102814874558576),(1580,85769423413275),(1581,11142342363015744405542),(1582,279803768724178326555694850080),(1584,1917040),(1590,12483428368),(1591,1523776),(1594,963870381855465495),(1598,12483444874),(1600,230284353321311817703318831118),(1603,113643491624268673533354039),(1615,1917048),(1618,7600896314764337471503),(1624,12483493912),(1630,837753100084912186),(1632,12987435652984156684320),(1633,927820694115704847),(1634,11142761241214684880934),(1635,702645112270495777),(1637,15704998000),(1641,1058470170803527819),(1644,13825949774),(1649,1040455771018895529),(1650,10469466140),(1652,716158662213771360),(1656,102816619585674),(1657,1040455771018879144),(1660,13208765039629923311714),(1662,1058442681200550027),(1664,569498362639491115160361623584),(1674,842260551761551505),(1677,788217356233130129)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568065 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x30c051c01f0b4d 0x3004244416d86ae 0x90c24788ab0986 0x9142b884c516ca) (w 0x73a12dc83f10d2 0x1aaa096c48f025a 0xb9c10b827d015a 0x187429783650f32)) (q (w 0x135c339866b0c5a 0x313412d812d16ca 0xa8405184bb107e 0x1ed4122832110d2) (w 0x1440038aad10b6 0x5b43f3800f0482 0x1342051c5290506 0xd4051832f058e))) (q (q (w 0xd612285290562 0x8c2051c1e103f9 0x2c041748bf7005a 0x14439861d157a) (w 0x4b614a8050815b 0x5b60da88bf1819 0x1425f84bd157d 0xfec259842a83fb)) (q (w 0xec210bc06d14fa 0xc24381690ec6 0xb94173829b03de 0x2ca2118c6171116) (w 0x49a12dc03f063e 0x644521822d174a 0x23c416d8bab0226 0x9e405d837b11ee)))) (q (q (q (w 0x11f4246842519b2 0xdcc21f82210a56 0xb24232848f0782 0x13c41e583e7008e) (w 0x121c270825b0a8e 0x13c402381cf003a 0x138412d854707ce 0x5e2023c01d090e)) (q (w 0x2ee002817d15de 0x149a093c4b109ad 0x4cc0ef422d8556 0x96e5808abd00ae) (w 0x4cc40e831310d1 0x66c23084c90682 0xe7406e88f70fce 0x414381810d0e8a))) (q (q (w 0xc0458cca820b 0x22c0838a2e8337 0x23dc0cd8105008e 0x9042cd8336820b) (w 0x10fc24382d7041a 0x66e08281cd0442 0x114015811b0419 0x66c122833f007a)) (q (w 0x81c2ac419b820a 0xd8c10a8360839b 0x22542ed86230cd2 0xbd457189330bbe) (w 0x1b8441f85cf039a 0x69c3908c59059a 0xcf4028834106ae 0x20c442687750126))))) (q (q (q (q (w 0x143f380910e8a 0xe8c1a489a8841b 0x18bc31985eb09be 0xa0413e82330bfa) (w 0x181c311826d04de 0x17842f188951432 0x73402d421595c6 0x216c556821505ea)) (q (w 0x69c482802b00a2 0x315401e80450e42 0x2443a287e7041a 0x19d44188035004e) (w 0x21343ba843f0872 0xc8429481050f6a 0x1b840e682f480b7 0x144556815f042a))) (q (q (w 0xf439081a7120a 0x83415087e718aa 0x9143a28831099e 0x21343ba80270122) (w 0xc8429481050f6a 0x14a4268402790b6 0x8360cd83af00b6 0x1c0c0288aad0325)) (q (w 0x2fc07f87450126 0x203c03980dd0212 0x121c0138675041a 0x1ed41d7805b08fa) (w 0xed2013c19b020a 0x1024201848500ea 0x187415082e280b7 0x16c1bd85050d0a)))) (q (q (q (w 0x137425c8051155a 0x334c42d85f50162 0xacc0e883d10056 0x4143da80270536) (w 0x7c2015cc61006a 0x1d1202dc0cd03ae 0x16941e080df11ca 0x1374219854519a6)) (q (w 0x16c0288aad0a0a 0x24fc49789090c46 0x285406e82e50c32 0xa6c40781050f6a) (w 0xac01382b303a2 0x16e3f3885b18c2 0x24bc1fd818f05e9 0xf0402887990c32))) (q (q (w 0x27d44f88cd30236 0xa8402d84b90906 0xa6c40781050fce 0x318401382b303a2) (w 0xe64434837306f6 0x313447a405b8056 0xdda03ac2f301be 0x82c243854709c2)) (q (w 0x102c04d409384d2 0xfdc370827b0e06 0xbd40af826d02c6 0x188c03a880f0e8a) (w 0x186449f8607125e 0xa841e0803b0f32 0x27d4669800d10d2 0x2ab43f387b516ee)))))) (q (q (q (q (q (w 0x36082809300a2 0x43c52b81210155 0x1f9c03a874505ea 0x374174893f0c46) (w 0xa840498aad0f6a 0x3425c8a15090a 0x24c0c1829b00a2 0x41401382b303a2)) (q (w 0x10415c80b2801b 0x34066811b03ae 0x744049805b0142 0xd401580270566) (w 0x1422006c10518c2 0xe1c0f54027872a 0x1d12015c1bb036e 0x173c56e403586de))) (q (q (w 0x6440db883f0dc2 0x208447b89771a2a 0x203c1e288608077 0x16c21888ee80b7) (w 0x346c0c7805701ca 0x3ec418800b131e 0x2245af405b932a 0x1d600588f71a2a)) (q (w 0x13e42ae834103d5 0x1f9c03c88f701f6 0x64401540938c5a 0x1d40498b5f030e) (w 0x19a407d87e700b6 0xae01d86730c5a 0xee0dd8079030d 0x16e01580cd11ed)))) (q (q (q (w 0x2f3c2e7407580ea 0xc74315892909ae 0x123c41f82a1036a 0x1d401d86e107c6) (w 0x1f9c015805b00a2 0xee007802b81f6 0xec044810711ed 0xac36581bb031e)) (q (w 0x23da005c0fb0016 0x2e005802b954e 0x135a01dc109008d 0x1f3a02dc5cf198e) (w 0xc32006c8fb001a 0xb040fe407583ea 0x222c334858309ae 0x2a0c2f08895073e))) (q (q (w 0x3cc55e89531516 0x1f9c15081a30113 0x24e43487b5109a 0x135c16083a703f9) (w 0x222c33485830b0a 0x2a2c54285e1112a 0x10fc17e409b82f2 0x2600280088157)) (q (w 0x220a059c0050b6d 0x144b940bf800a 0x37e00285a8819b 0x94a082c0050b59) (w 0x142bf4107800a 0x46e00287168213 0x8f2090c0050285 0x140a44143800a))))) (q (q (q (q (w 0x57e00286108293 0x84a0c3c0050831 0x1422a4193800a 0x75e00282a28337) (w 0x108a0f5c00504b9 0x141b841f1800a 0x2be00280ae83fb 0x2106c00504e1)) (q (w 0x142334001800a 0x1600283788427 0x19a408e816109ad 0x1dcc2f088950ba6) (w 0x68c18380e3174e 0x2960ad80a482c3 0x110a09cc1770271 0x9140b5415b832e))) (q (q (w 0x65e1f982d482d7 0xa7c066c0df0199 0xbda10ac2e50ae6 0x66a0f3c08b03ce) (w 0x136c1d48013097e 0x24a408f811d09ae 0x2a14016861b0baa 0x38c0ce870d05ca)) (q (w 0x4c0a280048337 0x5e448584d709b6 0x17542df8929023e 0x1af2002c0e3033a) (w 0x2a422b80cf0b96 0x4e160819d023a 0x12fc1d3821502bd 0x135c26d81450032)))) (q (q (q (w 0x225433981791216 0xb0400985d10bae 0x186c4f0858505ce 0x38c0cd80050d6a) (w 0x13fa002c49f033a 0x68c3974013890e 0x12544d240198f76 0x45409740a98706)) (q (w 0xb0c1d5851e819f 0x19a41b183651496 0x37c10941158c46 0xfd41fb801b0742) (w 0x6e0858141095e 0x33a206fc10501f1 0x28dc3b640f9970e 0x42e1908b1916fa))) (q (q (w 0x159208ec1050c79 0x2734662411f887e 0x1b740da883a8337 0x643e2419d8fc6) (w 0x84e40c84248033 0x121210ac2070809 0x94242423d8872 0x1ce07f8072804b)) (q (w 0x38603c80d701c1 0x31f40a68ce50ad1 0x6b42b380e100e6 0x11c00e8c6f084a) (w 0x84c09b810307d2 0x12c050817081c3 0x3840c88153039a 0x54406880aa8097))))))) (q (q (q (q (q (q (w 0x254070815d0932 0xd5c02540ab834e 0x3840d380ab0b0e 0x740d3809509ce) (w 0x42c0ad81888097 0x6440d281a90206 0x15b2055c0e10096 0x11ac09f80f90366)) (q (w 0x38402580ab11d6 0x73c179404b8322 0x2ae28781b91632 0x6e45c3850f18f9) (w 0x89c28640ab8156 0x2fc5cc40e18436 0x3e66088050817f 0x296a07fc34506c5))) (q (q (w 0x8c433540af815e 0x1ab430e878a826f 0x8a43ed414d8d6e 0x30e444b825a82bb) (w 0x77c028417180a2 0x3e612d80f8835b 0x209a0efc26900a1 0xa4c05142139182)) (q (w 0x86e4ac8b008147 0x2ce26f80b30cf5 0x3740798047184d 0x48609085ae844f) (w 0x90624783b7176d 0x45620881150aa9 0x7aa129c487121d 0x94c0288ca510fa)))) (q (q (q (w 0x1d4c3e284110f9a 0x96e2c981770f8e 0x3362129c25300a1 0xcb4129425b84b6) (w 0x96c40187c30f9a 0x2e6400d8a4a84b7 0x1784335864b02f2 0x1f1420882270462)) (q (w 0x1d4c3e9879f051a 0x23dc12d85930f8e 0xc9c0bc401b99b2 0x8c431385e11352) (w 0x20d43d48309044e 0x23dc12d801b0f86 0x9e01383b68037 0x49a12dc00f0035))) (q (q (w 0x89c118809b0cd6 0x1e7c14687c50482 0x96c00d87c70fa6 0x26a204dc593075e) (w 0x8c40bc8627064e 0x9c6138123179a 0x1f0c2438227104e 0x1f3441a83091062)) (q (w 0x6c12d809b0f52 0x5dc00c401b98de 0x5dc5fc85930036 0x152410540198036) (w 0x80c62d8249045e 0x1bca00dc50b03de 0x24a45824027854a 0x6208862b0002))))) (q (q (q (q (w 0x188c07f86970229 0x3fe11886268137 0x45627684ef1519 0x1dd2093c0ef02f9) (w 0xad2101c1c518b6 0x5b2113c46d05a2 0x95c22c416d8522 0xc441ae8b9b0aaa)) (q (w 0x31f2120c513061e 0x30c0e684a504aa 0x28627387cd0142 0x18b44458b3b1351) (w 0x3144339866b0516 0x30e3a987c71732 0x1d54068804f05e1 0x8c06187bf039a))) (q (q (w 0x34c0268211041e 0x31b427381bd0142 0xa34002816d0de2 0x1f3409980290f3e) (w 0x144c3a987c7014a 0x4e43e184b117a6 0x8e00c88fd11da 0x25540078b410f3d)) (q (w 0x2b5c1a886690f7e 0x23b40118c27176e 0x12d45e9801911fa 0x8e3e287c30962) (w 0x13600c80290425 0x123c26f8cf90915 0x222c08385850cf6 0x189c06e80ef1112)))) (q (q (q (w 0x155c4d48a050c46 0x20c4289804d0786 0x23f44768049075e 0x1d9c193832b0032) (w 0x155c502404d8b26 0x2ba027c3c318ea 0xe0c10981231836 0x309c027800f03f6)) (q (w 0xcac1938767009a 0x5dc47e80230b26 0x2b5a011c3af0032 0x24bc469404d8cd2) (w 0x329464081ea809f 0x10443a987c702ee 0xa415d40a58f7e 0x30e67e8754815f))) (q (q (w 0x12744de8929017d 0x2314314862b0936 0x2fe20885131352 0x222039c0730185) (w 0x1cc044cc27176e 0x14413d829118da 0x104405286f1159e 0x1f343e187c705f6)) (q (w 0x1f3c28980af0f3e 0xaec3df87cb0fa6 0x32f40b0800480e7 0x1f4c3a987c70de2) (w 0x2962108900800b 0x10e421d80850be5 0x1f3405084cd09c2 0x81c4ce803e810b)))))) (q (q (q (q (q (w 0x133c21d82268143 0x2140508439098a 0x1f34447807b00fe 0x216297862680f7) (w 0x1440fa80a181ee 0x144c0528c6d00f6 0x1f1c002808900f7 0xaec3cf87c30fa6)) (q (w 0x2bc14687cf00e6 0x641d780230f96 0xd0c5e488f6800b 0x16144d48581089e) (w 0x2254445862302ca 0x23b40bd88b30bc2 0x1ce2c988290ece 0xd1414781211509))) (q (q (w 0x2fc56783230686 0x164c41487671836 0x18c47b82bb0a26 0x1cc476804919b2) (w 0x23f40578a2b0aae 0xebc01180050032 0x2e0c0a685848093 0x28ac2c9807b0392)) (q (w 0x18e47685130aae 0xaea039c7a71039 0x31d405788fd00c6 0x155c02488f700e6) (w 0x142c980af1456 0x202002c0230032 0x285c01f4023871e 0x14637404980fe)))) (q (q (q (w 0x68c00c82ba800b 0xd92002cc6f000a 0x7e43df4063851e 0x18e182806280e7) (w 0xc7a034c069024d 0x27441e407b894e 0x2260e580b28103 0x3bc074811d0711)) (q (w 0xaf40af409d81e6 0x7d403382e905ce 0x94024402d805a 0x9601f838f00fe) (w 0x5f2024ca6b09c2 0x21cc30e8179005a 0x2ce0f482a4815f 0x1be03781050b89))) (q (q (w 0x30e15680db0fa1 0x1d2068c9f11561 0x2c5a069c6610c3a 0x1b1438e805f0512) (w 0x1f4a077c7150e42 0xec2082c6f11512 0x15c0c54107856a 0x4861398050823b)) (q (w 0x142091c23f00a1 0x1dc0284127840a 0x20e041805080ef 0x14209cc20100a1) (w 0x994346414d9402 0x5864c6805082bf 0x2c420bbcb0d00a1 0x2b2402841bd84ca))))) (q (q (q (q (w 0x72e5b880508393 0x1420e6ca6100a1 0x99421341e9931e 0x7ee1bf805083f3) (w 0x142100c2651755 0x2624028420599e6 0x83e132858c840f 0x142108c98b00a1)) (q (w 0x994298421387de 0x8fe13282ca844f 0x1420f2c1e500a1 0x2ed4028425596f2) (w 0x976518805084b7 0x142134c27500a1 0x2e4028426f9a36 0x9c61be80508173))) (q (q (w 0x142139c2650a95 0x9941de41ff83fe 0x9e6218805084eb 0x11c2058c0b100a1) (w 0x84028427d84ca 0x10e02180508043 0x142140c31900a1 0x158402842839722)) (q (w 0x36e06d80508513 0x142145c7d100a1 0x994003407d80fa 0x30e0618050800f) (w 0x5a028c0a300a1 0x1447940a38096 0x32f446a810484cb 0x1f14055825d170a)))) (q (q (q (w 0x6e412c809e8157 0x9ec5c2840b14e2 0x24a41b284d7160a 0x321c35b86b50c5a) (w 0x1b3c05580170f82 0xa343dd87c5014a 0x1f2c3e9851305be 0x30a04fc2650106)) (q (w 0xb7c04f80ab8322 0x2843dd409f84ca 0x1f4c28982df051a 0x1a7420340a183ea) (w 0x2324359837b137a 0x1f0464389df0187 0x28402580a3036a 0x144c04f81f5050e))) (q (q (w 0x1f3c3e987bb051a 0x1416f87c50f96 0x47c0f4400587e6 0x14a4587801f0516) (w 0xb9406e818c813f 0x1adc38c861d0372 0x321c1a3832318da 0xc2428988c5014a)) (q (w 0x23f441884930b26 0x142c9809f002e 0x20c16f80db18de 0xb7c055842504ca) (w 0x144c297409f84ca 0xb7c4e688fd0157 0x23dc18480f70c4e 0x27c63780050b26)))))))) (q (q (q (q (q (q (q (w 0x1e40618584820b 0x273447e85670a26 0x23dc18482df050e 0x109405184930b26) (w 0x14132809f020a 0x5da002c8ed18de 0x1b3c03b826f01f6 0x144c15f80a50de2)) (q (w 0x31b2039c7cb00e6 0x32c40528b3704de 0x336447e89130a26 0x31bc18480730b26) (w 0x99400282df01b6 0x39448086da80e7 0x1bf41d980b2813f 0x1cc21240a5902e))) (q (q (w 0x1f40bb407391ee 0x3ec13785668167 0x2ce0d983f90166 0x3ec0c4826f0295) (w 0x226c1c180a50eda 0x2cc41d883f100a 0x12c0518c6f0612 0x36c00280730322)) (q (w 0x1ce476826505be 0x28448683290471 0x188c466828703ea 0x23dc03988fd01ee) (w 0x1912050cc6f0612 0x193c576829d0012 0x1a1434183d90c3a 0x26bc2c9803100d6)))) (q (q (q (w 0x144c0fa8b4d026a 0x1f9c0d587d70cee 0x1eec3ab87e30fba 0x2b3419188928013) (w 0xe0c316861d0f7e 0x7d464388c90d6e 0x23dc24983090a26 0x12c051800911fa)) (q (w 0x14a400280730142 0x124424b80cc8063 0x3b407a806507b2 0x28a42818ae51192) (w 0x201444d82870706 0x20dc41d883f1662 0x2418480310ed6 0xb7c050804b0146))) (q (q (w 0x23b403980050a52 0x261bd89c2800b 0x27b2018c3e90049 0x24fc44482e70012) (w 0x16f40d4400983ea 0x9e33b802680cb 0x32f4378848316d5 0xec06e81030026)) (q (w 0x6401c82df008e 0x1f4c00283af090e 0xb9c513855080d7 0x9ec2a185111156) (w 0x2e5c2718af303de 0xe14241814d03f6 0x37408180131542 0x121c16f80470076))))) (q (q (q (q (w 0x1400c83af0072 0x2860dd8b2e80e7 0x27c40688299040e 0x13f406481d1052e) (w 0xa0409c8249045a 0x23b2052c48704aa 0x6401c80a500e6 0x1ce1d782df000a)) (q (w 0xec437680c903b5 0x15c4205815f0a4e 0x160c26d87bf0a22 0x222c494816f190e) (w 0x189c3158017176e 0x1f3c3e280f700d6 0x6401c87bb051a 0xebc243807305be))) (q (q (w 0xec13a406b800a 0x6f2052c487008e 0x2ce06e847906f6 0x8e4191832909d1) (w 0x29740b440c3850e 0x30c31381ef1116 0xc2447b842501ee 0x1cc052801718de)) (q (w 0x141d780190072 0x1ae476806b05be 0x2963e7816f0f7d 0x30e0f7851102d1) (w 0x91c0b4821f02bd 0x87412440c9890e 0x4bc09489c9019b 0x37428b80b281a3)))) (q (q (q (w 0x41616f81ef01a2 0x4bc64389570165 0x4140b4822b0a22 0x121c0d9849308d6) (w 0xb7c06480a30322 0x77430d40b38612 0x3ec1738013037a 0xe40f780d101ba)) (q (w 0x32403581910032 0x141d78073090e 0x1474083410585be 0x784097820101f6) (w 0x4145ac822b03c6 0x1ac0c880190072 0xebc03984870192 0x1092082c2df000a))) (q (q (w 0x12c03d80730166 0x2ce637800500d6 0x3ec06a84410025 0x41417f812f0262) (w 0x210c1f281b308d6 0xe403d8c6f0166 0x1ac02581910032 0x141d780730192)) (q (w 0x150c0b3400585be 0x1f4032813e8027 0x80a00cc0770322 0x143e64065838e) (w 0x3c035ca2b000b 0x20ec1d98436801f 0x7441d84073907e 0x102c376407783a6)))))) (q (q (q (q (q (w 0x2ce014806a80fb 0x2cc03582530f99 0x1ac086804681ab 0x316a035c0b304ca) (w 0x5a44f981ef064a 0x14443d988cd0c5a 0x292c21e857d0ce6 0x1e9453789670f72)) (q (w 0x2cc00780050f3e 0x354637828700d6 0x4160078cd881f7 0x17c0c681bb0d9d) (w 0x2c14339895d00ae 0x1f4c3e080a503aa 0x9941438c27001e 0x31bc07d81050822))) (q (q (w 0x26a052c0d500d6 0x26e208857d0efa 0x1f34007801b0a99 0x13ec052809b119a) (w 0x31bc07d8105050e 0x3e06a80b300d6 0xb0c1a2832503d9 0x18b42e089f300ca)) (q (w 0x10f40ea867309da 0x404169816f1496 0x3ec0828411001e 0x2cc27d8265000a) (w 0x31bc143806b184e 0x3e21288f701aa 0x1400784510ac5 0x5d428788708037)))) (q (q (q (w 0x31406384a080cb 0x2ea43ca803d10e2 0x6c0c88065034a 0x14007856304ca) (w 0x142b3800e800b 0x11ac2878bde800b 0xc84002400f827e 0xa840b888208037)) (q (w 0x143da800d0e8a 0x1960c18004807b 0x12035c23b0009 0x28cc002409b848a) (w 0x2ce24c8004814b 0x12062c1570009 0xcc400240c7866a 0x3ee0a9800481ab))) (q (q (w 0x12082c14f0009 0x544002410782aa 0x4a619b8004823f 0x12097c33b0009) (w 0xd5c00241358672 0x53619f80048297 0x120a7c01b0465 0x48c002408b8116)) (q (w 0x54615980048247 0x120a9c3550009 0x25dc002415586a6 0x57e00d875082af) (w 0x120b3c97b0009 0x132c0024169898e 0x5860b0800482e3 0x2df205ac0b50009))))) (q (q (q (q (w 0x2d9c00241758036 0x60e0e6800482ef 0x120d9cab70009 0x9dc00241b5874a) (w 0x75600d8c20839b 0x5220edc5070009 0x83c00241498036 0x78668a800483bb)) (q (w 0x120f1c2110009 0x84c00241e985f2 0x7ee475800483db 0x12100c2270009) (w 0x14cc002420799a6 0x2460488004841f 0x120cfc19f0009 0x65400241e583ca))) (q (q (w 0x84612d8004832b 0x12109c3df0009 0xbb400241118222 0x8b65bb8004844f) (w 0x12119c2690009 0x6c2d84185830a 0x91600d82e08477 0x12123c2eb0009)) (q (w 0xaa400240b98172 0x88611080048493 0x12129c2730009 0x5ac00241ff83fe) (w 0x95613c800482d7 0x12058c0b10009 0x1540024259855e 0x21e043800480ab)))) (q (q (q (w 0x12010c0210009 0x26400240438086 0x56e0ad80048133 0xd3212dc2830009) (w 0x6c1a7425d8036 0x9a6144800484cb 0x12065c0cb0009 0x51c002426f92da)) (q (w 0x77e0ef8004828f 0x12139ccf10009 0x8d400242758826 0x6b60d68004846b) (w 0x12056c01b0159 0x3e400241e783ce 0x16085800481f3 0x2ba016c01b0059))) (q (q (w 0x15412d401b8036 0x163c5fc40af814a 0x1040e840818102 0x1060d6859f02c2) (w 0x741848af9002d 0x42e1628c3b1742 0x42a01ec03d0fcd 0xd0405a80210082)) (q (w 0x52c0d3814d0536 0x201a010c0af025e 0x31c0014041822a 0x4a2063c021014a) (w 0x15c11a410b8166 0x23c0ac411582f6 0x2c405981290296 0x23e01080c70a52))))))) (q (q (q (q (q (q (w 0x23c08580d50005 0x23e06380b10042 0x1f5a058c9f10305 0x52c4d485891732) (w 0x7b41e940c78682 0x150c0b085a7008a 0x4a413d84a30636 0x188c33480c70422)) (q (w 0x4542f18895137a 0x11605880a50266 0x89c49280650251 0x15c02e821300a2) (w 0x12b436b4051814a 0x1e94028864d02f6 0x4cc0228a6f0f52 0x9ec10840458162))) (q (q (w 0x144c05f8acf0682 0x1d0460482670e62 0x114396873d0e6a 0x7f2022c03d0a52) (w 0x136c07983ab097a 0xa6c174850109b2 0xf8430b8a190cd2 0x178444a8b8d0252)) (q (w 0x10440f7822704f6 0x6cc1098233022a 0x1ee43f58813106a 0x21543a4804310be) (w 0x294099803d008a 0x23c01080b109ba 0xc245418016807b 0xb145d0801d0536)))) (q (q (q (w 0x10e64f80031876 0x860108133007a 0x19bc32e84ad009d 0xe0c05c80f308a6) (w 0xd6c2c384930822 0x9440df8bf9006a 0x23c01085630146 0x89c05840218576)) (q (w 0x83c0ff81b507e6 0xdc01080a50222 0x36c12a40218042 0x840418234806b) (w 0xf40e980b0807b 0x8406d8035020e 0xf612282a4806b 0x2cc1a0831703c5))) (q (q (w 0x91a022c29b04d2 0xc24022804f818a 0xc61d82c5193e 0x5d201ac021006a) (w 0x640c5804582b6 0x6601080350322 0x6b40cf812b04e5 0x84014803702ea)) (q (w 0x3c0d240198032 0x2b40348bae801f 0x86079861d17ee 0xd6112821f0241) (w 0x1ed2021c1330085 0x9c3f54051817a 0x1760cf8002804f 0x3cc5828309026d))))) (q (q (q (q (w 0x2e8464f8c3b058a 0x1a600b80e517fa 0x20e02e81230165 0x23e0418153025d) (w 0x9c4096801d00d1 0x77c05a81c90272 0x174032808f0226 0x33a034c0830032)) (q (w 0x4b40708199147e 0x7240e5803504e2 0x69c0aa81130272 0x4bc03481910096) (w 0x17404180b500ca 0x3ec55040358032 0xd202ec019023e 0x10e00c81df0086))) (q (q (w 0xd4021805d034d 0x8ac6718678806b 0xd41428127040a 0x79455040358032) (w 0xd400c80af016a 0x10c0ef82488087 0x41c55040438032 0xd400c8043018a)) (q (w 0x9ac48680c08033 0x90201ac28718b6 0x441d40438d42 0x3a40198149108a) (w 0x22cc5f481f503e6 0xc2407b88791362 0x600c8287038e 0xce1268b2303a9)))) (q (q (q (w 0x1761278b2304c9 0x18c62d803313e5 0x1743ae4033850e 0x18e1438c5b0066) (w 0x1960e382030ead 0x53a034c1ab1609 0x1cc42140838bfe 0x23e1e8820680e7)) (q (w 0x772052c0290fb9 0x2b600c818b00e2 0x29d2057c1b90131 0x2b40ee81bb00e2) (w 0x2840c540b18032 0x1f9a050c071031e 0x2ea400780b5828e 0x3e0c8818b0d96))) (q (q (w 0x6a409f8bcf0021 0x644137818b00f2 0x121c1c981bc8023 0x88408740b98032) (w 0x2ae205ec487008e 0x5bc12f8b8300da 0x24a415d82230822 0x3dc311862b132a)) (q (w 0xe1400c80bd059e 0x5f205ec00d012a 0x198443980210f02 0x6f40f7837b08f2) (w 0x6424380390a9a 0x86a010c017075e 0x1d1417a87b5155a 0xb3c200822302de)))))) (q (q (q (q (q (w 0xecc0108095070a 0x6405e801708c6 0x21c5504021812a 0x5ba043c48702d6) (w 0x83a05ec73b04be 0x2e54459822f0266 0xa1c08880bd00da 0x1b429040bd8032)) (q (w 0xbfc1d6825303ce 0x44400c8287017a 0x2084054885a817b 0x1d1417a883f0e06) (w 0x25405280bd001a 0x612052c1110032 0x30440bd80dd0266 0x6403681110032))) (q (q (w 0x21c05240a98222 0x4c10540218042 0x8bc12682c3137a 0x216448c85e3038a) (w 0x13ec0368c111806 0x1782009c019050e 0x1f5c3f580f90462 0x2961d780390f42)) (q (w 0xa1c43482310f69 0x1b460889b10bc2 0x3fc07b40bd8032 0x2f440787a51026) (w 0xebc01c8019014a 0x1f8c0698026814b 0x4f460540278de6 0x1b409e8162817b)))) (q (q (q (w 0x3060108c3a817f 0xb1400c80bf0301 0x2e8401080c1101a 0x7bc0e640bf8042) (w 0xa1c07b826d05fe 0x225430386230032 0x64054806d0bc6 0xdc05f40c18222)) (q (w 0x5ac55040218042 0x84167803b8076 0xe1400e80bf8096 0x4140508200818f) (w 0x33e00c81a5027e 0x1ab417380c30b09 0xa9c33089550c3a 0x12542438b6b06f6))) (q (q (w 0x1f7409b80688187 0x9c06180cf0fd6 0x5c5ab83850fd6 0x6401087dd018e) (w 0x62a013c7a10de6 0x2fa034c0b502ee 0x8408682f705fe 0xb3a05fc0270116)) (q (w 0xbdc08282ff034a 0x9642438a4d030a 0x22c0108091017e 0x9e0138037004e) (w 0x4d40a680571235 0x1ee205fc019031e 0xeac45181430ab6 0xc6c56788a1089a))))) (q (q (q (q (w 0xa1c660841102de 0x18a44de8623119a 0x30e07b862b1252 0x20ec421889b0a5d) (w 0x31e00c87ab1662 0xec06380c30445 0x12c07b86270a52 0x9c0108019001a)) (q (w 0xf4434403b870a 0x30c3da87030382 0x6420083af0446 0x64043840104c2) (w 0x5c1c28529004e 0xf600e803b8076 0x1eac05ec0e70179 0x2f43d240c38dfa))) (q (q (w 0x3184061816f0dee 0xf400b80cf0766 0x8400c803b070a 0xa6c5fd403b804e) (w 0xf604b8c610302 0x64086823f1305 0x246043808b0122 0x21c048802900e5)) (q (w 0xec01380210032 0x3a013c03b006e 0x8401381a5020a 0x127c4fd400f8076) (w 0x6c35b83850fd6 0x1e843f187dd01c6 0x44400387310de6 0x3c00c83af07e6)))) (q (q (q (w 0x4a40b381ce8043 0xf4404d853e804f 0x10fc013859f00ee 0x7e294801f09a2) (w 0x241728bf10e81 0x12e45c7848f17d6 0xa6c49f801909ba 0x23c059400982a2)) (q (w 0x222c00f8009004f 0xa1c25486230c4e 0x64003800d0042 0x3c1f98111070a) (w 0x10140118406800f 0x1bcc0ae87dc8013 0x8600b801f8e62 0x13ac12183910379))) (q (q (w 0xfcc0888019090e 0xb9c25589ca8047 0x24a423b805109ae 0x18ac49f89551116) (w 0xee00b86230c4e 0x2ab4114816517b1 0x1ed4381886910b6 0x100401d80f70e8a)) (q (w 0x1461d98463002e 0x8e24380270045 0x64010838500a1 0x3c01183f30222) (w 0xb743f54007800e 0x1bcc3d087e70fc6 0x9e003801c8043 0x1ed43d581d70f71))))))))) (q (q (q (q (q (q (q (w 0xebc00c87ad0dde 0x118c00b801f007a 0x44401380070032 0x1e04a800f07e6) (w 0x7e00780231875 0x7400b803d0031 0x1c00a8023003e 0x7e00783f30222)) (q (w 0x235c065807d1a01 0x5c3ee8177093e 0x1c00c80210fce 0x1bcc1f98111070a) (w 0x3c00f87e30fd6 0x15c1f840219876 0x2fd40f488791292 0x2bc38e4027850e))) (q (q (w 0x135c47f882d0982 0x9c24f84db151e 0x6407b862b1252 0x1bfc0fa80aa804f) (w 0xaec31380270e0e 0x1c00c800d01ee 0xfcc0888385003e 0x16a013c00f0042)) (q (w 0x21a405780750c2a 0x12a407b8a0f10b6 0x841c280e70076 0x7c20083b3000e) (w 0x44401380170032 0x1bfa01dc00f07e6 0xec3838703151e 0xe1400f80190766)))) (q (q (q (w 0x8400783f30222 0x4440038015004e 0x692007c00f07e6 0x3c0c880070132) (w 0x265c25b8a5e800f 0x5602f8446801f 0x7e31183010065 0x2af2010c493151d)) (q (w 0x225449f8027805a 0xb607983af0032 0x182430b85bf004d 0x3cc1d780190c0a) (w 0x112425682ee804f 0x6402380dd0067 0x3cc24989508077 0x2d3c3eb803b002e))) (q (q (w 0x1e841d780390032 0x1f9c3f587db0046 0x26c1f3403b8fba 0x138405c8aa1007e) (w 0x4a01ec4870442 0x3cc0528baf0612 0x5c01183af0072 0x24cc12e4013807a)) (q (w 0x1ea43c0896714de 0x1d3c3d687ab0f4a 0xebc01c80190026 0x4e01e80230076) (w 0x1ed415080f30149 0x8c01e80170026 0x3a009c3af0072 0xcc06e848b091e))))) (q (q (q (q (w 0x1f5c0d581a106f6 0x35c368400f969e 0x1a5c06e88e30062 0x140434288890036) (w 0x3c02480d909ba 0x1f8c0fa8513000e 0x2b5a007c019075e 0x19843398b410956)) (q (w 0x5c07984930036 0x1fac3f187db001e 0x641d787a10fba 0x300c409400f8026) (w 0x2fa4173403397ea 0x26c4311806d127e 0xa1c019830901ee 0x1fc11e80248067))) (q (q (w 0x15c28280d706f6 0x194c4dc86850dca 0x6442f8bf50036 0x9200dc3af000e) (w 0x153c14d80d7099e 0x15c49f82e705ca 0x3dc60289b10c46 0x12426e801b0612)) (q (w 0x6414380070066 0x83455981ea8037 0x20d4409806d0822 0xa1c42a877d1086) (w 0x200c03680008067 0x12c40f540018032 0xa1c43c88b317d2 0x3dc31489bd0082)))) (q (q (q (w 0x18408d80828077 0xc6c12780010076 0x31c4de8065006a 0x188c3138629119a) (w 0xa1c019830901ee 0x15c05340018032 0xdec28a82b7013a 0x28642df85050a02)) (q (w 0x20d448686050c12 0xfcc42f877d17ea 0x15c10a854e8067 0x233462d826b0df2) (w 0xcc18480f70c46 0x13742fa83cb045e 0xfa400080490062 0x1c00d80dd01d2))) (q (q (w 0x3c14380130a52 0x9c00f40018032 0x210c4dc8947005a 0x215442f877d17ea) (w 0x6e0798019050e 0x20ec41684b115ad 0x22540168929157a 0x3dc4d886230c56)) (q (w 0x5c079801b0612 0xa1c00985290002 0x6ba000c019001e 0xa1c3d28a6f041a) (w 0x246200dc7ad0e9e 0xa1c0c989b10086 0x4ec260861e803f 0x10ec03b870f0ab2)))))) (q (q (q (q (q (w 0x1c01284c509ce 0x9e12b838a804b 0x7641bd897f0112 0x2ec20384b10282) (w 0xc44187840b02f2 0x259c547843d071a 0x18406b8025002e 0x7c02b80671492)) (q (w 0x641438529075e 0x144c3d587ad0e9e 0x7dc06f401f8f72 0x1a140a281410a02) (w 0x45c00c819311d2 0x7e40044025800e 0x17d4117802500ae 0x1241f4803109ba))) (q (q (w 0x1d3c003801908de 0x2606e87b10f5a 0x1adc56b84bd0211 0xdec01340258ce6) (w 0x46c203808903b2 0x64c4f9805700c2 0x106c20b80250c5a 0x10f4188830f0816)) (q (w 0x259c07580f1151e 0x6c00f8009002e 0x1ea43d887b90a26 0x43a787ad0f56) (w 0x14a41d7800f050e 0x212000c0130032 0x1d2407b81f50a26 0x1cc439682670e82)))) (q (q (q (w 0x600c80130002 0x86c258802d0099 0x216c55680170126 0x107c418883f0542) (w 0x1d1400687b510d2 0x4c0008019075e 0x1f6c0d58ab88003 0x1b41f980c10fba)) (q (w 0x178c49781110032 0x2605488950cd2 0x1cea007c029107d 0x21c00780090052) (w 0x144c5c540018002 0x148c27140098fce 0x2fe410b837b04c6 0x8b40ed835b16ba))) (q (q (w 0x12c00c84870046 0x3e00080a301e6 0x8ec439814102fd 0x137c28081b10d0a) (w 0xc0c18586130cf6 0x4242258b408027 0x1814445894f0412 0x182c136841b082e)) (q (w 0x170c1d7801304fe 0x124c00c81f50a26 0x267c5a0401381e6 0x46c26f84350a02) (w 0xebc30981d90cf6 0x7d42e183030616 0x135200dc0f30032 0x24a45a086350956))))) (q (q (q (q (w 0x3cc34b869f12aa 0xf7423a890c803f 0x7c5cd8555049e 0x19c030801b04fe) (w 0x124c07985130026 0x3c0df8bf90032 0x14a43ab87df0fba 0x411b82510146)) (q (w 0x34405b8130801f 0x76c5f7854d043a 0x8c03d80c9045a 0x6440038019090e) (w 0x7c2009c0010096 0x26f45ce855507ba 0x92c1c086190922 0x226c51482e70b86))) (q (q (w 0x20dc00981bf1662 0x3c0d18309050e 0x158c2c3808d01e6 0x411b82510146) (w 0xbc037400f8032 0xe0c2e0826d121a 0x232435b80f501da 0x7d42898c870b86)) (q (w 0x1d0413382870926 0x1c9c39880390e76 0x641288237001e 0x158c2c3808d075e) (w 0x73a007c0010146 0x332009c00701fa 0x4c0b882f700a6 0x22c13a809b00d6)))) (q (q (q (w 0x40d3800f000e 0x291a007cc3b0003 0xa1c00b829b01e6 0x318400e80030612) (w 0x400c800f193e 0x45d08001058a 0x3c0008036801f 0x3c0008080801f)) (q (w 0x102c20e8aa08003 0x18ac4068929160a 0x291c07b816f01ba 0x5c1848493050e) (w 0x741628c9f18c2 0xa6c02a801917fa 0x21c0008c3b0006 0xac0508674801f))) (q (q (w 0x114008400b8016 0x6a402280b08023 0x6440ab804b0132 0x21c0008007001e) (w 0x1d845f68c5c801f 0x1c44d381e90612 0x145368189016a 0x6ec00c8103001a)) (q (w 0x16003800103c2 0x57c02b84111139 0x2840c586670ec2 0x1c0f081bb0032) (w 0x74c28d4013802e 0x1db200dc0c50166 0x6c009c0a10026 0x140058069050e))))))) (q (q (q (q (q (w 0x640dd80af03c2 0x160078001000e 0x1fac3eb81f50011 0x65a004c7a10fc6) (w 0x864161805d078e 0x66c135831b175e 0x26f41b180f700ca 0x13b431685c1132a)) (q (w 0x120433986690cda 0x240728a0f08e6 0x25ac44d809e8037 0x1b942608014803b) (w 0x2fd44098725106a 0x24a45cc880a802b 0x3bc31585130982 0x233418480f7159e))) (q (q (w 0x1304629401f8afa 0x7c3d2870f0f62 0x542be88cd0336 0x1c0fd800d003a) (w 0x240728a0f0002 0x1ec200ec019001e 0x12046618513003e 0x14a400a84930036)) (q (w 0x9f400480e5141e 0x1400c801d002e 0x6dc04c4009801e 0x2418a4015800e) (w 0x283c072801d002e 0x540078019000a 0x124c2e140058002 0x3740fa85130612)))) (q (q (q (w 0x1a2403481950016 0x9bc0ba866712be 0x1e4324818d0316 0x1c00c81bb03c2) (w 0x462004c00f0002 0x1b4428984210b12 0x1f743f187eb0fce 0x2fa00dc019141e)) (q (w 0x26c0b481d3020e 0x40c02480310bea 0x1704031401d800e 0x16433982190602) (w 0x111c26c816d0232 0x2fd439286e50abe 0x7e3dc88550efa 0x18b43d889b50db9))) (q (q (w 0x2c1424086730a26 0x8200fc01f0926 0x23fc21086e502e6 0x1a9a00fca0f003e) (w 0x2b3c22782c1030e 0x2cc40e18a8f0472 0x25ac44d86db1076 0x7c41b87ab1086)) (q (w 0x7400b8529075e 0x2450780150036 0x4002800f0032 0x1c8426089dc802f) (w 0x20fc20f86e110d2 0x7400b88310f6a 0x140048a0f0036 0x400a800f0032))))) (q (q (q (w 0x78402780ac800b 0x2600080070376 0x283c61d81250005 0x3c00c80050012) (w 0x1c006800a8007 0xa1c0228012800b 0x3c00c800500d2 0x6440ab80110096)) (q (w 0x1600080070006 0x39444e81050239 0x67450781a915fa 0x28c2b18011000a) (w 0x400c80030322 0x41c4384003801e 0xc0808185018a 0x70002))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1.H1 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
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
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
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
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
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
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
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
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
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
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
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
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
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
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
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
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h59 h61 h67 h95 h96 h97 h109 h123 h126 h128
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u125 := (R u61 Z3124 61)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u124 := (R u128 (R u127 (R u126 Z3291 126) 127) 128)
  have u120 := (R u128 (R u127 (R u126 Z3292 126) 127) 128)
  have u112 := (R u128 (R u127 (R u126 Z3293 126) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4103,(R u1 Z8 1),(R u1 Z8 1)⟩,Z950,Z1997,Z3525⟩,⟨Z342,Z1187,Z2205,Z3789⟩,⟨Z544,Z1395,(R (R Z2616 u55 55) u59 59),Z3935⟩,⟨Z755,Z1754,(R (R Z3093 u59 59) u64 64),Z4017⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4120 u120 120),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1000 82),Z2031,Z3613⟩,⟨Z405,Z1260,Z2247,Z3832⟩,⟨Z595,Z1447,Z2673,(R Z3957 u120 120)⟩,⟨Z786,(R u34 Z1801 34),(R u128 (R u126 Z3219 126) 128),(R Z4035 u96 96)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4138 u112 112),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1064,(R (R Z2112 u97 97) u109 109),Z3649⟩,⟨(R u65 Z446 65),(R u18 Z1297 18),Z2333,Z3881⟩,⟨Z631,Z1500,(R (R Z2752 u119 119) u125 125),Z3975⟩,⟨(R (R Z827 u96 96) u112 112),Z1852,Z3339,Z4054⟩⟩,⟨⟨⟨Z314,(R Z4158 u120 120),Z314,Z314⟩,(R u82 Z1115 82),(R u98 Z2154 98),Z3724⟩,⟨Z517,Z1349,Z2513,(R Z3914 u120 120)⟩,⟨Z690,(R (R Z1629 u31 31) u64 64),Z2946,Z3994⟩,⟨(R u82 Z906 82),(R u34 Z1922 34),Z3463,(R Z4072 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4107,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R Z966 u67 67),(R (R Z2010 u111 111) u119 119),Z3542⟩,⟨(R Z349 u67 67),Z1192,(R (R Z2219 u111 111) u123 123),Z3795⟩,⟨Z551,Z1401,(R (R Z2641 u119 119) u123 123),Z3940⟩,⟨(R (R Z773 u95 95) u111 111),Z1768,(R u63 (R u61 Z3135 61) 63),Z4022⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4125 u109 109),(R u1 Z200 1),(R u1 Z200 1)⟩,(R u82 Z1010 82),Z2044,Z3617⟩,⟨(R u1 Z414 1),Z1268,(R (R Z2275 u112 112) u124 124),Z3849⟩,⟨Z613,(R u61 Z1465 61),Z2700,Z3962⟩,⟨Z791,(R u34 Z1812 34),Z3317,(R Z4040 u109 109)⟩⟩,⟨⟨⟨Z247,Z4143,Z247,Z247⟩,Z1072,(R u34 Z2122 34),Z3680⟩,⟨(R u65 Z452 65),(R u18 Z1306 18),(R u126 Z2374 126),Z3899⟩,⟨Z643,Z1512,(R u126 Z2788 126),(R Z3979 u124 124)⟩,⟨(R u18 (R u1 Z838 1) 18),Z1877,Z3399,Z4058⟩⟩,⟨⟨⟨Z318,(R (R Z4163 u120 120) u124 124),Z318,Z318⟩,(R (R Z1151 u31 31) u55 55),(R u98 Z2161 98),Z3758⟩,⟨Z524,(R (R Z1367 u31 31) u59 59),(R Z2539 u97 97),Z3919⟩,⟨Z713,(R u34 (R u1 Z1666 1) 34),(R (R Z2959 u123 123) u125 125),(R Z3998 u109 109)⟩,⟨(R u82 Z912 82),(R u98 Z1938 98),Z3488,(R Z4076 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u97 97),Z4111,(R (R (R (R u65 Z34 65) u66 66) u67 67) u97 97),(R (R (R (R u65 Z34 65) u66 66) u67 67) u97 97)⟩,(R u18 Z971 18),Z2019,Z3560⟩,⟨Z377,Z1202,Z2226,Z3816⟩,⟨(R Z560 u67 67),Z1412,Z2647,Z3945⟩,⟨Z777,Z1778,(R u63 (R u61 Z3139 61) 63),Z4026⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R Z4129 u109 109) u120 120),(R u1 Z207 1),(R u1 Z207 1)⟩,Z1025,Z2068,Z3632⟩,⟨(R u1 Z423 1),Z1277,(R u61 Z2286 61),Z3861⟩,⟨Z617,Z1479,(R u61 Z2720 61),(R Z3966 u96 96)⟩,⟨Z795,(R u98 Z1828 98),Z3324,Z4044⟩⟩,⟨⟨⟨Z289,Z4147,Z289,Z289⟩,(R u18 Z1087 18),(R u34 Z2132 34),Z3688⟩,⟨Z486,(R u82 Z1322 82),Z2448,(R Z3903 u96 96)⟩,⟨Z650,(R u126 Z1533 126),(R (R Z2881 u55 55) u64 64),Z3984⟩,⟨(R u82 (R u65 Z864 65) 82),Z1894,Z3432,Z4062⟩⟩,⟨⟨Z328,(R Z1176 u95 95),Z2172,Z3763⟩,⟨Z530,Z1381,(R u34 (R u18 Z2561 18) 34),Z3924⟩,⟨Z721,(R u34 (R Z1729 u2 2) 34),Z2965,Z4007⟩,⟨Z922,Z1955,Z3495,(R Z4083 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4116,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z985 18),Z2027,Z3577⟩,⟨Z401,(R (R Z1234 u96 96) u120 120),Z2233,Z3828⟩,⟨Z571,(R (R Z1442 u96 96) u124 124),Z2664,(R Z3951 u109 109)⟩,⟨Z782,(R (R Z1795 u67 67) u97 97),(R u128 (R u126 Z3215 126) 128),(R Z4030 u120 120)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4134 u112 112),(R u65 Z226 65),(R u65 Z226 65)⟩,Z1057,Z2093,Z3641⟩,⟨(R u65 Z437 65),Z1286,(R Z2298 u47 47),Z3866⟩,⟨Z621,(R (R Z1496 u95 95) u125 125),Z2745,(R Z3971 u109 109)⟩,⟨Z805,(R u98 Z1838 98),Z3328,(R Z4048 u124 124)⟩⟩,⟨⟨⟨Z303,Z4153,Z303,Z303⟩,(R u82 Z1107 82),(R u98 Z2145 98),Z3716⟩,⟨(R Z510 u66 66),(R u82 Z1329 82),(R (R Z2459 u47 47) u64 64),(R Z3908 u109 109)⟩,⟨(R Z666 u109 109),(R u126 Z1545 126),(R u61 Z2917 61),(R Z3988 u96 96)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1911 34),Z3445,(R Z4068 u96 96)⟩⟩,⟨⟨Z335,(R (R Z1181 u95 95) u119 119),(R (R Z2195 u47 47) u59 59),Z3773⟩,⟨Z536,(R Z1391 u123 123),(R u98 (R u82 Z2587 82) 98),Z3929⟩,⟨(R (R Z747 u31 31) u47 47),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u126 Z2998 126),Z4011⟩,⟨Z938,(R (R Z1983 u47 47) u55 55),Z3505,Z4093⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4104 u109 109),(R u1 Z9 1),(R u1 Z9 1)⟩,Z952,(R (R Z2005 u111 111) u119 119),Z3536⟩,⟨Z346,Z1189,Z2211,Z3791⟩,⟨Z545,Z1398,(R (R Z2619 u55 55) u59 59),(R Z3936 u120 120)⟩,⟨Z761,Z1763,(R (R Z3094 u59 59) u64 64),Z4018⟩⟩,⟨⟨⟨Z184,Z4121,Z184,Z184⟩,(R u82 Z1007 82),Z2033,Z3614⟩,⟨Z406,Z1262,Z2253,Z3842⟩,⟨Z604,(R u61 Z1454 61),Z2683,Z3958⟩,⟨Z787,(R u34 Z1802 34),(R u126 Z3220 126),Z4036⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z4139 u112 112) u124 124),(R u65 Z237 65),(R u65 Z237 65)⟩,Z1065,(R (R Z2115 u97 97) u109 109),Z3661⟩,⟨(R u65 Z447 65),(R u18 Z1299 18),Z2338,Z3895⟩,⟨Z632,Z1501,Z2753,Z3976⟩,⟨(R (R Z829 u96 96) u112 112),Z1854,Z3341,(R Z4055 u109 109)⟩⟩,⟨⟨⟨Z315,Z4159,Z315,Z315⟩,(R u82 Z1120 82),(R u98 Z2157 98),Z3726⟩,⟨Z518,(R (R Z1363 u31 31) u59 59),Z2525,Z3915⟩,⟨Z694,(R (R Z1630 u31 31) u64 64),Z2947,Z3995⟩,⟨(R u82 Z907 82),(R u98 Z1932 98),Z3464,(R Z4073 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4108,(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z967 u67 67),Z2011,Z3543⟩,⟨(R Z352 u67 67),Z1197,(R (R Z2221 u111 111) u123 123),Z3800⟩,⟨Z554,Z1403,(R (R Z2642 u119 119) u123 123),Z3942⟩,⟨(R (R Z774 u95 95) u111 111),Z1769,(R u63 (R u61 Z3136 61) 63),Z4023⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4126 u109 109),(R u1 Z201 1),(R u1 Z201 1)⟩,(R u82 Z1011 82),(R (R Z2063 u112 112) u120 120),Z3618⟩,⟨(R u1 Z417 1),Z1271,(R u61 Z2282 61),Z3854⟩,⟨Z614,(R u61 Z1466 61),(R u61 Z2705 61),Z3963⟩,⟨Z792,(R u34 Z1813 34),Z3318,(R Z4041 u112 112)⟩⟩,⟨⟨⟨Z275,Z4144,Z275,Z275⟩,Z1076,(R u34 Z2125 34),Z3683⟩,⟨Z455,(R u18 Z1308 18),(R u126 Z2375 126),Z3900⟩,⟨Z645,Z1514,(R Z2802 u120 120),Z3981⟩,⟨(R u18 (R u1 Z840 1) 18),Z1881,Z3418,Z4059⟩⟩,⟨⟨⟨Z319,(R Z4165 u124 124),Z319,Z319⟩,(R (R Z1153 u31 31) u55 55),(R u98 Z2163 98),Z3760⟩,⟨Z525,Z1369,(R u34 (R u18 Z2551 18) 34),Z3921⟩,⟨Z715,(R u34 (R u1 Z1668 1) 34),(R (R Z2960 u123 123) u125 125),(R Z3999 u112 112)⟩,⟨(R u82 Z914 82),(R u98 Z1942 98),Z3489,(R (R Z4077 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z4112 u124 124),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u18 Z972 18),Z2020,Z3561⟩,⟨Z378,Z1211,Z2229,Z3817⟩,⟨(R Z562 u67 67),Z1413,Z2652,(R Z3946 u96 96)⟩,⟨Z778,Z1780,(R u63 (R u61 Z3140 61) 63),Z4027⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4130 u109 109),(R u1 Z211 1),(R u1 Z211 1)⟩,Z1048,Z2076,Z3633⟩,⟨(R u1 Z424 1),Z1280,(R u61 Z2293 61),Z3862⟩,⟨Z618,Z1481,Z2732,Z3967⟩,⟨Z796,(R u98 Z1829 98),Z3325,Z4045⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4148,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u18 Z1088 18),(R u34 Z2134 34),Z3689⟩,⟨Z497,(R u82 Z1323 82),Z2453,Z3904⟩,⟨Z652,Z1534,(R (R Z2883 u55 55) u64 64),Z3985⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z1900 u97 97) u109 109),Z3434,(R Z4063 u124 124)⟩⟩,⟨⟨Z329,(R (R Z1177 u95 95) u119 119),(R (R Z2191 u47 47) u59 59),Z3764⟩,⟨Z531,(R Z1388 u95 95),(R u98 (R u82 Z2577 82) 98),(R Z3925 u96 96)⟩,⟨Z722,(R u98 Z1735 98),Z2968,Z4008⟩,⟨Z934,Z1958,Z3496,(R Z4085 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4117,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z997 82),Z2028,Z3578⟩,⟨Z402,Z1235,Z2235,Z3829⟩,⟨Z572,(R (R Z1443 u96 96) u124 124),Z2665,(R Z3952 u112 112)⟩,⟨Z783,(R (R Z1796 u67 67) u97 97),(R u128 (R u126 Z3216 126) 128),Z4031⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4135 u112 112),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1058,Z2094,Z3642⟩,⟨(R u65 Z440 65),Z1288,Z2329,Z3868⟩,⟨Z622,(R (R Z1497 u95 95) u125 125),(R (R Z2747 u119 119) u125 125),(R Z3972 u112 112)⟩,⟨Z808,(R u98 Z1839 98),Z3333,(R Z4050 u96 96)⟩⟩,⟨⟨⟨Z308,(R Z4154 u120 120),Z308,Z308⟩,(R u82 Z1108 82),(R u98 Z2148 98),Z3719⟩,⟨(R Z511 u66 66),(R u82 Z1331 82),(R (R Z2460 u47 47) u64 64),(R Z3909 u112 112)⟩,⟨Z671,(R u126 Z1546 126),(R u61 Z2918 61),Z3989⟩,⟨(R u82 Z901 82),(R u34 Z1916 34),Z3452,(R (R Z4069 u96 96) u109 109)⟩⟩,⟨⟨Z336,Z1182,(R (R Z2196 u47 47) u59 59),Z3774⟩,⟨Z539,(R (R Z1392 u95 95) u123 123),Z2594,(R Z3930 u109 109)⟩,⟨(R (R Z748 u31 31) u47 47),Z1746,(R Z3015 u124 124),Z4012⟩,⟨Z940,(R (R Z1984 u47 47) u55 55),Z3517,(R Z4095 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z4105 u112 112),(R u1 Z14 1),(R u1 Z14 1)⟩,Z961,(R (R Z2008 u111 111) u119 119),Z3539⟩,⟨(R Z347 u67 67),Z1190,(R (R Z2217 u111 111) u123 123),Z3792⟩,⟨Z548,Z1399,(R (R Z2620 u55 55) u59 59),Z3937⟩,⟨(R Z771 u95 95),Z1764,(R (R Z3096 u59 59) u64 64),(R Z4019 u96 96)⟩⟩,⟨⟨⟨Z185,(R Z4122 u124 124),Z185,Z185⟩,(R u82 Z1008 82),Z2034,Z3615⟩,⟨(R u1 Z408 1),Z1265,Z2258,Z3847⟩,⟨Z610,(R u61 Z1456 61),(R (R Z2695 u120 120) u124 124),(R Z3959 u124 124)⟩,⟨Z789,(R u34 Z1810 34),(R u126 Z3221 126),Z4038⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4141,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1069,Z2117,Z3665⟩,⟨(R u65 Z449 65),(R u18 Z1302 18),Z2342,Z3896⟩,⟨Z633,Z1502,(R Z2778 u62 62),(R Z3977 u120 120)⟩,⟨(R u18 (R u1 Z833 1) 18),Z1866,Z3384,(R Z4056 u112 112)⟩⟩,⟨⟨⟨Z316,(R Z4160 u124 124),Z316,Z316⟩,Z1129,(R u98 Z2158 98),Z3741⟩,⟨Z519,(R (R Z1364 u31 31) u59 59),(R Z2537 u97 97),(R Z3916 u124 124)⟩,⟨Z695,(R (R Z1631 u31 31) u64 64),Z2948,Z3996⟩,⟨(R u82 Z909 82),(R u98 Z1936 98),Z3465,(R Z4074 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4109,(R u65 Z29 65),(R u65 Z29 65)⟩,(R Z969 u67 67),Z2014,Z3553⟩,⟨Z353,Z1199,(R (R Z2222 u111 111) u123 123),Z3810⟩,⟨Z557,Z1404,(R (R Z2645 u119 119) u123 123),Z3943⟩,⟨(R (R Z775 u95 95) u111 111),Z1770,(R u63 (R u61 Z3137 61) 63),(R Z4024 u109 109)⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4127 u109 109),(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1012 82),Z2064,Z3619⟩,⟨(R u1 Z420 1),Z1273,(R u61 Z2284 61),Z3858⟩,⟨Z615,(R u61 Z1467 61),(R u61 Z2708 61),Z3964⟩,⟨Z793,(R u98 Z1826 98),Z3319,Z4042⟩⟩,⟨⟨⟨Z287,(R Z4145 u120 120),Z287,Z287⟩,(R u18 Z1081 18),(R u34 Z2128 34),Z3684⟩,⟨Z459,(R u82 Z1316 82),(R (R Z2377 u109 109) u112 112),Z3901⟩,⟨Z646,(R Z1525 u62 62),Z2878,Z3982⟩,⟨(R u82 (R u65 Z859 65) 82),Z1882,Z3424,Z4060⟩⟩,⟨⟨Z320,(R (R Z1154 u31 31) u55 55),Z2166,Z3761⟩,⟨Z528,Z1370,(R u34 (R u18 Z2557 18) 34),Z3922⟩,⟨Z719,(R u34 (R u1 Z1669 1) 34),(R (R Z2961 u123 123) u125 125),(R Z4000 u112 112)⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1943 98),Z3491,Z4079⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R Z4114 u109 109),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u18 Z981 18),Z2021,Z3572⟩,⟨Z384,Z1214,Z2230,Z3823⟩,⟨(R Z564 u67 67),Z1423,Z2653,Z3949⟩,⟨Z780,Z1789,(R (R u61 Z3149 61) u62 62),Z4028⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z4131 u109 109) u124 124),(R u1 Z213 1),(R u1 Z213 1)⟩,Z1051,Z2077,Z3635⟩,⟨(R u1 Z426 1),Z1282,(R u61 Z2295 61),Z3863⟩,⟨Z619,Z1490,Z2733,Z3969⟩,⟨Z797,(R u98 Z1836 98),Z3326,(R Z4046 u120 120)⟩⟩,⟨⟨⟨(R Z298 u66 66),(R Z4149 u124 124),(R Z298 u66 66),(R Z298 u66 66)⟩,(R u18 Z1089 18),(R u34 Z2135 34),Z3691⟩,⟨Z498,(R u82 Z1325 82),(R (R Z2456 u47 47) u64 64),Z3906⟩,⟨Z656,(R u126 Z1535 126),(R (R Z2884 u55 55) u64 64),Z3986⟩,⟨(R u18 Z891 18),(R (R Z1903 u97 97) u109 109),Z3437,(R Z4065 u96 96)⟩⟩,⟨⟨Z330,(R (R Z1179 u95 95) u119 119),(R Z2192 u47 47),Z3765⟩,⟨Z532,(R (R Z1389 u95 95) u123 123),(R u98 (R u82 Z2583 82) 98),Z3926⟩,⟨Z723,(R u98 Z1736 98),(R Z2990 u62 62),(R Z4009 u120 120)⟩,⟨Z935,(R (R Z1979 u47 47) u55 55),Z3498,Z4087⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4118,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z998 82),Z2029,Z3579⟩,⟨Z403,Z1247,Z2240,Z3830⟩,⟨Z588,(R (R Z1445 u96 96) u124 124),Z2670,Z3955⟩,⟨Z784,Z1799,(R u128 (R u126 Z3217 126) 128),(R Z4032 u124 124)⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4136 u112 112),(R u65 Z231 65),(R u65 Z231 65)⟩,Z1059,Z2100,Z3644⟩,⟨(R u65 Z441 65),(R u18 Z1290 18),Z2330,Z3872⟩,⟨Z628,(R Z1498 u125 125),(R (R Z2748 u119 119) u125 125),Z3973⟩,⟨Z814,(R u98 Z1841 98),Z3335,Z4051⟩⟩,⟨⟨⟨Z309,Z4155,Z309,Z309⟩,(R u82 Z1109 82),(R u98 Z2151 98),Z3721⟩,⟨Z512,(R u82 Z1332 82),Z2488,Z3912⟩,⟨Z678,Z1617,(R u61 Z2919 61),Z3991⟩,⟨(R u82 Z902 82),(R u34 Z1917 34),Z3460,(R (R Z4070 u96 96) u112 112)⟩⟩,⟨⟨Z340,Z1184,Z2198,Z3784⟩,⟨Z541,(R (R Z1393 u95 95) u123 123),Z2604,(R Z3931 u112 112)⟩,⟨(R (R Z749 u31 31) u47 47),Z1751,Z3091,(R Z4013 u124 124)⟩,⟨Z941,Z1985,Z3521,Z4097⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4106,(R u1 Z16 1),(R u1 Z16 1)⟩,(R Z964 u67 67),(R (R Z2009 u111 111) u119 119),Z3540⟩,⟨(R Z348 u67 67),Z1191,(R Z2218 u111 111),Z3794⟩,⟨Z550,Z1400,Z2636,(R Z3938 u124 124)⟩,⟨(R Z772 u111 111),Z1765,(R Z3097 u64 64),Z4020⟩⟩,⟨⟨⟨Z194,(R (R Z4124 u109 109) u112 112),Z194,Z194⟩,(R u82 Z1009 82),Z2041,Z3616⟩,⟨(R u1 Z411 1),Z1267,(R (R Z2270 u112 112) u124 124),Z3848⟩,⟨Z612,(R u61 Z1457 61),(R (R Z2699 u120 120) u124 124),Z3961⟩,⟨Z790,(R u34 Z1811 34),(R u126 (R Z3228 u125 125) 126),Z4039⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4142,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1070,(R u34 Z2119 34),Z3670⟩,⟨(R u65 Z450 65),(R u18 Z1303 18),Z2344,Z3897⟩,⟨Z634,Z1503,(R u126 Z2787 126),Z3978⟩,⟨(R u18 (R u1 Z836 1) 18),Z1867,Z3395,Z4057⟩⟩,⟨⟨⟨Z317,(R Z4162 u120 120),Z317,Z317⟩,Z1135,(R u98 Z2160 98),Z3756⟩,⟨Z522,(R (R Z1366 u31 31) u59 59),(R Z2538 u97 97),Z3918⟩,⟨Z709,(R u34 (R u1 Z1663 1) 34),Z2958,(R Z3997 u109 109)⟩,⟨(R u82 Z910 82),(R u98 Z1937 98),Z3467,(R (R Z4075 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4110 u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,Z970,Z2016,Z3559⟩,⟨Z362,Z1200,Z2223,Z3813⟩,⟨(R Z559 u67 67),Z1407,(R (R Z2646 u119 119) u123 123),Z3944⟩,⟨(R (R Z776 u95 95) u111 111),Z1777,(R u63 (R u61 Z3138 61) 63),(R Z4025 u112 112)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4128 u109 109),(R u1 Z206 1),(R u1 Z206 1)⟩,Z1023,Z2065,Z3620⟩,⟨(R u1 Z421 1),Z1274,Z2285,Z3860⟩,⟨Z616,Z1478,(R u61 Z2709 61),Z3965⟩,⟨Z794,(R u98 Z1827 98),Z3321,Z4043⟩⟩,⟨⟨⟨Z288,(R Z4146 u120 120),Z288,Z288⟩,(R u18 Z1083 18),(R u34 Z2131 34),Z3686⟩,⟨(R Z484 u2 2),(R u82 Z1319 82),Z2446,Z3902⟩,⟨Z647,Z1532,(R (R Z2880 u55 55) u64 64),Z3983⟩,⟨(R u82 (R u65 Z862 65) 82),Z1888,Z3427,(R Z4061 u120 120)⟩⟩,⟨⟨Z322,(R (R Z1155 u31 31) u55 55),Z2170,Z3762⟩,⟨Z529,Z1375,(R u34 (R u18 Z2560 18) 34),Z3923⟩,⟨Z720,(R u34 Z1723 34),(R (R Z2964 u123 123) u125 125),Z4006⟩,⟨Z917,(R u98 Z1948 98),Z3493,Z4081⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z4115 u112 112),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z983 18),Z2025,Z3575⟩,⟨Z400,(R (R Z1230 u96 96) u120 120),Z2231,Z3826⟩,⟨Z565,Z1428,Z2655,Z3950⟩,⟨Z781,(R (R Z1794 u67 67) u97 97),(R u128 (R u126 Z3214 126) 128),Z4029⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4133 u112 112),(R u65 Z225 65),(R u65 Z225 65)⟩,Z1053,Z2089,Z3639⟩,⟨(R u65 Z434 65),Z1285,(R u61 Z2296 61),Z3864⟩,⟨Z620,(R (R Z1495 u95 95) u125 125),Z2736,Z3970⟩,⟨Z804,(R u98 Z1837 98),Z3327,Z4047⟩⟩,⟨⟨⟨Z300,(R Z4150 u124 124),Z300,Z300⟩,(R u18 Z1094 18),(R u34 Z2137 34),Z3706⟩,⟨(R Z509 u66 66),(R u82 Z1328 82),(R (R Z2458 u47 47) u64 64),Z3907⟩,⟨Z658,(R u126 Z1536 126),Z2912,(R Z3987 u96 96)⟩,⟨(R u18 Z894 18),Z1905,Z3439,(R Z4067 u96 96)⟩⟩,⟨⟨Z334,(R (R Z1180 u95 95) u119 119),(R (R Z2193 u47 47) u59 59),Z3769⟩,⟨Z533,(R (R Z1390 u95 95) u123 123),(R u98 (R u82 Z2586 82) 98),Z3928⟩,⟨Z724,(R u98 Z1739 98),(R u126 Z2997 126),(R Z4010 u120 120)⟩,⟨Z936,(R (R Z1982 u47 47) u55 55),Z3500,Z4091⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4119,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z999 82),Z2030,Z3602⟩,⟨Z404,Z1251,Z2242,Z3831⟩,⟨Z590,(R (R Z1446 u96 96) u124 124),Z2671,Z3956⟩,⟨Z785,(R u34 Z1800 34),(R u128 (R u126 Z3218 126) 128),Z4034⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z4137 u112 112) u120 120),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1063,Z2106,Z3647⟩,⟨(R u65 Z443 65),(R u18 Z1293 18),Z2331,Z3875⟩,⟨Z630,(R (R Z1499 u95 95) u125 125),(R (R Z2750 u119 119) u125 125),Z3974⟩,⟨(R (R Z826 u96 96) u112 112),Z1850,Z3337,Z4053⟩⟩,⟨⟨⟨Z310,(R Z4156 u124 124),Z310,Z310⟩,(R u82 Z1113 82),(R u98 Z2152 98),Z3722⟩,⟨Z513,Z1341,Z2511,Z3913⟩,⟨Z681,(R (R Z1628 u31 31) u64 64),(R u61 Z2931 61),Z3993⟩,⟨(R u82 Z903 82),(R u34 Z1918 34),Z3462,(R Z4071 u96 96)⟩⟩,⟨⟨Z341,Z1186,Z2200,Z3787⟩,⟨Z542,Z1394,(R (R Z2615 u55 55) u59 59),Z3934⟩,⟨(R (R Z750 u31 31) u47 47),Z1752,(R (R Z3092 u59 59) u64 64),(R Z4014 u124 124)⟩,⟨Z948,Z1988,Z3524,(R Z4099 u124 124)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
