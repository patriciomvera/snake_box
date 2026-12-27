import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2573142 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 3350935) (lf 141838208024582) (lf 141838208024582)) (lf 15637749927) (lf 5436416071) (lf 1892455)) (node (node (lf 17043571204107) (lf 3457387) (lf 17043571204107) (lf 17043571204107)) (lf 11745452199) (lf 1695823) (lf 132507057873101)) (node (node (lf 47830836371475) (lf 119856968712216) (lf 47830836371475) (lf 47830836371475)) (lf 12685090997) (lf 6241853525) (lf 136905641320629)) (node (node (lf 51129237069837) (lf 128655746220096) (lf 51129237069837) (lf 51129237069837)) (lf 95509714830349899516968988) (lf 12765570287955625000986) (lf 3260675))) (node (node (node (lf 11208351879) (lf 3424585) (lf 11208351879) (lf 11208351879)) (lf 10994736874783114616842) (lf 14564270217) (lf 62129454243913)) (node (node (lf 113809185431687) (lf 3424627) (lf 113809185431687) (lf 113809185431687)) (lf 62126769446929) (lf 5436465225) (lf 1925295)) (node (node (lf 1253401) (lf 136349911810076) (lf 1253401) (lf 1253401)) (lf 136902151184565) (lf 48934106587159) (lf 13872528070710125199416)) (node (node (lf 10551960982613777367054) (lf 131955757547606) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 9298023808194401632412) (lf 8389369947) (lf 3162391))) (node (node (node (lf 900803498022609030) (lf 3359063) (lf 900803498022609030) (lf 900803498022609030)) (lf 4094009387) (lf 113813212455051) (lf 1117024664621465800)) (node (node (lf 11879456911) (lf 3416479) (lf 11879456911) (lf 11879456911)) (lf 132504104607889) (lf 1080978823360118984) (lf 1085497268139327664)) (node (node (lf 50029859676187) (lf 113261375242286) (lf 50029859676187) (lf 50029859676187)) (lf 32439015923739) (lf 1777753) (lf 68727329235005)) (node (node (lf 12953264273) (lf 136355146301546) (lf 12953264273) (lf 12953264273)) (lf 11806492703664571351088) (lf 139103053717661) (lf 3260709))) (node (node (node (lf 10403045515) (lf 3473761) (lf 10403045515) (lf 10403045515)) (lf 15906349229) (lf 6241787981) (lf 15772442795)) (node (node (lf 14161240211) (lf 113259361976336) (lf 14161240211) (lf 14161240211)) (lf 102266662445202) (lf 133605092925651) (lf 1099011914909499570)) (node (node (lf 102814874558603) (lf 2031736) (lf 102814874558603) (lf 102814874558603)) (lf 35738222026805) (lf 136903762043081) (lf 778303)) (node (lf 96218610196615) (lf 56630687948871) (lf 6375989279) (lf 3277107)))) (node (node (node (node (lf 9799024774) (lf 3473729) (lf 9799024774) (lf 9799024774)) (lf 12416524425) (lf 7047094345) (lf 56631493189671)) (node (node (lf 43432789811215) (lf 3309933) (lf 43432789811215) (lf 43432789811215)) (lf 35737416622125) (lf 12322848423588720623686) (lf 139104396091597)) (node (node (lf 87421443301523) (lf 138548666662936) (lf 87421443301523) (lf 87421443301523)) (lf 16443154581) (lf 7852433429) (lf 139104933028021)) (node (node (lf 10478164998020038606860) (lf 138551351017536) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 139101174472891) (lf 121510733439131) (lf 3350935))) (node (node (node (lf 13356032135) (lf 3359055) (lf 13356032135) (lf 13356032135)) (lf 102815948431499) (lf 50033081294923) (lf 57731273269289)) (node (node (lf 96217938911371) (lf 3277173) (lf 96217938911371) (lf 96217938911371)) (lf 106114751783085) (lf 7583965261) (lf 1080992568866095278)) (node (node (lf 10330573028832560988168) (lf 105563719991326) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 136902151184537) (lf 12617996333166656897046) (lf 136905641238713)) (node (node (lf 10671546511) (lf 126458467762266) (lf 10671546511) (lf 10671546511)) (lf 4362592303) (lf 68725718605853) (lf 3375389))) (node (node (node (lf 1138699) (lf 3539287) (lf 1138699) (lf 1138699)) (lf 3288702989) (lf 129207314800843) (lf 59930565173291)) (node (node (lf 3422740499) (lf 3408255) (lf 3422740499) (lf 3422740499)) (lf 8855301943827497287824) (lf 1728595) (lf 1666395641519816786)) (node (node (lf 32437673615379) (lf 131953073193006) (lf 32437673615379) (lf 32437673615379)) (lf 11584834533905444192282) (lf 5973401625) (lf 14020102025498287898684)) (node (node (lf 105563586494608) (lf 138554572243056) (lf 105563586494608) (lf 105563586494608)) (lf 106115490054320) (lf 1135028616763703452) (lf 3211559))) (node (node (node (lf 13624369291) (lf 3309923) (lf 13624369291) (lf 13624369291)) (lf 26941189349415) (lf 7315496973) (lf 1941613)) (node (node (lf 46732801122323) (lf 128652524994576) (lf 46732801122323) (lf 46732801122323)) (lf 3825639475) (lf 120410953375891) (lf 66528306159701)) (node (node (lf 120407194820755) (lf 117660227125306) (lf 120407194820755) (lf 120407194820755)) (lf 33539064504349) (lf 136903761928345) (lf 1056893)) (node (lf 126455515504774) (lf 118211393167559) (lf 1585337443887579224) (lf 3211577)))) (node (node (node (node (lf 2617368583) (lf 3178821) (lf 2617368583) (lf 2617368583)) (lf 1400875) (lf 14027399367) (lf 1612345298024710182)) (node (node (lf 25840603750407) (lf 3408241) (lf 25840603750407) (lf 25840603750407)) (lf 62126769446959) (lf 14027448523) (lf 1135039063399415980)) (node (node (lf 118207768879239) (lf 102265050841116) (lf 118207768879239) (lf 118207768879239)) (lf 66524816023605) (lf 16443416787) (lf 1135041812513849524)) (node (node (lf 12684861589) (lf 128656685744206) (lf 12684861589) (lf 12684861589)) (lf 139100906021021) (lf 990912328639266970) (lf 3383707))) (node (node (node (lf 40133852274697) (lf 3490127) (lf 40133852274697) (lf 40133852274697)) (lf 129205167022219) (lf 50033081278475) (lf 13282196222757367775272)) (node (node (lf 113811198828687) (lf 3375481) (lf 113811198828687) (lf 113811198828687)) (lf 106114751783057) (lf 7583965201) (lf 62129722499121)) (node (node (lf 10268876937) (lf 126454441230366) (lf 10268876937) (lf 10268876937)) (lf 1116998273120764056) (lf 119311441748119) (lf 136905574121656)) (node (node (lf 10671595665) (lf 136354072559706) (lf 10671595665) (lf 10671595665)) (lf 4228243487) (lf 6241755165) (lf 3408159))) (node (node (node (lf 5033287691) (lf 3473755) (lf 5033287691) (lf 5033287691)) (lf 7315234829) (lf 981897982156300426) (lf 1630362445917274154)) (node (node (lf 5570453523) (lf 3539327) (lf 5570453523) (lf 5570453523)) (lf 63225878454323) (lf 63227623530515) (lf 134706483716307)) (node (node (lf 50031738740763) (lf 1572928) (lf 50031738740763) (lf 50031738740763)) (lf 102816351084699) (lf 66526426865689) (lf 139104127525053)) (node (lf 1482921) (lf 178126521466952) (lf 778327) (lf 3359023))) (node (node (node (lf 15944059559947) (lf 3424615) (lf 15944059559947) (lf 15944059559947)) (lf 11142112670088899674150) (lf 13758980237) (lf 68726792478797)) (node (node (lf 954862087519248530) (lf 138548129792016) (lf 954862087519248530) (lf 954862087519248530)) (lf 3825639445) (lf 981902380739747986) (lf 68727597867093)) (node (node (lf 120409073868947) (lf 131953878499386) (lf 120409073868947) (lf 120409073868947)) (lf 68723839311925) (lf 1117012018962432152) (lf 8658034753)) (node (lf 2751782921) (lf 127008023109831) (lf 1859683) (lf 3440955)))) (node (node (node (node (lf 4765048839) (lf 3293509) (lf 4765048839) (lf 4765048839)) (lf 58827831894059) (lf 14564335817) (lf 15504007335)) (node (node (lf 87420906365067) (lf 3506545) (lf 87420906365067) (lf 87420906365067)) (lf 62125695672337) (lf 13893165199) (lf 1974479)) (node (node (lf 963857191877664914) (lf 119857237147676) (lf 963857191877664914) (lf 963857191877664914)) (lf 66524816023577) (lf 16443482325) (lf 66528306077753)) (node (node (lf 17044242358287) (lf 138552290541646) (lf 17044242358287) (lf 17044242358287)) (lf 139100905971869) (lf 120410617757850) (lf 3244303))) (node (node (node (lf 110511187370119) (lf 3162451) (lf 110511187370119) (lf 110511187370119)) (lf 1053944578930204810) (lf 12175328513094859710474) (lf 136904835915945)) (node (node (lf 9346855575561) (lf 3187075) (lf 9346855575561) (lf 9346855575561)) (lf 132503030833297) (lf 132505178595529) (lf 13577380161132188794928)) (node (node (lf 119309428007049) (lf 138549069316126) (lf 119309428007049) (lf 119309428007049)) (lf 33539064487979) (lf 118761685926038) (lf 1121530463204868280)) (node (node (lf 12953313425) (lf 133056342933606) (lf 12953313425) (lf 12953313425)) (lf 96718788228421268288241712) (lf 121510733455517) (lf 3522847))) (node (node (node (lf 9597722763) (lf 3318163) (lf 9597722763) (lf 9597722763)) (lf 15906218155) (lf 1679437) (lf 15906726059)) (node (node (lf 10403111059) (lf 95667175669776) (lf 10403111059) (lf 10403111059)) (lf 1378164161628233746) (lf 12470404365078758055954) (lf 134156727894226)) (node (node (lf 85232590957988797898440714) (lf 1884262) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 103366643761306) (lf 66526426767385) (lf 139104060407996)) (node (lf 56628003282983) (lf 14228750536) (lf 6376087631) (lf 3522863))) (node (node (node (lf 774704907479523466) (lf 3342697) (lf 774704907479523466) (lf 774704907479523466)) (lf 11142112669538808283150) (lf 15906611405) (lf 13429734148749316948012)) (node (node (lf 47830433718291) (lf 1245208) (lf 47830433718291) (lf 47830433718291)) (lf 12416622771) (lf 1744981) (lf 13724936101522781667380)) (node (node (lf 8043618172539944263826) (lf 113262583201856) (lf 8043618172539944263826) (lf 8043618172539944263826)) (lf 68723570810909) (lf 51133398278171) (lf 3162371)) (node (lf 7046897705) (lf 963883583378350214) (lf 133606435250403) (lf 3244349))))) (node (node (node (node (node (lf 1138823) (lf 3375425) (lf 1138823) (lf 1138823)) (lf 12416589993) (lf 5973286983) (lf 57731273482311)) (node (node (lf 43431850270731) (lf 3506539) (lf 43431850270731) (lf 43431850270731)) (lf 11745452175) (lf 44535523139655) (lf 139104127639757)) (node (node (lf 47830836371463) (lf 126454038577176) (lf 47830836371463) (lf 47830836371463)) (lf 16443187381) (lf 7852466261) (lf 139104664576213)) (node (node (lf 51131384569869) (lf 131954281152576) (lf 51131384569869) (lf 51131384569869)) (lf 106115557187765) (lf 12765570287955624935450) (lf 3285391))) (node (node (node (lf 13355835527) (lf 3162443) (lf 13355835527) (lf 13355835527)) (lf 10994736881380184383498) (lf 15638012041) (lf 62129454243881)) (node (node (lf 96217938927759) (lf 3473779) (lf 96217938927759) (lf 96217938927759)) (lf 91880723694654925561987088) (lf 7583965263) (lf 1892559)) (node (node (lf 48929945346057) (lf 138548935098396) (lf 48929945346057) (lf 48929945346057)) (lf 136901614280857) (lf 48934106488855) (lf 13872528070710125068344)) (node (node (lf 86441664369572064459407374) (lf 133055269191766) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 9298010295745849426076) (lf 6241869853) (lf 3211543))) (node (node (node (lf 900812294115631238) (lf 3424599) (lf 900812294115631238) (lf 900812294115631238)) (lf 3020251149) (lf 129207314784459) (lf 1080992019110232232)) (node (node (lf 7674638247921714299016) (lf 3506557) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 8855301943827497320616) (lf 941365585509941392) (lf 1990771)) (node (node (lf 50029725442067) (lf 119858445107246) (lf 50029725442067) (lf 50029725442067)) (lf 11584834534455804051498) (lf 5973401685) (lf 14020102025498824900700)) (node (node (lf 86871888822416) (lf 138554169589866) (lf 86871888822416) (lf 86871888822416)) (lf 12953559225) (lf 139103053652125) (lf 3309861))) (node (node (node (lf 11476787339) (lf 3490145) (lf 11476787339) (lf 11476787339)) (lf 15906218125) (lf 7315529805) (lf 15772246187)) (node (node (lf 14161436819) (lf 117657408552976) (lf 14161436819) (lf 14161436819)) (lf 133052988022930) (lf 133605361361107) (lf 133605831098546)) (node (node (lf 120407060603019) (lf 2064508) (lf 120407060603019) (lf 120407060603019)) (lf 35738222026797) (lf 119311441666201) (lf 210015311609918)) (node (lf 95668787273862) (lf 47834057990151) (lf 6241853521) (lf 3309875)))) (node (node (node (node (lf 1105927) (lf 3506497) (lf 1105927) (lf 1105927)) (lf 15637881001) (lf 7047159881) (lf 1612345848116297798)) (node (node (lf 43433863553039) (lf 3342701) (lf 43433863553039) (lf 43433863553039)) (lf 26941189365777) (lf 12322848423588720623630) (lf 139104396091565)) (node (node (lf 118207768879251) (lf 86871887822876) (lf 118207768879251) (lf 118207768879251)) (lf 9002857885867424759956) (lf 102762974726248130400632852) (lf 139104664330421)) (node (node (lf 10537361549) (lf 117661569302606) (lf 10537361549) (lf 10537361549)) (lf 139100906021045) (lf 121510733373595) (lf 3482023))) (node (node (node (lf 7305658333200028598407) (lf 3408207) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 129205167038635) (lf 58829174317131) (lf 66528037642313)) (node (node (lf 113810124955787) (lf 3309941) (lf 113810124955787) (lf 113810124955787)) (lf 97318524526737) (lf 5436448785) (lf 1974385)) (node (node (lf 10330573028832560971784) (lf 113260301500446) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 136901614182553) (lf 12617996333166656798742) (lf 136905641107641)) (node (node (lf 87421577519247) (lf 128657491050586) (lf 87421577519247) (lf 87421577519247)) (lf 4362592287) (lf 8389369941) (lf 3490077))) (node (node (node (lf 1812045835) (lf 3211609) (lf 1812045835) (lf 1812045835)) (lf 7315267629) (lf 120410416439435) (lf 59930564976683)) (node (node (lf 5570224147) (lf 3441023) (lf 5570224147) (lf 5570224147)) (lf 8855301943827363070096) (lf 50033618231379) (lf 1666395641519816754)) (node (node (lf 50029859659795) (lf 136351119769646) (lf 50029859659795) (lf 50029859659795)) (lf 103916399648939) (lf 66526426882073) (lf 139104664527069)) (node (node (lf 434221) (lf 138555109113976) (lf 434221) (lf 434221)) (lf 630857) (lf 1135028616763637916) (lf 3162411))) (node (node (node (lf 13624500363) (lf 3342691) (lf 13624500363) (lf 13624500363)) (lf 26941189349391) (lf 14027432139) (lf 68727060930667)) (node (node (lf 29139004497941) (lf 131951059927056) (lf 29139004497941) (lf 29139004497941)) (lf 4094074931) (lf 133605092909203) (lf 66528306159669)) (node (node (lf 102815008776331) (lf 119859250413626) (lf 102815008776331) (lf 102815008776331)) (lf 68723570860085) (lf 1117012018962530504) (lf 8658067521)) (node (lf 1384489) (lf 113812943986823) (lf 1585337443887579216) (lf 3309881)))) (node (node (node (node (lf 4764852231) (lf 3195205) (lf 4764852231) (lf 4764852231)) (lf 32438747504683) (lf 14564270279) (lf 15638257891)) (node (node (lf 43432789794823) (lf 3441009) (lf 43432789794823) (lf 43432789794823)) (lf 62125695688721) (lf 114912858300559) (lf 1080994218401956012)) (node (node (lf 118208171532435) (lf 105563585773596) (lf 118208171532435) (lf 118208171532435)) (lf 66524279119897) (lf 14832836821) (lf 1135043461982617780)) (node (node (lf 14832607389) (lf 131955220676686) (lf 14832607389) (lf 14832607389)) (lf 139101174472885) (lf 120960977617050) (lf 3211529))) (node (node (node (lf 9740205152083657170950) (lf 3539279) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 837765199746654346) (lf 58829174300683) (lf 13282196226605859799080)) (node (node (lf 7600842263877932630150) (lf 3424633) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 132504104607919) (lf 101553901283135817486237712) (lf 62129454063665)) (node (node (lf 14563877013) (lf 128653464518686) (lf 14563877013) (lf 14563877013)) (lf 1116994424494424216) (lf 118211661586583) (lf 136905573990584)) (node (node (lf 12953313437) (lf 138553095848026) (lf 12953313437) (lf 12953313437)) (lf 11732417495893935505438) (lf 8389369885) (lf 3440927))) (node (node (node (lf 2885902347) (lf 3490139) (lf 2885902347) (lf 2885902347)) (lf 11879686315) (lf 1053955576194228362) (lf 1630361895557480490)) (node (node (lf 10403094675) (lf 83572547584016) (lf 10403094675) (lf 10403094675)) (lf 63225475784723) (lf 63228026216531) (lf 134706483716275)) (node (node (lf 50031738707987) (lf 1687630) (lf 50031738707987) (lf 50031738707987)) (lf 846779546229620890) (lf 8120901705) (lf 139104597410012)) (node (lf 1482925) (lf 1679561) (lf 778319) (lf 3408175))) (node (node (node (lf 24740957921293) (lf 3457383) (lf 24740957921293) (lf 24740957921293)) (lf 11142049619144025096206) (lf 14832771277) (lf 68726792478765)) (node (node (lf 954862087519273109) (lf 85772107743256) (lf 954862087519273109) (lf 954862087519273109)) (lf 7852204085) (lf 1089988771796639890) (lf 68727597867061)) (node (node (lf 120409073868939) (lf 133053390143546) (lf 120409073868939) (lf 120409073868939)) (lf 35738221912093) (lf 1117012018828214424) (lf 1056881)) (node (lf 7046766631) (lf 118211393151111) (lf 63229100089443) (lf 3473723)))) (node (node (node (node (lf 10134560903) (lf 3342661) (lf 10134560903) (lf 10134560903)) (lf 58827026554891) (lf 15638077641) (lf 1044962122311188646)) (node (node (lf 113809185431691) (lf 3539313) (lf 113809185431691) (lf 113809185431691)) (lf 35737416572945) (lf 936862535504150670) (lf 1974447)) (node (node (lf 963853893275631750) (lf 126454307012636) (lf 963853893275631750) (lf 963853893275631750)) (lf 66524279021593) (lf 14832803989) (lf 66528305946681)) (node (node (lf 10551960965571011592206) (lf 119861129461846) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 139100905906333) (lf 1810525) (lf 3375377))) (node (node (node (lf 110511187435657) (lf 3277139) (lf 110511187435657) (lf 110511187435657)) (lf 1053944579064422538) (lf 12175328519691929477130) (lf 136905372803273)) (node (node (lf 10035389090457605750796) (lf 3219847) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 106114751733905) (lf 114912858284177) (lf 13577380161131920359472)) (node (node (lf 7969822186296669536392) (lf 1425454) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 33539064487963) (lf 972895731106496662) (lf 2072701)) (node (node (lf 10537345169) (lf 136354877866086) (lf 10537345169) (lf 10537345169)) (lf 11806492703664705601592) (lf 139103053766861) (lf 3178789))) (node (node (node (lf 10403029131) (lf 3375457) (lf 10403029131) (lf 10403029131)) (lf 12685025453) (lf 5436448843) (lf 130307900334251)) (node (node (lf 12013723795) (lf 1179664) (lf 12013723795) (lf 12013723795)) (lf 102816485367955) (lf 12470512451469814947858) (lf 134156727894194)) (node (node (lf 102815008792731) (lf 1917034) (lf 102815008792731) (lf 102815008792731)) (lf 846779546229620890) (lf 103972048106303450790821912) (lf 1139544861982818492)) (node (lf 56628003266567) (lf 1630279) (lf 6376087583) (lf 3178801))) (node (node (node (lf 918820095555379338) (lf 3359083) (lf 918820095555379338) (lf 918820095555379338)) (lf 97318524510351) (lf 14832738445) (lf 13429788191944845393964)) (node (node (lf 17044108140551) (lf 105563317338136) (lf 17044108140551) (lf 17044108140551)) (lf 12685058227) (lf 5973385299) (lf 13724936103172250435636)) (node (node (lf 8043618172539944263818) (lf 117660629778496) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 68723570745373) (lf 51133398212635) (lf 3187075)) (node (lf 7046766601) (lf 1035941177416278150) (lf 15705358563) (lf 3277117))))) (node (node (node (node (node (lf 1204359) (lf 3408193) (lf 1204359) (lf 1204359)) (lf 11879653513) (lf 7047028807) (lf 57731273482279)) (node (node (lf 43431850270727) (lf 3178861) (lf 43431850270727) (lf 43431850270727)) (lf 792729753094504590) (lf 44535523139599) (lf 139104127639725)) (node (node (lf 10256524826167014998022) (lf 128653061865496) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 12685058197) (lf 5973385237) (lf 139104664576181)) (node (node (lf 10478164980977407000588) (lf 133053792796736) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 106115557187757) (lf 12765570287405265141786) (lf 3293443))) (node (node (node (lf 11208417415) (lf 3244363) (lf 11208417415) (lf 11208417415)) (lf 102816082665643) (lf 8560262142083443769480) (lf 66527500755017)) (node (node (lf 113810124972175) (lf 3506547) (lf 113810124972175) (lf 113810124972175)) (lf 91882494582086001678942224) (lf 5436465169) (lf 1892527)) (node (node (lf 48932092846089) (lf 95668115193886) (lf 48932092846089) (lf 48932092846089)) (lf 106115288604825) (lf 47834326425623) (lf 13872528070709319761976)) (node (node (lf 10671579287) (lf 136353804124246) (lf 10671579287) (lf 10671579287)) (lf 9298023808193998979228) (lf 68725718605909) (lf 3522841))) (node (node (node (lf 900812294652502150) (lf 3473751) (lf 900812294652502150) (lf 900812294652502150)) (lf 7315234859) (lf 120410282221707) (lf 1117020816129196200)) (node (node (lf 1204243) (lf 3359103) (lf 1204243) (lf 1204243)) (lf 8855234388183685070992) (lf 1080978823360118928) (lf 64329148424243)) (node (node (lf 50029725442059) (lf 126455514972206) (lf 50029725442059) (lf 50029725442059)) (lf 11584834534455804051482) (lf 5973401673) (lf 14020102025498824900668)) (node (node (lf 105563720745112) (lf 133057014022256) (lf 105563720745112) (lf 105563720745112)) (lf 12953559217) (lf 1135028616763703500) (lf 3326245))) (node (node (node (lf 13624270987) (lf 3514795) (lf 13624270987) (lf 13624270987)) (lf 8707709976289488486540) (lf 5436448781) (lf 129207851638955)) (node (node (lf 7748434236364146507923) (lf 119856431841296) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1089973376486105234) (lf 120410819158163) (lf 2007157)) (node (node (lf 120409073885339) (lf 105565599039546) (lf 120409073885339) (lf 120409073885339)) (lf 35738222026781) (lf 136903762043033) (lf 8658067577)) (node (lf 126455515512999) (lf 56630151012359) (lf 12987084340327049003088) (lf 3326259)))) (node (node (node (node (lf 2617319431) (lf 3522881) (lf 2617319431) (lf 2617319431)) (lf 15637749897) (lf 5973286921) (lf 1612345848116297766)) (node (node (lf 25840603750411) (lf 3285391) (lf 25840603750411) (lf 25840603750411)) (lf 35737416622121) (lf 12322848423588720590862) (lf 139104127393965)) (node (node (lf 87421443301511) (lf 95667980976156) (lf 87421443301511) (lf 87421443301511)) (lf 1515577) (lf 14564368595) (lf 1135043461982863540)) (node (node (lf 14832345243) (lf 119860592590926) (lf 14832345243) (lf 14832345243)) (lf 103916399599773) (lf 120410684874907) (lf 3514795))) (node (node (node (lf 13745036271623) (lf 3440975) (lf 13745036271623) (lf 13745036271623)) (lf 102816082649227) (lf 58829979623499) (lf 66528037642281)) (node (node (lf 96217938911367) (lf 3342709) (lf 96217938911367) (lf 96217938911367)) (lf 106114751783081) (lf 7583965257) (lf 62129722695761)) (node (node (lf 12416393367) (lf 117658348077086) (lf 12416393367) (lf 12416393367)) (lf 864792845361676440) (lf 12617996332616565440534) (lf 136904835801273)) (node (node (lf 87421510402190) (lf 131956025983066) (lf 87421510402190) (lf 87421510402190)) (lf 4228341807) (lf 6241820701) (lf 3522845))) (node (node (node (lf 1812062219) (lf 3359067) (lf 1812062219) (lf 1812062219)) (lf 4094009357) (lf 129206509461643) (lf 1630362445917470794)) (node (node (lf 3422773267) (lf 3473791) (lf 3422773267) (lf 3422773267)) (lf 1466419) (lf 63227757764691) (lf 1666395641519685682)) (node (node (lf 32437673615371) (lf 138550143057966) (lf 32437673615371) (lf 32437673615371)) (lf 103916399648923) (lf 8120901717) (lf 139104664527037)) (node (lf 160532187676712) (lf 696393) (lf 1135028616360984732) (lf 3309867))) (node (node (node (lf 7453250302387237781643) (lf 3359079) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 26941189316623) (lf 14832738507) (lf 62129722712141)) (node (node (lf 46731190542357) (lf 133050571571216) (lf 46731190542357) (lf 46731190542357)) (lf 7852171315) (lf 133605361344659) (lf 68727329415253)) (node (node (lf 120407194820747) (lf 126456320278586) (lf 120407194820747) (lf 120407194820747)) (lf 68723570860077) (lf 977398781112287384) (lf 8658034801)) (node (lf 3288670247) (lf 127008023060679) (lf 1585337443887546448) (lf 3359035)))) (node (node (node (node (lf 2617434119) (lf 3227973) (lf 2617434119) (lf 2617434119)) (lf 58827026571307) (lf 15638012103) (lf 128108608643271)) (node (node (lf 43433863667727) (lf 3457393) (lf 43433863667727) (lf 43433863667727)) (lf 35737416605713) (lf 113813078204559) (lf 1974507)) (node (node (lf 118208171532423) (lf 113260167282716) (lf 118208171532423) (lf 118208171532423)) (lf 35737953443865) (lf 16443449557) (lf 2039929)) (node (node (lf 8117414155484147122316) (lf 133054732320846) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 139101174472877) (lf 120960977551514) (lf 3293449))) (node (node (node (lf 92918464454791) (lf 3178833) (lf 92918464454791) (lf 92918464454791)) (lf 1053944579064430763) (lf 58829979607051) (lf 136905372803303)) (node (node (lf 7600842271574514024582) (lf 3449251) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 106114751766673) (lf 132505178595533) (lf 13577380161132188991568)) (node (node (lf 14563877001) (lf 131951999451166) (lf 14563877001) (lf 14563877001)) (lf 1116998273120665752) (lf 118761685926086) (lf 1121530463204868280)) (node (node (lf 10671562897) (lf 128658296356966) (lf 10671562897) (lf 10671562897)) (lf 1581121) (lf 105181121517887267174711324) (lf 3473695))) (node (node (node (lf 5033385995) (lf 3539291) (lf 5033385995) (lf 5033385995)) (lf 12684992683) (lf 1053962173263995018) (lf 15906726115)) (node (node (lf 12013707411) (lf 85771570872336) (lf 12013707411) (lf 12013707411)) (lf 63225878437907) (lf 50033618214931) (lf 134706483585203)) (node (node (lf 50031738707979) (lf 1753174) (lf 50031738707979) (lf 50031738707979)) (lf 103366643826858) (lf 5973286937) (lf 139104597409980)) (node (lf 12081004712) (lf 1745097) (lf 778271) (lf 3457327))) (node (node (node (lf 9887797121271134789642) (lf 3178857) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 11142112670088899674126) (lf 15906513101) (lf 68727060930637)) (node (node (lf 1237015) (lf 86871619387416) (lf 1237015) (lf 1237015)) (lf 7852236853) (lf 1089990970819895442) (lf 66528305913909)) (node (node (lf 6862900449933387776138) (lf 136351925076026) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 68723839311917) (lf 1794139) (lf 8657969217)) (node (lf 3825606697) (lf 127008023044231) (lf 194620672491619) (lf 3506491)))) (node (node (node (node (lf 13355786375) (lf 3211591) (lf 13355786375) (lf 13355786375)) (lf 58827831861259) (lf 14027399305) (lf 1908841)) (node (node (lf 87420906365063) (lf 3359091) (lf 87420906365063) (lf 87420906365063)) (lf 62126769446953) (lf 1712209) (lf 1925351)) (node (node (lf 963857191877664902) (lf 128653330300956) (lf 963857191877664902) (lf 963857191877664902)) (lf 11511056563710483300376) (lf 16443416725) (lf 66527500640313)) (node (node (lf 10551960982613777399830) (lf 126458199326806) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 7084401006900703232156) (lf 6241869909) (lf 3490065))) (node (node (node (lf 110512261177481) (lf 3342675) (lf 110512261177481) (lf 110512261177481)) (lf 1417261) (lf 120410416455883) (lf 136905372803241)) (node (node (lf 10035389090457605750792) (lf 3375485) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 132504104607913) (lf 132505178579089) (lf 16175177905)) (node (node (lf 1269787) (lf 102266258800686) (lf 1269787) (lf 1269787)) (lf 33539064422427) (lf 118761685827734) (lf 68727329366109)) (node (node (lf 12953297049) (lf 138553901154406) (lf 12953297049) (lf 12953297049)) (lf 11806492703664705601584) (lf 121510733389981) (lf 3195173))) (node (node (node (lf 11476770955) (lf 3408225) (lf 11476770955) (lf 11476770955)) (lf 15906250925) (lf 6241755211) (lf 130307900137643)) (node (node (lf 14161207443) (lf 102264245534736) (lf 14161207443) (lf 14161207443)) (lf 133603213615283) (lf 12470512453668838203410) (lf 134156727763122)) (node (node (lf 120407194837147) (lf 1966192) (lf 120407194837147) (lf 120407194837147)) (lf 102816283967642) (lf 136903762043093) (lf 1056863)) (node (lf 1324083581899038726) (lf 47834058006599) (lf 6376054863) (lf 3211569))) (node (node (node (lf 918828892453707914) (lf 3391851) (lf 918828892453707914) (lf 918828892453707914)) (lf 11879702699) (lf 15906480269) (lf 13429788193594314162220)) (node (node (lf 47830836387863) (lf 113259898847256) (lf 47830836387863) (lf 47830836387863)) (lf 12148170901) (lf 6241820755) (lf 139104933028083)) (node (node (lf 8043618171440365453450) (lf 119859653066816) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 95507501207548606221221916) (lf 50033349713947) (lf 3195139)) (node (lf 11879653543) (lf 1035945575462789254) (lf 16242229475) (lf 3309885))))) (node (node (node (node (node (lf 1204363) (lf 3440961) (lf 1204363) (lf 1204363)) (lf 15637815465) (lf 5973352521) (lf 57731273252903)) (node (node (lf 25840603766799) (lf 3244397) (lf 25840603766799) (lf 25840603766799)) (lf 1450033) (lf 44535523106831) (lf 130307900154029)) (node (node (lf 10256777027746147745798) (lf 131951596797976) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 16443220149) (lf 7852499029) (lf 139104933028053)) (node (node (lf 10478164998020038606868) (lf 136352327729216) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 106115557187741) (lf 121510733439179) (lf 3326211))) (node (node (node (lf 13355901063) (lf 3342667) (lf 13355901063) (lf 13355901063)) (lf 96218878664843) (lf 1663051) (lf 66527500754985)) (node (node (lf 113811198713999) (lf 3178869) (lf 113811198713999) (lf 113811198713999)) (lf 91882494649641645356941328) (lf 62127843434513) (lf 1695919)) (node (node (lf 10330573028832560988180) (lf 1294366) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 136902151184553) (lf 12617996333166656897094) (lf 136905641238745)) (node (node (lf 10671579279) (lf 138552827412566) (lf 10671579279) (lf 10671579279)) (lf 4362592315) (lf 68725718605901) (lf 3244315))) (node (node (node (lf 900812294652559497) (lf 3490135) (lf 900812294652559497) (lf 900812294652559497)) (lf 4094042157) (lf 129206375243915) (lf 1925227)) (node (node (lf 1812127763) (lf 3383707) (lf 1812127763) (lf 1812127763)) (lf 8855301943827497320592) (lf 1080978823360086160) (lf 63228563054643)) (node (node (lf 50031738724379) (lf 128654538260526) (lf 50031738724379) (lf 50031738724379)) (lf 11584834534455803985946) (lf 8120901719) (lf 14020102025498824769596)) (node (node (lf 105563720745104) (lf 136355548954736) (lf 105563720745104) (lf 105563720745104)) (lf 12953526449) (lf 995415378645057692) (lf 3162407))) (node (node (node (lf 11476885643) (lf 3539297) (lf 11476885643) (lf 11476885643)) (lf 1433647) (lf 7315628109) (lf 1062978719843958954)) (node (node (lf 15944596496403) (lf 126453501706256) (lf 15944596496403) (lf 15944596496403)) (lf 1482805) (lf 133605361377491) (lf 68727597867123)) (node (node (lf 102815008776339) (lf 113262180548666) (lf 102815008776339) (lf 102815008776339)) (lf 68723839311931) (lf 136903762026649) (lf 8658067569)) (node (lf 126455112851590) (lf 12027736550504451858438) (lf 1585318752055656528) (lf 3391797)))) (node (node (node (node (lf 1543626759) (lf 3547567) (lf 1543626759) (lf 1543626759)) (lf 8560118009301034123400) (lf 99135754527527676485877768) (lf 1612345848116068390)) (node (node (lf 43432789794827) (lf 3375473) (lf 43432789794827) (lf 43432789794827)) (lf 35737416622097) (lf 12322848423038629232654) (lf 1135039063399416012)) (node (node (lf 118208171548823) (lf 1277980) (lf 118208171548823) (lf 118208171548823)) (lf 35737953542169) (lf 14832804051) (lf 1117027414004367540)) (node (node (lf 121506572230805) (lf 126457662455886) (lf 121506572230805) (lf 121506572230805)) (lf 139100906021037) (lf 120960977617098) (lf 3547567))) (node (node (node (lf 22541666230281) (lf 3457359) (lf 22541666230281) (lf 22541666230281)) (lf 129205167055019) (lf 58829979639883) (lf 13282160193960348811304)) (node (node (lf 113810124955783) (lf 3252619) (lf 113810124955783) (lf 113810124955783)) (lf 97318524493969) (lf 5436416017) (lf 62129722695729)) (node (node (lf 14563877015) (lf 119857371365406) (lf 14563877015) (lf 14563877015)) (lf 1116998273120764072) (lf 119311441748167) (lf 136905574121688)) (node (node (lf 10671595673) (lf 133055537627226) (lf 10671595673) (lf 10671595673)) (lf 4228341791) (lf 8389369933) (lf 3359007))) (node (node (node (lf 2885804043) (lf 3391835) (lf 2885804043) (lf 2885804043)) (lf 7315365933) (lf 129207314768011) (lf 1630362445917470762)) (node (node (lf 5570256915) (lf 3506559) (lf 5570256915) (lf 5570256915)) (lf 32439150206995) (lf 47834460741651) (lf 1666395090623021106)) (node (node (lf 50029859659787) (lf 1523770) (lf 50029859659787) (lf 50029859659787)) (lf 103916399583387) (lf 5973385241) (lf 139104664395965)) (node (lf 1417385) (lf 696397) (lf 778331) (lf 3326251))) (node (node (node (lf 1155085) (lf 3408231) (lf 1155085) (lf 1155085)) (lf 25841409253391) (lf 15906480331) (lf 62129722712109)) (node (node (lf 954848893111279762) (lf 136349106503696) (lf 954848893111279762) (lf 954848893111279762)) (lf 4094107701) (lf 1089990970954121427) (lf 68727329415221)) (node (node (lf 120409073901723) (lf 128655343566906) (lf 120409073901723) (lf 120409073901723)) (lf 68723570860061) (lf 1117012018962530456) (lf 1056889)) (node (lf 3825541159) (lf 118210990497927) (lf 1585337443753328720) (lf 3391803)))) (node (node (node (node (lf 4764917767) (lf 3260741) (lf 4764917767) (lf 4764917767)) (lf 58827831877675) (lf 13490512009) (lf 15504007367)) (node (node (lf 81605370723237347941498886) (lf 3482023) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 62126769446957) (lf 13893197967) (lf 1974503)) (node (node (lf 711652314142883974) (lf 117658213859356) (lf 711652314142883974) (lf 711652314142883974)) (lf 66524816023593) (lf 14564368533) (lf 66528306077785)) (node (node (lf 1302559) (lf 136353267253326) (lf 1302559) (lf 1302559)) (lf 139101174472861) (lf 990912328639266970) (lf 3326221))) (node (node (node (lf 92919001325703) (lf 3260753) (lf 92919001325703) (lf 92919001325703)) (lf 1053937981860438154) (lf 12175256455500821782538) (lf 136904835915977)) (node (node (lf 1187857) (lf 3539321) (lf 1187857) (lf 1187857)) (lf 132504104607917) (lf 114912858316945) (lf 13577380161132188991536)) (node (node (lf 14564139161) (lf 136350046027806) (lf 14564139161) (lf 14564139161)) (lf 1531963) (lf 972895731106496662) (lf 136904768684216)) (node (node (lf 12953313433) (lf 131956831289446) (lf 12953313433) (lf 12953313433)) (lf 35738222010417) (lf 139103053766869) (lf 3490079))) (node (node (node (lf 5033517067) (lf 3244381) (lf 5033517067) (lf 5033517067)) (lf 11611234445) (lf 1053962173398212746) (lf 15906726091)) (node (node (lf 14161191059) (lf 86871082516496) (lf 14161191059) (lf 14161191059)) (lf 1378133375302656018) (lf 63227757748243) (lf 133605898215603)) (node (node (lf 85231410240267290920763402) (lf 1785946) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 103366643826842) (lf 8120901657) (lf 139104597278908)) (node (lf 1368103) (lf 1745101) (lf 6376087639) (lf 3506479))) (node (node (node (lf 112710479126669) (lf 3309929) (lf 112710479126669) (lf 112710479126669)) (lf 11142112670088899641358) (lf 14027432077) (lf 68727060930605)) (node (node (lf 17044108140563) (lf 95667712540696) (lf 17044108140563) (lf 17044108140563)) (lf 93091568025198314593337364) (lf 1089990970954113170) (lf 13724918087124272185396)) (node (node (lf 8043492070650799079562) (lf 138550948364346) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 68723839311901) (lf 51133398278219) (lf 1056833)) (node (lf 7046832169) (lf 1035945575865450695) (lf 194621209362531) (lf 3522875)))) (node (node (node (node (lf 10134610055) (lf 3293511) (lf 10134610055) (lf 10134610055)) (lf 10994520702001000833034) (lf 15638143177) (lf 66528037642343)) (node (node (lf 96216999387271) (lf 3391859) (lf 96216999387271) (lf 96216999387271)) (lf 62125695639569) (lf 5436465229) (lf 1925327)) (node (node (lf 963857191810515078) (lf 131951865233436) (lf 963857191810515078) (lf 963857191810515078)) (lf 106115288703129) (lf 1761367) (lf 13872528070710125199448)) (node (node (lf 10551960982613777399822) (lf 128657222615126) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 9298023808194401697948) (lf 6241869901) (lf 3522833))) (node (node (node (lf 756688309946753158) (lf 3391829) (lf 756688309946753158) (lf 756688309946753158)) (lf 3288703019) (lf 129206509478091) (lf 136904835670185)) (node (node (lf 9731956873) (lf 3391869) (lf 9731956873) (lf 9731956873)) (lf 132503030800529) (lf 132505178546321) (lf 16175145137)) (node (node (lf 32437673631771) (lf 105564793733166) (lf 32437673631771) (lf 32437673631771)) (lf 34638576115739) (lf 118211594469526) (lf 68727329366077)) (node (node (lf 12953297041) (lf 131957099724906) (lf 12953297041) (lf 12953297041)) (lf 11806492703664705568816) (lf 139103053766813) (lf 3227941))) (node (node (node (lf 13624254603) (lf 3440993) (lf 13624254603) (lf 13624254603)) (lf 12684992653) (lf 7315497035) (lf 15772442827)) (node (node (lf 12013756563) (lf 105562780467216) (lf 12013756563) (lf 12013756563)) (lf 133603213598867) (lf 120410953392339) (lf 1099011914909499570)) (node (node (lf 102814874558611) (lf 1982578) (lf 102814874558611) (lf 102814874558611)) (lf 1548349) (lf 119311441764505) (lf 1056831)) (node (lf 1324114368224616454) (lf 56630687899719) (lf 6376054815) (lf 3162419))) (node (node (node (lf 1171471) (lf 3441003) (lf 1171471) (lf 1171471)) (lf 96218744414351) (lf 8707854109071898132620) (lf 139104396091627)) (node (node (lf 47830433718279) (lf 117657945423896) (lf 47830433718279) (lf 47830433718279)) (lf 16443154611) (lf 7852433491) (lf 136905641320661)) (node (node (lf 1286173) (lf 126456722931776) (lf 1286173) (lf 1286173)) (lf 95509714816837451367415836) (lf 12765570287955625001034) (lf 3227907)) (node (lf 12416524455) (lf 1646665) (lf 16242262243) (lf 3277119))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24fa4e6c4e70a69 0x237a4e7c2930542 0x273e4e788d90522 0x128c4e8c5d30911) (w 0x275620c83d893a7 0x21b24ebc08704e9 0x231c3d7486d918e 0x276630f89588f5f)) (q (w 0x241a4edc8c71005 0x20324eec9c70aae 0x1e34405480d8f1e 0xd5a4efc7b7077e) (w 0x22d445949e1827a 0x224a4f2c80713c7 0x15ca4f3c8b3116a 0x158c1ec49e98832))) (q (q (w 0x27b646387d093d7 0x217a4f7c3a91275 0x22ce45989f1916a 0x27d639189f38bda) (w 0x1c7a4fbc5d50bd9 0x1ebc42d49f98c3e 0x1d8a4fec1a113f7 0x216a4ffc791118a)) (q (w 0x231c4624a01918e 0x28163b1885b1407 0x231c3f64a078bda 0x239a504c85b0fdb) (w 0x235a473c9b70962 0x21ca505c9350962 0x283630888738f16 0x1d8c501ca031161)))) (q (q (q (w 0x276c3e84a0f93f2 0x2846224858e8fa3 0x223a509c46b13a9 0x285e4628a15918e) (w 0x286625b84bb07b1 0x1ee250dc47f07b1 0x22bc4434a1d8f1e 0x73433d87bf143f)) (q (w 0x19ec50f88149443 0x21943ce467b87a2 0xd6250fc8990f3b 0x288e13a813d0422) (w 0x247a512c291077d 0x1d8a513c9ad0b46 0x1e3c4684a29919e 0x1ed23dcc7b90ec6))) (q (q (w 0x247a515c7d5112e 0x12c42f64a2d86ca 0x28c6088853c945f 0x67a519c3a7129d) (w 0x86413a4a3582a2 0x28e638e86ba946f 0x216c44783bf0bda 0xb7c0044a3b9006)) (q (w 0x1f7e45c87de947b 0x28fe0e682d90f76 0x14f21dcc3670771 0x1ada520c4110832) (w 0x19ac30f872513ce 0x28ac0cf4a438eca 0x27861af89e09457 0x1d52522c2f905c1))))) (q (q (q (q (w 0x200a523c25504b2 0x1f040e64a498fda 0x1bf436e47c18f06 0x1e0c40b83d09497) (w 0x205e18f81d48f07 0x2172526c22d0011 0xd5a527c8bf1182 0x2a40044a518722)) (q (w 0x24ec058895294a7 0x294e529893a94ab 0x218a52bc3a70779 0x296e4058a5990ca) (w 0x225c4174a5d8bd6 0x20c64328830905f 0xe4c0ea4a5f8fae 0x298e4fd85ea94c3))) (q (q (w 0x201645f88c11009 0x29960af81610011 0x216c533c8c71099 0x29ae3c687f494d3) (w 0x214a3f7c8c10fdd 0x299c45e4a6b94d6 0xf443c4881a94db 0x232c3b14a6f8f8a)) (q (w 0x205e19288169197 0x29c62dd843d0b29 0x1f522afc55f13d5 0x2ac00447d58f16) (w 0x5ec003817893d7 0x24ac2ef898a82f3 0x17842ee892c82f7 0x5b4004417b82f6)))) (q (q (q (w 0x27943914a7382d2 0x29de2e7895694eb 0x210a53cc2cd0689 0x29f63d98a7b916a) (w 0x231c4204a7f8a56 0x1f663c787d89083 0xf62540ca7b1059 0x151c4b04a838b76)) (q (w 0x210442d4a8592aa 0x2a2646088be950f 0x7523dbc78d0f6d 0x218c2f54a8b8402) (w 0xab40ea478d8f1a 0x2a3e15481d4951b 0x66a548c16b0011 0x20441e8419b94fe))) (q (q (w 0x7343c487c49527 0xf44178881b0f13 0x1f16225859485e3 0x2a3a54ac6fd0e65) (w 0x94c1aa4a8f855a 0x2a2a54bc3850792 0x2a2e39987370e02 0xd5a3dec7bd0399)) (q (w 0x19c1aa4a998712 0x59c0044a9b86ae 0x296c1de4a9d82d6 0x2a860b781ac953f) (w 0x2a8e0b580a90359 0x2a964a883a914a9 0x1b6a553ca4f0bdd 0x231c4144aa98dfa)))))) (q (q (q (q (q (w 0x1234556c85b1557 0x2ac6460884e955f 0x2ace3b58765130d 0x1ed255ac6fd0e5d) (w 0x1dbc49b4ab7905e 0x1ddc3b789869573 0x2af63b789609577 0x68255fc77712a1)) (q (w 0x22d44164a7f94fe 0x2b0e225858e9583 0x26e64dc84d31351 0x2b161b383651245) (w 0x1d8c1de89db1189 0x25f4269898493b7 0x24a41d48924930b 0xeac1d8893e924b))) (q (q (w 0x277c0d04925924a 0x63c078493f8756 0x3c20c7c0d30a36 0x4fc48d49df85fa) (w 0x233a563c96d1262 0x1ee40d048cf90ca 0x1dcc3b789c68f73 0x2b2e3c588949593)) (q (w 0x21ea566c0270011 0x8641a34acf918e 0x7441984ad186de 0x74c1994331866a) (w 0xa3c1df4335839e 0x109c264859895a7 0xd6406f82e295ab 0x22d44504ad786aa)))) (q (q (q (w 0x227256dc7f115b3 0x11b4229489d918e 0x2c4463c5930b32 0x2b7e0ff81e495bb) (w 0xeea570c3f30055 0x11cc2e64ae3900a 0x2b9e2ea892695cb 0x1c92574c0af13d5)) (q (w 0x174c4a94aeb9162 0x2bbe089800895db 0x28242f74af1822a 0xbe418083569413) (w 0xd7412a823695e7 0x22e43bc4af586ae 0x73400087bb15ef 0x2bee10a821b15f3))) (q (q (w 0x227a57ec6e90e45 0x86413c4aff9182 0x227c460886e9603 0x9d43e883bc90df) (w 0x1dec3bc80008fa3 0xc003811a8ef3 0x1e4443d864e8ef7 0x227e544889090f7)) (q (w 0x1b32581c77b0359 0x143c2e64b058dce 0x29265248346960f 0x10740234b098776) (w 0x252a20ec1e515c2 0x253a585c9750432 0x5bc2c94b0d8432 0x2c4625c83d8961f))))) (q (q (q (q (w 0x1fda589c0d90011 0xdbc3a3478f8f1e 0x3d40d647f78b66 0x2c5e1b38978962b) (w 0x2c662f788b30e49 0x2c6e25882930d75 0x187c3924b1d8eba 0x20a650a8828963f)) (q (w 0x1e2c4044a158d76 0x2c8637287528f17 0x2c8e0fe820515c1 0x1d5a3c5c78b1129) (w 0x2244ac6e506be 0x16dc5414b25815a 0x1662593c58f1507 0x1c3a594c17109d2))) (q (q (w 0x19a45904b2b8a2a 0x16241ac4b218d92 0x2cbe0b88592965b 0x1d4a598c8971101) (w 0x1c3a599c759060e 0x2cd63ac8753060e 0xb8243ec8c110f9 0x14442794b3785f6)) (q (w 0x2cee17f82e29673 0x21fe45088b510fd 0xd72450c78f0685 0x14643ac4b3d82de) (w 0x20e645c8838967f 0x187c58c4b419022 0x22e44114b198962 0xf4421b88111047)))) (q (q (q (w 0x2d1622485989687 0x1ae25a3c3890ead 0xa3c4754b49850e 0x99c1488b4b9292) (w 0x2d2e4e78b4a969b 0x16625a7c66b0e91 0x19ac35c4b5189ce 0x2d5645a887096a7)) (q (w 0x244a5abc3e907b1 0xa429f4b5986de 0x144c1ec4b5b804a 0x145421083d896bb) (w 0x2d861f9853e96bf 0xd645b1c2fb05c5 0x17f25b3c35d16cb 0x2dae3338b698d3a))) (q (q (w 0x1cbc39b83030e21 0xb240e782c696db 0xb26590864c858f 0x2c8630e86e50e5d) (w 0x2dbe186861d0e6d 0x190a5b8c2f90659 0x2dce39787330416 0x1a4a5bacb310ca1)) (q (w 0x2dde3a9875704c2 0x1e463c888bd0e91 0xf440008af71021 0x39c018802d1023) (w 0x2bde093812901da 0x1a945bcc6a10bf5 0x1d3c183871296f7 0x2dfe5bd86da96fb))))))) (q (q (q (q (q (q (w 0xd625c0c61d0e61 0x29bc0e64b83870a 0x2e1628a875294df 0x1cba5c3c50d0b1d) (w 0xf41ec4b898c7e 0x1da43bb8988807b 0x2a7e54f85e89717 0x17262e483d70b95)) (q (w 0x14e22e5c8651131 0x110c2ca4b8d89ce 0x157c5184b8f8b76 0x2e4628c86d89463) (w 0x1cba5c9c4e30b26 0x1cca5cac63f0ac2 0x14e25cbc72f0416 0x236a5ccc53f0826))) (q (q (w 0x30a5cdc93b010e 0x29ba5cec47308f6 0xc5c284846904a2 0x6243a387490622) (w 0x1ea445e83bb030e 0x11b42c942519006 0x3f40ce44698b32 0x23043d845098bbe)) (q (w 0x1d8c5018722973f 0x17a25d0c6e71407 0x2ac44644a05940a 0x2e963b1857f1747) (w 0x2e9e2e787690b42 0x2ea621484311021 0x1dc41bb814104a1 0x163c034845284a3)))) (q (q (q (w 0x9840ea4bab8b26 0x1dac1bb83ba975b 0xbfc36a870e975f 0x1dc453a83ba9763) (w 0x2ece0b7835694eb 0xeb41d8894f124e 0x194c1a086ce976b 0x15fc3c8884c976f)) (q (w 0x2136335864c8f23 0x2ee600e84170089 0x2a1c2f64bbb8412 0xebc0ce4bbd8a56) (w 0x2e7c4274bbf82a2 0x13542658810909f 0x10bc0a085828997 0x220444b885089ab))) (q (q (w 0x10bc329857f1103 0xbfc1838354912f 0xebc09f819c973f 0x155c4f987249783) (w 0x16842c149f38c3e 0x2f1653485e89787 0x172c4314bc78b02 0x218e14e86b68b97)) (q (w 0x2f2631084ad0d69 0x1222431c62d10c5 0x17a25e5c5ed155a 0x682421c84313e2) (w 0x1ad24f8c52914fa 0x12842f64a7d8946 0x2f3e2ab85e8979b 0x233e3b188cf108d))))) (q (q (q (q (w 0x28125e8c8c90ec5 0x16845024bd38b66 0x22fc46088c897ab 0x23263a188bf8ec6) (w 0x1d1240dc81b07a1 0x28042f24bd7917a 0x219442348c5918a 0x28061188a3c908f)) (q (w 0xd245ecc78f11a1 0x20345d74bdb8ec6 0x14e25efc86717bb 0x17925f0c535004e) (w 0x30a5f1c6b50b96 0xfec29a4be5806a 0x2fa62a08be797c2 0x17aa5f5c4a30d71))) (q (q (w 0x2fbe2c08bed94d2 0x2dca5f8c2f30df1 0x285c3b14bf38a22 0x2fd630f860a942f) (w 0x2fde42f8a7b0a51 0xf425fcc2f903a9 0xd2c1704815902a 0x18d631a872e97f7)) (q (w 0xd225fec6fd0ea5 0xf6c29d4bff82a2 0x300610386428a77 0x160a601c2010c85) (w 0x2a1c2f24c0582a2 0x20641e84c078a56 0x3026221858e9033 0x1b6437182ff0e25)))) (q (q (q (w 0x19ee125867a9817 0x1bda606c8b30e3d 0x7cc3194c0f9156 0x1d8a0f9c60b0c22) (w 0x27400448c5918a 0x122c55685ea9823 0xf4260ac0891827 0x2abc2f64b419682)) (q (w 0x30662b38732982f 0x1662429c86510a5 0x2f643b14c1b82e6 0x2f7e5ef85e897b3) (w 0x21c25eccbd90689 0xae40ea48719582 0x2e8c2c042b9857e 0xe1c1ab4ac18ec6))) (q (q (w 0x82e10583c89747 0x274a60ec3e10911 0x9541194c1f87c2 0x308e1a882e09843) (w 0x14d2612c0db0011 0x2240cf43f187e2 0x30a61ed848c984f 0x277a615c06908a1)) (q (w 0xed45a549df81aa 0x2df628c8b7c9697 0x27da4fcc76d13f1 0x176c5df49f78eee) (w 0x2f0e2e78bc2977f 0xee2517c773145d 0x17445de43b9874e 0x2a7e3bb8a9e977b)))))) (q (q (q (q (q (w 0x2f525e5c5d31795 0x17446034bd58b9e 0x2f8e3b98be2980f 0x27ca616c5cf178d) (w 0x1dc451d49f38ede 0x9461d582509477 0x258cc7731631 0x1e1c00047858f0a)) (q (w 0x1df63be80008f0f 0x23bfc77f0001 0x1eec0e640018f02 0x1eee3df81cc8f03) (w 0xbda0e6c7c30399 0x1ffc1d942f78fce 0xf4640983d08767 0x142a207c821081d))) (q (q (w 0x23443b1450b907e 0x1d8e46687628f7f 0x142a17bc8c105ed 0x22d4207450b9182) (w 0x1eae43287aa881f 0x1e923cfc80f0f3d 0x203c3d647a5901e 0x1e8645c87a08f5b)) (q (w 0x1f2a3e1c8b90f8d 0x22ec3be47c79172 0x1ef645d87bc8efb 0x1dfa1e8c8bb07a1) (w 0x22bc3dd477f915e 0x1f2e45788148f77 0x23f3c88d106d 0x21643ca4001911a)))) (q (q (q (w 0x1ffe42c881e8f2b 0x20623c2c8590f09 0x20043cb480f90b2 0x1f3e40087ce8f2f) (w 0x1e1a3f2c8010fc9 0x14445d847879002 0xee63b583b89003 0x2f52409c3ad15a1)) (q (w 0x66424748158ed2 0x29ec41785850a5a 0x2f4446587631562 0x207e2178c1c9033) (w 0x29ba410c3650775 0x189c5374837880e 0x19c11b483f8c4a 0xd5c033817690b3))) (q (q (w 0x1c0708af490cb 0x22be4ff8802911b 0x22d63a389e10b01 0x1ae245cca170d71) (w 0xaf40ea48bb8f16 0x233636088c1856e 0x2e42468ca81091d 0x144437149e18a1e)) (q (w 0x2adc0cf4ad18db6 0xd5a5c8c48f156f 0x4043c34bb182b6 0x1e225eac1a10206) (w 0x29b42c14c1d86ea 0x30c606e84f0985f 0x1b8a619c0e309e1 0x18c11b4c358be2))))) (q (q (q (q (w 0x22ee45d83bc986f 0x1c9261cc1f70f11 0x20f24f2c3bf13ca 0x132436e4c3b8f0e) (w 0x122a61fc2cd187b 0x2ade04484a7156e 0x30d616684c91869 0x22e2620c3890eb1)) (q (w 0x132429448b98cd6 0x15e02b84369887 0x311651487b70339 0x20b63648ad91059) (w 0x311e04283e50919 0x1d1a624c80d0775 0x10bc3c84c4b917a 0xc9c0ea47918cd6))) (q (q (w 0xeea627c321189b 0x20bc2474c51915e 0x2d263348b4898a7 0x14f262ac3910ead) (w 0x2640044c5781ea 0x1b943644c59813a 0x31763c3887898b7 0x19e4444c80f1111)) (q (w 0x2cc44224c5f849e 0xf842f985270c9a 0x66a630c4d3085e 0x31420cdc3e10112) (w 0x19d45374c6386ca 0x285c35a4c658cee 0x31a633586b498cf 0x2dda635c30103a9)))) (q (q (q (w 0x4f42ca4c6d8e0e 0x1d4a638c42718df 0x132429c4c738e0e 0xefc3c586ba98eb) (w 0x5042d4858098ef 0x4f4166835698f3 0x31f6011853e98f7 0x15fa26dcb4109b5)) (q (w 0x2e9263fc4c9085e 0x4c1f34ba5885e 0x320e04988109903 0x18ba462c4a31189) (w 0x43c29c462f83f2 0x17042e183d8990b 0x32263c4888a990f 0x2cd45c2c5131709))) (q (q (w 0x1aec0fa87209917 0x19ac3a14c8d8c5a 0xf6c2648534991f 0x13d2648c9d30afe) (w 0x324e29e853501ba 0x1e1a33cc8870cf1 0x43c29e4c958126 0x122c6408488992f)) (q (w 0x2fc65f887249903 0x326638184e10db1 0x1b6a5f8cbf10e3d 0x11742444c9b8e0a) (w 0x7743084c9d88c2 0x1440078786993f 0x1372650c48d0912 0x328e293852b0196)))))))) (q (q (q (q (q (q (q (w 0x32c26e8ca11079 0x114a41ec5270a56 0x18bc3914ca588de 0x374004462f8e3e) (w 0x1f2c42b85b4994f 0x1b2406884d88b6b 0x44429f44d98d96 0x14421d485787ea)) (q (w 0x19ea654c48d0912 0x187c35a86bb08ce 0x119c22e864c9957 0x21e63c48878995b) (w 0x17a2657c3ed0a69 0x32ce3a38cb1949e 0x32d61dd8a5b0bd1 0x1652647c6e7191d))) (q (q (w 0x75265bc173089e 0xbfc1704cb985fe 0xd741c782369977 0x32fe1c48358997b) (w 0x33063ab86d506ad 0xd5a5fbcbf70bd1 0xd9454f4cc382ca 0x331e3e181dc998b)) (q (w 0x672664c3f50a79 0x331c3c04a6394c6 0x332e40183be998f 0x8c4666c16106b1) (w 0x4440858008999f 0x165407084f299a3 0xa7418b83b899a7 0xd9c4578a568773)))) (q (q (q (w 0x335e1f0852699ab 0x94266cc71b0e8d 0x38c44642518b52 0x14aa66dc4f3111b) (w 0x94c42c4cdd87c2 0x8ac1ac485986ae 0x10446494cdf870a 0x3d463a4ce187aa)) (q (w 0x3396213859499c7 0x384673c4530b29 0x33a65d584f3000e 0xeea675c38f03a9) (w 0x2244aca03112a 0xe2c6754ced822a 0x33c600f8ca699df 0x16e62de85b907b1))) (q (q (w 0x2a4a679c1150a79 0x28a267acca91046 0x1cf4326478d8f1a 0x17ac52787488e7b) (w 0x1d4a527c5b306de 0x109c1644cf78d12 0xb262c985950992 0xb8a67cc5410e65)) (q (w 0x1fc6144cfb81c6 0x14b267ec1ad0a7a 0xf6267fc4d70202 0x8ca680c5610aba) (w 0x150c2f2423380ce 0x159c1ec4d038b56 0x11cc4ea4d058ad2 0x18ec5b649d58a26))))) (q (q (q (q (w 0x334c2c74d0787aa 0x342619581d499a7 0x48e05e81230341 0x295a685c3670775) (w 0x1cf426c4d0d86ce 0x1cf60f983e10906 0x186c01281ff03c5 0xe5c3ac4d0f8a7a)) (q (w 0x1e1c27e881a9a23 0xfb468787369a27 0x1a141c787589a1f 0x1c241c587569a2b) (w 0x1d641a786669a2f 0x34662218b8f0d06 0x346e32c874d15ad 0x2db25b4cb691a31))) (q (q (w 0x1d2268ec3d50836 0x1e1c4134d1f8d62 0x32a404780931a43 0x348e1f08cff091a) (w 0x34963c087c7043d 0x349e4658ad90d91 0x1ad2694c4c91909 0x218456587431642)) (q (w 0x1c42590c85d1512 0xe6c3ac4d2b860e 0x1c42697c6851a5b 0x335a698c64303a2) (w 0x233e4678cd789a6 0x1b8a571cae30e8d 0x2a0c5fe4d3389da 0x128c3358be29a6b)))) (q (q (q (w 0x2aac5338c9097c7 0x34de33487549923 0x163a69cc6970bf5 0x2ff269dc47908de) (w 0x3d429f4d3d8b76 0x139c69d8d009a7f 0x350e23983d89a83 0x1b72634c4a318d1)) (q (w 0x182a6a2c70105ba 0x350469e4d4790e6 0x348421d4d3d9a02 0x3c1e784cf0877) (w 0x123441e852700a2 0x216c555884113a6 0xf3e25185e5180e 0x2ff43aa83910b8d))) (q (q (w 0x1a2c3aa44cf8dfa 0xf643448bfc93a7 0x1b6a603c4e31506 0xf22619c6d91866) (w 0x14345084d21870a 0x350621e8cd29423 0xa943eec7bd0fb9 0xf543838b72854b)) (q (w 0x352e28883d89a93 0x3536050809b0011 0x1b2436782ed0df5 0x354634287549a9f) (w 0x3502636cc6d07b1 0x31cc1ec4d4187ae 0x12c42f54c739506 0x1cd618687349aa7)))))) (q (q (q (q (q (w 0x172c35c4d558dca 0xf541f48c929aaf 0x28462898a109ab3 0x1d1a3adc8010eb5) (w 0x22cc2f44d5b8dce 0x3576264853e9167 0x171a530c39514c1 0xa743c44d5f87aa)) (q (w 0xba451f4d61852e 0x303e4078c0e9ac7 0x303a6b2c46d16b9 0x1b62607c2f50a06) (w 0x35a62708d678dfe 0x303e3a48c0f0e85 0x35ae27681710b31 0x14e225ac4b51621))) (q (q (w 0xf5c2b54b1189d6 0xb7c1ae456b87a6 0x1b841a685929adb 0x1b8638184e30eae) (w 0x1b3a6b7c7e105ad 0x203c4554d71859a 0x35d62e585ec9ae7 0x151c2f64d778d6a)) (q (w 0x139627285929af3 0x13d26bdc21d0ca5 0x30342f64d7d8a1a 0xf5c3448b34981b) (w 0x18e419587369aff 0x360e6b98d4e9b03 0x1a4a6c2c4eb05c1 0x1acc1df4d8787ae)))) (q (q (q (w 0x278c40185ed0e4a 0x28a446589ff14b2 0x36262e586ba8d67 0x14a26c5c4b1145e) (w 0x157c64b4d8d89a6 0x363e2698526992f 0xd5a6c8c44b0011 0x134c4f84d93947a)) (q (w 0x29ac1a349f181fa 0x139c1f4853494d7 0x365e38487329b2b 0x313c0ea87090e61) (w 0x1d5a6ccc2b7057a 0x1d2c4664d9b8e0a 0x1e3c1a348cd8e0a 0x367e3458c4e9b3b))) (q (q (w 0x1d526d0c3270e6d 0xa1c1e44da384ba 0x16602c80789b4b 0x1c426d3c38303a9) (w 0x36ae3988da98a2a 0x355e2588d57145d 0x36b615d82b503a9 0xb5a6d7c5b31965)) (q (w 0x17d436486cb09a2 0x1e243c0886b0fbe 0x1bc46324db198ca 0x18ac6d846f18de6) (w 0xdec1bc836f0c5a 0x323c3a1871f13f2 0x22743af86e70e8e 0x278c42e8a8910b6))))) (q (q (q (q (w 0x51c2c0462b90be 0x36c60128ca68c5b 0x257a6d9c1150359 0x16cc4b14db58db2) (w 0x36e6273895e9b6f 0x168c4b18391121d 0x34a42c04dbb8b42 0x119428282f09a53)) (q (w 0x6240c381f50492 0xbc62d98bde8493 0x1662232c6dd12bd 0x1416274853f092a) (w 0x23e25efc31912c1 0x30a429e4dbd821e 0x29746864c299556 0x5744ab4a5d8b42))) (q (q (w 0x155c6de4dbf921e 0x258a6dec961150a 0x16846df4dc186ee 0x8c41ae4dbf8b66) (w 0x37162a489549b87 0x255a6e3c78b16a5 0xc6465a4dc9885e 0x5343c34cb58aae)) (q (w 0xdc41dd4dcb8292 0xbcc3a34dcd8622 0x1e026e7c3710776 0x14f26e8c289051a) (w 0x8bc49d4b5796ae 0x33162d18cc49ba7 0x37561b0830f0775 0x375e144828d0399)))) (q (q (q (w 0xd726ecc16f0b31 0x243a6edc35905f6 0x129446d4dc19b82 0x377e0b283589bbb) (w 0x1b626f0c5a31859 0xd626f1c5150a1a 0x8bc1ac4de58722 0x37a6578853e9bcf)) (q (w 0x257a6f5c50d09e1 0xbec3ab4ded9bc6 0x1654070858e9bdf 0x37ce3ac89629be3) (w 0x29fa6fac3990ead 0x28c46d4a7f81fa 0x30c62868c309bef 0x2baa6fcc38b03a9))) (q (q (w 0x29a42bf4dfb9082 0x234466b4dfd8bd2 0xb741aa48d187c2 0x3806556848a9bff) (w 0x15be2b783d50ae1 0xd5a2b8cd7317e1 0x1ddc5144bf185be 0x187c4f24d738756)) (q (w 0x16cc48749e58522 0x27e2701c1b30bd6 0x28f46994e0593c6 0x1c0436d4d338012) (w 0x1c5c3a14e0785ba 0x2ed440085988e2f 0x10bc3aa895702de 0x258c2458389084e))))))) (q (q (q (q (q (q (w 0x256c4a9866b0116 0x187c4ac869d0d46 0x2aac56586690d76 0xa4c42d88611aae) (w 0x253c4b08a2f0962 0x249c0dc88db075a 0x38261d489510762 0xb344b183891769)) (q (w 0x17cc36486cf0dce 0x16645a884c912be 0x10bc4aa895702de 0x123424583e1084e) (w 0x17b442d8aab113a 0x256c4ac84a50116 0x1a6434a869712a6 0x6e446d8e0912ba))) (q (q (w 0x25441d8892712c2 0x38261d6894f0752 0xd526d3c3851b4d 0x3772705c35901be) (w 0x383649d8a550146 0x1092707c6a312a5 0x166422984950926 0x114e2c98a830b76)) (q (w 0x124e0a085db033d 0x4e609c8209008d 0x2861f980a10935 0x2d3a24aca830b25) (w 0x2dca553c4b1154e 0x1b22698cb6d1a62 0x1eec412486f90de 0x384e17183569c23)))) (q (q (q (w 0x36c629a8db10a79 0x130a70ac7d904e9 0x144c2c94e1788d6 0x5a40d64e1987b2) (w 0x292452b4e1b8226 0x387617d83a49493 0x143c6a14e1f84b6 0x1b626a1c5990b2a)) (q (w 0x1d1265dc6e31976 0x104c1fd46738ce6 0x388e29f85391c43 0x1b8a712c4e70dc5) (w 0x389e27386d905fe 0x1b8a714c24115f1 0x38ae2738e2705c2 0x3862716c22d16cd))) (q (q (w 0x371c6864e1988d2 0x1a9c5764dc78542 0x2d84286853c9c5f 0xe0c1714e3187e6) (w 0x1cc2719c35906ba 0xfb41ec4e358c86 0x2b9c5398a769c6f 0x38e62978b7294e7)) (q (w 0x38ee0ed81d915f1 0x38f65a985cb0bdd 0x1d5c3aa84790b8d 0x390636d834d1c7f) (w 0x86432486c912e5 0xd1c56d86c88c93 0x390e4a7895f15b7 0x2c343b082710c0a))))) (q (q (q (q (w 0x17cc3644e458faa 0xd1c724c9731c8f 0x1fcc45186491c97 0x1d7458e86b91c8a) (w 0x253a324c2930ec2 0x1fce3c78761068e 0x22743f982191c91 0x236c324889b111e)) (q (w 0xd7c372895b1276 0x12dc23a87590ea6 0x192624e869f07b2 0x2b840db81b9008d) (w 0x7440e981e50742 0x6e40e7841c8743 0xe841cf83a3036e 0xe8610c895a873f))) (q (q (w 0x295c40187ed068e 0xf623f9cac50522 0x1d743f94ae1896e 0xc9c1e447f38ec2) (w 0x15cc1cf841d1646 0x2b843f98951036e 0x290432486a30d3e 0x139c2c4858d0936)) (q (w 0x132453b816f02ba 0x38c41f9853d16c2 0x4f457381a514e6 0xa4c46e439f9c5e) (w 0xf642d984b71c7a 0xe7c488897712de 0x127434f85410eba 0x163424d8a410c92)))) (q (q (q (w 0x5bc0ae84e70b12 0x14f45b084c914ee 0x6945398e3107e6 0xe7e717813d15ce) (w 0xf6455384b711b1 0x24f44a3836f0b66 0x19241cf890d129a 0x38c409e8e2f0eba)) (q (w 0x5bc29e85410992 0x1a7c2c484e702ba 0x29dc2c6849b1482 0x69453983f316c2) (w 0xe7e351895915ce 0x1d4c1af86e515b5 0x204a20ec7610eb2 0x10744e485b31412))) (q (q (w 0xf6410c85f308ea 0x252448f89c512e2 0x29041cf89bf136e 0x1a64351849b093a) (w 0x139c2c685890d3e 0x1d7453b816f02ba 0x1324718813d1c5e 0xfcc29e854116c2)) (q (w 0xe7e57381a514e6 0x14cc26f8ae50935 0x290a20ec5950b32 0x34c225bc5570632) (w 0x14cc26f849b1a3a 0x12dc4b085990a62 0x2d4430086ab0522 0x258c2e789570896)))))) (q (q (q (q (q (w 0x25440d9841c896f 0x1a7c225895b096e 0x43c08a800911f2 0x24ec2e789570226) (w 0x6b4573839f1c5e 0x194a20ecae7073e 0x864336854f1686 0x29644a786b90bde)) (q (w 0x22941ab8acb1662 0x1d3c36482e31146 0x257c39786e50e12 0x255c54183ff0b36) (w 0x187c6c485ee896f 0xa4c25b89611b7a 0x127420d84bb11b6 0x14c429985f30936))) (q (q (w 0x257c2cd8a830992 0x256c5a885950b32 0x23e434f80490896 0x44c08781150012) (w 0x24ec2e78957035a 0xe7c2408e2f0eba 0x1b321cfc41d15ce 0x1f64138441d95fe)) (q (w 0x17be3518958896f 0xadc690439f873e 0x1d7634c895c8c93 0x105429e439f873e) (w 0xe7c57647f3883e 0xc041e1832c873f 0x34aa49ec733172e 0x2b54367494d8e9e)))) (q (q (q (w 0x8c7104a098ca6 0x2542521c53f0a72 0x11e43334a738776 0x1d5256ac4430b2a) (w 0xd641ab86591002 0x19063f9864095b7 0x22570ca7107b1 0x6a40d38a770a0a)) (q (w 0xe7c57680af0156 0x3740d6439f95ce 0x16fc2ca4a7782d2 0xe7c4aa4ae582ba) (w 0x32f41ab439f8ba2 0x13cc287859495cf 0x143c2794b1d9836 0x2d0e20a83fc9647))) (q (q (w 0x2be265ec41307f9 0x61a038c07100e6 0x1b2a073c14301ce 0x2fec3334d1d8be6) (w 0x1d4c3aa846d05f6 0xd2c3334bfb8d06 0x38863a987550b0e 0x1652596c7511659)) (q (w 0x19645968757069a 0x1cc45228e210cae 0xf64680841f1866 0x1b6c36c80e317f6) (w 0x1d52596cde30dfa 0xbe40ea8685071e 0x2cb43998b97148a 0x1bf436d86d901c6))))) (q (q (q (q (w 0x22c04a88d6965b 0x24ac04388e097f7 0x15940e24bfb97f6 0x30c2ca80771866) (w 0x1fc5fd8de3173a 0x223c25186ba9c43 0x1ddc148827513da 0x1232717c95312a2)) (q (w 0x18747174e3d87c2 0x190c10682071c42 0x38866f1841f07b2 0x1aec25884a311c1) (w 0x129c35d4e459716 0x27b44478e449c93 0x24ea726c9cf04ea 0x38864ae89251c42))) (q (q (w 0x107c08a810d0ad9 0x1874726895c9c9f 0x393c0d6809d00fe 0x2542726c93b1bc6) (w 0x38847268e4f93de 0xd2c1e486630d3e 0x84411783511402 0xb84103872d165a)) (q (w 0x38c20f864303a2 0x35da710c6db0db2 0x249a6bbc7730946 0x2543dc4e4d8762) (w 0x254c6bb895c9ca3 0x17b272ac6691ca7 0x38063b984a31c02 0xac03f895312ba)))) (q (q (q (w 0x199c21384470012 0x14c42978aed1caa 0x18742a08ad51866 0x38c321820d1806) (w 0x107c1ec869f0db6 0x3802223c6d91bc6 0x394c3348667084e 0x150403f895312ba)) (q (w 0x333c0e24ad595da 0x2b54015800902d6 0x30cc2b285310a5e 0x744170834d1bc6) (w 0x2b5636d86d901c6 0x25740bd8d7712a5 0x139c0b786670cd2 0xb842a08ad50886))) (q (q (w 0x1b6c36c80e303a2 0x834601861d0d3e 0xb84223834d0792 0x81c36d80e303a2) (w 0xf64710872d0c86 0x111e36c8de3083e 0x754343822b0ccd 0xf4c221856d0656)) (q (w 0x38c52283d905f2 0x340c2d78cf48d0f 0x258c3b984a3079e 0x2104417885b12ba) (w 0x15041f08527108a 0x1a7c4ac895312aa 0x15d4273868707fe 0x132459686c30c8e))))))))) (q (q (q (q (q (q (q (q (w 0x111c398839f1bc6 0x17b21e7c6db0db2 0x3132396c7730946 0x254256ac2f919be) (w 0x4f456a8e4f144a 0x216c4068a670b02 0x16843b9872d10ce 0x255c4ae893b12c6)) (q (w 0x3136522830d12a6 0xe7c1e7869f0d42 0x132459684470e62 0x150436d86d901c6) (w 0x24ac09f8914879f 0x4fc48f444792ce 0x17a2667c971126a 0x7446114d038b66))) (q (q (w 0x11d43218d430cce 0x1a1c26087310886 0x1b64273841901c6 0xf3c34f8de30db6) (w 0x150462646878d3a 0x38bc4ae4aed95da 0xac1e4807f1c9e 0x1cc430e8c03040e)) (q (w 0x8ac0ea803515da 0x2cb47038a010696 0x1a8436d80e30992 0x131c36c852f0a62) (w 0x11d423586670422 0x378c3438c330982 0x1a741e784190d3e 0x29140e88e3488d7)))) (q (q (q (w 0x11ac49d44c185c2 0xf3c20c86a10982 0x1b6c36c80e30d3a 0x273c72243cf8d2a) (w 0x1dd44e4446b9306 0x2d2c49f876b0983 0x6843da8acb08d6 0x2fec4938687873e)) (q (w 0x2fec343493f9276 0x45c03083290186 0x24ec07a830d0012 0x2bb63b386b49403) (w 0x258c4a9895d0946 0x2fec0cf87b51596 0x24ec500801f0186 0x24ea500c39f027a))) (q (q (w 0x28044934c239c9a 0x5ac6764a019846 0x19a413083591402 0x43c49f4a01948a) (w 0x1941968e4f0186 0x199c1328451070a 0x18741868b2d1402 0x108c1e9869f0d42)) (q (w 0x1fcc07a84e70836 0x8ac34a869d16e6 0x1ccc17c81d5148a 0x1b6c36c80e3172e) (w 0xd6249fc3cf0e5e 0x97412d86671856 0x17c2284a018456 0x280449f82630cce))))) (q (q (q (q (w 0x2dcc1e9869f09ce 0x291411586950d3a 0x2e5c39982f903aa 0xf3c36d86d901c6) (w 0x199c2c6835888a3 0x24fe115826304be 0x128c3b389cf1429 0x24e4498892b183e)) (q (w 0x2fec343892d126a 0x1a1e07a801f0186 0x254a500c80d14e5 0x122a50ac833183e) (w 0x28544c74a738946 0x28044198a731316 0x26dc1f0848e942b 0x28544d08c2b9326))) (q (q (w 0x1fc5c58a011066 0xe7c72786870056 0x25e45ee889a8d0f 0x29cc7228999122a) (w 0x11aa500cc2b139e 0x2aac406888f0776 0x29cc4c5446b9066 0x2e2c2358a011342)) (q (w 0xac03f809d073e 0x96c49d8687021a 0xcb4727835f071a 0x113c56a83590012) (w 0x187418684270b1a 0x291417c81d50456 0x29f212dcadf01c6 0xf84496438d8ee6)))) (q (q (q (w 0x2874555819f091a 0x128c1c6889b111e 0x5ec4ac895312ba 0x1fc0618bfa82f7) (w 0x5bc611893b02f6 0x98412e8359027a 0x24fc12d86670cd2 0x108c20d84511866)) (q (w 0x1a745b983d5082a 0x8ac34a86a10d3e 0x291417c861d03aa 0xf3c3998b970e5e) (w 0x1b6c36c80e3165a 0x96e45087be82f7 0xf3e4bc80951251 0x1d7c2d18bed0b05))) (q (q (w 0x1e143e644518ec2 0x166c620421f843e 0x1a940f3446b8cd2 0x390449c41e7850a) (w 0x31a440084e709c2 0x21844968acb0a72 0x1d7c58c85eb0a8e 0x24dc30f84a30ec2)) (q (w 0x20043468baa8d0f 0x24bc49c87570eb2 0x1a1c2cd85a30b66 0x24ac498893505c6) (w 0x2dec70583551266 0x1a8435386a50d36 0x89448588d706b2 0x1f363538baa8d0f)))))) (q (q (q (q (q (w 0x1d6468a88010d1a 0x16cc4ab89630eae 0x8941aa859b0b46 0x2a14614885a9143) (w 0x1d843af8b190bd6 0x22445084a312c2 0x1a6c4a9895912ba 0x243c46d86a70d4a)) (q (w 0x7040de81370d0e 0x7541c281b7025a 0xc94194831f061a 0xc960db8c22863f) (w 0xebc4a7431f863e 0x1a1c0db89268d0f 0x16a46f9431f863e 0x5ac1ac48a18b36))) (q (q (w 0x1a1e3438926927f 0x2544500c3ab124d 0x162428784f4942b 0x1d5428c870e94fb) (w 0x30bc5a74ad58eb2 0x2c663b0875f085e 0x28525eec22503a9 0xc7c4a84bed863e)) (q (w 0x30ae2d08b189853 0x30be08481670359 0x313621784a508a1 0x3132592c0a91649) (w 0x22cc3914df3828e 0x12942178c129167 0x393a609c7610ebe 0x1bf41714e21964a)))) (q (q (q (w 0xd52717c3550eaa 0x304c5524e358602 0xe3c56b4e4580fe 0x395628784f09ca7) (w 0x1a4a59fcb3f0e1d 0x1d5411b84790d36 0x8da72bca470eae 0x1d6412c86930d36)) (q (w 0x396672b83d70a32 0x391472dc6a112b5 0x2fb44f7831f0b46 0xa0c1ae4e459852) (w 0x122c213859901c6 0x342272ec07f0ec2 0x13a41ae8a85044a 0x17b42cd859301c6))) (q (q (w 0x3974555885b0bd6 0x294c722895715e6 0x2a94706890f11b6 0x6b40d781b5015a) (w 0x2fb418f87610ebe 0xe9c4a789ef0752 0x38d2529c12d1852 0x1a9c4a94e3585f2)) (q (w 0x8bc4ad8c4d1c8b 0x27bc0da88db027a 0x5bc4ab815b121e 0x294c5f683a7129e) (w 0x38d44a74e5d9852 0x397e72e8c29074e 0x398610181ff0509 0xddc3348e2f12c5))))) (q (q (q (q (w 0x2b2c1e086b906be 0x17ac4338861101a 0x1a6c4ae82a10962 0x397472f8e61065e) (w 0x243c0da88db0b46 0x59c0ad80ad12ae 0x27bc4a78a9d02de 0xc7c18687610ebe)) (q (w 0x294c61483a717da 0xcbe59f870c863f 0xf0625284b11325 0x1c362d085a31245) (w 0x1d843af82931aad 0x294e3af8de093df 0x2cfe490855711e5 0x2fb64d885571201))) (q (q (w 0x27ca614cc4d128d 0x129460b4de1894e 0x27ca60bc7610ebe 0x25144a48e2f8962) (w 0x23de4a588f711b2 0x14f401585610271 0x252636a8e38928b 0x115c12c84c71435)) (q (w 0x2dec3538d690472 0x252e142869b0d42 0x2dec6b484571435 0xb2c263825d0d42) (w 0x1cac36c42cb9296 0x80c4a54a1b8a72 0x62c0d981b10596 0xfbc0d6817d031a)))) (q (q (q (w 0xcb20c5c003015a 0x19c7308285078e 0x62c00480a9035a 0x2dfc181872b0a7a) (w 0x291418f869b0d4e 0x14e439586dc8317 0x62e522818b09ce 0x2a9a165ca3312a1)) (q (w 0x243c46d836f1b7e 0x1d7c4ae895b12c6 0x19ac43d885a9297 0x25dc4b98a2f0be6) (w 0x25b446e897112de 0xa141088e571296 0x5741e381b90786 0x388c5218003035a))) (q (q (w 0x1a6c35282cb0ec2 0x1cac29786a70d42 0x1d64388487b8a82 0x14e45b984df14fa) (w 0x1a8411c825910f6 0xf0c19086a50d36 0xfbc16583c7050a 0x2c940d6816d0012)) (q (w 0x19c004817d128a 0xf1c0dc82850366 0x2c94165818b035a 0xa141138009022a) (w 0xc9c59281d50552 0x388a0c5c2cb0642 0x384113c6a50d4e 0x21ee0898005035a))))))) (q (q (q (q (q (q (w 0x256c4a98c1311b5 0x28cc2d1890e9467 0x290c27489570366 0x2c405186a50d42) (w 0x62c089887b00fe 0xf6c60b40b18596 0x62e29c853f0a82 0x255c0a385a317dd)) (q (w 0x38340c584c909d2 0x1d843af81b3121e 0x295403f81130596 0x79c05188db10f7) (w 0x1d5252ac267000a 0x1cac680894b0d1a 0x6cc0dc83c30a82 0x1a6c35081ad0a7a))) (q (q (w 0x2c940f380250052 0x75415480b114aa 0xa041658321064e 0x253a058c94f0162) (w 0x2c6058893b075a 0x25724a5caab0915 0x1a9434d89591c5e 0x258449d81b911b6)) (q (w 0xc343b083ad11f2 0x2c605882cb063e 0x17de3c4886b0bed 0x122a435c42f0911) (w 0x13ac7114bef885e 0x36fe73081e69827 0xd4a058c0b1129d 0xf1c19682f90602)))) (q (q (q (w 0x8b4706ce6103ce 0xc7c08a81a50012 0x114271ccb250162 0x397e2178e5d8946) (w 0x244c4bc89811306 0xddc58c4e6392fa 0x22844b1895b12ba 0x398c4a9890f12ae)) (q (w 0x8bc34d8e570d22 0xc0c18086a71c6a 0x56c0b7813d03a6 0x2c9471c81ad02d6) (w 0x397c4ae48a18162 0x254c487895712b6 0x3984353822f0d36 0x4f418f88a1065a))) (q (q (w 0x38e40d6815b02de 0x23aa450c0b1164a 0x238434d842f1cba 0x235435088e90d4e) (w 0x4f445081b911ca 0x38e40d6815b02de 0x6b258cc0b1164a 0x2c640b381131bee)) (q (w 0x22745044b198162 0x21fc3674a09959e 0x164c21384c90ca6 0x216c2f5859b0b2a) (w 0x1d843af85f31412 0x282605681ac90ff 0x2b7470d4df7822a 0x5bc6fb800909d2))))) (q (q (q (q (w 0x6b256ec22f045a 0x37dc00481130506 0x3976058822d1c73 0x27044828e2f137d) (w 0x16cc5194e5f936a 0x398e487895712c6 0x15fc1ed8c5310a1 0x2dc18f81c898a7)) (q (w 0x108409c4e659632 0x2f2a09cc53d0056 0x16142648be10a82 0x10bc244882b1562) (w 0x26c2733c7610ebe 0x26a44d68c4f1c5e 0x399a734c30d1202 0x38bc4cb4e6b8782))) (q (q (w 0x23f44c78993189e 0x313c72f4e6d861a 0xf6c7348e6d1cd6 0x1a6c35382810272) (w 0xc7c18687610d4a 0x397e1178225016e 0x255c4ad8c4d12a5 0x397c58c4e69921e)) (q (w 0x399400480b115ba 0x4f40d381a502ce 0x3976058822d1cba 0x38e2577caef0359) (w 0x2c41168e5d02b6 0x5ac0548e0c9c73 0x16846164e0d8006 0x255c529875f1246)))) (q (q (q (w 0x263452989149cbb 0x1cac7208e5c9cbf 0x1504286833305c6 0x36c471a83550992) (w 0x5bc5bd8b5b0052 0x37dc7308285027a 0xf1c1e181b3015a 0xc7c0588e0d1142)) (q (w 0x69c1ac4e0d9c72 0xf1c1e18e0d1b7e 0x22860588e391142 0x2c471c83c31c15) (w 0x62c5524dbf9142 0x59c0d68b1900fe 0x36fc45081130162 0x2c66071835c954b))) (q (q (w 0x38e44508167154a 0x5bc1ac48a18162 0x36fe4508e4e954b 0x5ac0d381390011) (w 0x2b7c1158cdf1c16 0x4e61e181b90d3a 0x236c706c08b1cc5 0x186472f8e411276)) (q (w 0x244a28adf0d46 0x4f40b381a709ea 0x14342a084c90372 0x14c429781390e56) (w 0x2c44508dbf189e 0x398a71cc0b102d6 0x1fc00480af148e 0x19ac4f74e5d80c6)))))) (q (q (q (q (q (w 0xd644468e5c9cbf 0x1cac09c8e39035a 0x313c05885310a5e 0x36fc1e181b91142) (w 0x38e601181ac8273 0x223400481150a7a 0x39761ac822b0452 0x383646d8e0d12a5)) (q (w 0x250c4a08e67128d 0x1bf4360849d1c1a 0x24324a3c6db0e52 0x23644a189411852) (w 0x251c53e8c411c1a 0x9641a885fb0d52 0x236609e8c4f0456 0xb8a486ce6911b5))) (q (q (w 0x243434a83551292 0xfbc1f98cc911b2 0x59c29e800907b6 0x397409e81a502d6) (w 0x313c19080b10272 0xf0c0dc83c71142 0x139c70941399b7e 0x2c409c816f09d2)) (q (w 0x4e66df83c30642 0x126446ccc250359 0x2cc0d6449987e6 0x45471c490d984a) (w 0x37a424c890d1283 0x2c41ac83570452 0xf0c0dc88a1189e 0x62a24cc1391b7e)))) (q (q (q (w 0x24ec46d89530116 0x5ac0b3800916c2 0x6e409c8499034a 0x6cc4508dbf0162) (w 0x2bcc70941399b7e 0x25842ab8e088317 0x12663b0875f11f2 0x4e4450893b063e)) (q (w 0x24642d989b28273 0x1af43aa48a18e1a 0x251e34a8d389287 0x1d524a4c69512b9) (w 0xf545b94c298dfa 0x1bdc33887429a73 0x1f043c488a91036 0x3ac0768031005e))) (q (q (w 0x1e9454481270252 0x16cc2f4886710ba 0x236c4ad89630a92 0x1d843af88f9121e) (w 0x337c614831f061a 0x1c54627823d04b2 0x36fe36183591c9e 0xc343b0869511ed)) (q (w 0xf844a948f7863e 0x1a7424c88f69bd3 0x62c6df8335046e 0x25541ab835901b6) (w 0x126618f877b01ea 0x1262421c8431b19 0x393c0d981b9034a 0x38c59c44998272))))) (q (q (q (q (w 0x2ed42c987571982 0x16cc4ab896302de 0x23de49d859b0b46 0x257472b8e5f12c5) (w 0x1a7434b86d512b6 0xf8421389590b32 0x254c2528c170916 0x24ec0c58009015e)) (q (w 0x216c55581b911b6 0x6cc48788f70bd2 0x393c47c85490ebe 0x18c03f83570ec2) (w 0xc7c09c895506b2 0x16625dac499035a 0x14071890d092e 0xd5c72781b9176a))) (q (q (w 0x12640d6835900c6 0x337c6278960892f 0x17cc301895b0e4a 0x134c6c786cf0bde) (w 0x145f8890d12be 0x227442081b9061a 0x17a442f89e310b6 0x1d7c0d9890f11ee)) (q (w 0x1d8472788f90a92 0xd640318357059a 0x6b418f813912aa 0x17be24b89570932) (w 0x1a74301c3e112b1 0x2bc4a98a33182e 0x125c4ab85ef0012 0x6b41ac807f00c6)))) (q (q (q (w 0x23e42a481b911b6 0x12640d9890f11ee 0x4e4727831f12aa 0x126634e8958892f) (w 0x226424684050d75 0x2f43cd879d1556 0x129c3b0875f0062 0x23de04588da8bdf)) (q (w 0x1a4a519c27d1c69 0x1d541178bb588f2 0xb6c1a94cc18eae 0x36fe371895e86a7) (w 0x257a61ec6e51879 0x2ed43ab4e0985be 0x1a6c4ae4bb58eaa 0x384e2ab8d569c1b))) (q (q (w 0x38e629c8be1022d 0xabc0f0809f0509 0x397612c81d4855f 0x11cc72fca830b8d) (w 0x300a731c519190e 0x300e3988733083e 0x7d41778461106d 0x1d143a186b5048e)) (q (w 0xca41bc7670d6e 0x732006c40d001a 0x2f4121800d0f2a 0xf4c26340338176) (w 0x1bf427a4243898a 0x7ce1f081f2898b 0x1ada263c4a30bd5 0x399614887958c3e)))))))) (q (q (q (q (q (q (q (w 0x2a062938a810911 0xb5a733c3911bbd 0xf22734c2e90192 0x398c3ac4e6b8712) (w 0x1a5c3224e638eaa 0xe2c3aa46458d82 0xc9c7354e6d8e12 0x39c633f87549cdf)) (q (w 0xf62739c42f0b05 0x5942c94e75897e 0x21be437860a9cef 0x13d4649800507f5) (w 0x1d9c3358c669cf3 0x39ee6808dea98cf 0xb8273ec2190c9d 0x17e45964e7f81c6))) (q (q (w 0x3a0e2cd87589d03 0x15042a38737126d 0x6fc02e807c9d0b 0x3a1e1e984170186) (w 0x3a263b4876f1395 0x28362f98a0d0ec5 0x3a2e4b0854b11f1 0x258c44c8a591c05)) (q (w 0x75425887090d76 0xab415982a912ba 0x380e0dc88db050e 0xf9443981dd0c19) (w 0x37cc26c886f1146 0x20ec3e184c90be6 0x2a4c4a98be712b6 0x116435386a10f06)))) (q (q (q (w 0x1bf44ac83d912be 0x18f431c863f1a92 0x24ec0ea83a303d6 0x1874372890f075a) (w 0x2c439983070e6e 0xe8e19b868712aa 0xa1400180291b61 0x95452a8b2503ce)) (q (w 0x380c1e483a3039e 0x2c439987370c3a 0x15242aa854f12aa 0x15040d981b911b6) (w 0xe9c4a887610ebe 0xcdc34383ad1276 0x2c42ab89608163 0x155c47f40b191f2))) (q (q (w 0x1b5407182e48747 0x20b440f42e585fe 0x20b62f9876109a6 0xe8e74583a31349) (w 0x262a437c42f1385 0x2f9a47fc8fd0a92 0x24124d2c535082a 0xe541e44a558a92)) (q (w 0x384421c4e038552 0xcdc0db82ca8873 0x2c61d789270162 0x3a3629a84150e6d) (w 0x2282747c3e11779 0x254a748c59b0b26 0x1f2749c95d0946 0x4fc487407d80be))))) (q (q (q (q (w 0x3a5e0a48e3a9d2b 0x254a74cc09512a5 0x12e425f8e9b91ee 0xf4c1eb856c8973) (w 0x30c62988c309d3b 0x29f24a6c5191299 0x7c40064a7d81c2 0x7c63b58d0c801b)) (q (w 0x2d4a602c5db1809 0x1d946ad4b538ece 0x2d3e3b38b4e9a1b 0x1a1a6adc5d71b19) (w 0x176426a4b25964a 0x207e2ec881e89ab 0x309a63cc5db18f1 0x10646704c278bc2))) (q (q (w 0x28d62ed8a3499c3 0x33fa66bc5d919ad 0x1d946e64cff8bbe 0x37361d38dd49b1b) (w 0x35da6b9c5d51ae5 0x1dcc2634d778ba6 0x37563b68e64898f 0x3a32732c7770775)) (q (w 0x1dcc6344e8d8ac2 0x233e2ec88ce98d3 0x371a662c3a71989 0x1a843e64dc78eea) (w 0x283e3b68a0e8f9b 0x225a5d0c7651741 0x1dcc46248978bb2 0x2ade2f08ab6918b)))) (q (q (q (w 0x2b8a646c76d1919 0x174c5f14ae38ed6 0x29762e78a5c97c7 0x355a65ac76f1969) (w 0x1dac6e74d578ee6 0x36be3b48dae9b9f 0x27c2370c5b70dc1 0xea43e849f18bb6)) (q (w 0xe9e1d38cd48fa3 0x29fa553c773154d 0x17745404a7f8bbe 0x30363b78c0c9503) (w 0x2f5266ac76f1c25 0x17740cd45df8bbe 0x27961d489e48337 0x20625eac7771409))) (q (q (w 0x1d9c59048198bc2 0x1cb62e9872c9643 0x472691c5e11a45 0x285208cc119000a) (w 0x1dcc5e4411d9c42 0xebe1d78a349793 0x29ca51ac5d71b1d 0x174c2634a738ba6)) (q (w 0x323e3b68c8e898f 0x331268cc5bb1a31 0x174c7004cc58b9e 0x38060038e2c9b1f) (w 0x2e92462c5d31189 0x1da45274ba58bb2 0x29763bb8a5c949f 0xe9a468c5dd11a1)))))) (q (q (q (q (q (w 0x177463043a78ed6 0x2da62dd8b6898c3 0x32aa4f2c77513c9 0xd944ed4cab8eda) (w 0x388612c86929c27 0x38b60dc81c10231 0x1a9c4ac8cdd12a5 0x22c2464cdd8d4a)) (q (w 0x3a7e2e883e1094a 0x25e3bf8799012d 0x11523ccc3351a41 0x1b6a750c0690b16) (w 0x31f2751cad10e26 0xddc5714c7d803e 0x1d843af85ec95c7 0x1a944ac4ea58162))) (q (q (w 0x258a754c3e11d4f 0x216c7524eab8cd6 0x3abe18387309d5b 0x1d8404283e30919) (w 0x2ef403f8b149d63 0x24ea58ac75f182e 0x164a759c3ad1d4e 0xf847594eb58b36)) (q (w 0x1a9449d4b15962a 0x24ea75bc3ad1d67 0x3aee1d68eb98d42 0x4ac0f781f90c1d) (w 0x1cc05c83690f02 0x16b40768185030e 0x3aec4ad842b1526 0x305c24480830ef2)))) (q (q (q (w 0x4f475b895907c2 0x23e443680b10ec2 0x1e940d9890f036e 0x3ac475288670f5a) (w 0x1a1c16581b911b6 0x2c5419b8ead1556 0xb2c0dc88db0162 0x14aa039c3370d0e)) (q (w 0x1d8403980f91d52 0x21041d6893b0162 0x1a1c0db88f91d5a 0x396a039c3370596) (w 0x243c1d6893b1be6 0x1a1c0dc88db0366 0x327a05cc3370596 0x3adc4ac86290be6))) (q (q (w 0x1f2405c883d1952 0x3e4650877d104e 0x305c5de840f0106 0xf2c1e6803107ba) (w 0x1d843af8eb100e6 0x210455583ad0162 0x6dc47c8ead10da 0x3a9442f81b911b6)) (q (w 0xc619b82cb0d0e 0x1ce38487f712c5 0xeb449d887b1649 0x1a1c16581b911b6) (w 0x1b940394083866e 0x256430f89610e62 0x75435d861d1d6e 0xacc15482ad12ba))))) (q (q (q (q (w 0xeb449d875f050e 0x218456581b3121e 0xb2c752885d1512 0x1a1c01889550272) (w 0x2d6c1424073866e 0x5b426480090472 0x255c16486c91c36 0x1a844ad8df30be6)) (q (w 0x380c37e874f12be 0x1cc43728daf12c6 0x1d8430e861f12c2 0x2b3c1d6893b0162) (w 0x6e446d8ead113a 0xf241af81b3121e 0x1a1c165813900e6 0xc44aa8083066e))) (q (q (w 0xf6c0d28d5c8173 0x255c30582c90d92 0x1a844ad8df30be6 0x24ec37e874f12be) (w 0x2274567886d075a 0x243c0dc88db1d5a 0x4e403983c90366 0x30344b0803112aa)) (q (w 0x1a1c16580b10ec2 0x2a0c4ab412b866e 0x1a843a9895b1be6 0x30344b0812b172a) (w 0x6e446d80b10ec2 0x7544ac81b3121e 0xe4c1d6893b1c06 0x255409c80730792)))) (q (q (q (w 0xcdc34382cb0062 0xb5403881888257 0x2bdc43f82e9067e 0x6b45a880f512be) (w 0x124033806b12ae 0x8e42cd8df30cda 0xa143a9895b0422 0x23e405882010d42)) (q (w 0x1e940d9890f036e 0xd7c75288670f5a 0x1d840dc88db188e 0x7543348ead1556) (w 0xe4c1d6893b1c06 0x255409c80730792 0xcdc34382cb0062 0x257c70d8e2a80e3))) (q (q (w 0x236c6f985f312ae 0x1a1c0d9890f0372 0x396c2f883370596 0x1e043e181dd0c1a) (w 0x1cc44b08de10626 0x24ec09586e500e2 0x6dc47c886d075a 0xc44aa80830272)) (q (w 0x3ab45558761188e 0x2b2c724829f0532 0x236c3af8ea510c2 0x2e46bb86690372) (w 0xcdc34382cb12b2 0x2f8c72d40318162 0x2e401889630b66 0xeb449d80b112b2))))))) (q (q (q (q (q (q (w 0x1a1c16581b3121e 0x24ec7068eb7066e 0x187c4ae4031875a 0x1ce2f9860c80e3) (w 0x3912041c3350791 0xc61d6893b0062 0x129c058c1b911b5 0x1a9c4a9869b12ba)) (q (w 0x1a1c1d6893b0596 0x236a018c031066e 0x4ae0dc80b98962 0x23c20c2ca590bd1) (w 0x24520c4c999094a 0x2342100c8d5094a 0xf844de4239885e 0x2a245a742c99332))) (q (q (w 0x21c424642cb90ba 0x187c6fd852a867f 0xeb63b0875f07c2 0xf2e251875f1d1d) (w 0xf363de87e90639 0x2f2207c0510f09 0x21e43184489810a 0x18a621785848c1f)) (q (w 0x1123d6c42f0ca5 0x29c06147e98846 0x1fde06c8356814f 0x310218dc31b14dd) (w 0x2204329483d8cfe 0x21e6345875890e3 0xcbe345832f13a5 0x99243dc69b1845)))) (q (q (q (w 0x287c05e407b80f6 0x287e1548d209103 0x271257bc5110e21 0xdf24e2c9c90dce) (w 0x24ba3fcc7bb0ff2 0x7542d082ff1986 0x296415685eb0e66 0x150462788990792)) (q (w 0x12c46ab89370d72 0x1d7c47a88d719aa 0x21ec4ae8c230ec2 0x1a1c50a81bd037e) (w 0x2ec0448e44962b 0x12c435c889b0f3e 0x243c0df8b1511b6 0x91c33b837b049a))) (q (q (w 0x2574611875f047a 0x9361af8a1510f6 0x139c1be82e705c5 0x39dc3fe835701c6) (w 0x25544ab880f02ca 0x153c2cd85a10b5e 0x28bc2f585490aaa 0xd7c01887610ebe)) (q (w 0x1bbc307437b8962 0x21fc3668c8f07fe 0x257c264859b0b72 0xa7c5a885990b2a) (w 0x19445a986b5084e 0x8bc166895b0cd6 0x5941ac83570422 0x1fea1bec4b10ebe))))) (q (q (q (q (w 0xbd43fc47c18f82 0x19ac5a98743053e 0x168472d80310ebe 0xd7c611837d12ae) (w 0x216c44e8acf0962 0x217454488611596 0x236c0de88f906f6 0x2574126890f037e)) (q (w 0x1a1c50a83b510f6 0x152407e8cdc853f 0x216c420829f12aa 0x249c46d88f906f6) (w 0x25741da8c230ec2 0x6f40df824d10f6 0xa7e3438a15121e 0x1b9c4b0437b8b66))) (q (q (w 0x1fee3508c228ff3 0xf2243fc6a71845 0x75458ac327055a 0xd640348176964b) (w 0x14646984be39c16 0x323e3358e5a988f 0x1a1c0ea822515ad 0x187c3904c9f9846)) (q (w 0x323c6d286b89953 0x308c3af81c3063e 0x128c14f817f06be 0xdec26388611596) (w 0x335650a887b12ba 0x1ae40fb87dd0545 0x323c251875f071a 0x39346118cd5016e)))) (q (q (q (w 0xa7c1bc824d076a 0xdec26388611596 0x391450a887b12ba 0x323c611424d9846) (w 0x257214fc87b12ba 0x255a151c87b0946 0xd6409e81651856 0x21ec4ae8687070e)) (q (w 0x1fec4ad824d142a 0x1b621bcc87f12a6 0x139c5f0437b89ce 0xb2e16584c68fbb) (w 0x254c1bc890f0b66 0x25743fd895b10fe 0x39121bcc24d10f6 0x2d3c4618a59098e))) (q (q (w 0x256c126887b12ba 0x308c3438379045e 0x2b3c67286508ff7 0x2fe4399487f917a) (w 0x15042ab8961172e 0x165c07e8c4297f3 0x19441be842712aa 0x2104567889d1596)) (q (w 0x355c42d88610532 0x1d143728bf90bda 0x23e41ab84b110fe 0x6fc0de816511b6) (w 0x16844878957070e 0x1d7c3fd859b0b66 0x285443d895d0ec2 0x894108829f049a)))))) (q (q (q (q (q (w 0x1a1c1bc822f12b6 0x1e1a126c9271846 0x5942ca429981f6 0x1d843af8d52853f) (w 0xdf62278c1a86f3 0x165e5a7889f16a5 0x206a3b0c5cb16a5 0x104c5ae47fb9ac2)) (q (w 0x13c243fc5390a7e 0x361c387489f8b12 0xc0c5aecbb515aa 0x162e2c58be297f3) (w 0x106e20d84190e6d 0x30ae5ae825d15a9 0x1662621c29311ad 0x132475a4c8f884e))) (q (q (w 0x1d9445f8d0c99ab 0x160461e87469a63 0x27fc42988bd187b 0xf844954d539452) (w 0x312e4ff8c4a9b0f 0x18e43988da90e6d 0x14445f04da5864e 0x8da388cda90e22)) (q (w 0xe2c1ab4da98cb2 0x19c0358b509b5f 0x37ce19687329bc3 0x24626fdc88d0db9) (w 0x67c1d78e8f827e 0xf2435f8d989d4b 0x83a754ca611b33 0x3ab6002804103d2)))) (q (q (q (w 0x3a943658ad90f65 0x25a44d1899d0be6 0x4fc48e49a3933e 0x1fbc1a183450432) (w 0x25b275acea50f62 0x259c217897311a2 0x268c75a896f12d6 0x2fec27780e5059a)) (q (w 0x4cc43d892702f2 0x3ab40db8565025e 0x37c449d83d9097a 0x284c34d841b073e) (w 0x150434b86c1096a 0x1d3c3a686fd0e0e 0xd7c39887370dca 0x18f434a83970712))) (q (q (w 0x5e675482bd1b32 0x25a225ac6fd0e61 0x25cc4b6896b0472 0x3a7c4cf423992de) (w 0x9e410c88e9136a 0x3a943da87d5105e 0x21ec25a89530472 0x150434a8697124e)) (q (w 0x1a6c49d8bfb0aca 0x83c0eb839f0712 0xe5c0e18737026a 0x3aa431e82bd1b32) (w 0x4d459c8b26826b 0x106c70b87370aca 0x5e4398874d0d82 0xaf431e81c3096a))))) (q (q (q (q (w 0x1a646cc83971d52 0x8e62f989a8826b 0xc03681a91c45 0x4544a0853e91a3) (w 0x350c27a88d10012 0x5f40018e2291a3 0x2bfc725417d89ea 0x182472149418fde)) (q (w 0x1f4c4158279091a 0xc44a746099282 0x237404586089283 0x23b24b9c94112da) (w 0x2504304808b1c8e 0xd1c3f88ad912b2 0x25042c784c912e6 0x254c4ad839f161a))) (q (q (w 0x234409e81a502fa 0x24ec261856d08ee 0x106c70b8737046a 0x1a5c360869b093a) (w 0x1b943a7874d0e0e 0x4d40db86990e62 0xe5c1ca838906be 0x5e415e8d990d2a)) (q (w 0x4d6754863d096a 0x1b0420d84bd07b1 0xaf46cc874d0e0e 0x4d43988ea90c7a) (w 0x3a3a09acea90c7a 0x367c09a417982a2 0x106e1c4835482fb 0x4d223bc3890ea9)))) (q (q (w 0x1a6c49d4609989e 0x23e42a489f08fe3 0x23464aa895f12ae 0x21ec5fd892719c2) (w 0x171c0df81b30986 0x1c1c3f88c290652 0x1ca436084730d32 0xadc09a83950eaa)) (q (w 0x2a0a476c17d0c12 0x1b0419481c3097e 0x4d41ca87550e52 0x16fc30482b702fa) (w 0x97391da 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(6,1188999232510689289),(24,516155),(25,370242004494155684002153376734995344924686),(30,954875282531164297),(43,12175256455500821782571),(44,774704907479539853),(56,131949516365927),(57,13208386729564038815782),(61,4787153802823830210221431613161610),(62,918845935957803149),(65,9150454358653925695640),(75,23575750664013640577925126),(80,7933036814230610911367),(83,62871780364736984255660168),(88,12953313296),(92,9664602193),(115,85837127803408787347546131),(140,117658348617879),(142,105562915332159),(145,389328223416177169592833102629515731017742),(149,106113543315537),(154,1139547611097211064),(156,118209916428351),(188,981870484633411611),(189,1121530463943221474),(190,1139547611097571521),(194,1932114615195107416),(196,1135020365459718225),(197,8929070911222122234002),(199,121508115734677),(205,255042247670909128711262617617),(230,222104838832168),(243,6494042137350315819142),(248,1441220604597854256),(249,7302553858654636807933867944697928),(256,927827294809628700),(261,1049444828667314345),(271,17531121683048928624328710),(275,968389380350853254),(281,837765199746654363),(284,8486484121854260568154),(289,131955422773392),(292,47189460052425859839010432891090083866),(294,10604224575),(296,1020100375767538236669171064861),(301,38689094494810157191938090),(332,15089576277628300705802),(335,990912328102273181),(337,86866855059519),(338,33851841631294956146851856),(343,788223404620783751),(348,132503232192657),(355,1080969475564880016),(356,9298194954321929101383),(357,4612194984015327518780),(370,134704335896755),(376,316950432457304545898778787869),(379,126034796609696959604080660),(397,299606879753503323454850826265),(399,12416393279),(402,106114550276159),(407,76473708765689468830515373),(408,136352328261784),(410,136351858401432),(415,13245185627274198171662),(425,6936818044362321772691),(444,1585329197415915537),(445,1099011914909573335),(446,1058466323049701515),(454,1657386792527921231),(463,95),(464,128646820257835),(465,136353804386393),(467,563001634830377008),(470,2454451367623817491130021256298518),(471,1288079525166702606),(473,14757683523982301970462),(476,96718677800186443045756969),(480,131955220422673),(485,34155954829757059619610646),(486,2361439975203838165016),(487,7600923336362504347663),(488,216059672625224),(504,1040450275608510671),(519,1823999081979174918),(525,1139516821147631786),(526,1878064824006098994),(540,262466865186226001313681178634),(541,32039854976035745423245318),(547,7600896314770914394139),(552,3357667750071486357530),(553,42041582025015593858441730874942767240),(562,134154512908402),(564,120410617782426),(565,1139516821147066461),(571,1139544861982597307),(580,82209907568657337390530567),(585,10551947471814895312910),(586,1139531116342476954),(587,56826413437432737830223935),(588,1925222),(602,1139547611231748280),(603,15975159617400802197542),(604,1085482422650658831),(608,1135039056150757441),(610,76473745672675772358877330),(611,193521630543951),(613,27506272503542194532073478),(615,626472924476854018960980017339),(618,104576031414278396255133725),(620,916177787583101432530488442964),(621,34457559077345613054541842),(626,990912328840200339),(642,66196621656182437750923407),(644,10551929457416385806361),(645,126034796753829742013726740),(669,972895731106103367),(687,119311441690777),(693,136354006221005),(695,136354006220952),(696,62476312257366017395436919340032163912),(709,547230857286301562250231775387),(715,37783101309053563100954672),(730,37480131907821365445066780),(732,121510733349021),(740,138553297944732),(741,3023201),(751,123623216985053249499414538),(759,279798327856941718981478326286),(763,4206317070397085155368),(769,126449676312647),(772,1139547611097211052),(775,36271648864101102147436584),(788,104576031423285595711594522),(789,7160000111673110308158931550593053),(790,104575551798932480008347677),(791,7627077366491404415415201427030088),(794,1121530463808970968),(800,9150666052579047956630),(802,74962293209714411527602344),(804,1085473625619234989),(825,114852675792886373519163437),(828,14610325769466728251436),(829,37480722275689318188646449),(835,12483543103),(857,316949224232488240312916361272),(880,9335147000265996673211),(888,37783396502006285545832488),(902,138548934844507),(904,9298262528113656627335),(907,940873120095347690419899826265),(918,193521630511183),(922,1121530463204868153),(926,1247046469598402444111371694857565554346160133588142177020594382037064),(941,76473708738656327737770163),(942,1695856),(944,13023964328121953026096),(945,233105055793214),(956,213856219643910),(957,117657945956491),(958,216055242899462),(959,218254266155014),(960,213308745809960),(961,220457719136328),(962,222652312666118),(963,224851335921670),(964,224853617901608),(965,3023169),(966,576512435524599870),(967,3547451),(968,21270183513565901537836806884918157372),(970,111225898316026438285582384),(971,3350797),(972,9150454358104169881752),(974,3514641),(975,3547409),(976,3186967),(978,3547417),(981,3514653),(982,13355924648408021327914),(983,3383583),(987,3514655),(988,4722789855321559056398),(989,218256548134952),(990,216057524879400),(991,237503102304318),(992,174276083023912),(993,3186983),(994,990912328437547147),(995,3186987),(997,218258695880776),(998,990912328639283375),(999,3350827),(1000,38688024574640084908064782),(1002,3481903),(1004,3547439),(1006,1094495120471548039),(1007,3186995),(1010,3350835),(1011,3285329),(1012,1049431082355728518),(1014,3383611),(1015,3416379),(1016,1974318),(1017,128107534688406),(1019,846779546229465235),(1020,136347831410803),(1021,34155253799430815851380785),(1023,3318087),(1024,136355885244595),(1026,3121473),(1030,3547457),(1031,222656742391880),(1032,3099395317538511470598),(1033,94905289007684416478355482),(1034,68725584363582),(1035,106115288629401),(1036,2596373760651725951946609912168479),(1037,224306009833544),(1039,100949254004974105169363023),(1040,96718788228421268221132829),(1041,3187019),(1044,3023183),(1046,2353044272575195520487022754652223),(1047,3481935),(1048,3514703),(1051,63145794036037720617211347521329856569),(1052,3187027),(1054,9335137998014611202235),(1055,36573880323514957748928556),(1056,3383639),(1057,316947410142773538019747749910),(1059,3514711),(1062,13356005721448725102666),(1063,2842911),(1065,3514715),(1067,1040449725516685447),(1068,70729097265498520244568235),(1073,111225898316026438285271081),(1074,539798683541831705747122258066),(1077,100949253964441708053258310),(1078,3383655),(1079,9298212923638247186507),(1080,1562807901146923050),(1081,3481959),(1084,1139543211641372845),(1085,16174530623),(1086,3416427),(1087,995413729243398294),(1088,13614057440757258764296),(1092,200666509836360),(1094,1053958323832209555),(1098,53174251825758666165099982740552925240),(1099,32342381650910976496230442),(1102,3383667),(1103,8154424767462272884882),(1104,138553096110173),(1111,176480206962750),(1113,38690090862203211298308152),(1114,517286690623895503302918893763445859770450),(1116,316950433158366405036788400176),(1117,316946806196318507278103183408),(1119,209465555796030),(1120,132504104632497),(1122,508957341333971006),(1123,8634062630277010899082),(1124,38690238436163497690366014),(1125,230906032537662),(1126,626471715551056930027127570625),(1127,316947410474810426097557692478),(1128,73148055830955089736228878),(1132,6604650535400697315462),(1139,1080990364070625361),(1142,9335174030110232363201),(1147,79170139185167),(1151,963883580156223566),(1158,510085402036187522577743298694),(1170,105564794503231),(1182,1121530462130905240),(1183,846779545692659851),(1184,1523775),(1185,1139544862318100657),(1186,5050852365374812762992500056113287),(1187,1974499),(1188,1925232),(1189,15237433987234829778958),(1190,134706416558269),(1209,9335174030110232158366),(1218,8929206021953145167936),(1234,8597218685024632193230),(1244,8929260079443331440723),(1250,9298249016208954138736),(1254,1094495120471548102),(1255,864786795631353905),(1256,1504246261309063238),(1257,1139544862318100653),(1258,14832836817),(1259,91276186993368266130579473),(1260,126451958292585),(1261,4722789856972907184176),(1262,1117024659184681049),(1263,116560246309013),(1264,133605831188693),(1265,3449209),(1266,36574175471422335386845231),(1267,3088753),(1268,1117012018828288152),(1269,932332543839166598),(1270,3383599),(1271,4169450597800854544401),(1273,36574175471425634928361497),(1274,38690090862203211029807160),(1275,1585315452715278367),(1276,13872496542763753201752),(1277,2892063),(1278,13023824688490857283598),(1279,227057741840446),(1280,10603733055),(1281,38690090862203211029659704),(1282,576512435524665406),(1283,576512435256164414),(1284,788217356300238983),(1285,1080950781651853342),(1286,316947410622438425180156444710),(1287,36574286196931022201487422),(1288,1058466323519676623),(1289,119311240405195),(1290,12886196287),(1291,202868486029374),(1292,116562259992721),(1293,75264598406562216347639958),(1294,3547423),(1295,869297544769167533),(1296,37480722275684918531293224),(1297,747772610141253106745984901134),(1298,96718788444595699803684911),(1299,1080983767806247005),(1300,235304079048766),(1301,11179150281119902154766),(1302,8855139778499468304443),(1303,1585329197550338065),(1304,968386083359498375),(1305,842274847292006575),(1306,12618090910408166268998),(1307,91277847263391892245962766),(1308,911162559004888571988586995760),(1309,1020099166546584232057572409392),(1310,1094477525801844870),(1311,4206091864026900660242),(1312,118211527385238),(1313,8486470663288824971407),(1314,102266997989522),(1315,139104596893867),(1316,316932297389292601654705995802),(1317,1139547611231568050),(1318,842269349062525062),(1319,4612172458869559615517),(1320,1139513522008596634),(1321,3357703783266551832602),(1322,1053925882802675799),(1323,11806492703664571375664),(1324,3514721),(1325,2892097),(1326,4612095889978306289712),(1327,2744623),(1328,139101174472872),(1329,316941063208379525779469582358),(1330,102814874558598),(1331,3383643),(1332,2892123),(1333,12802319643320634392602),(1334,3121499),(1335,3099395317540793450536),(1336,1139531116141191322),(1337,1504264403250921486),(1338,36574286084320138648584248),(1339,986404327542382734),(1340,11585361456711785209882),(1341,3449175),(1342,133055739748507),(1343,26599578080276728162492430),(1344,26599578134329822517215302),(1345,139103053766856),(1346,16644751449),(1347,2892119),(1348,3416445),(1349,9187573042176412975271),(1350,869293696008708268),(1351,106114953126063),(1352,842260551895761030),(1353,213310893555784),(1354,1139547611231617208),(1355,869297544769192109),(1356,1139516821147631770),(1357,103366643826827),(1358,102815008776326),(1359,28413151358205853660839984),(1360,986391133402873998),(1361,842269348257251467),(1362,986391685037899935),(1363,37783101309053563637825553),(1364,1139547611231699122),(1365,3383631),(1366,2892111),(1367,13023824698389683552270),(1368,3416411),(1369,136352327803005),(1370,1139547611231748312),(1371,34155069322977379661070353),(1372,136350046101534),(1373,16644571265),(1374,2031745),(1375,1572993),(1376,38689094629935189986885658),(1377,990912328639307915),(1378,1134992872366907451),(1379,8486340030308973068315),(1380,16644964481),(1381,3481969),(1382,109411541598346),(1383,3383659),(1384,133605831123122),(1385,96718788228421268019732497),(1386,9335169527061367193780),(1387,1089974476467503274),(1388,3449203),(1389,76473708734147778764562586),(1390,8080642281020750913695),(1391,126456253759655),(1392,9335038906177552973978),(1393,37783211921949166332739613),(1394,1139531115805270173),(1395,76473192009122789901680778),(1396,113810124980367),(1397,15200693644016407478328),(1398,13577366650333306880080),(1399,7932816108707785031814),(1400,118208171532426),(1401,102816753819802),(1402,8633918497494601515146),(1403,1135041812513841332),(1404,1918659564040838266886),(1405,32340684347767820887670790),(1406,113643749955256794804297784),(1407,3416435),(1408,91277847263391892178780174),(1409,7895922620561037049995),(1410,13651153631026661179442),(1411,1135028616293875868),(1412,316932297389292601655242866714),(1413,9150422825756194070571),(1415,990912328639144095),(1416,1094493471136465043),(1417,85222285721734),(1418,1121502422705234089),(1419,7600923318221502128187),(1420,950362337122140307),(1421,13577380161131920089105),(1422,599229175598864247485581377675),(1423,113643749955255696299327544),(1424,874060931337305936670510252112),(1425,1089992620221554834),(1426,9187347846801613250732),(1427,1139531116342493384),(1428,986406529451647123),(1429,1117027414004408500),(1430,1139547611231772898),(1431,990912328639144083),(1432,3481963),(1433,139104060407989),(1434,9335169527061367455956),(1435,103916332540050),(1436,1103514963975757970),(1437,134706416214162),(1438,986391134678106271),(1439,1116978479696125980),(1440,186372858675272),(1441,1049465171377447046),(1442,1058466323049865370),(1443,1139544860908855483),(1444,13577871088677286715472),(1445,1080959577744744497),(1446,1080943079768596527),(1447,14020088508102268911676),(1448,1094495120404332698),(1449,13577366650333239574576),(1450,3449191),(1451,7969961830324536705174),(1452,7084252354570109820987),(1453,118211594215559),(1454,626472622208523650349258932396),(1455,134704738697353),(1456,968389382498336903),(1457,133053592002706),(1458,8929066403223441719442),(1459,1089973925570625682),(1460,9335142501614171562171),(1461,1090000867967975594),(1462,9298280542513307254996),(1463,136903694032953),(1464,864792845294567576),(1465,9187577558973267247304),(1466,1914089222441615402),(1467,9335151511563212128460),(1468,15436898479),(1469,1859759),(1470,136355885326525),(1471,134156727500975),(1472,136905573728361),(1473,869297544030929050),(1474,139104060383445),(1475,990912329109119178),(1476,1121530462131003561),(1477,16913006721),(1478,1094495120471548054),(1479,1139539913039519898),(1480,232756606401022289577106423822),(1481,1094498968963555482),(1482,1121530462063894697),(1483,136905573990569),(1484,118211594494102),(1485,95667175546895),(1486,8154384215269987958920),(1487,134702725243050),(1488,37783396492988639521259576),(1489,869297544366366874),(1490,38689574245281106435366974),(1491,562999986703908926),(1492,27506161805062804009533446),(1493,8634067138824709456076),(1494,130304812941480),(1495,11806479192865823457309),(1496,846779546229530781),(1497,986391685037965471),(1498,9335151511563211866284),(1499,7505387856700126030729720984199195),(1500,109412682498185),(1501,109413823348873),(1502,4722762847470978908182),(1503,1288079525166702614),(1504,10551960980964509982742),(1505,1558314196654440474),(1506,1562819445750726744),(1507,38689094629935190389702682),(1508,1657386792527913033),(1509,4722762843622621134918),(1510,12987084340326780493897),(1511,12987084355170590228505),(1512,228707009282110),(1513,4722929484506019119133),(1514,423388948413816894),(1515,15200693646216236204092),(1516,38689094494810157191938074),(1517,38689094494809606832078874),(1518,842272098110234792),(1519,136343804387353),(1520,118761685926023),(1521,65893947393870761792094364),(1522,62870636635062723996123271),(1523,8486475169637500305608),(1524,8486470663288825380953),(1525,13577380161132188786736),(1526,1117012564556595289),(1527,100949253964441708053258254),(1528,1094478076094660755),(1529,75264487744112722557165768),(1530,13208413754460270772294),(1531,38689094629933541055152150),(1532,5132063722038993922395282962063532),(1533,927828394320977935),(1534,1139547611231781084),(1535,94904034426425421198606367),(1536,1080992019110232241),(1537,9187577558973266985127),(1538,12765561280205473407007),(1539,76473745663681217957617864),(1540,1058466873409683661),(1541,9298276039463033012434),(1542,4464634540575400067152),(1543,63140926257734053179022696360545189960),(1544,716152614832693386),(1545,73450730012249808406995078),(1546,316941063208379535128204140561),(1547,3246982779830578323470),(1548,1121530461929537689),(1549,986403780672577675),(1550,15089999637986056503336),(1551,12322934004626561294410),(1552,851282595832750218),(1553,11678236735),(1554,98416425255046),(1555,10551893428619366842385),(1556,1139547611231781052),(1557,626472622208523650349258932401),(1558,4722780864069048614938),(1559,842260551761551502),(1560,119861331779735),(1561,9003105606939157643476),(1562,133597307232307),(1563,1053937981860438159),(1564,1842029975445053484),(1565,186368428949510),(1566,517286691759710441107412338424200550645786),(1567,134156726722611),(1568,1139540462862344379),(1569,5829819707764255350814),(1570,4722789855321559089174),(1571,5111783788315420822729688700616904),(1572,15975456864323064266808),(1573,38690238436155800974508092),(1574,32342123337931752686698513),(1575,136902151184556),(1576,4722789856972907184184),(1577,492728548786953075409384194062),(1578,1139544860908806301),(1579,118761685827607),(1580,87420973490319),(1581,1666466560019808338),(1582,198463056855046),(1583,33853944816845430664527933),(1584,284758853980834210783664201807),(1585,38689094508322055585726493),(1586,37783101318056363772248104),(1587,37783101309060161110409278),(1588,13577366650333239771215),(1589,103916265373864),(1590,76473745650166570851860680),(1591,120960977551387),(1592,120960976511003),(1593,9335174027361318961352),(1594,118761685434451),(1595,316946806048744554688426737712),(1596,12765709898993713274909),(1597,103366642786331),(1598,118211594018951),(1599,104579868404601372392775759),(1600,6775131975356348764950071230414920),(1601,207997805689110650529914150922),(1602,972895731106177177),(1603,139103053611165),(1604,200664362090536),(1605,9335169527061367455961),(1606,113652604392412726822567977),(1607,120410617364555),(1608,8377170021389043361204896317169738),(1609,8929206035155875692742),(1610,15089792453708613804042),(1611,968386083359547545),(1612,1139544311555875029),(1613,1139544311555596466),(1614,12322848430735546228806),(1615,8929070907372690718783),(1616,1012735900909727103666564030482),(1617,6937420966373282454330931436748870),(1618,1067481768373346442),(1619,116008611299462),(1620,113643749955257346237980728),(1621,61147003124512628533347499552801423432),(1622,1630361895557636173),(1623,1040450275608510665),(1624,1715941833081323608),(1625,38690238436155800974721084),(1626,36573474445595293937795097),(1627,1058466873409495179),(1628,134702188298408),(1629,1094498968359354514),(1630,1035947225669755014),(1631,1139516821147566234),(1632,626471413208682846405227020459),(1633,986391685037965469),(1634,3357703773920434716701),(1635,1918668573440592896006),(1636,1040450275608019079),(1637,15200693613227263066160),(1638,846779545692643467),(1639,8855274911783164182555),(1640,118207768879242),(1641,8929215044004330766538),(1642,120406858768467),(1643,103367400792108542938767439),(1644,940873120095347681622732800057),(1645,73148646126798443791212718),(1646,12618361128035075940374),(1647,1058452027854921882),(1649,118761684885527),(1650,120960977158219),(1651,70730278001249820706291850),(1652,599233709292125307270466224332),(1653,1139514622124392616),(1654,968361341193699466),(1655,139100906021032),(1656,116008611340426),(1657,972895730300870791),(1658,55497418992198156086805039802011418694),(1659,1139544862318362829),(1660,136905573728345),(1661,133055068405939),(1662,6774859662702258768415708425093199),(1663,12618090908207934595091),(1664,136903762043084),(1665,12987084357369613451293),(1666,136903761952921),(1667,9298280542513911234761),(1668,1121498024121827481),(1669,96718788498638895332155448),(1670,14020088512500852293692),(1671,616564265785070719723181252782),(1672,1139540462862344349),(1673,28110587807869519404285958),(1674,1139539913106481325),(1675,1139547609687875765),(1676,9335110971468977643707),(1677,76473598085222830704124084),(1678,13651113095330943262770),(1679,940873120095311652825176965169),(1680,869297544769175725),(1681,465561775549407417097021457150760446427167),(1682,17531343052985563827470346),(1683,38689906390261073732845630),(1684,7018248577946078808968689353449498),(1685,1135041812513849533),(1686,1139540462862180509),(1687,1139539913106366621),(1688,37783396492988639789695036),(1689,8966135553747701547142),(1690,9335174031210750632136),(1691,139104597016685),(1692,9187577558973267247317),(1693,130306826453197),(1694,9335174031209609765079),(1695,118211594469399),(1696,8929215044004330725581),(1697,986403230916870298),(1698,1121529911972421813),(1699,1914087023150121030),(1700,9335174029561080512725),(1701,134704336044232),(1702,113809252556943),(1703,921139219441970303187357958226),(1704,1139544861915447469),(1705,40378910957826702094111176657683841050),(1706,1121523865060548665),(1707,4169450601101067157521),(1708,8929206035155875651785),(1709,12618090910408166268950),(1710,118210788769875),(1711,995415378108162204),(1712,1842034374364004401),(1713,4206114382025037512722),(1714,121510599155912),(1715,1121529913046376658),(1716,1121529913046393045),(1717,1094495119531794579),(1718,1094477525197996179),(1719,1801471740275482642),(1720,1666430276136091730),(1721,28723126303),(1722,1661898637552844880),(1723,508966138500808783),(1724,12987084355170590187600),(1725,13355924648406880313355),(1726,1089990971155439762),(1727,9335169527061703000269),(1728,1121523315305160857),(1729,7504798598752878612143434870915144),(1730,8966086009753687195827),(1731,7600770183740147687454),(1732,13023977838920633810992),(1733,38689795660254836148273169),(1734,11806479223652350410805),(1735,508955141706694670),(1736,986402131471908998),(1737,8965964399367460831366),(1738,8966104026902922125513),(1739,1139547609419415733),(1741,1139544311153000629),(1742,15975159623998677270554),(1744,1121523865061171369),(1745,1139544858761240749),(1746,76171514204268461733347497),(1747,106115557187752),(1748,1067448780742549642),(1749,76171514204269013099806900),(1750,106114953126033),(1751,1139513522210095258),(1752,972895730300936330),(1753,968361341394993287),(1754,134155586912370),(1755,16912195613),(1756,120410953375858),(1757,103916398944347),(1758,136350113390681),(1759,124258908258418),(1760,138548934615101),(1761,1058448728715903115),(1762,14362026009),(1763,37783101309046965024546833),(1764,119853948723275),(1765,1842004685268148230),(1766,11806492703664504217625),(1767,114859759342597481028894773),(1768,1747432393037717551),(1769,129205167022126),(1770,111225640025577860217970735),(1771,1819489987075645487),(1772,986403780672577695),(1773,102816485294234),(1774,9664340047),(1775,986391685037899933),(1776,1094495120404078731),(1777,133605831155925),(1778,1139513521471725722),(1779,1058449279075868826),(1780,113256610586695),(1781,981904030141407378),(1782,124259378307186),(1783,1139544860908757171),(1784,120960977551507),(1785,75264635255001721095913624),(1786,1139544860908757149),(1787,968370137823658119),(1788,1139514622124327080),(1789,73753441168057331587858579),(1790,38689094629935190389702730),(1791,1094478076094881962),(1792,1089973925906169995),(1793,1139516820946280621),(1794,15532703509397612847192),(1795,1121529913046163637),(1796,102816350888050),(1797,103366643761299),(1798,1433712),(1799,1892430),(1800,181972664418344),(1801,38689094508322055585660957),(1802,15975159617400802197518),(1804,986407629500252314),(1805,986406526565638286),(1806,9298023808193931870364),(1807,9298023808193931911324),(1808,1080994218401956011),(1809,8486470663288824971398),(1810,1094498968963571890),(1811,1094498968963571893),(1812,18438037404183536125165574),(1813,8966135553749580988562),(1814,117660697419921),(1815,36574175471425633317494801),(1816,968391031765778567),(1817,8929093429219252453522),(1818,102816753819818),(1819,1040449725651321031),(1820,7969961829221736317074),(1821,31131758528153741401669642),(1822,100949106390486919353589774),(1823,9335151499467107565724),(1824,5132053817913626334644123978662043),(1826,1433678),(1828,111225898279992691517685777),(1830,10603716655),(1831,12886327359),(1832,38689094571372449563402262),(1833,9335142475223274987690),(1834,995415378779332754),(1835,9335151508261589835914),(1836,9335106460720444039306),(1837,1433706),(1838,130304208887976),(1839,9335047913376606388380),(1840,833262149740863630),(1841,1139540462124204220),(1842,1441187619047702584),(1843,1139531114798727325),(1844,1378133375638200343),(1845,1139516821147680944),(1846,1139547610761617589),(1847,9335174003719671251113),(1848,1139544862318485692),(1849,104576031423286146071388186),(1850,1085484072456257681),(1851,990912328639144093),(1852,4908912642396202648349303235002568),(1853,9187460452737296728210),(1854,13355929156955920621615),(1855,116010960453811),(1856,1139547611231772903),(1857,139104060145757),(1858,8560117999400060117022),(1859,4219238909606520932819894937985166),(1860,16913465473),(1861,136349643120727),(1862,1121514518809747640),(1864,1135022565288525917),(1865,16107814993),(1866,85765866643483),(1867,2089234281818527575651939109789706),(1868,113252852031503),(1869,113259361722383),(1870,119311374590104),(1871,12322888959833657434129),(1872,1053963822531436699),(1873,9298276039463032750258),(1875,1433702),(1877,138546049294443),(1879,1121523863249158325),(1880,100948516031621766676881415),(1881,1892398),(1884,1925166)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573142,get4 s2573142 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573142 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd5c0c580e3118d 0x25cc552816f0452 0x4d434a869911da 0x5f430483951852) (w 0x1ee11d807a91db 0x10ac33e854f1111 0x2964245864f0bce 0x228c452882f1662)) (q (w 0x86411dc5f30d92 0x256425c88f912a6 0x13244a7895b12be 0xe7c355805f0b32) (w 0x254a215c3ff093a 0x256425c88f90476 0x1664264895b12be 0x10ac132821100d6))) (q (q (w 0x1a5c11e839f0d56 0xffc360849d0d32 0x130c2e3807b02da 0x166c13381b90366) (w 0xadc36084730d32 0x16fc64988d080f7 0x130c0e18bfb0822 0x8ee23989411852)) (q (w 0x8ec0df84bf1cbd 0x1a64239807b124e 0x1cac38386950d82 0x1cec3aa86e50e52) (w 0x30a415b81350652 0x1fc40be8609072a 0xe844a7407b91da 0xe5403d8758826b)))) (q (q (q (w 0x1e3203dc17d0c12 0x1dbc503417d8ede 0x51c0a8890a8477 0xe860a0891084cb) (w 0x10ae47c80fd12a9 0x2fbc4a944b9924e 0x1dbc2f244bf92b6 0x297c24544c38aae)) (q (w 0x109c328460984ea 0x12dc3df48898cd2 0x11a443f8592896f 0x107c4e648a389ce) (w 0x10644e648a5882a 0x112c4d248d18822 0x1b7430a80db0012 0x14644f087dd139a))) (q (q (w 0x2d4445283d91aca 0x139c2c984691146 0x131c04a89fc91db 0x268e2f08b9092e7) (w 0x27c601887670ec5 0x14e24fec03117b1 0xb7464d4a5f9626 0x2c4e14883bc961b)) (q (w 0x26d25c8c6e519f1 0x123424583e1085e 0x2d344e7898297b3 0x2d3651b895a939f) (w 0x3422161c2030585 0x1a841194bef8646 0x14e2119c6671a32 0x29ac2c14c9b81b6))))) (q (q (q (q (w 0x338633b878094d7 0x3992684c5ab101d 0xdc460e4d998632 0x367e1178e66983b) (w 0x1e3270bcd611159 0x16ac40d4d1f9a3e 0x385c37b4e438b5e 0x154c5e64e1785e6)) (q (w 0x34262d78d08979b 0x17de37386f30bed 0x77a723c1f90c1d 0x392e13882750022) (w 0x2238bc7170bc9 0x1f0c7254e5f82be 0x13243644e4b8f02 0x3a96598864e9d1f))) (q (q (w 0x3192754c5a10bd5 0x1de2756c54d0aa6 0x1eec33c4eb5829a 0x19ac75289f08cf3) (w 0x36766ce87be8f77 0x3922628c5d518a1 0x120c3054eb78542 0x1b8c56884f09d77)) (q (w 0x2a245588c3c95a3 0x1d9c2588ea8987b 0x1fee25487fa9d53 0x1bea75ec5a30c59) (w 0x18f439c44ff89fe 0x1bf43ab4ebf8656 0x3b0e3a5872e9d83 0x1e32762c76d1951)))) (q (q (q (w 0x18ca763c0310b46 0x3b263068611080a 0x1ada75ac1491d69 0x154c2f24ecb8cd6) (w 0x165e14985969d9b 0x96e018821904b5 0x13fe36584ff0d9d 0x3b3e048808d0f09)) (q (w 0x3b4634e85ff0c35 0x30f2769c39305c1 0x54453c85a102a2 0x10bc6024a798062) (w 0xf44425855a987b 0x12f625e8e748ab7 0x358a425c2190685 0xc41a38343019a))) (q (q (w 0xc0c18087548687 0x39d62f986ce9ac7 0x2a5425a841f1801 0x3b0420f8c869803) (w 0x1be276aca95096a 0x1be639087250a06 0x19f2392cc890cf9 0x109c24d4c8988be)) (q (w 0x2f4443e86529daf 0xa441d34ed98be6 0x3b7604a83ae9db7 0x26c276fc03113fd) (w 0x3332770c9cb0b42 0x12944cb4ccd845a 0x3b8e2f485eb0a8e 0xe92772ca3d12bd)))))) (q (q (q (q (q (w 0xe961ab835d04aa 0x5663bf87a702b1 0x3b9e0ea863d12b9 0x126a774c28f11b5) (w 0xa6c1df4eeb87b6 0xdfe3e0837e9ddb 0x4ea3e0c5a10e8d 0xddc48a4eef8a82)) (q (w 0x1b5436b817a9de3 0xf6431f873682f7 0x3bd6217895a9de7 0x23ba77bc76912c5) (w 0x3b8e77185e90a8e 0x3be649082011af1 0x16cc4e581891af1 0x10a6bccee31df2))) (q (q (w 0x128c47544238846 0x258a1e0c3c111c2 0x94c5c1424d849a 0x151c4e34d219a42) (w 0x3b8e2f585e90962 0x263277cc2dd12bd 0x17b42d08efb894a 0x107c2b64efd8bd2)) (q (w 0x3bfe39987310a26 0x249a625c5a11895 0x2f7c47c4f019d32 0x3c0e04a81a097bf) (w 0x1cca782c29113b5 0x30ca783c7090646 0x14842c04f098dfa 0x2e5c0ea452190a6)))) (q (q (q (w 0x285c35d4f0b8dfa 0x41c3be87a29e1b 0xc441b981cc820f 0xa4451283bd062e) (w 0x3c3e258895c8f47 0x281451485211889 0x211c2bc85288a43 0x15e65148a05188a)) (q (w 0x2a6e1aa8a9b046d 0x1f42788c541172d 0x21e2789c28f0116 0x3ba41de4879871e) (w 0x1ac32e8ca49e2b 0x2fae1488bea994b 0x3c5e4bc808b11bd 0x3c665f585cb098d))) (q (q (w 0x3c6e26385cb0719 0x3c21e7c291079d 0x131a078c0d30a3a 0x239278ec4a31b12) (w 0x277a78fc8f10b42 0x1840bb451d8a3a 0x131c52d8a249e43 0x3c963bc88849e47)) (q (w 0x206a793c80f1bad 0x124a794c5b10b5a 0x5442904f2b943a 0x3cb60a88c448a43) (w 0xc4414487891e51 0xb344fe4f2f862e 0x26340a389149e63 0x295c13583469e67))))) (q (q (q (q (w 0x204279ac80b0fea 0x118c62f4f378296 0x160a62fc7430e8e 0x2f443c68ab108b6) (w 0x140bb4f398b3e 0x6143eb41778006 0x3cee60e8e42830b 0x253a79ec81512c5)) (q (w 0x18ec39b4f3f82a2 0x2c2c4e04f4187b2 0x1a141cd8c289617 0x3c163ba8f048737) (w 0x55e3bf87a702ad 0x10bc48e47a7819e 0x3b362508ecc9e87 0x1c0619187010e65))) (q (q (w 0x1e127a2c2dd06ad 0x19ac4c94f47809e 0x18e43984f499322 0x1ddc709432b8656) (w 0x270c2d089aa9c27 0x54c0aa87849e97 0x18ce62e86329e9b 0x2ffa7a7c4cd1021)) (q (w 0x168c4894bff8432 0x3d4e2d184d49ea3 0x21c610c88711809 0x3d560a784350b09) (w 0x2572536ca6d0e85 0xe541974f5780f6 0x3d4c7958854865f 0x27027acc0951e57)))) (q (q (q (w 0x3d6e4e189bf00f6 0x2ada7abcf5712c1 0x270255bc42f0282 0x32a64da89bf1952) (w 0x2ed27aec7051181 0x24d27afc1d30726 0xc1c36d4c439886 0x24dc09f8812860f)) (q (w 0x3d864ba89cb1242 0x3d8e3b987691391 0x3d964b88219137d 0x2b2c4b18b5312b5) (w 0x7440e982c49ecf 0x3dae0eb820e9ed3 0x1d5a15bc2b70791 0x3f42bc4f6d9dfe))) (q (q (w 0xf844db45798a92 0x23f42ab89969edf 0x25c476e89ac9ee3 0x23bc2ab88d29ee7) (w 0x17a42f58f71094a 0x28743cf81229eeb 0x24242ab89ca8247 0x3de62d989209eef)) (q (w 0x3dee48a85b31331 0x17b42f485a10311 0x27242d9891e9efb 0x3dd42d08f769eff) (w 0x24242a489a69f03 0x3de67bc89ca934f 0x27727becf811ef9 0x17a42f58f710946))))))) (q (q (q (q (q (q (w 0x3e062a4890293bb 0x26ba7c1cf491331 0x24644d989ad0c56 0x38bc4c7462b9362) (w 0x23f44cb88e11326 0x26647a487489c5f 0x378c31f856c9f0b 0x15c27c3c4b5152a)) (q (w 0x74c19745718a0e 0x378e6f18c0a865f 0x3bf27c4c4a3140d 0x3df478f89b317da) (w 0x5444d94efd9eea 0x54446e4f1f92ee 0x6840ce808711ca 0x3df61eb857291bb))) (q (q (w 0x3dfa7b0cf611381 0x2546c74f8b8946 0x35761ed8d5c9f1b 0x252e42d84a51295) (w 0x2baa15bc395056d 0x32642b94aeb93fe 0x14e429f84130c2e 0x368e6d18bb49f1f)) (q (w 0x1bf454a8c310db1 0xe561ca8d509f23 0x14e429f84130ae5 0x12a425685709aa3) (w 0x8ec5028a0f1162 0xb122b8c61f13fe 0x285c7244f9384ba 0x187c58d4a178526)))) (q (q (q (w 0x3c3630f8f0c9637 0x24627cac2931b15 0x23227cbcbc1177e 0x28ac13a4f998cd6) (w 0x6242d982009457 0x241c2a489a08313 0x2354258891e9343 0x3e765a789ac9f37)) (q (w 0x245a52aca55133d 0x2ca7cfc8f30a92 0x22c4cb4fa1800a 0x2ac0d64fa391de) (w 0x3a862368ea09f4b 0x3c23f4c20d0fd1 0x391472740f18612 0x273e13389ce9f4f))) (q (q (w 0xd12192c3251c9d 0xc41a343458062 0xd260188348868f 0x28da1d9c0310765) (w 0x177471e4a378062 0x21ae2ec886a8bbb 0x3af271ec7751d6d 0x17545e04eb78b9e)) (q (w 0x176e2ed8f549783 0x1fda197c07b065d 0x7446d247f781b6 0x28963ba8a249b4b) (w 0x1e525e6c5d31799 0x173c75447958eda 0x2b4e1d48ad29d53 0x2c6a75ec76f1d99))))) (q (q (q (q (w 0x10447434b1b8eda 0x29ae0188a6a9d0f 0x2f6a6fdc2df1bf5 0x1dbc4fa4bdb8062) (w 0x125e24b8c2293eb 0x2d322eac5d514c5 0x1dcc6c54a638062 0x175e2eb8bd8969b)) (q (w 0x31424b9c5d312e5 0x1da46254bd98eee 0x31463bb8f229897 0x3942178c76905e1) (w 0xc46ce45e18bc2 0x36762e88ee29b17 0xd62421c5cf1085 0x1da4502458b8b16))) (q (q (w 0x3b360188f349ca3 0x1c5a2e8c5d11af1 0x1dd43d147178ede 0x29e62e78a788f47) (w 0x2f32512c3a91449 0x174c75e4bcd8ede 0x1f063b487c08ba7 0x212a2ecc5d91ce5)) (q (w 0x1dcc78e484b8062 0x2fae3ba8bea9af3 0x25ca5ffc03117fd 0x1d9c45c49738762) (w 0x2f661d58bd89173 0x3c622e7c5cf1895 0xea46284c4b8eea 0x17861d885e098a3)))) (q (q (q (w 0x1e8a119c6830465 0x1da453c47a38752 0x39ce252848a94f3 0x339a75ec4a50bb9) (w 0x231c279850f07ae 0x23942d188d499cf 0x3c6630f8b4c9dc7 0x8da78ec6550bf5)) (q (w 0x29f443f4f2384a6 0x361e6c389309e6b 0x1772363c6c70ca5 0x21c2494f55905e) (w 0x24e447889b31246 0xe1c6ef4fa99c9a 0x3eae25385dc9bbf 0x23bc4dd8fa3132e))) (q (q (w 0x1e544f389f89f47 0x25a62a3896893cf 0x39326b7c0011add 0x49438f4fad8272) (w 0x1e7c4f180bd0e42 0x129c724889b1126 0xf6c62b41258c3e 0x3ebe2ba843698af)) (q (w 0x299c1a28c3f0c59 0x319441b4c3f8fda 0x3ece273858e9f63 0x31d2657ccaf07b1) (w 0x27846054c758a82 0x3ede1668bfe9f6b 0x23d446b81251255 0x310c49a89371262)))))) (q (q (q (q (q (w 0x34dc3ca412597f6 0x24dc78c88d69a6f 0x25a64b489749e33 0x17627dcc5a31361) (w 0x51c2d184c714d2 0x9c41e782789f77 0x241c1b38d98879f 0x3ef64c189c912e2)) (q (w 0x1f027dfc49d1dd5 0x722658c5a11962 0x37940e44fc18146 0x37960d6809900c6) (w 0x2fda570c3e915c1 0x16642ca84c90b36 0x35d66ba86ba97ef 0x25f27e1c5a3098d))) (q (q (w 0x16fc2c94f519ea2 0x25f431489789f8b 0x3c7a346299302 0x8fc0cf8f47839a) (w 0x362c3db8311062e 0x28a46228e1317b2 0x168468f4fc786ca 0x27fc45e83a706ce)) (q (w 0x32c26d4d1f8062 0x3f2e1b187889f93 0x214c5028c750b01 0x31d662280f51452) (w 0x22be1d488af15a5 0x3bb273ac4d31ce9 0x375c1df4eed862e 0x116c62f880f0e36)))) (q (q (q (w 0x16846c68ba70f1a 0x15344ff88bd1006 0x200c44a471b8aa6 0x1b9c659489593fe) (w 0x37be17f8dee98bf 0x3f3620984170275 0x23927e7c23f147d 0x3843714fd19df6)) (q (w 0x135c7a74fd381be 0x3f5607a8f029e9f 0x2d827ebc34d0791 0x38c60028e3109ea) (w 0xd727ecc16d1f49 0x5cc58e4fdb845a 0x11142c74b1d800e 0x5a60b484e49fbb))) (q (q (w 0x334a272c16d0f89 0x16527efc3d708de 0xfea7f0c44502e6 0x13a45974fe3882a) (w 0x3f767ee8baa9fcb 0x29ba52fca5f0b25 0x311c5b94fe78cde 0x2c460898b10988f)) (q (w 0x27327f4cf33068d 0xfcc6794feb9c6e 0x2e5c5b886da99e7 0x204c4a74b718e66) (w 0x17ea409c95b121e 0x3fbe3518fed8d3e 0x254c46d8e3d12b9 0x143c28c86de9c7b))))) (q (q (q (q (w 0x236c6e3894e8dbf 0x3fc605781ac9b8f 0x1d944e44ff3822a 0x17644d94ff58eda) (w 0x26aa7fbc9c31332 0x7c29e4f9d9f3a 0x309c46d4ff98046 0x22446d4ffb92a6)) (q (w 0x1d9c4e34ffd92a6 0x2e944994fff8eca 0x1602800c92f1256 0x213c801c39f02a2) (w 0x2542803cbbf200b 0x15fc42a880d03e2 0x29720f8c39f085e 0x7c44c088e9094a))) (q (q (w 0x6cc5c585ea83e3 0x54463a4a5d873e 0x28fe0648a3e98eb 0x2d3a685c0311a15) (w 0x22f432885d9067a 0x28a44ff8b3110a6 0x19ac3b3803113e2 0xd9c7ce49f1873e)) (q (w 0xc45024f9d92fa 0x1822805c39f2013 0x30f449a500d8116 0x3cc46a94c3d935a) (w 0xe9a6a9c39f0062 0xf542e243a7873e 0x3ba40f84f3187a6 0x239410c8f1283e3)))) (q (q (q (w 0x2f9c26481f11356 0x17242cd81b10d2e 0x24ec4a98b8b1e62 0x15fa0f8c3670d36) (w 0x8644258653186a 0x2b3c53387ed085e 0x252c2f547ed873e 0x252e1cf84a50116)) (q (w 0x29aa0f8c1f112a1 0x1a540f84c35885e 0x33f408788fa83e3 0x7c267ec39f0986) (w 0x7c64b185c90366 0x28145ec8a8919b1 0x249a66cc39f17a2 0x17c47da41f183e2))) (q (q (w 0x3b768028edc9dd3 0x1a6c5f3893b0992 0x1a5c798859b12a6 0x3e120f8c95703e2) (w 0x2602789c97906ce 0x2ac46a985d906ce 0x3e161cf803117a2 0x24744f8c42f13e1)) (q (w 0xe7c3c85005923e 0x354c7c28b168f23 0xc41e0878c962f 0xf6c4354f85873e) (w 0x22f429a8aab201f 0x128c3c88b4f0992 0x166c7ff895d12b6 0x40464a8895306ce)))))))) (q (q (q (q (q (q (q (w 0x166c80888bf1f39 0xe7c0f88fff0062 0xdbc0a38d52917f 0x40465d2895a9f3b) (w 0x2572809d0032001 0x6dc482501593e2 0x26fc4e084a30986 0x3ffc5148a59202a)) (q (w 0x30f2261c39f0062 0x25411049f193e2 0x32c3e78bdb0346 0xdb426d881b01a2) (w 0x29e42a684310852 0x174c0a88c052006 0x26fc4e08933118a 0x29644a984c313e2))) (q (q (w 0x28a450e878f1562 0x1b0c28f87bf17a2 0x166c1cf8fff0062 0x8864ab88bf03e2) (w 0xc449a81af1f79 0x174c37844c3866e 0x2f9c264857f0872 0x19d433b86f302aa)) (q (w 0x128c67e4155873e 0x5541dc89791252 0x1d1c09e81510986 0x1efc4068d530e92) (w 0x20c45e88a891562 0xe7c0188a2914b2 0x319439f8c8c82ab 0x23142e9838d0a9a)))) (q (q (q (w 0x260c4bf861f0946 0x5541b3836b12f2 0x27fc52c888f1162 0x3ffc1cf80311452) (w 0xee61cf8d1e82ab 0x261a21cc85d098d 0x1a740aa89c70772 0x3ffc2cd85c91e62)) (q (w 0x556110864703e2 0x249a1dcd003124d 0x2f9c26490030366 0x3cc42e481550b36) (w 0x88434e8bd11562 0xe7c01881f11ffe 0x27c4499415592ae 0x3c4c8028f850362))) (q (q (w 0x3e740a88ab11512 0xc42cd8b1717a2 0x88634e839f03e2 0x2dca261c30d1a15) (w 0x2a243a386f18dca 0x1bce1cf803117a2 0x25e44c184a314b9 0x29642cd86f306ce)) (q (w 0x3cc42e480311452 0xe7c0f881550442 0xd9c37885ce8de7 0x166c26490031252) (w 0x1bcc5f38f310062 0x8845e88ab11e62 0xe7c0aa81f10062 0x173e2ec895a8443))))) (q (q (q (q (w 0xcdc4df8f651869 0x130c39946f1873e 0x1762261c7470dca 0x260a379c66b14da) (w 0x88439fc7670ed6 0x6cc2e4422183e2 0x1fbc53c42218442 0x1cbc30a86d88f9f)) (q (w 0x1e3c7db86da917f 0x176443888550be2 0x256c438c151085e 0x25724f8c953124e) (w 0x249c4ad81510de6 0x27c437289530de7 0x1a742cd86a51276 0x36124f8c22103e2))) (q (q (w 0x1ccc36c86db0642 0x3d24536900294f3 0x249a379c6f31256 0x1a8449d89531dba) (w 0x1b945f384c90de6 0x8844f88f3116e6 0x1da40aa81f10b36 0x7c645f853482ab)) (q (w 0x5564b1815512ad 0x272a110c39f1921 0xc440a46f39fea 0x5560aa89570a82) (w 0x22fe2a0859b2015 0x27c64c684a31359 0x2132536c39f1409 0x5544b14b17885e)))) (q (q (q (w 0x302c2648ba482ab 0x301261ac9c30bf6 0x2c225e2c39f178a 0x26441b283190432) (w 0x265c799891511fa 0x2472584c03112f2 0xe7c0188ba50c5a 0x2c465888cba987b)) (q (w 0xc45e88ab11879 0xc646314c3d873e 0x25e44cb891511fa 0x3e5a631c39f0062) (w 0x1324499853901ea 0x2ac41328c3d0bb2 0xc451487b717a2 0xfbc5184c65873e))) (q (q (w 0x1fd44298eb69463 0x86464283470992 0x24544c88b0906ca 0x2aec4c689791e66) (w 0x132461e89568feb 0x1fd434b85fb1622 0x1a6c49d8abb0b36 0x2f3c48247f5866e)) (q (w 0x28a45d28a591382 0x3dc45ea4b09873e 0xc42cd8979035e 0x166c5844bcf873e) (w 0x25f45f68bd4987b 0x2aec2cd8c3d073e 0x2c442648bcf035e 0xc43fa86970bf6)))))) (q (q (q (q (q (w 0x3eec4ad47f5866e 0x255c4a9895d121e 0x263475b89149623 0x2f563fa8b10979f) (w 0x10bc263822110b5 0x277261ec95d12b6 0x29641cf8c85835e 0x2aec018859b1452)) (q (w 0x1fd65ea87f5073e 0x2f5655d8c6512a5 0x26ac1b282191b15 0x5e45ea897d1232) (w 0x132434d90011276 0x32642e383d317ce 0xc42cd86970bf6 0xe7c3fa8abb02aa))) (q (q (w 0x36c3714bd59622 0x404a632c5391976 0x17ec6324c8d8062 0x32342648c91995e) (w 0xcdc0188bd11562 0x17042e1859b073e 0x1fd455d8cfd82aa 0x249a3fac95717aa)) (q (w 0x27f25eac0f51e5a 0xc47e38c450192 0x318a68fc39f06ca 0x318e1cf8f331a52) (w 0x16042648bd50a71 0x9940188bd11562 0x1a5448f4bd5873e 0x2964631862d098e)))) (q (q (q (w 0x13245e88a291562 0x2aec018859b17ce 0xf4c6af4c63873e 0x34a463189569a53) (w 0x347a631c7f50d3a 0x25f448c892f02f2 0x166c6318bd51362 0x1a5464241799576)) (q (w 0x2aec2cd8a2914b2 0x5e43fa8031073e 0xe7c0188c7482f3 0x24ac251893497ab) (w 0x1e3434a8bd518c7 0x1e025eac39f0062 0x2f544ab4c758622 0x1fd40bc8abb0b36))) (q (q (w 0xe3433d86ba82f3 0x128c462861f0a9a 0x248448f891b0ba6 0x223c429862d179e) (w 0xc44ff8a2910b6 0x4b429e45d3873e 0xcb45228aa90c2a 0x13ac2878e3f0602)) (q (w 0x1cbc54a8b9703e2 0xcdc0aa81790dfa 0x1b6c2758a448cf7 0x19ec2fd8be70feb) (w 0x5e469486fd152a 0x269233dc33702aa 0x321c31b85fb0fea 0x1cbc54a83370cf6))))) (q (q (q (q (w 0x19ee0aa81790dfa 0x2cb419686551ac5 0x34a434a8b728feb 0x260a462c69d0dfa) (w 0x1fd2522c7730eee 0x401c49347f5992e 0x1fcc3fa895701ea 0x23142e18c87082a)) (q (w 0x19ec34e89a50992 0x1cbc5cb8a950b36 0x5e60aa81790dfa 0x2ae44cb88711eb5) (w 0x10563b789b10ede 0x1b6c64c8ed31c7d 0x1a5c2fd86d909d6 0x19ee0aa8179066e))) (q (q (w 0x255c3facc3d12a5 0x26fa33dc67b0b36 0x1b62438c9c10eda 0x1a942fd8b7f1b0a) (w 0x1b6465785fa918b 0x255a55cc3d507a6 0xc45148853191a 0x6cc20a8bd5873e)) (q (w 0x166c355869b1276 0x321c55c84c90e76 0x2ae633d815502f2 0x19ec56481b319f9) (w 0x19ee4ab81791572 0x1b0255cc76f132d 0x2304105c6450416 0x1d2c6948e630c8b)))) (q (q (q (w 0x55433d870516fa 0x2c2a3a5cb1102f2 0x2f52585c3370ede 0x324426481b3157a) (w 0x1c0c19b81790b36 0x19ec0aa874b0b86 0x255c56485d28cf7 0x132428785c708b2)) (q (w 0x1a54694869d17ce 0x19ec323873b0b36 0x2fd449845d382aa 0x263a3a5c937126a) (w 0x2544cb899317ea 0x2d543a581510346 0xc451488cb0f6e 0xcfc5fa41a3873e))) (q (q (w 0x24bc4d480950946 0x68c4c689b1135a 0x3d41ed85f10366 0x24ec29c853518ca) (w 0x1a7434a8ac9066e 0x19ec0bc86a10ba6 0x214c1dc41a3873e 0xe7c56480311452)) (q (w 0x68c26481b312ae 0x19ec2cd85d30d2a 0x3d6449341a382f2 0x255c4ad890f12a6) (w 0xf642878534867f 0x17ec23c86370c2a 0x75453083951852 0x1cbc5cb8a790642))))))) (q (q (q (q (q (q (w 0x5e40d186fd152a 0x22fa0bcc155066e 0x33120d1c1791576 0x260448e89bf0522) (w 0x174e51689828773 0xefa30ac8bf02f1 0x3d74105467b97be 0x10bc535835f1c7e)) (q (w 0x2ae449089c1028e 0x1a6c30a876f1616 0x34a40aa81a30b36 0x144c2e3847908e6) (w 0x402230ac39f02f2 0x18543a5c39f1592 0x18560bc85410b36 0x22fc0d988cd0829))) (q (q (w 0x166c2b989e9083e 0x18540bc85130e76 0x55434d893b0d56 0x5542e1855f0346) (w 0x166c3a581790c2a 0x28120d1c1790a82 0x166c34a839f1592 0x68c0bc85410062)) (q (w 0xbec6c241a392ae 0x17ec20acaa90db2 0x1bf471f83370d2e 0x5e40d1851302aa) (w 0x1e3c3f68fe88c2b 0x1d2e10c886710b6 0x1fb61cf8a450bd1 0x1b621dcc74b0771)))) (q (q (q (w 0x17ec4ad895318fe 0x3d0c5e748bf873e 0x1b64264862d0afe 0xee449d86a50bf6) (w 0x18543f6885b14ce 0x144c71f835f0a82 0x5540bc81a30dfa 0x30fa1dcc39f0b36)) (q (w 0x1d2c48e8615828e 0x17a23a5c39f10b6 0x51c37848cd873e 0x23343b98993123e) (w 0x3d7c46246f18e96 0x1bc449d86fd00f6 0xcdc2cd83b900f6 0x144c71f835f0a82))) (q (q (w 0x5e40d181550dfa 0x15840aa8c8712ae 0x18521dcc1790346 0xa4454f4615873e) (w 0x24ec30a8913123e 0x1a543f6885b0d42 0xd7c37e85410062 0x6e41e046f1873e)) (q (w 0x243a3a5c39f0bce 0x136c80146158c2a 0x39c3d880ed1562 0x241c7b984a1030e) (w 0x1dcc6318993123e 0x1d2c13285e90bce 0x1b0c30a87a910b6 0x1ec75c839f066e))))) (q (q (q (q (w 0x1bf42a0851f0de2 0x11644ab835f0aca 0x1bf42898e3f0b8e 0x68c2cd81550772) (w 0x68c2b08c8702f2 0x2622073c15502f2 0x55655989cb0ee2 0x253a0bccef11331)) (q (w 0xea4589418781ce 0x14d430b8fb48347 0xee67ff86f284cb 0x185648a8c791255) (w 0x237c21784a72019 0xe7c4e789811306 0x1bce40281a28de3 0x252a0f3c1cf03cd))) (q (q (w 0xb745ee474b885e 0x1ec62528c148f53 0x364a3f6cc9b1c71 0x2143d348c5999a) (w 0x122c2bf85d9009a 0x17ac42d8aab14ce 0x2161cf842f094a 0x235a3d3c39f0f61)) (q (w 0x1e9a3d8c933010a 0x1ec4489c8db1dea 0x1ea41ab47b192a6 0x2e2c3d847a986b2) (w 0x27a651e8af48f63 0x123c29dc4c90a75 0x28b61cf842f174a 0x270438d854d09b5)))) (q (q (q (w 0x3d40cf814b145a 0x101c24f882f0f6e 0x1d8c51485e10a82 0x1b0c28f8a050f1a) (w 0x314a38dc39f012a 0xe7c29c853d0992 0x6bc5848952945b 0x2602522c1551c9e)) (q (w 0x254c61a8ba50e36 0x302c26481552002 0x2914492893b0bf6 0x1a6c2fd8c0b0992) (w 0x278435585c90b36 0x1f0238dc6970bf6 0x1b54372835706be 0x22f44b18be716e2))) (q (q (w 0x15fc6fe8a670a82 0x2e2c2fd895b085e 0x252c46d4a45873e 0xae44ad8a61885e) (w 0x2f9c36c87270d82 0x17ec7038a450992 0x166c49d89531716 0x11e42398f310d36)) (q (w 0x1a5c2fd89e10b8a 0x61c2e4815b035e 0x28747ea4a458e36 0x25442a8541145a) (w 0xe7c493857f1bfa 0x1b0415c88da945b 0x13245f386d90e4e 0x256c217894b145a)))))) (q (q (q (q (q (w 0x2e2c516c9530bf6 0x381c2cd89251276 0x171423c84731e62 0x17ec4f0871b030e) (w 0x255c34d8a450d2e 0x1f5451185808e37 0x2fec5e887631562 0xb040d9887b1276)) (q (w 0x11cc23c820b050e 0x13247988e890b8a 0x1a5c2fd89e11816 0x1a6c2cd8187070e) (w 0x82e1cf85c90e36 0x21ec49d8ef71459 0x3cc4703859b0366 0x253c2e2847908e6))) (q (q (w 0x1a6c34b85fb13c2 0x1c6c2e4820b01ce 0x218c2fb420b92ae 0x2cc445e8b170e86) (w 0xdd44288a671596 0x19ac21787910afe 0x1c5c63442c1873e 0x2b3c52c888f117a)) (q (w 0xe7c251866b1106 0x17147748b168b8b 0x25c44ba82c10992 0x259c4b7897712ca) (w 0xb060aa86010b36 0x17166668e5f1189 0x8442fbc89712b5 0x1c6e0c683568e2f)))) (q (q (q (w 0xb0413286d70326 0x99607385c90416 0x256c4ae842f1b1d 0x6bc4a98927012a) (w 0x9942a085130ae6 0x82c79886a51276 0x3bd46fe42658b92 0x5543fa854112a6)) (q (w 0x278460584c9073e 0x556105859b04ca 0x220c132ca59098d 0x25bc4bb8971162e) (w 0x185c29a42c192ce 0x2b3c3d6895a8f23 0xd6410885e910b6 0x17c45c5800902c2))) (q (q (w 0x2fc20b0c39f0a82 0x166c4a9816102be 0x24cc58b893482bf 0x28745678f031272) (w 0x254c2f4886710b6 0x393c07a81151276 0x15040af83f50a7e 0x17c41608b8b0f22)) (q (w 0x39c10585c90d4a 0x254a0afc39f0b36 0x29941ad82110bee 0x74c19641618be2) (w 0xd6c11b8b970e66 0xc6648111031a 0x1e4642d88cc8bef 0xe7c5c5813d178d))))) (q (q (q (q (w 0x1fd438b835a8feb 0x5842fb854112a6 0x57c26486d70da2 0x55435285f10582) (w 0x166c073820b0b92 0x216c55584be82bf 0x17240c9815e82c3 0x24ec3358c4a82bf)) (q (w 0x25bc4bb896512e2 0x1bcc5a742c192ce 0x9c41868f6a8bef 0x219c40687d9077e) (w 0x75431c83c114ba 0x28f410882290de2 0xd6416389cf0082 0x56c0d781b106ae))) (q (q (w 0x2dc2020c93b1716 0x360471c82c78daa 0xd6451e822903aa 0x381c5328bf106ae) (w 0x1b5e1488d788da3 0x254c70380410da1 0x1b46727859b0582 0x4440c682c706ad)) (q (w 0xb043688be11992 0x27a2163c1930b36 0x93c72546d194ca 0x314462581a305de) (w 0x403c4c046f18522 0xf3c0eb86f10c36 0x1f64555895d0946 0x17a4433885b101a)))) (q (q (q (w 0x8a40ea81eb0c72 0x1b4453283590422 0x24ec4a98e070c02 0x1041cf85411c9e) (w 0x381c5c58e4f12a6 0x17a453485ce8083 0xe7c2a08953027a 0x6160c28274879f)) (q (w 0x273c0d6821100fe 0xe7c0d8811506b2 0x249c04a84be8b9f 0x2aac4ae839f0946) (w 0xf3c2e785e910b6 0x104727893b12a6 0xe7c2a08b8b0b36 0x57c16082c70326))) (q (q (w 0x166c0aa8f310d4a 0x255c10585c901ce 0x256c53089528083 0x1a941dc893b037e) (w 0x1724020859b0416 0x6343d4415592ae 0x17aa0afc387162a 0xf041cf8bfb02c2)) (q (w 0xd620b0c59b037e 0x3d8c0b042c19e46 0x57e0af81b31276 0x1040aa8957129e) (w 0x10610585c901ce 0x15fc4288acb18d1 0x25d44b6842f0c3e 0x259c4b7897712e2))))))))) (q (q (q (q (q (q (q (q (w 0x1ec20aac39f0b36 0x5860bf81af0376 0x2c22163c15b1b65 0x56c6fb43cf942a) (w 0x5844a983cf0b9f 0x5840c985c482c3 0x13240aa83b90b36 0x39c2e4820b1816)) (q (w 0x1aa402085fb13c2 0x254a0aac20b0082 0x5540d9824d2022 0x82c1dc85c90b36) (w 0x17ec4f08c0b0992 0xd720aac9570082 0x13044c44161947a 0x1b545b943cf8e7e))) (q (q (w 0x216c39644c197ce 0x1b462a088bf14ce 0x1b943a182651185 0xf3c4ae866b0da2) (w 0x17aa368c95b12c6 0x257453384a310b6 0x256c1cf842f0afe 0x3cc43688be70992)) (q (w 0x82c0208953079e 0x39c4a7815f0b36 0x255c0aa820b0b92 0x102073c6a10083) (w 0x187c71e41558d2a 0x200c33d89590376 0xe7c14889ff111e 0x25444b083b912ba)))) (q (q (q (w 0x55434e8e4f1276 0x57e2e4804101ce 0x82e287851317cd 0xee64a984c712b9) (w 0xf3e5148a5913b9 0x166c0de839f1846 0x57c0aa81b31d12 0x22d2073c0e70b92)) (q (w 0x5561cf8ab11512 0x258c0aa885d0771 0x2dcc26084c90dca 0x1fda0aacb8b17ce) (w 0xb1c0d680090326 0x64c1ac415f82b6 0x9943eb42c782b6 0x8c40af807f04ea))) (q (q (w 0x166c14882c70422 0x393c4ae89511276 0x373c18a8ce082bf 0x2a243bc8c511896) (w 0x3dc2188951101a 0x3e34433885d01f6 0x249c47c85e912e6 0x254c0af896312ba)) (q (w 0x166c0aa85410aca 0xe7c727893b1716 0x1a8407385c90d2a 0x104798869d030e) (w 0x1a54260871a82ab 0x308c536415f870e 0x1a540af85411ec6 0x55435081870366))))) (q (q (q (q (w 0x3cc407385c90b36 0x37ca020c0410d3a 0x143c28c8d45172e 0x31445b78d7881cf) (w 0x106020895682ab 0x1b8a0afc2f506fd 0x43c6ae42c78fda 0x2574251817c8773)) (q (w 0x166c4a989610d2e 0x13245f444c1873e 0x256c1cf8ba5140a 0x34a455d895312ae) (w 0x15ca260c4c10b36 0x884435857f0772 0x131c42d8aab14ce 0x8861cf842f0946))) (q (q (w 0x1a6c1058fa712ba 0x255c7278a150d4a 0x166c69484c112b6 0x257430f86d68773) (w 0x13064a9896112b2 0x166c350893b0d2a 0xee64a883b90d3a 0x249a2f4c61f1af1)) (q (w 0x36f42ec84db0296 0x21fc558849f0a9a 0x13245e8817d140a 0x254c4b0895b174a) (w 0x1b0c2cd851f12ae 0x321c1ff8abb0b86 0x136e1cf80410772 0x1a8449d869d0981)))) (q (q (q (w 0x25442cd84db0d2a 0xf3e1cf83ce8983 0x393c50a85cf0b89 0x1041dc83910982) (w 0xe7c71743b9830e 0xf3e56483ce8983 0x5dc00444db836e 0x1b5420d8357045a)) (q (w 0x39aa2e2c38909d6 0x2f9c2b98a8f026e 0x2c3471f84db0b8a 0x1a9434d8b7b0416) (w 0x61c1dc83890b36 0x368c3cc41378082 0x27fa26dc389176a 0x30f44ab46d1873e))) (q (q (w 0x254c26d87030ae6 0xee40db86970b36 0x191236bc041030e 0x2c342e3847308f2) (w 0xe242fd820b0d52 0x1b5c19f46458082 0xee409b893b0c8a 0x219420d4137830e)) (q (w 0x1714163433f8712 0x34a409b45c589b6 0x106c3698476826f 0x2b0236bc6610caa) (w 0xf0455746f1873e 0x6e4564839f13ba 0x14f41ed895311ee 0x6e45f38adb034a)))))) (q (q (q (q (q (w 0x1bce34a83890ae6 0x1b5419f4717836e 0x2fec0c2433f89d6 0x205c73582870576) (w 0xcfc5f385410ae6 0x84411581d50e2e 0x38fc23c846d0cce 0x32646948ac90b8e)) (q (w 0x1a5449d86d7161a 0x166c09b869d0d42 0x1041dc81870712 0x2d6c30d4137873e) (w 0x3e3c3f68117083e 0x2fc41ab86d30daa 0xfb41c484db031a 0x321c0d981bd0d2e))) (q (q (w 0x2aac6ee848c830b 0x2fec4a98f7510b6 0x14f41ed8abd073e 0x1b5472b8003022e) (w 0x24ec2fd8389058e 0x181c4ac42c78d36 0x150455e8a6c867f 0x32fc5f881bf058e)) (q (w 0x6141c4818d06ae 0xee40c381370366 0x166c1e7859b0082 0x1ebc42d8f74830b) (w 0x1b9407a81251e06 0x2b6c4a986d910fe 0x24ec564818d037e 0x1a7435086950dae)))) (q (q (q (w 0x170c0d981bd030a 0xee41c4859b026e 0x4961cf8041030e 0x4e420d827d1cd5) (w 0x15cc5f385c50daa 0x2dec26d8c991a52 0x61c09286a50d36 0x256a09bc0410772)) (q (w 0x136c4ae87030442 0x308c69486450d2e 0x166c09b895712a6 0x61c09283b90082) (w 0x380c5868a8c826f 0xc9418f8b7b1cd6 0x34a4379893a830b 0x1a8436b8c231932))) (q (q (w 0x166c0c281370d3a 0x61c09280410772 0x61621787a6826f 0x249c65f822f1225) (w 0x6fc4ab8c2312a6 0x1d7c09b81b3031a 0x1042cd83b9024a 0x3f040d64125830e)) (q (w 0x8861018c00826f 0x159461881370389 0x326436c8e4116e6 0x61c34d86a50bf6) (w 0x1040928d290dfa 0x2404e81c8858f 0x2dc461881ad1bca 0x251c10586d91c82))))) (q (q (q (q (w 0x61c69486fd0d2e 0x39a1dcc041024a 0x316406140e78a26 0x75425a82c30412) (w 0x379460842c38c26 0x1b647208c31035a 0xe2c0e4893d0586 0x1aa437e8e3f071e)) (q (w 0x1bf41638dfb0772 0x39c2e3847b08e6 0x7140208125030e 0xb0e6758e3e81cf) (w 0x49437e81870416 0xb0a163cd290082 0xc8c16381f10a1e 0x39c2b28a95172e))) (q (q (w 0x10409286fd030e 0x2a7c6bc898281cf 0xe7c2a08953139e 0x69c04e81608587) (w 0xb0c0b0cb9d0132 0xb0e2cd861d041a 0x24ec4e78a9f12a1 0xe7c2a0835f1c9e)) (q (w 0xb0c25a820902c2 0x166c34a82210cc2 0xd7c3508e4f1276 0xe3c0ea8b970b8e) (w 0x34a41058e3f0716 0x39c59681870d3a 0x71409280410dfa 0xe3c0ea8b970aca)))) (q (q (q (w 0x34a41058e3f0716 0x39c34e86fd030e 0x7c2073c041024a 0x34a471f8b730a1e) (w 0xe2423b84791a02 0x1bf40c380e700f6 0x1fca073c041024a 0x3b542fd8b71025a)) (q (w 0xe44680872f0c6e 0x38d40ea41618dfa 0x58459686850cb6 0x1bf42e18ed5172a) (w 0x32fa0b0c391190e 0x5841908e5d031a 0x133c6438ed5172a 0x39c2e185c10722))) (q (q (w 0x1040c381250dfa 0x2f9c1058e788083 0xe7c45940e78082 0x5861cf819c824b) (w 0x149a0c3c39f0341 0xe7c2f6419d873e 0x67e1cf819e8343 0x160a0f8c39f145d)) (q (w 0xe7c2c042c3873e 0xc8e1cf857e858f 0x179a1dcc39f0bd5 0xe7c2f244cf873e) (w 0x14ae1cf852a8a4f 0x14a2296c39f0a59 0xe7c2c24529873e 0x16061cf8a3a8aff))))))) (q (q (q (q (q (q (w 0x1232245c39f0915 0xe7c247448d873e 0x160e1cf87b8891f 0x2e822c2c39f153d) (w 0xe7c4f945c1873e 0x17961cf8a028b8b 0x232a2f3c39f0f7d 0xe7c5e845eb873e)) (q (w 0x19161cf8a288bdb 0x320236bc39f0ec5 0xe7c65046f3873e 0x1c6e1cf8bda8e2f) (w 0x311239fc39f1945 0xe7c64e4743873e 0x1e661cf8a4e8ec7 0x3b7a3d3c39f19e9))) (q (q (w 0xe7c65a47a9873e 0x1ee61cf8d568f63 0x18b23dfc39f140d 0xe7c633462d873e) (w 0x1fd61cf8a0c8fdb 0x3032428c39f1a4d 0xe7c4fa4863873e 0x220e1cf8cdc90cb)) (q (w 0x283a3c6c39f0f19 0xe7c25f4897873e 0x18261cf8608897f 0x34c2459c39f1191) (w 0xe7c5a648b5873e 0x230e1cf89fc917f 0x5f211dc39f0475 0xe7c3dd417d873e)))) (q (q (q (w 0x96e1cf825a8f77 0x3b6a45cc39f1171 0xe7c4ed48c5873e 0x232e1cf8ec69193) (w 0x3942489c39f1db1 0xe7c25b4925873e 0x14861cf8520896f 0x3ce2178c39f05e1)) (q (w 0xe7c6c5493d873e 0x276e1cf8f7492cf 0x384a4eec39f13b9 0xe7c09149f3873e) (w 0x15e61cf85788247 0x15c24fac39f1e09 0xe7c5154571873e 0x27fe1cf8f9493fb))) (q (q (w 0x285a501c39f1f31 0xe7c7394a05873e 0x28361cf8f96940f 0x340a46ec39f11b9) (w 0xe7c77e4a0f873e 0x288e1cf8aea942f 0x3c62514c39f17a5 0xe7c6ba4a2b873e)) (q (w 0x28be1cf8c5e945b 0x18a2457c39f115d 0xe7c6584629873e 0x29161cf8cb29477) (w 0x1aca527c39f1f11 0xe7c78646b3873e 0x29861cf8f2c94bb 0x2fda532c39f1e05))))) (q (q (q (q (w 0xe7c44a4a6b873e 0xe7e1cf8dfc912b 0x368253cc8530c89 0xc9c6d58a8d8c7a) (w 0x2a7e03d81d10c7a 0xaa557c8470a55 0x13242964047808e 0x263426986149567)) (q (w 0x267a30ac98b1332 0x266a2ebc42f0bae 0x122c2eb89a90bba 0x5845df83a08baf) (w 0xe241908ad68743 0x313c7354ab99cd6 0x61a55ccab9044a 0x315c2464abb8112))) (q (q (w 0x153c2aa881a9583 0x2bae181832c95b7 0x182621782190c11 0x1ae2584ca5b0341) (w 0x216c44783b908ce 0x18ec6a54b0b8952 0x1232588c7370e66 0x167c1dc4b13812a)) (q (w 0x1fcc3214b17893e 0x1fce09f819e8c87 0x6825a6c0f70f0d 0x128c5b8c7af10b6) (w 0x33c4084b8b94ca 0x7bc7144b9589fa 0x9d40638053002a 0x1f640c3819f04ee)))) (q (q (q (w 0xee25d0c2ef143a 0x2c245694bc7955a 0xefc5d083bc95a7 0x28742f34b09901a) (w 0x2f3e0b58dc29743 0x2f4632c8b9f1a35 0x27d25e9c68316d5 0x86438d49f58752)) (q (w 0x684556848c97ab 0xddc0d14bdb8946 0x2f4e21f8bd297bb 0x65c726829313ad) (w 0x2fa60b7859493af 0x15fa5fbcd5b12f9 0x231a415c82b1562 0x281a606c17101ba))) (q (q (w 0x1d7c25283b9155a 0x126c34f8ea09823 0x387470f81e6982b 0x3e4469e8a9483cf) (w 0x30f626986f0986b 0x26ea61fc4d30afd 0x10bc4e04c4587c2 0x213e427857e989f)) (q (w 0x13ca629cf250cf9 0x38d456b4c5794ee 0x31966f782e098bf 0x319e11b806b1639) (w 0x31e61278245068d 0x256a63fcbdf12a1 0x17ea640c9590be6 0x26943974c858c26)))))) (q (q (q (q (q (w 0x2eaa31ac635191b 0x13ba33fc6890cfe 0x325e3838c919cf2 0x8d264dcec30d81) (w 0x1a2c6964c6798ce 0x32763688cca8d17 0x14b2531ca63129d 0x2a0c0b44ca189a6)) (q (w 0x112c2cc416987b2 0x28341d0896a9947 0x19fe33f87528743 0x1b5a4b5c69912a5) (w 0x3f42944a0d9596 0xa8435c40fd8a96 0x32745658a38995f 0x211c2964a398dae))) (q (q (w 0x107620e85ec8a5b 0x16942bf85db1e6d 0xf8c1ee8ab10b4e 0x10bc40c85ed174a) (w 0x31242f343e389a6 0x169e5ba86d68b4b 0xd6240cc5a11199 0xc047574b75870e)) (q (w 0x2e962a08b208603 0x2bae3978aeb0e6d 0x1b5a624c3210791 0x1b445eb4cb19662) (w 0x7a25ebc66b0ece 0x341454a40218042 0x32d62d084c69967 0x1ae2665c4b10771)))) (q (q (q (w 0x11ae2588ccb08d6 0x2ed417f8b2516b9 0x1c245da4ccd844a 0x2e7c3aa4cdd83a6) (w 0x20c43224ce18716 0x169e21785a699d7 0xd5c3718fd3113d 0x162407084f0913f)) (q (w 0xc1c54d4cf58a1e 0xb740e98695128e 0x26164c28628860f 0x134c67ec42f0afd) (w 0x340e4ab895312b6 0x32c27d80511021 0x214c49e862d180a 0x19143db819f001e))) (q (q (w 0x29b4203813f0e86 0x116c21b462d8f1a 0x3c10b8af89023 0x1d0c0cf8347009e) (w 0x17b43f786450f6e 0x151440d4c058062 0x2c7c4ac4d1b8a86 0x207a58fc9610eda)) (q (w 0x139c171481f99d6 0x16cc3c64d1f89d2 0x2abc3224d278ed2 0x1efa696c3e1155f) (w 0x1b9c4594d318062 0xa5414d8c749167 0x67214dc3bd0776 0x12bc5494c758996))))) (q (q (q (q (w 0x28044104d4b8956 0x28542f64a01832e 0x32c43294d53957e 0x355e51a89569963) (w 0x2d965e7823116c9 0x310a6aecb7d0b25 0x1f6450e8275030e 0x1e2e3c58bea9abf)) (q (w 0xf6401e84190185 0x5c444688c6807b 0x1e2c0d14d75800e 0x35e601c813a8f17) (w 0x36063ab8b9f15ad 0x36161c8815b06b1 0x2ec26c5c0df1e41 0x8c449f4bb18722))) (q (q (w 0x171625185c4927f 0x38fa4fdc9fb02c1 0x2542474d938a26 0x165458385989b43) (w 0x263c73a898a960f 0x26564c689951322 0x1f061de88050f81 0x24ac49a8c691271)) (q (w 0x152446948059266 0x29b466a85289267 0x2d4a634c5eb14f6 0xf846504cd58522) (w 0x1f6238807c9943 0x36ae0618257046d 0x26aa4bdcbf712f5 0x25424d5c9af1a3a)))) (q (q (q (w 0x2afc32289af8752 0x1b3426989aa97ef 0x34762d1878c9357 0x26226d9c51109e9) (w 0x1cca6e1c9c90522 0x3b2a6eecd7d1b66 0x241c48289090522 0x241e1bb88d4920b)) (q (w 0xee2484c54914d9 0x128c47f4de58b96 0x2e841d74df39342 0x37f62d081849743) (w 0x370c148866b1301 0x370e55f86bb0d6a 0x24ea709c5a10a41 0x1a5c4ae4e299c1a))) (q (q (w 0x38f6253848c9c5f 0x2d4a725c4091c8d 0x4ac45089631bca 0x3c8c4ae8aa5197e) (w 0x6cc1e482871182 0x4ac5d24de592b6 0x2574553866b06f2 0xe2454f89631d22)) (q (w 0x38c6f2835f1b4e 0x253c3af82df05b6 0x6cc0dc88db0062 0x165a553c95b000e) (w 0x2a9c57a45978256 0x1c018894f135e 0x125e1e18496954f 0x253c24b869f154d)))))))) (q (q (q (q (q (q (q (w 0xd4a553c9af0062 0x1d7c1e48de51e46 0xd4e0038031129e 0x16cc5178d6d12bd) (w 0xe241c28963046e 0x155c34f835306be 0x1d7c0038aa712c2 0x6cc487832511f2)) (q (w 0xc44a78953092e 0xd4e49d89af124e 0x16cc0dc859711b5 0x258c3ae81b3121e) (w 0x256c4d7835f0712 0x165e018894f0d3e 0x21844b08acb1635 0x25642fd8379186a))) (q (q (w 0x1a8c4ae8f6905c6 0x255a553c69906ae 0x13962cd85a309ca 0x253c24b8aa711b5) (w 0xde2553c9af0062 0x6e446d812b0ec2 0xa1c55389630eba 0x1a7c4ad85970792)) (q (w 0x3e9408d84970372 0x243c00484e5064a 0xc44a789af0366 0x249c49d895306a6) (w 0x165c16083c886a7 0x125c1a980030d3e 0x26bc4a98031129e 0x2552160c9271276)))) (q (q (q (w 0x13243108b610996 0x299c56582c70d76 0x216c4308435085a 0x4ac149837908a2) (w 0x1a64351895d12b2 0x236c3af869f12b6 0x243c2d1800b0372 0x6944ab89af0366)) (q (w 0xb0409e8a9d02de 0xc449d894f12a6 0x24ea160ce45124e 0x391449d43538d4e) (w 0x368a160c2c10762 0x16ec6a043798dfa 0x13960e98e52885b 0x23322cbce210d26))) (q (q (w 0x137c24a47618a8e 0x32ac2634aa787aa 0x16ec79a4ba58946 0x368e3fb81ac9adb) (w 0x330a6f2c6371505 0x21ec4ae4cc38722 0xa8e15182c09ca3 0xc1a729c6fd0db1)) (q (w 0x3ac416043078d36 0x283e3b48a0e9cbf 0x35fa532c3b114c9 0x1dac6854e638b76) (w 0x68e3ba81a28ed7 0x2062665c7731995 0xc43f948198ed2 0x313662682c08fe7))))) (q (q (q (q (w 0x28ea60bcc170581 0x11e47ef4a3b8ed2 0x2b0e5618fdc9a17 0x2f72518c3d31461) (w 0x1dcc5854bdd8eea 0x30360038c0c9617 0x13ba608cc110581 0xc44104c5798ae)) (q (w 0x39ce3b88eec9043 0xb022f7c5ef0581 0xeb4160482d905a 0x8ce2218232875b) (w 0x27f24f9c03113e5 0x1dcc4ff49fd8762 0x23761d888dc93ff 0x2912516c7731459))) (q (q (w 0xf2c1604a458ed2 0x29860188a608797 0x2f12092c76f0249 0xf541054bc58eee) (w 0x17de3b385f68417 0x1e2a304c0310c11 0x165c347478b8eee 0x148601885208b2f)) (q (w 0x280a347ce4d1c29 0x1da451447678ece 0x280e3b28a2e8ed3 0x29723bac77518ed) (w 0x1dcc5c5476d8eda 0xea61d48f14945f 0x2d9236fc6df113d 0x1ddc3e0489f800e)))) (q (q (q (w 0x1ace3bb86b28f83 0x336252ece4d1abd 0x1c9c64b47778eee 0x2c261d58b0896cb) (w 0x22525c5c22f1999 0xc431647718ee2 0xed455f83bc8c5b 0x31de1338324912b)) (q (w 0x22ca5edc77317b5 0x125c72748b38eca 0x21c64388ca8892f 0x28ba527c773149d) (w 0xeac3bb4a2f8762 0x1dde37e8b648757 0x1f72042c1850109 0x43450441858aca))) (q (q (w 0x2d9654285289413 0x1b7264bc6390bf5 0xe241ab8b4719ea 0x33362a381249953) (w 0x5cc7ed4cd992c2 0x1d5c23c8c289abf 0x18e431b8cef07b2 0x1a8c5d54e4d8dfa)) (q (w 0x39e6396895c9ceb 0x2a5a744c8570011 0xdb43394a97866a 0x16cc2ab8a028ce7) (w 0x366e1c98d9a9407 0x24bc49b84d31609 0x26b47d589a8925f 0x23aa750c99b11ca)))))) (q (q (q (q (q (w 0x19ac3cc48eb8116 0x349c7cf47998946 0x3eaa757c7bf134e 0x6245364ceb99d6) (w 0x26ac4dc41898f7e 0x24024d5c41d15fe 0xee42a489a70b42 0x256a4dcc51f0342)) (q (w 0x2d1c12644d589aa 0x752758ca150d0e 0x7040214eb79bde 0x54467e4ec38276) (w 0x13ac16f86e29d8f 0x1b8e4f68a3685bf 0x26ca765c06508ad 0x12943c6486f90de))) (q (q (w 0x3b045d68bfc9da7 0x3b561508a38975b 0x2d263ac8b490791 0x2e92316c5a30c59) (w 0x260a5d2c5530a9a 0x25fc4c388fb0b8a 0x1edc0cf4ed992f2 0x3b041308bfc9db7)) (q (w 0x24d415088d684c3 0x2dc65b8819e9dbb 0x232276fca4f12a5 0xddc4bb4ee98542) (w 0x37d2488cac51222 0xf840ce4ac58e0a 0x1adc2518f829beb 0x2c8c2cc4eed8d76)))) (q (q (q (w 0xc4c18d4b238b2a 0x2ee2189c5510ab2 0x14a218dc0c30376 0x264a2a8c8470746) (w 0x1a0c68045599ede 0x14340338cd316d6 0x2ee6227858f0b2a 0x1a0c3ac8c2116d5)) (q (w 0x2ee62dd8bb90886 0x25e2610cdf512b1 0x297a778c9830946 0x3ecc2738be1089e) (w 0x1e9e22e87a694bf 0x292e07080df1495 0x3bf642d88411841 0x37a60ce8de912b1))) (q (q (w 0x216c781c72d12a5 0x1cb45438df49e0b 0x2d2e5a588c8950f 0x23340d084a11c85) (w 0x373c12587809e1b 0xef41dd81f50e92 0x92620382488777 0x321c1ec86890eb1)) (q (w 0x101e1418358877b 0x2c7a3a4cedd1191 0x2adc4ad4dcf8746 0x2ade4ae890f11b6) (w 0x122a76ecc2912bd 0x19ac5764f13885e 0x3c5637e8b9695db 0x3c6648a836512f1))))) (q (q (q (q (w 0x261655f8a791309 0x29e632287b71ff5 0x255a790c21912cd 0x1d244944f259e7e) (w 0x25723a4ca15157e 0x129c65749298346 0x30f463d841c995f 0x15147944c7b89a6)) (q (w 0x102796c3b913ee 0xd944b34f3196a2 0x146094f33828e 0x8042d18fd09827) (w 0x341a79aca6d0f7e 0x13241914d078d86 0x116c231864c9e6f 0x103444086ba9e73))) (q (q (w 0x60405d440d8816 0x12c43ce8a591996 0x2a5478a8c6a9103 0x17cc4b64c6b9d82) (w 0x151c3df4f3f92de 0x3d2654287be9e87 0x25744b08a85112d 0x3d265648f4911ce)) (q (w 0x12940448f550f69 0x20c42474f559576 0x31f62738c7c9eb3 0x10ee02a845b0875) (w 0x3d1222dc26118d5 0xe0c6ff4f458706 0x7541108e6e9bff 0x32cc77f42219bfe)))) (q (q (q (w 0x8342114f5b8dfa 0x3d7625287be8847 0x10da7b1ca0d0d75 0x384622f824f1c22) (w 0x3d9614780871611 0x246a6d5cf231b55 0x17b27b5c9bd06ee 0x15e446949ab9356)) (q (w 0x15e647188e511ae 0x14a2471cf650bcd 0xa445164f65908e 0x3dc61488c9c9edf) (w 0xed44d78a390475 0x378c5f04f738522 0xc5c38e8fb09bc7 0x296c396471d8622))) (q (q (w 0x2df41ac4a5b944a 0x139c2c98cbb06f6 0x2cdc5be86dc89cf 0x15742708be68dbb) (w 0x2aac4e84b3787aa 0x1bf420a4f7590b6 0x3b2c02c847e882b 0x105620a8ec080b3)) (q (w 0x55a765c6a51c9d 0x30b407c80ff0862 0x15242698843073e 0x16840428e5a81f3) (w 0x1d7c01881b111b6 0x1cec126817f0582 0xddc16582c081ff 0x1a844ad8e0d12a2))))))) (q (q (q (q (q (q (w 0x24ec07f890f0b52 0x17e461940ff935e 0x142c37286ed12be 0x50c5d484f901da) (w 0xf744ac84cb14a6 0x147c1f085491cbe 0x243c19288f910ba 0x12344a584310852)) (q (w 0x216c555808b097e 0x15d40d988a10772 0x236c25284810ebe 0x1cec12682c10372) (w 0x11fc68040ed81fe 0x2ec4b0866900de 0x15041498b1b13de 0x14f44ac895d0486))) (q (q (w 0x1294240869d0d2a 0x55e4aa82c10116 0x8c405d806f00d9 0x4544ae80090526) (w 0x1a540d281a90226 0xf6c076895502ae 0x22c21384bf091a 0x1e7c2e484811296)) (q (w 0x2b2c42d8aab10ce 0x236c25283b910c2 0x6cc45082c10372 0x1cec126875f0aea) (w 0x1be49d80ff1282 0x108c39c40ed8d42 0x6a64148e4882af 0x1142016c02d0911)))) (q (q (q (w 0x5161608431028a 0x3fc39d80b10499 0x2354042891c87bb 0x50c00083b2810b) (w 0x21ac78985d90026 0xed44ad81970582 0x6e4042814504ce 0x216c5338aab0062)) (q (w 0x228416084a50772 0x1d7c2ba824d0366 0x1cec076806f07ba 0x36241dc406f81fe) (w 0x1ac47568862810b 0x152c1d640ed8d5e 0x151c50740ff8632 0x5163b28a288287))) (q (q (w 0x1e4a1d9c1651745 0x16fc14f43dd8efa 0x1674250881a8847 0x2c5c56d8a6d0f7e) (w 0x3272214c64514b2 0x2b4a18ac28d062a 0x2f72218c3190aae 0x33945394451901a)) (q (w 0x32c2bf44898b36 0x1914429814b0e86 0x166c5e3848a8997 0x13e62cc8593084e) (w 0x922285cff10011 0x349c2d2854b8f56 0x15fe2d986450ed2 0x1d62231c4631441))))) (q (q (q (q (w 0x128c69345a9994a 0x1d7e11284e48ddb 0x148c38b87631a35 0x148c24647658202) (w 0x20a65a68ada8f27 0x30745eb82f30b49 0x153453642f39ac2 0x12ac0e68d09101e)) (q (w 0x36347398295095e 0x169214ac6d11006 0x12ae1da8abf0e32 0x1b3a0d4c1a91c79) (w 0x1de43e582d309a2 0x19f43928885110e 0x4c12581f70d5e 0x9e425b840500a2))) (q (q (w 0x21cc2f387d900e6 0x117c2f68aff0dae 0x1dc2169c5f31962 0xdbc45a44d198fe) (w 0x1f2e3738bd68d5f 0x34da421c8ab1a9d 0x130a42ec35f076e 0xdec02044c386ce)) (q (w 0x2aea443c6a716f6 0x2402510c0891582 0x167c5494a298282 0x3dd42934a538b3a) (w 0x2b4e596895e8a4f 0x257a5a6ce2512bd 0x216c23547cf8f9e 0x2fe45da446b911e)))) (q (q (q (w 0x3a2c0cd88da9747 0x25644a9809f124e 0x69c0308a3d0972 0xa0c2038355027a) (w 0x27e35286a712aa 0xac34983d307ed 0x3f4c36f80091882 0x29fa0cdc38906a2)) (q (w 0x3a2c4b0895d075a 0x12e44aa88f912b2 0x23bc0448996875b 0x249c7fe83ac8113) (w 0xac1ed83f71d0e 0x4640cd8a99147a 0x2ed437e8817061a 0x2c340ea820903fe))) (q (q (w 0x6b21d6c3890792 0x31145de419b8336 0x13040cd80f510ca 0x6e456483a30782) (w 0x27c142822d075a 0x1b9437e81ff0412 0x255440b8bb503aa 0xe2435083c9061a)) (q (w 0x2dec586869b0d4e 0x33d4729409f8d4a 0x1b545a3419b9d82 0x1b947a441ff99ea) (w 0xc7c0e081ff0db2 0x2e0c1aa819b066a 0x1a6c5bd809f044a 0x27e1c483c90d4a)))))) (q (q (q (q (q (w 0x7546ff87051981 0x27c15982ad0552 0x1a845da409f8712 0x2e7a0cdc2b30712) (w 0x7540cd82a984fa 0x1a6c5d1419b855a 0xf2455c8c5f045e 0x1d7c04f83890336)) (q (w 0x20cc246409f813e 0xf045fd8a5d12a6 0x2eec1fc84110186 0x2d43548ed107b6) (w 0x12e400283890792 0x257205ac09f1276 0xace4d5819b8ee6 0x2b641d6cc810d95))) (q (q (w 0x257c351819b0bd6 0x27c6118a99059a 0x8a4108832f016a 0x1ca4372822b04ae) (w 0x96456a8329148e 0x62c00281e303a6 0xe2427282530792 0xaca05ac1cf013e)) (q (w 0xb040d686a308a6 0xfc486895f0902 0x143fb80b50372 0x73c54c818b059a) (w 0x1b94197822912aa 0x2b54194872b0e52 0xe2412983c903a6 0x964620851919b6)))) (q (q (q (w 0x27c272822b148e 0x255c3a5893a807f 0x2d64ad88db12a6 0x27c0dc816f0336) (w 0xfc2cd822b065e 0x78e27282591882 0x66c3a18c630f19 0xcbc0f18c230972)) (q (w 0xca4620859b013e 0xf240e9825915aa 0xfc09e838904a6 0x242447a41e389ca) (w 0x255425c819b0e86 0x255a12bc4810582 0x95c0b7819b18f6 0x4f40f184810582))) (q (q (w 0xcbc4aa895f007e 0x291c620859b0dca 0x74c12c8ad50652 0xe2427282530792) (w 0x94c37e8082807f 0x20a0f1c389148e 0xe246208ec11f26 0x2e6c0cf4083839e)) (q (w 0x282c45b8a1d04af 0x166c432872310f2 0xace66c876f0a8e 0x964620859b1999) (w 0xc94159895487f3 0xc340e081b7013e 0xfe465f42b38652 0xc344aa82b3027a))))) (q (q (w 0xfe63dc89348567 0x287412b8c4311ae 0x4f43b0854710ce 0x19a42cd8ac91706) (w 0x11dc5a389d3148e 0xe244aa82b30dca 0x6dc04f83251276 0xca44b083290382)) (w 0x567 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,220453289410566),(6,1188999232510689289),(16,126455515504783),(22,82209907568657337927475207),(24,516155),(25,370242004494155684002153376734995344924686),(30,537330057645358923178858102924),(31,9335142490067554492589),(32,1094496220117393614),(35,4056972195766900522854823616430215),(43,12175256455500821782571),(44,321265438754912535830947586691931193868431),(55,8389353535),(56,131949516365927),(57,13208386729564038815782),(61,139104932995265),(62,111611974221965),(65,42041764586509368734842735270944768144),(66,4722875446808317394992),(68,9150512881256066441231),(75,23575750664013640577925126),(79,1139528366422450351),(80,7933036814230610911367),(83,62871780364736984255660168),(88,12953313296),(90,70730204155709134499479644),(92,9664602193),(115,69521389070625237620080840),(118,309521584107542003042698534952),(120,134700644655253),(124,21269980637471547409555155377421778969),(126,12618117929806504124441),(127,299615645461887267889878343702),(131,3172948079714691530758),(140,117658348617879),(142,105562915332159),(145,8782503735888970096005641551355918),(146,544999332760977464),(149,106113543315537),(154,128655343083563),(155,58034896418086111723847830),(156,118209916428351),(161,1585335796432035869),(162,563016479780880413),(170,616559425727757102134346514479),(171,75264635254997320633229446),(172,27202970889757340920266758),(175,37481017220918218510893084),(176,1288063580369010710),(180,9335038901779036364947),(187,981871590655615111),(188,9298086840439994327101),(189,1121529913650340019),(190,66526628151358),(194,9187573043827760636039),(195,1288063580368977934),(196,76169927396920721639407678),(197,8929070911222122234002),(199,121508115734677),(205,1966209),(206,1540279456911474758),(207,1288063580369010702),(208,193522637144144),(209,1441214007528095791),(212,316946806048740053836638593038),(230,222104838832168),(241,76473524077542662173188248),(243,5111642646223656232253288860467334),(248,193521630511121),(249,7302553858654636807933867944697928),(255,626471110018100837005806428315),(256,927827294809628700),(261,1035949424760234190),(271,17531121683048928624328710),(272,5132066197314535751313687005462698),(275,968389380350853254),(281,76473229078273864857125019),(284,8486484121854260568154),(285,66526359715902),(289,131955422773392),(292,5760432135305891039584357900853274),(294,16912728127),(296,1020100375767538236669171064861),(299,10552321315666024194074),(301,4722848401019082522671),(304,1139547611231649965),(306,235852828213327),(330,316950433453397200681702924305),(332,15089576277628300705802),(333,960738189273935717818543079441),(335,990912328102273181),(337,10603864127),(338,33851841631294956146851856),(340,1103484725191123119),(343,788223404620783751),(345,76472454166386387824517273),(347,1139543209829400749),(348,132503232192657),(352,639039),(353,1558296054712582170),(355,1558296054712647706),(356,9298194954321929101383),(357,4612194984015327518780),(361,174245177230202167180350143428537725829158),(367,1094498968694907027),(370,134704335896755),(376,4612082370932885618717),(377,8295822478326691569783518437711912),(379,126034796609696959604080660),(384,136904768463029),(387,133606837543093),(393,4464512927989814886425),(394,4722659250933439209497),(397,515043206896254627164032450700),(399,12416393279),(401,1558296054712647754),(402,11678195775),(405,1121530463137374361),(407,1139543762806513837),(408,136352328261784),(410,136351858401432),(415,126450884206631),(417,777460801270952862130324717608),(418,1414163272303001626),(419,1414163272302936090),(420,1414162721943142426),(425,1695790),(444,76473745663680669208248497),(445,1099011914909573335),(446,1058466323049701515),(447,37478951172067865624117276),(454,1657386792527921231),(458,1139544861915488429),(461,9335174031210683146397),(463,4722780864069048614986),(464,86446239720617420114878486),(465,136353804386393),(466,76169411027718040785748122),(467,68723839295536),(468,11806564795893561131055),(469,4612231004564197179423),(470,13651644583309495656498),(471,1288079525166702606),(473,986394433817034909),(476,193522637176912),(477,7870515857365493512154195773866044),(478,9335137985368885264541),(480,131955220938833),(485,4169428079804328435734),(486,2361439975203838165016),(487,9150666037730405482558),(488,216059672625224),(494,145686498721798),(497,2596457949037800486361735711146015),(504,1040450275608510671),(508,72541378834442184189788177),(518,316946805495342236874246856718),(519,1823999081979174918),(522,76473745663672971687551162),(525,1139516821147631786),(526,4722888963653842223154),(529,1139531115805499549),(532,15053119674932378714137),(533,117657944973335),(534,9335142492817743012045),(536,38690090700057678773952529),(540,228706002632783),(541,32039854998553744164143110),(547,7600896314770914394139),(552,15975443379912662442013),(557,1139547611231650008),(561,37480722275687667310362664),(562,134154512908402),(564,120410617782426),(565,1020139064050529427770711605265),(571,1139544861982597307),(580,100953386305342292135370766),(581,1504246261309063182),(582,1504246261309030414),(583,1504245711217672206),(585,10551947471814895312910),(586,1139531116342476954),(587,842274846822055999),(588,1925222),(597,4464639044722836881468),(602,1139547611231748280),(603,4722645732437975711782),(604,117658348617751),(606,132505379938449),(607,12323478996806590398478),(608,614090803521155593102628077624),(609,7708108006276379245455877534654523),(610,76473745672675772358877330),(611,193521630543951),(613,4722776351121827160083),(615,193520221225040),(616,5132063714481362479017583337545790),(618,104580716887273118481244189),(620,916177787583101432530488442964),(621,626472622282310626644432740504),(626,1139543759182471338),(627,614091710068004932916350238866),(636,66196436950036622055432206),(639,921139219441970303187357696050),(642,66196621656182437750923407),(644,10551929457416385806361),(645,7637668203528969142410),(654,134702188167317),(656,4722780864068981317663),(659,38689020824938449124016198),(660,1540279456911474710),(661,1540279456911376406),(662,1932092074401251350),(669,972895727079022663),(677,8701381527835383251056709337325594),(680,129666444702583427904978966),(684,8855473096552094556231),(685,36271058496239748084465688),(687,119311441690777),(693,136354006221005),(695,136354006220952),(696,316950131222090942203143323710),(700,539806540489630936125871210512),(703,316950431387276293283661455386),(704,124523824041323385426788400),(705,576494839244439566),(706,3394597262068055244848),(709,66800641758581733673123996),(715,8929305125893824938171),(722,576496490592567352),(723,38689611206323248063561770),(724,9335043406478376927403),(730,37480131907821365445066780),(732,121510733349021),(736,4612231017210124419128),(738,4464621029225755246617),(740,138553297944732),(741,3023201),(743,7932942221043364503687),(744,871585959134056323021737558103),(745,8855301932278463569979),(746,38689020788899753278783510),(747,827014676889565655717609332750),(748,12765628834750780792858),(749,12765628834200420605963),(750,12322888959833724805134),(751,123623216985053249499414538),(752,576504186167091222),(754,4722911482202137542712),(755,28992077886),(756,4464621029226627850288),(757,28186771518),(758,27918336062),(759,34154847912501202261254158),(763,37783101309053562094321711),(769,126449676312647),(772,264946674421302480245042307086),(775,36271648864101102147436584),(778,7018337710537631101633530939990094),(788,856725237389638869256136818714),(789,480520577804869152488502464714038332555327),(790,576510784042164253),(791,7627077366491404415415201427030088),(793,297139463225581012236298698758),(794,75264635367604908268863694),(800,9150666052579047956630),(801,8855486620552029077654),(802,28723642430),(804,1085473625619234989),(825,114852675792886373519155245),(828,33853944816841031007174696),(829,96723215838848410381172784),(831,76473561187221736735260878),(835,12483543103),(837,1139543211641249949),(839,15975591962965029765134),(855,37783396492987538264776733),(857,4464621020978478563384),(867,109412029908191688335450154),(872,27717009470),(875,28455206974),(878,74962366929137810728763538),(880,9335147000265996673211),(881,15237492522483032907790),(886,563012081130389533),(888,4722780864068645797914),(889,827042477460455760500823244872),(892,7627107077052457967525339045756980),(896,1121529912375025817),(902,138548934844507),(904,9298262528113656627335),(907,123624987840968476690931730),(909,576493191252230170),(910,517290344743233387603466977292448157933625),(914,37480832969660159670714408),(918,193521630511183),(922,1121530463204868153),(926,1247046469598402444111371694857565554346160133588142177020594382037064),(927,846853145309220565352855535686),(929,576494839244472342),(932,8855301933380122673182),(941,76473708738656327737770163),(942,1695856),(944,1585337445699518551),(945,1504253408134668358),(946,826972057051852366034575286295),(947,4612208498113751253054),(948,68725382823965),(949,1441220604597854264),(950,4464621029225822404656),(952,76472675203001665288912952),(954,34155991687204314250936368),(955,5132066197918740406717715165331656),(956,213856219643910),(957,117657945956491),(958,216055242899462),(959,218254266155014),(960,213308745809960),(961,220457719136328),(962,222652312666118),(963,224851335921670),(964,224853617901608),(965,4169450592853186543663),(966,70374918848574),(967,3547451),(968,226507986010200),(969,100948589850123809736286222),(970,13577348635934797389872),(971,3350797),(972,4612194984014454939677),(974,3514641),(975,3547409),(976,3186967),(977,122113314242282402439618589),(978,3547417),(979,55497418989722276008234279252146061382),(980,27717009467),(981,3514653),(982,13355924648408021327914),(983,3383583),(984,4464526432741718720537),(987,3514655),(989,4612194984015730008106),(990,216057524879400),(991,70374650413118),(992,37783211917445566705401904),(993,3186983),(994,990912328437547147),(995,3186987),(997,37783396492999086156791868),(998,990912328639283375),(999,126035128894303908177338399),(1000,38688024574640084908064782),(1002,3481903),(1004,3547439),(1006,1094495120471548039),(1007,3186995),(1010,3350835),(1011,3285329),(1012,128103306305670),(1014,4612194984016132833342),(1015,3416379),(1016,1974318),(1017,1288061931101593614),(1018,38689869460746876463071270),(1019,103366643605651),(1020,136347831410803),(1021,34155253821948813988233265),(1023,3318087),(1024,136355885244595),(1026,911200040096166714917453103134),(1030,3547457),(1031,222656742391880),(1032,12175256457150223441930),(1033,94909310753730187271462938),(1034,68725584363582),(1035,106115288629401),(1036,193522435842136),(1037,224306009833544),(1039,316944992623171196288982704190),(1040,11806492703664504242205),(1041,3187019),(1044,26901403531150036876476422),(1045,1508755908451713050),(1046,287236849679589296934451019839),(1047,3481935),(1048,3514703),(1051,63145794036037720617211347521329856569),(1052,3187027),(1054,9335137998014611202235),(1055,36573880323514957748928556),(1056,3383639),(1057,1000367381956234640780901908562),(1059,3514711),(1061,11585037196439035723823),(1062,13356005721448725102666),(1063,1292583126337929242),(1064,4722888963654916128830),(1065,3514715),(1067,1040449725516685447),(1068,70729097265498520244568235),(1070,7464553205552632735953291902951481),(1073,544999333566283856),(1077,12322906976431257542726),(1078,3383655),(1079,9298212975317508284491),(1080,931005871798913197877985361976),(1081,3481959),(1084,1139543211641364653),(1085,16174530623),(1086,3416427),(1087,995413729243398294),(1088,129661463334018364190367758),(1089,1540327285734432790),(1091,1099011914573996207),(1092,1630433370859986986),(1094,1053958323832209555),(1098,1441187619047702576),(1099,4464634545523806371902),(1102,3383667),(1103,8929282580402863816843),(1104,138553096110173),(1105,1094495120403939478),(1106,1094502817254269129),(1111,576496490189807633),(1113,4612231017211466842174),(1114,4612231017210392854588),(1116,4612194984014522073136),(1117,316946806196318507278103183408),(1119,508963938403483665),(1120,132504104632497),(1121,576493741612089370),(1122,563012080190840879),(1123,8634062630277010899082),(1124,576496490592567344),(1125,576510785451679773),(1126,193522637176920),(1127,316947410474810426097557692478),(1128,1094495120404390089),(1132,6604650535400697315462),(1134,86446239720610822038478870),(1137,4722659250933439127569),(1139,1080990364070625361),(1141,8855085735304879267855),(1142,1094502817254269082),(1147,79170139185167),(1151,963883580156223566),(1154,61149599567608197000338663577494085656),(1155,5756032738067560767504),(1158,510085402036187522577743298694),(1160,1135009371148263485),(1161,38689869460746876731506730),(1170,68725651472446),(1172,1441283826516459567),(1175,7505105637502890508614596360028190),(1177,684626314170916880),(1182,576510785250377754),(1183,1058449279075737739),(1184,1523775),(1185,1139544862318100657),(1186,5050852365374812762992500056113287),(1187,1974499),(1188,1925232),(1189,4722780857471039037457),(1190,134706416558269),(1203,576493741612023834),(1204,1117010367815032890),(1205,1974350),(1209,4169378535257940418582),(1213,846816881224440323224990384150),(1218,4908922545916147892858507464523802),(1226,7505090787060779112545627602010162),(1232,1080981568514555993),(1233,23879015370797896071069710),(1234,8597218685024632193230),(1235,1135024764043100249),(1237,40213893525859268897552254628077748274),(1239,12885418031),(1244,106394770266968807229284432),(1250,9298249016208954138736),(1254,1094495120471548102),(1255,1080969473349263407),(1256,1504246261309063238),(1258,14832836817),(1259,11142342353119804121105),(1260,126451958292585),(1261,106394622638973023098503260),(1262,106394622792125097779920988),(1263,116560246309013),(1264,133605831188693),(1265,3449209),(1266,36574175471422335386845231),(1267,36574286196933771584536624),(1268,73450877460084016599351430),(1269,932332543839166598),(1270,3383599),(1271,4169450597800854544401),(1272,1080983771161509969),(1273,35738087718941),(1274,62126769537071),(1275,1585315452715278367),(1276,13872496542763753201752),(1277,1589804755402833942),(1278,1771099123350428139534),(1279,508963938403475473),(1280,96718788228419618752159773),(1281,4612231017208245100569),(1282,38689795660246588066226193),(1283,1504245711217238030),(1284,788217356300263559),(1285,1080950781651853342),(1286,24764219454),(1287,193522435817501),(1288,1058466323519676623),(1289,119311240405195),(1290,12886196287),(1291,871585959134110393705593700480),(1292,116562259992721),(1293,75264598406562216347639958),(1294,3547423),(1295,869297544769167533),(1296,6775032974612055878588699829854225),(1297,4722911475605067776056),(1298,1441214007528063023),(1299,1080983767806247005),(1300,8043464980325101428760),(1301,614066017368594650819365044254),(1302,508963938403745840),(1303,4169360520859430936598),(1304,118210990121095),(1305,842274847292006575),(1306,12618090910408166268998),(1307,11142315338119512449038),(1308,316949224232465717916732997680),(1309,563013731203350588),(1311,4206091864026900660247),(1312,118211527385238),(1313,8486470663288824971407),(1314,563013731270459452),(1316,316932297389292601654705995802),(1317,1139547611231117459),(1318,842269349062525062),(1319,62128313196606),(1320,1139513522008596634),(1321,213311497658440),(1322,1053959970750283865),(1323,11806492703664571375664),(1324,3514721),(1325,4169360520860639100975),(1327,8966176086696251818199),(1328,576510784042164246),(1329,11142887365091176865806),(1330,1288072927291629590),(1331,3383643),(1332,2892123),(1333,66196141802131443239542806),(1334,70374918914110),(1335,3099395317540793450536),(1336,1139531116141191322),(1337,1504264403250921486),(1338,36574286084320138648584248),(1339,986404327542382734),(1340,7600707147087581798426),(1341,3449175),(1342,133055739748507),(1343,26599578080276728162492430),(1344,26599578134329822517215302),(1345,139103053766856),(1346,16644751449),(1347,4169428079804328591439),(1348,3416445),(1349,9187573042176412975271),(1350,1121528812863496361),(1351,106114953126063),(1352,842260551895761030),(1353,213310893555784),(1354,1139547611231617208),(1355,9150454358104304099480),(1356,1139516821147631770),(1357,8633923006042299809964),(1358,102815008776326),(1359,1121529364297031849),(1360,986391133402873998),(1361,842269348257251467),(1362,986391685037899935),(1363,1139531116678127770),(1364,1139547611231699122),(1365,3383631),(1366,2892111),(1367,4722762847470307754006),(1368,3416411),(1369,1540347076876484630),(1370,1139547611231748312),(1371,594281946773462707135102566431),(1373,10551893428619366809617),(1374,2031745),(1375,1572993),(1376,100953275899579284265820174),(1377,1053963273782313099),(1378,1139544311152943261),(1379,8486340030308973068315),(1380,16644964481),(1381,3481969),(1382,109411541598346),(1383,3383659),(1384,8966135553199758000274),(1385,1139547610694828146),(1386,9335169527061367193780),(1387,1089974476467503274),(1388,3449203),(1389,224306345377817),(1390,8080642281020750913695),(1391,126456253759655),(1392,76472638732920062094139546),(1393,37783211921949166332739613),(1394,1139531115805270173),(1395,76473192009122789901680778),(1396,113810124980367),(1397,9187523502581048737944),(1398,13577366650333239771216),(1399,7932816108707785031814),(1400,118208171532426),(1401,102816753819802),(1402,8633918497494601515146),(1403,1135041812513841332),(1404,1918659564040838266886),(1405,32340684347767820887670790),(1406,113643749955256794804297784),(1407,3416435),(1408,91277847263391892178780174),(1409,7895922620561037049995),(1410,13651153631026661179442),(1411,9298145413631751454874),(1412,130870942632526845019676686),(1413,226506979254320),(1414,1139544311555645621),(1415,990912328639144095),(1416,9187564034978970435768),(1417,12322785372643577421855),(1418,1121502422705234089),(1419,1585337443686146125),(1420,950362337122140307),(1421,13577348635934461386769),(1422,8929210537655118815371),(1423,13873068562588591915064),(1424,874060931337305936670510252112),(1425,8929210537655118545042),(1426,9187347846801613250732),(1427,1139531116342493384),(1428,986406529451647123),(1429,1117027414004408500),(1430,1139547611231772898),(1431,990912328639144083),(1432,3481963),(1433,139104060407989),(1434,9335169527061367455956),(1435,9187573049875075080398),(1436,1103514963975757970),(1437,134706416214162),(1438,986391134678106271),(1439,1116978479696125980),(1440,186372858675272),(1441,1049465171377447046),(1442,1058466323049865370),(1443,1139544860908855483),(1444,7464553198301734487226637532143696),(1445,72541969292404120854446140),(1446,1017933926738837618),(1447,14020088508102268911676),(1448,1094495120404332698),(1449,13577366650333239574576),(1450,3449191),(1451,7969961830324536705174),(1452,7084252354570109820987),(1453,118211594215559),(1454,626472622208523650349258932396),(1455,134704738697353),(1456,968389382498336903),(1457,133053592002706),(1458,12618689956778504503318),(1459,1089973925570625682),(1460,9335142501614171562171),(1461,1090000867967975594),(1462,9298280542513307254996),(1463,136903694032953),(1464,38688873214947163602370574),(1465,9187577558973267247304),(1466,869297543829495962),(1467,9335151511563212128460),(1468,15436898479),(1469,1859759),(1470,136355885326525),(1471,134156727500975),(1472,136905573728361),(1473,869297544030929050),(1474,139104060383445),(1475,990912329109119178),(1476,1121530462131003561),(1477,5132048865245557208181454417551531),(1478,1094495120471548054),(1479,1139539913039519898),(1480,136901546647641),(1481,1094498968963555482),(1482,28110587807869520008265734),(1483,136905573990569),(1484,118211594494102),(1485,95667175546895),(1486,8154384215269987958920),(1487,134702725243050),(1488,4722776344524556066830),(1489,626472622208523650349258973356),(1490,7464798281412636652810498506170447),(1491,562999986703908926),(1492,27506161805062804009533446),(1493,8634067138824709456076),(1494,9335174031209676570792),(1495,11806479192865823457309),(1496,1139513522008613021),(1497,986391685037965471),(1498,9335151511563211866284),(1499,7505387856700126030729720984199195),(1500,5132066197012119779442892062802094),(1502,4722762847470978908182),(1503,1288079525166702614),(1504,1288061931101593622),(1505,1558314196654440474),(1506,27808651554915339658027039),(1508,1657386792527913033),(1509,4722762843622621134918),(1510,193522167308361),(1511,1058448728715944075),(1512,9335156016262552576187),(1513,9335142501613366255786),(1514,4722848400468722704410),(1515,4612208498113751007292),(1516,35738154893343),(1517,508955141706661902),(1518,11806479219254303776797),(1519,136349642924089),(1520,118761685926023),(1521,65893947393870761792094364),(1522,62870636635062723996123271),(1523,8486475169637500305608),(1524,990912328102273183),(1525,13577312604387052888111),(1526,1117012564556595289),(1527,136901614207129),(1528,1094478076094660755),(1529,75264487744112722557165768),(1530,13208413754460270772294),(1531,28724166703),(1533,927828394320977935),(1534,1139547611231781084),(1535,94904624852840169098043423),(1536,76473745663680668939780273),(1537,9187577558973266985127),(1538,2596413366571885129873384861286418),(1539,76473745663681217957617864),(1540,1058466873409683661),(1541,9298276039463033012434),(1542,8634062628076712550547),(1543,63140926257734053179022696360545189960),(1544,414371851876311054),(1545,8966153565948462940307),(1546,8154397743114857177230),(1547,396355254343573518),(1548,1121530461929537689),(1549,986403780672577675),(1550,1842040971433844776),(1551,12322934004626561294410),(1552,12618608822715979284559),(1553,11678236735),(1554,98416425255046),(1555,10551893428619366842385),(1556,1139547611231781052),(1557,626472622208523650349258932401),(1558,4722780864069048614938),(1559,842260551761551502),(1560,119861331779735),(1561,9003105606939157643476),(1562,76473745663672971351752855),(1563,1053937981860438159),(1564,1842029975445053484),(1565,186368428949510),(1566,38689869393186286123597850),(1567,12765664862997775466522),(1568,1139540462862344379),(1569,8855148803289835233310),(1571,623997044361407791259945992392),(1572,1121502422705283248),(1573,4169450600000951689263),(1574,3948013093976497405969),(1575,9150638968849547518027),(1576,4169378535259148582959),(1577,307042983687456023622700843014),(1578,1139544860908806301),(1579,8929188018558074085518),(1580,87420973490319),(1581,1666466560019808338),(1582,198463056855046),(1583,1089974476467544234),(1584,284758853980834210783664201807),(1585,1080977170870444062),(1586,1139531664487506066),(1587,73148646149317538956542123),(1588,66194370797584786511085590),(1589,9335174031209676865708),(1590,76473745650166570851860680),(1591,120960977551387),(1592,120960976511003),(1593,9335174027361318961352),(1594,6936809416135599331503817682403334),(1595,10268172335),(1596,1414190210337841178),(1598,1094495120403849351),(1599,136352327991353),(1600,128658296430691),(1601,207997805689110650529914150922),(1602,15705383139),(1603,139103053611165),(1604,13429788193594314154028),(1605,9335169527061367455961),(1606,75264635318065312367788238),(1607,120410617364555),(1608,599232500292505204447992463560),(1609,8929206035155875692742),(1610,15089792453708613804042),(1611,1121524965713928361),(1612,1139544311555875029),(1613,626472924403049029917168238768),(1614,576496490592534576),(1615,8929070907372690718783),(1616,103367400792108542871592982),(1617,986403781007851659),(1618,130305953980587),(1619,116008611299462),(1620,76473561196225635710099634),(1621,61147003124512628533347499552801423432),(1622,1630361895557636173),(1623,111225898279994890541080593),(1624,4722848421910810181674),(1625,9335174031208602861721),(1626,1585335795895197775),(1627,1058466873409495179),(1628,134702188298408),(1629,1094498968359354514),(1630,1035947225669755014),(1631,1139516821147566234),(1633,1139531114798792861),(1634,3357703773920434716701),(1635,1918668573440592896006),(1636,1040450275608019079),(1637,193521630543889),(1639,8855274911783164182555),(1640,118207768879242),(1641,8929215044004330766538),(1642,111225787599529898595065903),(1643,103367400792108542938767439),(1646,9335174029561348718773),(1647,1058452027854921882),(1648,1139540460647653546),(1649,118761684885527),(1650,120960977158219),(1651,599233709255209296722970951818),(1652,599233709292125307270466224332),(1653,316946806011882599434980302862),(1654,968361341193699466),(1655,139100906021032),(1656,116008611340426),(1657,972895730904850567),(1658,121510397894811),(1659,1139544862318362829),(1660,136905573728345),(1661,133055068405939),(1662,12765628834200420999194),(1663,12618090908207934595091),(1664,136903762043084),(1665,104580717454789895864901658),(1666,136903761952921),(1667,9298280541962477576307),(1668,222659493994568),(1669,1090001416650145997),(1670,14020088512500852293692),(1671,616564265785070719723181252782),(1672,1139540462862344349),(1673,28110587807869519404285958),(1674,1139539913106481325),(1675,1139547609687875765),(1676,9335110971468977643707),(1677,224306345467980),(1678,576510785451704349),(1679,986406530055569587),(1680,869297544769151130),(1681,465561775549407417097021457150760446427167),(1682,17531343052985563827470346),(1683,68724845953053),(1684,121510666248348),(1685,1135041812513849533),(1686,38689426653311919024750614),(1687,1139539913106366621),(1688,70374650413115),(1689,8966135553747701547142),(1690,9335174031210750632136),(1692,9187577558973267247317),(1693,130306826453197),(1694,9335174031209609765079),(1695,118211594469399),(1696,8929215044004330725581),(1697,986403230916870298),(1698,1121529911972421813),(1699,1914087023150121030),(1700,9335174029561080512725),(1701,213310893596689),(1702,113809252556943),(1703,921139219441970303187357958226),(1704,9150553451042148909206),(1705,27918860446),(1706,1121523865060548665),(1707,12618554794363924963398),(1708,8929206035155875651785),(1709,12618090910408166268950),(1710,9150688562879261024410),(1711,986391134678147211),(1712,1842034374364004401),(1713,139104060121269),(1714,121510599155912),(1715,1121529913046376658),(1716,1121529913046393045),(1717,1094495119531794579),(1718,76473487310172899324944534),(1719,2140056527769685803014),(1720,1666430276136091730),(1721,28723126303),(1722,8634062628076712738963),(1723,508966138500808783),(1724,65289410679054060817121415),(1725,13355924648406880313355),(1726,1089990971155439762),(1727,9335169527061703000269),(1728,9335142493365753831594),(1729,7504798598752878612143434870915144),(1730,1139513521471742109),(1731,8486430102296889712670),(1733,8043586647342552670351),(1734,11806479223652350410805),(1735,508955141706694670),(1736,986402131471908998),(1737,76473561097148644541825180),(1738,8966104026902922125513),(1739,1139547609419415733),(1740,11806461178467314008089),(1741,1139544311153041589),(1742,106394622792082212799569937),(1743,9335110967618539217053),(1744,12322780866295170981919),(1745,6936818032266620067982),(1746,9298280542513239957673),(1747,106115557187752),(1748,1067448780742549642),(1749,579418808948415062281202778248),(1750,106114953126033),(1751,1139513522210095258),(1752,972895730300936330),(1753,1103514964244193426),(1754,134155586912370),(1755,16912195613),(1756,120410953375858),(1757,103916398944347),(1758,136350113390681),(1759,124258908258418),(1760,138548934615101),(1761,7464550728467797665528642026471471),(1762,14362026009),(1763,56220363837385567984287809),(1764,119853948723275),(1765,1842004685268148230),(1766,11806492703664504217625),(1767,113648177664781274600841272),(1768,1747432393037717551),(1769,129205167022126),(1770,111225640025577860217970735),(1771,1819489987075645487),(1772,986403780672577695),(1773,102816485294234),(1774,9187568539678109270162),(1775,986394433816969373),(1776,1094495120404078731),(1777,76171477315281166639186055),(1778,9335174025712856965339),(1779,1058449279075868826),(1780,12618608887587232473170),(1781,981904030141407378),(1782,124259378307186),(1783,139102986346675),(1784,120960977551507),(1785,8855401038960740999249),(1786,12618036865563303231567),(1787,968370137823658119),(1788,1139514622124327080),(1789,9003105611335123452051),(1790,38690238395621754188062737),(1792,1089973925906169995),(1793,1139516820946280621),(1794,15532703509397612847192),(1795,1121529913046163637),(1796,102816350888050),(1797,103366643761299),(1798,1433712),(1799,1892430),(1800,269898132273184108093777444874),(1801,38690238323561959986257951),(1802,15975159617400802197518),(1803,297140974715081595626671513649),(1804,986407629500252314),(1805,986406526565638286),(1806,9298023808193931870364),(1807,9298023808193931911324),(1808,1080994218401956011),(1809,8486470663288824971398),(1811,1094498968963571893),(1812,917550),(1813,8966135553749580988562),(1814,117660697419921),(1815,1892464),(1816,8929206034605582499975),(1817,8929093429219252453522),(1818,102816753819818),(1819,1040449725651321031),(1820,7969961829221736317074),(1821,31131758528153741401669642),(1822,12322933991431280402446),(1823,9335151499467107565724),(1824,5132053817913626334644123978662043),(1825,224308761436232),(1826,1433678),(1827,36271648864101102483046444),(1828,111225898279992691517685777),(1829,36271648864106050285371436),(1830,76473745663676820716421307),(1831,12886327359),(1832,10604118079),(1833,1139547611231699154),(1834,995415378779332754),(1835,9335151508261589835914),(1836,9335106460720444039306),(1837,1433706),(1838,130304208887976),(1840,833262149740863630),(1841,9335169527061702992077),(1842,1441187619047702584),(1843,1139531114798727325),(1844,1378133375638200343),(1845,1139516821147680944),(1846,1139547610761617589),(1847,9335174003719671251113),(1848,1139544862318485692),(1849,11806461178467313852433),(1850,8634116678970970357964),(1851,990912328639144093),(1852,193530153336911),(1853,9187460452737296728210),(1854,13355929156955920621615),(1855,116010960453811),(1856,1139547611231772903),(1857,139104060145757),(1858,8560117999400060117022),(1860,8523364151432687272074),(1861,136349643120727),(1862,1121514518809747640),(1863,1666447868389384290),(1864,1135022565288525917),(1865,16107814993),(1866,85765866643483),(1867,2089234281818527575651939109789706),(1868,113252852031503),(1869,113259361722383),(1870,119311374590104),(1871,12322888959833657434129),(1872,6774919088359793276237139554197518),(1873,9298276039463032750258),(1874,1914089222441812010),(1875,1433702),(1876,1585335795895197713),(1877,138546049294443),(1879,76170222544830299038679102),(1880,134155183833151),(1881,1892398),(1882,1751932692720738310),(1883,1139531664017686696),(1884,1925166),(1885,108202698242201285848326219),(1886,12322888959833657188366),(1887,9187577559522083152025),(1888,1139547611231649980),(1889,4381495708741934918596408827347078),(1890,13872496542763753201720),(1891,104576031409769848825667615),(1892,891425031574052344718489354278),(1893,15503720511),(1894,1059715361652860161445872222223),(1895,1823983689688825871),(1897,576511335140409361),(1898,316949224232465717916732997649),(1899,936862535235256395),(1900,614090803521155615093397389368),(1901,1932078327082991630),(1902,1139547610761625714),(1903,113257281683518),(1904,1135043460169924701),(1905,981870490338172944),(1906,842271545871089778),(1907,1121524412400894064),(1908,4722875425365827223569),(1909,936862535503691847),(1910,7464550728467797728587283751043120),(1911,6789090952341407989849),(1912,1080977173152145472),(1913,9187451442788792991913),(1914,128648968003659),(1915,2064513),(1916,102816485367922),(1917,981897974504890385),(1918,13024437192337589420111),(1919,9187577548526832779416),(1920,113260301246479),(1921,193527871840344),(1922,226513220673624),(1923,1139547609419391129),(1924,76473745663672971553325268),(1925,9335174031209408135340),(1926,15054128501592962039887),(1927,16106790929),(1928,136905573605465),(1929,12322906976431257542670),(1930,1139547611231617193),(1931,7600923328665922953231),(1932,7600923335263932358715),(1933,508966138500841551),(1934,15906685155),(1935,9298140900131283918875),(1936,4722848401019082498074),(1937,1053939631262097546),(1938,119859249930267),(1939,25390246441301327309316143),(1940,224306613780509),(1941,32342123337931203065126926),(1942,1010265462251754731707113398301),(1943,299609599688991978583224606749),(1944,8966113033551817031834),(1945,4722776346173823598621),(1946,65894057930196373654405182),(1947,1558361475721683018),(1948,1630361895557537869),(1949,4612104892779514535976),(1950,138544572727358),(1951,8634112156672665083962),(1952,9187564034979037544632),(1953,576527278596030526),(1954,1094480824873951386),(1955,15717659162145441464860687),(1957,1135035763588415581),(1958,1824007880823758854),(1959,34759827421229969580310534),(1960,981890282352779328),(1961,12765628834200219279389),(1962,31133049944363984213950481),(1963,139101173907568),(1964,1932087675817869326),(1965,76473745663670222505738424),(1966,576509136117153809),(1967,9335151511563211907253),(1968,6369300612288459074867893543829551),(1969,4722875446807511941168),(1970,1932092624492707862),(1971,15680867498409660645424),(1972,1080963428250927248),(1973,9298194926832661831741),(1974,76473745668169972097417368),(1975,4169432583403486060591),(1976,4722875425365827190831),(1977,4722911480552333254703),(1978,1589814654229102662),(1979,1135043455740772441),(1980,1135043456009175133),(1981,1135020366264770638),(1982,1117012018358452376),(1983,1135039057962598493),(1984,1035911484024758359),(1985,9298240005716868702286),(1987,626472924476808980763803721880),(1989,9298239962828331688015),(1993,8855504605810728960144),(1997,1080949682140225564),(1999,963856092365529116),(2000,7600842265527267221642),(2001,6774938895399978805198602399047727),(2002,932332544376094859),(2004,708177872841365309530366246959),(2006,118209915641903),(2007,12175837419852752576522),(2009,1094495670428688586),(2012,1117012562409136157),(2015,932356183070220359),(2017,1585329197348937757),(2018,1139531116342124698),(2020,34457559077345613054541847),(2021,15089729419809256800296),(2022,7416487435122425118868),(2023,34456304550111119189278738),(2025,133605830647955),(2027,7121285486749288890523),(2028,986402128519151755),(2032,990912328303599755),(2033,1049465170840576134),(2034,990912328974688403),(2035,279807396055062016701030105128),(2037,73450766923757856256327884),(2038,15436898511),(2039,1859791),(2040,932332544376094855),(2041,968387730009702535),(2043,856730678146176996341057290266),(2044,118761685377159),(2046,113259361591311)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2573142 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d845648d9d11dd 0x95c56487af10b6 0x95c505878c84af 0x30a409e859b1592) (w 0x94c12e8b831882 0x7041598e6b056e 0xe244aa8325036e 0x2d212bc03f013e)) (q (w 0x199c53682c10902 0x70c55285c708da 0x1c0c36983a31592 0x1d54614859b031a) (w 0xadc15a825d0106 0xd545c1809f1cd6 0xe2401f825703c6 0x38fc289872e8107))) (q (q (w 0x257478d8aa50c3a 0x166c37e82c11846 0x97661486691d82 0x2430b8619008d) (w 0x5ac0d381a51a52 0x382c0e781b9154a 0x249a023cb83031a 0x114061849d0baa)) (q (w 0xf1c69481771b16 0x97461482630b36 0x6340e184b9013e 0xe542fd80470336) (w 0x3b040ff8e530dfa 0x73c0e9833300f6 0xd540418b83027a 0xe2401f825703c6)))) (q (q (q (w 0x3ac0fd860e84c7 0x49c094838d1216 0x1e94565850912ba 0x254c4338861143a) (w 0x1cbc2a088cd11f2 0x2a0c3518e4d07fe 0x1c5411e82630b6e 0x180461486690b36)) (q (w 0x63425c809f04ba 0xe542fd80470336 0x3b040ff8e530dfa 0x73c0e9833300f6) (w 0x20c1868b83027a 0xfc12b81e306aa 0x88201fc9550712 0x2ed47408b2d0cb6))) (q (q (w 0xfc1c486fd1852 0x66c536404780f6 0x166c03d87370a82 0x81c101809f1846) (w 0x20e01f81d51cde 0xac00440eb8e12 0xbe477f412787ee 0x3ba041c0eb0106)) (q (w 0xc2a069c51b01a6 0xaec0e141298642 0x34c09481d51cde 0x3ac0418357031a) (w 0x1ce2041c03f0712 0x39bc10182070a26 0x34c09481d51c7e 0xe240d983571766))))) (q (q (q (q (w 0x1ce46ec8d9281a7 0x39bc10182070cba 0x6cc0ea8ad719f6 0x1ec1c48bb508ee) (w 0x39ac0dc8f9281d7 0x34c07581d105f2 0x2432069c07b08ee 0x15b439b40eb968a)) (q (w 0x1c11b80eb1a52 0x2cec67d8351000a 0x1a7c09340eb8a32 0x69c0d28d290d3a) (w 0x2a6c5d98bcf02ce 0x8140dc80eb06ae 0x39bc101820703fa 0x34c38481d515ae))) (q (q (w 0x27c1c480830366 0x2a6a041c047007e 0x2b5c620809f0cb2 0x20c68b8389008e) (w 0x1c6d440d3807e 0x345c56b80d31676 0x11c0418b471882 0x20e01f809f0712)) (q (w 0x34e5a38bd11881 0x358c71a86591769 0x3ae01f83890606 0x49e38282dd1951) (w 0x1a7c1088e9913f9 0xd5c54d8355027a 0x25cc4ae41e39276 0x166c5da869f12a6)))) (q (q (q (w 0x249c0f18def05fe 0x3da40dc84b91276 0xe240758e6b050e 0x160a075c09f007e) (w 0x20c49384b91592 0x7ee34f895283c7 0x24ec49381e3012a 0xaec5f24221813e)) (q (w 0x34ec24d857907fa 0xf4c237847d08ea 0x29b42cd8c410d26 0x254c1108bb51002) (w 0x78c03f8095010e 0x75456483a30712 0x24ec493803f01d6 0x1d0a043c083013e))) (q (q (w 0x249c0438357027a 0x20c56483890972 0x256458d88da810f 0x2b244ae8a0d12c2) (w 0x6e4041809f1276 0x3a7c49d4087810e 0x216c46d8aab12b2 0x2574611872d0372)) (q (w 0x27c4aa80870582 0x24ea043c0830746 0xf8446d8c170116 0xb0443d89590372) (w 0x1efc252896a81d7 0x21c0758abd11b6 0x27c4aa80830746 0x21a0f1c4b90372)))))) (q (q (q (q (q (w 0x34b44a942218d32 0xe8c04380eb0442 0x2af40f1809f12aa 0x383c043c9590106) (w 0x20046ec895683c7 0x1a5c54d8bb5097e 0x216c55584810d3a 0x2aac50384270342)) (q (w 0x2af425281a110b6 0x3a2c043803f0712 0x24ec045808312aa 0x682110c1e3013e) (w 0x97624182578ede 0x97424584a71c5d 0x1ed43d7882f10b6 0x12e44938abb14fe))) (q (q (w 0x3a2c04382211846 0x23e4041896112aa 0x78c04f893b0116 0x28bc717422191b6) (w 0x8840dc84b9124e 0x2554745893b03c6 0x21e0438083013e 0x7f40f286970589)) (q (w 0xfc40b81c11cd6 0xfe20f1c087013e 0xf64212854116e2 0x2fec36c88db0e06) (w 0x195434183c10486 0x796334893b0d3e 0x34ec09d8177023d 0x2ed4349851d0ad6)))) (q (q (q (w 0x2b2409e832503ca 0x24d47428a2a82ef 0x12742ea41e59262 0x3d408f801f182a) (w 0x1e420fec59b027a 0x305403f819f0f5e 0x7f409d854113aa 0x186c33386a903ca)) (q (w 0x166c0c7858b0da6 0x25540bb8c410eaa 0x6dc1438325037a 0x81410381e3027a) (w 0xd540ff8e0b058a 0x3da456b80471592 0x205c0e08e6b013e 0x5de0438389007e))) (q (q (w 0x1ebc4ae846b11b5 0xa1c0f28b9b033e 0x23820c7cac91cd6 0x20bc589899308d6) (w 0xf040cf87b50f5e 0x24ac7428bda83c7 0x1a8c5fd81e3126a 0x2b240bb83db031e)) (q (w 0x24ec4aa8ad7008e 0x4f40db8287064a 0x70416282071ed2 0x205c735809f0712) (w 0x133a023c03f010e 0x166c4fe88671d0a 0x31041e08bfb0d1e 0x19c79186590d3e))))) (q (q (q (q (w 0xb1410380470422 0xa1c04f893b12aa 0x205c0db81c11cd6 0x11e09e8087007e) (w 0x75454d835119c1 0xe2415e86950d7a 0xfc40b8e6b008e 0x11aa023c087013e)) (q (w 0x236c3b989d713da 0x257465f82111276 0x3b0a033c287124e 0x171c694811f0a26) (w 0x1a247918c670006 0xb6c17e84771ce2 0x230475b812705fe 0x32fc54c8067057a))) (q (q (w 0x39ac0e081b7008e 0xfc04381bd102e 0xf2201fc389013e 0x7402140479ed2) (w 0x10e29b813b1f9a 0x3c8a033ca430359 0xf6c76b409f800e 0x5de1c48a9a824f)) (q (w 0x106a0c7c32f1535 0xde44af41e390b2 0x2aa464284b483cb 0xe4c66e41fd92be) (w 0x8863828f5e83ff 0x9761b482d10689 0x2afc0cd807b1ded 0x98e0208bfc8337)))) (q (q (q (w 0x2af2119c233171d 0x2c9449d419b8336 0xad66808d968567 0xade4a98dad11ed) (w 0xaee1bd8d1f1ab9 0x191216ec0a30359 0x38c59e42fd9db6 0x304c4af430b918e)) (q (w 0x26043e589828653 0x174c46443699312 0xde60cd89711306 0xbf60cd809505f9) (w 0x19e21c9c19b1ec5 0x27c17143958496 0x23ac4c9409f95ae 0x22c058892687f3))) (q (q (w 0xad2203c953012a 0x7fc736803f0d06 0x1c144af42b58642 0x114e36d895e8823) (w 0x1c3a267c5f912bd 0x1b0c2ff45098d86 0xefe0cd83be8a33 0x13d2171c6c305c5)) (q (w 0x66c0d044f58d86 0x146e0cd88cc8343 0x257a28ec6fd12bd 0x66c38f45378e06) (w 0x162e0cd87208af3 0x257a270c4e112bd 0x1b0c27744e389c6 0x13ce36184f289df))))))) (q (q (q (q (q (q (w 0x257a27bc6c309ed 0x13ac4af44ed89da 0x17e636a895e89d7 0x1ad22ffc19b0d71) (w 0x66c35b460f8336 0x19560cd87448c33 0x1d1a1dcc19b0771 0x1bfc4af465d8336)) (q (w 0x19e60cd86ba8ccf 0x257a347c19b14ad 0x66c2c146b59516 0x1ade5a8895e8b07) (w 0x17f235cc6c31671 0x1b0c59545fd8d86 0x1b4e0cd8afc8d77 0x2db236ac19b1779))) (q (q (w 0x66c53646d98d86 0x1b7e5c9895e8db7 0x2f2a37ecc0b12bd 0x2ff44af46ff8336) (w 0x1c163618b348e07 0x324a387c19b1859 0x32644af471f8d86 0x1b460cd86d08e43)) (q (w 0x18ba2f2c19b0bc9 0x66c2f3462f8336 0x17ae0cd85ea8bcf 0x19122f6c19b0bd9) (w 0x66c36b46458336 0x1c6e0cd871a8daf 0x1d0a391c9e112bd 0x35a44af47298336)))) (q (q (q (w 0x1d0e0cd8c0e8e5f 0x33a23a2c9cd12bd 0x34f44af47478d86 0x1d7e3618cd28e97) (w 0x257a3b7c6c316d1 0x30cc4af4773980e 0x1e966b5895e8f23 0x233a3dcc6c31ab1)) (q (w 0x1b0c64548598336 0x1ea60cd87a890cb 0x257a45bc6c31afd 0x66c6e648c19b2a) (w 0x1b86370895e919b 0x257a3e8c19b0fa1 0x389c4af48cf9c56 0x1efe0cd87be91c3))) (q (q (w 0x38ca475ce0712bd 0x1b0c70048f58d86 0x2426720895e91ef 0x257a486c6c31a55) (w 0x1b0c4a649939a66 0x273650d895e929b 0x1fd24e9c6c314f9 0x2fc44af47f58336)) (q (w 0x62e361818a93c3 0x3922428c19b10a1 0x2aa44af49ed8336 0x28365bf895e9417) (w 0x257a50dcea312bd 0xdec4af47dd8fba 0x28ae3618c9e86f7 0x17523c6c19b0f19))))) (q (q (q (q (w 0x1b0c4e245d58336 0x1c463618710938b 0x2d7251ec6c315a9 0x1b0c6154a438d86) (w 0x295e3618da4948f 0x257a25ac4b512bd 0x32ec4af4a5d9a8a 0x29f66f0895e94db)) (q (w 0x230a53fcd3512bd 0x23b44af48c38336 0x2346468895e91db 0x257a451c8a312bd) (w 0x37ec4af4a8b961a 0x2ae63618b6a9553 0x96a452c8a512bd 0x66c464425b8336))) (q (q (w 0x2af6760895e9193 0x257a54aca9512bd 0x2b444af4abf9802 0x2b46740895e9593) (w 0x232a37cc19b0df1 0x66c48948cb8336 0x12de0cd84b69227 0x3b32290c19b0a41)) (q (w 0x66c2f04ad58336 0x24f60cd893c8bc3 0x17424b3c19b12cd 0x66c4ed45d18336) (w 0x27760cd89dc93b7 0x18aa56bc6c315ad 0x66c2b8462b8d86 0x28160cd8a048ae3)))) (q (q (q (w 0x285a197c6c3065d 0x3e1c4af4a178336 0x288e0cd8a2295fb 0x2982457c19b115d) (w 0x66c5354a618336 0x2c363618d0a94d7 0x38c258dc6c31cc5 0x66c1cf4b2b8d86)) (q (w 0x2c763618b1c873f 0x252a596cfd312bd 0x1044af494b8336 0x19ee0cd867a8083) (w 0x257a59acfb312bd 0x1b0c5b1439b8736 0x2d167f5895e9673 0x311a378c19b0de1))) (q (q (w 0x5ec4af4b518d86 0x27a64f4895e82f7 0x2c5a54fc6c3153d 0x66c5844b178336) (w 0x2d760cd8c3c9613 0x319a5b1c6c317a5 0x1b0c6734b698d86 0x2db63618c5e96d7)) (q (w 0x32425b8c19b1939 0x3c244af4b7f8d86 0x2eee729895e9727 0x257a55acab512bd) (w 0x1b0c62b4bbd986a 0x2cee3618b3a978f 0x280257bc6c315ed 0x32cc4af4a018336)))))) (q (q (q (q (q (w 0x2f3e3618d809797 0x20825e8c19b1809 0x66c1d448218336 0x28e60cd8a388753) (w 0x34b214dc19b0535 0x66c1f14bd38336 0x2f960cd8cb087c7 0x257a2d3c19b0b4d)) (q (w 0x66c3164307860e 0x2e2e3618b8a8c5b 0x34c244fc6c3113d 0x1b0c6a04bf18336) (w 0x207e0cd881e97f3 0x31a23b0c19b0ec1 0x1b0c2cb4bfd8336 0x2abe0cd8aae8b2f))) (q (q (w 0x26e2600c19b1c25 0x1b0c6ee49b98336 0x26563618994980b 0x2412603c19b1d5d) (w 0x1b0c21649058336 0x2d9e3618b66885b 0x257a605c6c31af9 0x66c0c44185830a)) (q (w 0x10760cd841c8313 0x36ca607c19b19d5 0x66c3394c138d86 0x305e3618d6c8ce7) (w 0x257a272c6c309c9 0x1b0c5914c299ace 0x986130895e9647 0x257a615cc6b12bd)))) (q (q (q (w 0x66c6fe4a4b9496 0x30ce0cd8f34985b 0x261253cc19b14f1 0x3c2c4af49858d86) (w 0x297e52f895e986b 0x257a61ecf3112bd 0x2b144af4c459b36 0x2eb65d6895e958b)) (q (w 0x3cca5a5c19b1695 0x66c7744c478336 0x16960cd85a498af 0x22ea62fc19b1da9) (w 0x66c65748bb8336 0x2f560cd8bd498cf 0x257a5d0c19b1741 0x66c7864c699e2a))) (q (q (w 0x31ee0cd8f2c98d7 0x2ee216fc2df12bd 0x66c7764bb98d86 0x10360cd840c990b) (w 0xeea5a4c19b1691 0x10544af43bb8336 0xc560cd8314882b 0x257a471c19b11c5)) (q (w 0x3d144af4c8b9eb6 0x324e0cd8f209923 0x257a218c19b0861 0x66c7b846dd8dba) (w 0x2160cd80849933 0x3dca64ec19b1da5 0x66c4d54c9f8336 0x66c07c49ab8d86))))) (q (q (q (q (w 0x10a60cd842881f3 0x257a22dc45b12bd 0x66c27c4b8d971a 0x32a63618cfa89f3) (w 0x3d72657cde312bd 0x66c2bf4cb18336 0x2cde59b895e8aff 0x257a273c4e712bd)) (q (w 0x66c2654c7d98fa 0x29260cd8a488997 0xbca659c19b1a39 0x66c14a42f38336) (w 0x6a60cd81a8852b 0xb4a65dc19b1e85 0x66c26142d38336 0x221e443895e8987))) (q (q (w 0x11aa293c19b0a4d 0x1b0c5d1446b8336 0x2d60cd80b49747 0x63a069c6c301a5) (w 0x8844af418f8d86 0x886131895e8337 0x257a131c2bb12bd 0x1b0c04f42bb8e02)) (q (w 0x174e2e98970813f 0x1b0e4ab88a10e1d 0x17e40ea838f06a9 0xa045bd8a8b1212) (w 0x4f42e786c309c2 0x302c264854103c2 0x37dc0b7800516b6 0xa600180291b62)))) (q (q (q (w 0x7864ab806f12c5 0x2392361c9e712b9 0x21aa380c86b0542 0x256c4a9842f1056) (w 0x14f4415c3db12ae 0xf0409e81c90aca 0x7546808ef29213 0x1cbc475847f12bf)) (q (w 0x287c60280790d22 0x115c34d8b7b000a 0x1e635080030d4e 0x242403c882b1289) (w 0x45409e85cf0b92 0x37dc0b786a1015a 0x1a6c1e082430052 0xa1203cc4c90d4e))) (q (q (w 0x2c5454781d5044a 0x2dca22bc389056a 0x15945188d49098a 0x173c00284570392) (w 0x1a6c0568df702de 0x1e603c80290d4a 0x1c4448682a90791 0xa422b855d0e56)) (q (w 0x1cc2154c0ad0d36 0x1a6c15683c70c86 0x4a459243c78d4a 0xa141128351069e) (w 0x3bc08a82a9078e 0xa400285650aba 0x3be2e78df7015a 0x36fc4e68a8f1fad)))))))) (q (q (q (q (q (q (q (w 0x15940e480ef11d6 0x173c6fb807917c2 0xaa03ccb7b022a 0x35442b9852f0842) (w 0x18ac037886e81df 0x1e341608a170a4e 0x136c29f88a107b6 0x3bc28a850d1bda)) (q (w 0x255a037c3c10a82 0x277442d8a67058e 0x304c2088a8e81df 0x3bc45084db1cd6) (w 0x14e426480050272 0xa403c81b700de 0x2dec34d86a10d4e 0x2b408a85cf027a))) (q (q (w 0x2fb2077cdf702de 0x30cc260887110d6 0x10445478e6b061a 0x228426d86e51826) (w 0x19143c688b11062 0x14e41ed80ef0da2 0x140db806f0a7a 0x2dec05681150b9e)) (q (w 0x37dc0b786a10d4a 0x1a9c34d83c10052 0x1c045b8406f80f2 0x7409d830d10e2) (w 0x30cc51385410a7a 0x22c41e086e501e2 0x3be32288310da2 0xd341eb84f51419)))) (q (q (q (w 0x1a8434d875716ee 0xf6c07789528253 0x4a461985410a7a 0x4f400284c90c52) (w 0x191442986a70d36 0x22842cd86a10d4a 0x2f842a087be81df 0x1a9c34d83c101de)) (q (w 0x1a9c34d83c10f1a 0x236c626895681df 0x4f4077895b121e 0x1e403781c90d42) (w 0x37dc0b781150b9e 0x2dc45da81e080df 0xabc14382ab1972 0x1e61a68351050a))) (q (q (w 0xaac5b88df903c1 0xa141aa82af050e 0x2a2c6098d5081df 0x7840ea8bb51cb2) (w 0x354427a8a8a8253 0x140018e5903aa 0xaa445083ce8553 0x4a600280030252)) (q (w 0xd3c0948035041d 0x1e4077827d044a 0x19041988c7f1db2 0x1a9434d8b7b0b9e) (w 0x37dc0b786a10d4e 0x1bc0dc81b50052 0x14e203cc0ad022a 0x2f82077c7270eee))))) (q (q (q (q (w 0x3bc609820f0e56 0x3be0028bb51416 0x27c429c84c90de1 0x78436d878d0a82) (w 0x4a6353869b1142 0x14fc01a83ef01dd 0x282c66e8c1303aa 0x8941a78129176a)) (q (w 0x2dec09e800504fa 0x1a9c35286a10d36 0x190c18081d4806b 0xa141aa82af0556) (w 0x37dc0b785cf006a 0x2b401486a50d36 0xd608a806f00f2 0x32e40ea8a330e61))) (q (q (w 0xa1415782ab0c86 0x1a6c6fb803506a2 0x45403780290d4a 0x1eb2014c079015a) (w 0x25f44bc80358be6 0x2e2c772406f92fe 0x32fc1c48a99045a 0xd6203cc69b0052)) (q (w 0xf3a077c9e1149a 0x98c094c8a103c2 0x1a9c35285fb1436 0x1a840148c9101de) (w 0x6dc0d980790d36 0x23d447b830a84c7 0x4a4154c6a115ba 0x6cc03c869b0d4e)))) (q (q (q (w 0x1e32094c263036e 0xaa4131c1e11142 0x1e40dc83c10366 0x173458742a98d36) (w 0x1adc6dc8009088a 0x150452242ab8052 0xa1460186b50dca 0x1a444af8059149a)) (q (w 0xd7c1c283c3078a 0x3244121802901de 0xaac45089630082 0x6cc59b85fb05be) (w 0x4a40dc82a90d4a 0x1a9c03c86a10d36 0x59c0148a9080b3 0x231a02cc05900f3))) (q (q (w 0xc1407941299b72 0x39409985170322 0x281c47840f38a72 0x89a099c99910de) (w 0x3ca0c8c2831632 0x44c70489e109d6 0x6b4014819081e7 0xa400480790226)) (q (w 0x79c3a788868323 0xa46dc8b0f0326 0xd7447b80a900b2 0x1e40c8822d06b2) (w 0x236c62b895c844f 0x79c0d8869b12a2 0x89c054805903c2 0x8b41ac835f06ba)))))) (q (q (q (q (q (w 0xa601480790322 0x256447c85c512b9 0x31fc4a885a50582 0x7547308bbd12c2) (w 0x43c02c86a516f6 0x1a6c1af8ddb11ee 0xa41c78aa30152 0x1e40c8822d06b2)) (q (w 0x1e66e089508053 0x3a920c8cbdf16e1 0x2644113c6d70be6 0x193a154c2c1131e) (w 0x1b5c59885a70472 0x256c2d389528473 0xb1e2648ec68557 0xb4442582f50839))) (q (q (w 0x1ca180c5e70f1e 0x392c30c43058c3e 0x1ab46a343318bfe 0x37d41f08a81108a) (w 0x1fea1e1cc61085e 0x128c37f43c5895a 0x10463b48962878f 0x1b6a210c541121e)) (q (w 0x13062a084578b36 0xa41e983250ae5 0x1316289824d0b9a 0x347c40089431ed1) (w 0x236c252808b09f2 0xe2473581b91532 0x4e40b7893b1c9e 0x2e8a275c2c10052)))) (q (q (q (w 0xe2473586a1066a 0x308c50a81c30562 0x15cc69484eb10f6 0xcd626084c50a26) (w 0x1a844ab84d5124d 0x157c19285bb0052 0xb0448784c5066a 0x166c28d885b14ce)) (q (w 0x135219ac4c10a82 0xb0461189270d42 0xcfc13944c58b36 0x28b424682110d3a) (w 0x2b5c4ae83c1016a 0x1ec0dc8287056e 0x24ec7278e6b0712 0x255c26280290272))) (q (q (w 0x340423c85bb1cda 0xc44a782c10902 0x299c55588670fb2 0x15042cd851b10b6) (w 0x1a8477a8322816b 0x166c160895709a6 0x4dc07a8882856f 0xadc541816f0ad2)) (q (w 0x255401f8e4f142a 0x216c4208a67016a 0x243c2a0859b0a36 0x2cf205ac031129e) (w 0x14346548bc70506 0x32041e14137961e 0x2574352895b12b2 0xb042a0869b0d42))))) (q (q (q (q (w 0x4dc15bc95709a6 0x255401f8e4f142a 0x28aa09bc031129e 0xa450a8389162a) (w 0x25744f788da867f 0x310403d81b90cd2 0xcfc49d8c231c9e 0x150405a8d17026e)) (q (w 0x9ca05ac031129e 0x256414989ed0c0e 0x123434a869d12ba 0x1f645558acb094a) (w 0x236c108807f186e 0x6b4433885b10c2 0x14c450781b911ea 0x24ec7278d2109d2))) (q (q (w 0x3404014813908d2 0x253c0b782c10a82 0x2c747d041378062 0x109c28684f3178e) (w 0x22c2d98c1109f2 0x393c0dc88db094a 0x5bc16084811276 0xc2a1e1c031129e)) (q (w 0x14345e384c58506 0x1a8447b88c716d6 0x5bc09b83c309ab 0x2d40f08963049a) (w 0x1204018894f121e 0x5bc26a40b58582 0xc44a782b7026f 0xade4aa82c10902)))) (q (q (q (w 0xf0e126803f1429 0xf0c15b83250add 0x1aea15bc031129e 0x2d1c735883d1ed2) (w 0x2fa44ab81e1097e 0x216c555848b084e 0x236c252808b0342 0x308c7278fad0372)) (q (w 0xc44a785411276 0x3a9a26ac2c10902 0xc0c735828713ce 0x310437286bb0cd2) (w 0x9347288a151d62 0xadc19a84d50052 0xc44a780b512c2 0x15043b440b58a82))) (q (q (w 0x391215bc0b5121e 0x2d42a08335949e 0x397456b44eb9c1a 0xe246208d17162a) (w 0x149e3468a9a8a2f 0x1d622d3c3891882 0x345c7f282e30a4e 0x2572293cd010ede)) (q (w 0x17161af868913ea 0x12744ae82870d81 0x1c9c3df89f51192 0x149c1af85c50ea6) (w 0x1dbc17185a712a2 0x345c49d85411fca 0x168c36d45279a02 0x13042a0852712ae))))))) (q (q (q (q (q (q (w 0x104448780b509d6 0x104605a890f0a82 0x38bc2d3ca4f1c1d 0x2d42e4c5410b8b) (w 0x243c2a081448b9f 0x1b0a0a2c961016a 0x39ac54d82870d2a 0xbfc334830303a6)) (q (w 0x2d1c62086e50d76 0x15040a289630712 0x157c268414592c2 0x13464a889610a82) (w 0x27d444786e510b9 0x25744f286d1112e 0xadc4b184d1116e 0x173c4ac814512a2))) (q (q (w 0x13ac49d841112c2 0x51605a85410982 0x311c4ae8b1b12ad 0x10464a7836513ea) (w 0x89c18782890e49 0x25642d289f3062a 0x253c1b286ab0d2e 0x24ec09a895b08b2)) (q (w 0x29645388f028983 0x29244058957027a 0x257414881a3198a 0x10442b288f90982) (w 0x253c48783650a82 0x24ec0a2813512c6 0x51c56a4411816a 0x1cb46c7895714b2)))) (q (q (q (w 0x254c213844312ba 0x9545b18ab90d2a 0x15045998759073a 0x243c1b28683076a) (w 0x24ec2088457129e 0x258c0a280b50a82 0xf1458d895c84ab 0xc442d185ad12ae)) (q (w 0x16944f986db0f7e 0xd9405a854112c2 0x38321cec90f129e 0x27cc3df830f078a) (w 0x16b41b285410b4a 0x23e4487894f016a 0x1b6c0a2839d0aca 0x16921cec0b50a82))) (q (q (w 0xe7412a441198fe 0x157c208425592c6 0xd941da80b51a02 0xe760a2894f121e) (w 0x9561ce82b704a9 0x3df215bc6a71735 0x20fc75d439d87a6 0x87410b86eb1022)) (q (w 0x320411384d90c9a 0x17ac56c8b5512b2 0x1e0c41d86d71662 0x10463238a931046) (w 0x115e4a98a4f12b9 0x1efc28f85c50821 0x115a260c3ff0a82 0x13044ad86950d3e))))) (q (q (q (q (w 0x1a5422b44c18a82 0x3202268c5411422 0x2ddc275c64d0d2e 0x2c9c21384d112b6) (w 0x13041ec851509be 0x255c4328669073a 0x166c2d185b10b5a 0x1da436d8b3112c6)) (q (w 0x2d42a089610dae 0x243c0908145129e 0x32042648d4e8983 0x22a4351858f1772) (w 0x254c3c1843d0d4e 0x255c4ae8a4f095a 0x166c2d185ad00f6 0x1b6c3df8ad912c6))) (q (q (w 0x2d42a085eb0ed2 0x243c12a8951028a 0x130468084590e2a 0x13062d986ae84ab) (w 0x216c2a0859b0a35 0x13460a2894f0f52 0x1efc2d384ad0821 0x2194334868312b6)) (q (w 0x16b44ab8b1b12ba 0x258c268851b0b46 0x25843d4885b0982 0x23e42af856508b2) (w 0x147c0a2894f04aa 0x51605a890f0a82 0x83c05380210079 0x1a8c39581d51b5a)))) (q (q (q (w 0x1a4c03e87051666 0x14541ec841f16be 0x10ac394402196ee 0x14244938d05027e) (w 0x1d7c01081d30372 0x2fe434f8b770a2a 0x293c0f8895311b6 0x255c2cd80b50d56)) (q (w 0x68424e890f0b46 0x51401f894f0a82 0x256c21384ea8043 0x2e1c3af403d8cd2) (w 0x2d436b8b31007a 0x1a5403d8865028a 0x255c2cd802112ba 0x1d1a010c90f0b46))) (q (q (w 0x1a5434c8bab0a1a 0x255c2cd81450ad6 0x7ca01ec90f0b46 0x2d5434b89591902) (w 0x5144aa80b50bd6 0x21dc4a9871512ba 0x1a644a984a1101e 0xf434a85ad0b62)) (q (w 0x243c2a081a112ba 0x1d641af88c8807b 0x109c32686690d62 0xf54351875f1902) (w 0x256c5fc86ab18da 0x232203ec6d71662 0xc441e2878906e6 0x1f44b086b3062e)))))) (q (q (q (q (q (w 0x12b44a98f290d3e 0x844a8803d0e5a 0x51405a85410342 0x168c4ab85ad0b36) (w 0x1b4442d4021921e 0x8605a8021007b 0x8405a85410db5 0x110c2dd875e8043)) (q (w 0x84210407d87ae 0x2b449d40a7816a 0x5161e18686815b 0x356c0f9ca7b0bd5) (w 0x258463f85c084ab 0x1a0c4ad43738a82 0x36ec3bc87590bb6 0x10044b1859b14a6))) (q (q (w 0x25444fb88150db6 0x29c2a08d05037a 0x191442986d110b6 0x67c0288c3e8787) (w 0x10045298779029e 0x404081823b0db6 0x191442987b704aa 0x355c1e189610823)) (q (w 0x19140818101108e 0x15044aa84d304aa 0x22521e1c957124e 0x12b41e2881b1f96) (w 0xd8c61c8b70878b 0x1bac25587191036 0x120c329441f8dd2 0x187449d860b026a)))) (q (q (q (w 0x256434d895b1902 0x257434b86950d82 0x2cc42f58b55149e 0x15043df849d0dae) (w 0x10ae34f8f008843 0x256a241c85b0341 0xb3423244ab8c12 0x13462648db48983)) (q (w 0x120416082b70b05 0x13ae5618008856f 0x24ea207c00f081d 0x16843c645099cb6) (w 0x32ec7dc89208b1f 0x29641dc45a78f1a 0x16401f45ad9016 0x255c5d0892680b3))) (q (q (w 0x1a7c02045c5929e 0x17c4372837a8b9f 0xf6c4ac8bf513f2 0x1b722edc745168a) (w 0x119423b875501b6 0x27e46bb86e50cd2 0x2c7c4a98c7f0c3e 0x1a7434f855f12b2)) (q (w 0x21fc34a895d0bb6 0x21b42db85bb1b72 0x146c42f89e310b6 0x228a2edc9610b36) (w 0x181e5a68b2d01b6 0x29f47914609919e 0x31fc7358359151e 0x2df437e8125061a))))) (q (q (q (q (w 0x15042af8d0112c2 0x18241bd86e511c2 0x166c23485fb0dbe 0x30a092cdb90b26) (w 0x12944ae88db0572 0x3dd41dc42b98946 0x254c032805f0572 0x230400483db082e)) (q (w 0x234409287dd0e8a 0x11a41ec859b084e 0x36e436f85930d6e 0x18245a68e0911c2) (w 0x38144ae40658bf6 0x2eac0b086990f66 0x1d643e686571846 0x15cc452861b12b2))) (q (q (w 0x1b945dd8961073a 0x1d146f6854101ea 0xd3409e837b166a 0x945878927169a) (w 0x164c0b989930222 0x966dc853f0c12 0x258c12689fb141d 0x243c09e8927004a)) (q (w 0x3d473b8593161e 0x1d142a08db90a7e 0xdf403240258c12 0x34043ee8b450012) (w 0x2d347048db908d2 0x36b40e241258c12 0x2d8400e8ffd0186 0x67c07a807f0a7e)))) (q (q (q (w 0x1ebc126892702c2 0x150428d885b02de 0x11cc23d87dd030a 0x5940b985cd1326) (w 0x36e437e8125027a 0x1c8c2cd860911c2 0x25644fc8e50838b 0x278c07a861b02c2)) (q (w 0x22941f78961143a 0x2eec433885f10fe 0x71428d85bb1506 0x249c3ee8b5b0a82) (w 0x36e40b9816f1326 0x166c1bd86e50c12 0x186c2ed8064838b 0x1f745ad80270a82))) (q (q (w 0x49437e88a311da 0x139a032cdb90e46 0x494032800914fa 0x1c8c3048b4d1c12) (w 0x19409e81c480cb 0x11c415c86fe80cb 0x37b450983d912a6 0xfbc1f9801d0a82)) (q (w 0xf6c4c98c7d0fba 0x164c012842702e6 0x23843048065166a 0x128c2ea40259b72) (w 0x258c126895d0b66 0x249c2b987030d2e 0xfd429f80f50222 0x10f422189530bf6))))))))) (q (q (q (q (q (q (q (q (w 0x941e983d71a76 0x1f742c9813d166a 0x36e45878e77121e 0x4962678e7480cb) (w 0x254c49d8a2f1291 0x4942fd84490d42 0x150459a802501ea 0x1946dc8b0f124e)) (q (w 0x3c044d141258fba 0x14543508eb11276 0x35441ed89531756 0x157c092853f16c2) (w 0x2c3c49380651a02 0x164c09e8b35084e 0x2522032c7dd1b72 0x254c2fd86ff0946))) (q (q (w 0x14fc5b083db07ea 0x2cd421380251b72 0x2522092c7dd0a82 0x2cd422489530e5a) (w 0x1ebc42d87dd0a82 0xc408a892702c2 0x49407a8065129e 0x7166dc8593027a)) (q (w 0x1a8c4a986971cf1 0x1ebc42d81c50bf6 0x3d408a892702c2 0x1944a78031024a) (w 0x4f401287dd0a82 0xfea032cdb90b26 0x14541ec843d0c2e 0x14fc5c684650826)))) (q (q (q (w 0x19400480d901be 0x36e459a859300d2 0x1b942604065804a 0x253c1b78a45068a) (w 0x2de449d412592c6 0xf6c5ed8f0107ea 0x9342ea8d3f12a6 0x5cc0b78009124e)) (q (w 0x30f409e81250f4a 0x16e45418d65121e 0x128c2cd80251b72 0x19439688670f1e) (w 0x24ea092c54112a6 0x5bc4938b7b145e 0x25443d1893a838b 0x1bcc65f87ff0d4a))) (q (q (w 0x1adc094842714fa 0x176c2fd8601038a 0x9428f817f0b9a 0x219c40684a30a26) (w 0x254c396885b1556 0x15844b083ff0a82 0x4941e9887f01ea 0x2fda0e2cdb900ca)) (q (w 0x1a84332893b16ea 0x1adc213884d12b6 0x243c2df816512c6 0x296401285f1038a) (w 0x254c396885b159e 0xf3a0e2c0650a82 0x15842cd894f0062 0x71403281250ac6))))) (q (q (q (q (w 0x3fbc012894712ba 0xfc47f64125804a 0x71609280251b72 0x249a15cce3d11b5) (w 0x364004816d12e6 0x24ec2fd865f187a 0x251c5bd861712ba 0x2e3407a81c512a6)) (q (w 0x166c09287dd0e8a 0x1b5a012c02500ca 0x254251848d105e 0x254c4ae893b07c2) (w 0x1a7c34a86a112b2 0x253c01889550d3a 0x89c4ac4065804a 0x256c09a86a30cd6))) (q (q (w 0xa7c4b1893b0d3e 0x36621e80a70b7a 0x89c326821d086d 0x253c35189591902) (w 0x29c1ec850d1cee 0x1a7c4ad866b0aea 0x208c2f6887d0b36 0x11842d584ad1526)) (q (w 0xb042a087bf0db6 0x15c32641258902 0xb044ac8c81044e 0x2574411866b12b6) (w 0xffc35186991526 0x1d7202bc95b12a6 0x254c34f8057024a 0x17b443e87bf08c2)))) (q (q (q (w 0x20544ab86db0b56 0x5742c940578a82 0x30845e984c90972 0x128c4ae869712b2) (w 0x29c40a895700ae 0x15043df86db0b36 0x34044aa85eb14f6 0x13342da40579a0a)) (q (w 0x1a5c4ac8c2119ae 0x150425184a112ba 0x255423080a702fe 0x15c70781259a02) (w 0x1b6c3df85eb14f6 0x4940fd41c58a82 0x1efc2f58a7b00ae 0x21421f8c5410db6))) (q (q (w 0x210a1fdc4cd0a0e 0xfec2da880f09a6 0x5fc25683f11902 0x1efc36d8461014e) (w 0x1c542f58ad90a82 0x71402b8d0112aa 0x15c09289530eba 0x29ec2a087bf0db6)) (q (w 0xf7c30540578bd6 0x19cc16b41258812 0x15e417484d7107e 0x17043f188510d96) (w 0x4942da880f0ff2 0x5fc4ac8c8107f6 0x1efc36d8461014e 0x2b645aa89e30a82)))))) (q (q (q (q (q (w 0x25842f68a890bd6 0xbbc18e412592b6 0x21dc31787cb1e76 0x10240fc880f0fd6) (w 0x16ac3fc85c10af2 0x7164b084610a82 0x38ba174c4a31c5d 0x3b2a18ec541149e)) (q (w 0xfee43d83f18366 0x393a209c77914a5 0x112643d81b30d36 0x379c117818d179d) (w 0x28540df8ffd097e 0xb0424089271846 0xfc4018894f0722 0x128c396885b1556))) (q (q (w 0x29c2a083fb12ba 0xa4727418d8582 0x6bc0d9856f045f 0x218c37284da87e3) (w 0xa8c2af861f0d42 0x308c43d8e51142a 0x6344ac83f1028a 0xc44a7854112c2)) (q (w 0x3884741418d814e 0x361407c8de70d36 0x23e4727819702b6 0x34140418955028a) (w 0x253c1c8818d1a02 0x5fc01882c103c2 0x1aea041c957014e 0x36ec5d887571bde)))) (q (q (q (w 0xd2207cc59b014e 0x41410b82d502a6 0x294c40787a1039a 0x1a5400b840112b6) (w 0x25544ae8255146a 0xc5c188855f078a 0x16743df8c7f0632 0x1fbc2f58a7b0b3e)) (q (w 0x258436888030bda 0x258c07c894f032e 0x20c36d8057102a 0x6364a889570a82) (w 0x288c2f28409083d 0x167c3df8951031a 0x258c07c894f12c2 0x20c36d8057102a))) (q (q (w 0x29c0d989570a82 0x6364b5895c81f3 0x6fc46d84b1094a 0x20c3df80a7078b) (w 0x10446ab43f18a82 0x102420f815e87f7 0x288c2f281f7048e 0x23e463f867b1b32)) (q (w 0x25441fd89550abe 0x258407c892707e2 0x20542cf8a7b1006 0x17ac36887bf00ae) (w 0x15044ab80830db6 0x16d2041c0a702fe 0x31fc3698a230812 0x278c053817f06e6))))) (q (q (q (q (w 0x1b6c3df84610bd6 0x157c1e289610a82 0x15c0418575014e 0x49207cc5410f7e) (w 0x12944a98e0f0d3e 0x25542b781bb11b6 0x20c2ba80a701f2 0x15e02b85410f7e)) (q (w 0x165a07cc1b3045d 0x308c2df88651b3e 0x112468080f9049a 0x15c018894f014e) (w 0x4dc72740f98106 0x120407c81450366 0x15c01882c1129e 0xdfa02bc0a70106))) (q (q (w 0x3dbc12781f905de 0x128c5f58a250346 0x21845658867101a 0x6bc1e140838e5a) (w 0x170c1c88759161a 0xf5c1e9856d014e 0xbd437d40f980ae 0xb540a986cd1186)) (q (w 0x1de404683ae824b 0x22ac3d08125020a 0x5c200880f1526 0x9542698a350b3a) (w 0x2b6453d87bf0db6 0x41632287b70bd6 0x109c489831d12b1 0x1d7c4a9895b026a)))) (q (q (q (w 0x4144ab842d00fa 0x48463b80f9129e 0x25542b5856d0e2a 0x11641eb83d30a82) (w 0x29c4b185c31276 0x1724640407d80ae 0x3e4697823281f3 0x141c27e86c90be2)) (q (w 0x170c22c817f0b6a 0x258c2ba8057014e 0x17ac56c85410db6 0x12b4250818c81f3) (w 0x25042a087bf01f2 0xe740dd80a681f3 0x22dc4ae410580ae 0x1efc08288db0962))) (q (q (w 0x15c05385c30a82 0x2b642bb8d82824b 0x17ac5f284af0b3a 0x256c64087bf0db6) (w 0x68455684be826f 0x1a8c4a984a50116 0x250449d8135026e 0x29640f88948826f)) (q (w 0x254414788951016 0x1a0c3ac835f072e 0x24ec22c81370b86 0x4de38a894112c6) (w 0xe640ea82bf0841 0x257434586890eb2 0x15c05385c30946 0x17246408be482a7))))))) (q (q (q (q (q (q (w 0x109c21f895b026a 0x57e4a0893b00ae 0x1a0c4ad8135044d 0x1a8c23f89590cd2) (w 0x12740a9895302be 0x150409b88db00ee 0x250407c8957024a 0x24ec4b180a70b86)) (q (w 0x15044a087bf00ae 0x25445658b4881f3 0x128c396808310c2 0x1932041c963066e) (w 0x17b443e88510aee 0x1b9429389570db6 0x1a8c640895b0cd2 0x3154395808312a6))) (q (q (w 0xf4c1eb83bd12ba 0x1f42a0817f1276 0x3e41c887590d06 0x15c4b180a70b86) (w 0x315439580830582 0x170c49d817f0a82 0xf5c1c883bd12ba 0xf4c053896301f2)) (q (w 0x41446d408380ae 0x20c26a87bf0962 0x3e41c883bd12ba 0x15044b185c300fa) (w 0x15c1eb83d3014e 0x4842f981c480fb 0x1e0c41d84d9073a 0x25844f185790812)))) (q (q (q (w 0x17ac56c84590f7e 0x20543fc86db0b56 0x15c2b5851f0a82 0x17d434a80708107) (w 0x20ec26c808312b6 0x1024684878310d2 0x16ac4f18ad90af2 0x205436d85eb0f7e)) (q (w 0xe743fc851f18ee 0x11642a089610ad6 0x1c603e893b00ae 0x1cec02b80d91dbd) (w 0x150403e881512ae 0x1a547178c808107 0x256206cc08312ba 0x1c544ad8e2f0e7a))) (q (q (w 0x17ac56c8b5500e2 0x21dc06c85ed10fa 0x12843c1883b1a12 0x2054041875d12a6) (w 0x150436d85ab0f7e 0x1c602b845900fa 0x1c4221868108fd 0x254c25288db00ee)) (q (w 0x1274041895d0eba 0x1b6c3df89570b36 0x15c0538541102a 0x6cc611407180fa) (w 0x1c605380711c9e 0x1f60d780290ad9 0x170c28b81bd0739 0x253c03e824d142a))))) (q (q (q (q (w 0xf5c1e980a70062 0x257202bc07100ae 0x1c42a0869b066a 0xba44a9405780ae) (w 0x25742518e0e80e3 0x20e39586ba80fb 0x23da06cc5451751 0x29a41dc40f982d6)) (q (w 0x4960db877a820b 0xbe41e441379546 0x57e269841c82a7 0x26220c6c369130d) (w 0x130a0e2c91116b2 0x17b20fcc80d117a 0x89a117cb4f1512 0x152454342338cd6))) (q (q (w 0x9562cd84c6848f 0x24dc2a381f30a51 0x286424d41f3925a 0x54442742e98136) (w 0x31bc39442f9977e 0x191218ec4810582 0x74c17143358a5a 0xda65b38af5046e)) (q (w 0x7160e2891112c9 0xdce322884716c9 0x387c70e825f0185 0x3d8212fc35d06b2) (w 0x248212fc25f0a8e 0x7cc2a389691782 0x97c5bb880115ea 0x1e3c3db8dab1276)))) (q (q (q (w 0x191442385290bce 0x262212fc9550992 0x27d42f189810ece 0xdfe368888f1b86) (w 0xdfc49a8ccf0e51 0x18740fe8af5038a 0x1cdc37286b90bf2 0x211c294825f0e66)) (q (w 0x16342c3843d0c8a 0xc4aa84c90936 0x1a9c49d86990d3e 0x7ca0fec4810582) (w 0x14442878b73063a 0x7f42488a190976 0x704097812d0376 0x132407a84810582))) (q (q (w 0x7c013801b0232 0x1a8c34c80dd023e 0x151c45e87428233 0x1da4368866b0b66) (w 0x23a425484b111e2 0x160a08fcf9b0962 0xadc493412f9736 0xdca08cc0f50232)) (q (w 0x120416086a316e6 0x144434c83d512aa 0x4646f581f389e2 0x46606e84c901ea) (w 0xb0418e859b0f19 0x126c24e89270902 0x46429980f519e2 0x1a9c097892683fb)))))) (q (q (q (q (q (w 0x120416081fd05d2 0x46426f853301ea 0xbb40668d6e825f 0x21443678bb7009a) (w 0x320400585830e52 0x17ac56c800912b6 0x120416085ed10fa 0x109c06e84c901ea)) (q (w 0x1a7c097844b0d46 0x4be49381191b72 0x7f64ab82f9129d 0xb0446e81bb0741) (w 0x24ec32287b70902 0xc08b825f8d4e 0x249c07a84810582 0x2fb217cc12f01ba))) (q (q (w 0x2dcc78f87bf0b1e 0x1a6424e872916ee 0xb0400f81110936 0x115400480f50902) (w 0x304c3dc892705f2 0x1c7c28783d701ba 0x1a8c09785310a66 0xda217cc69f0232)) (q (w 0xb043538729027a 0x249c06e80f50902 0x2d9a18ec69f05f2 0xb04394813d00d6) (w 0x2ddc45043698902 0x126c34c849d0772 0x1fc368885b06d2 0xda624082c10b06)))) (q (q (q (w 0x160c1b481bb1735 0xc7400186a7022e 0x304c1eb850f05f2 0x3d424082c10e3e) (w 0x4bc299853101ba 0xbe6493869f0232 0x3d418ec1bb056d 0x3740018117124e)) (q (w 0x17e45bb8e1e86d3 0xdcc034835c86e7 0x2f8c01d80c30382 0x1104035805f07b2) (w 0xadc50c809b05d2 0x1a7c09780f506d2 0xbe42708699124e 0xc08b81190a66))) (q (q (w 0x332c4ae403b81ba 0xba415b405f91b6 0xec18e85c70882 0x1384493812f01ea) (w 0x45c08c853305f2 0x97a01dc0dd0006 0xec07a84810582 0xc08b8927025e)) (q (w 0x3d415b403b81ba 0x36ec1ac4069924e 0x4f44ab81fd0646 0x1324322872910a6) (w 0x2843538dab084e 0x1204160801b003e 0x249c34f812f01ea 0x13840348a190076))))) (q (q (q (q (w 0x374004811905f2 0xf545f9401f8076 0x37461884f10077 0x2862c38e5480d3) (w 0x46600f8115194d 0x258c06e8c051779 0x32645d3830d18fe 0x13244a8895712ba)) (q (w 0x120416085fb06a6 0x172c754412f8d46 0x113409741fd96a6 0x1a6421381190896) (w 0x4be45c895a8233 0x223c2a4890511f5 0x109430e86d117fa 0x255427983d908b6))) (q (q (w 0x15045fe403b8076 0x2ff201dc9550076 0x124449d803b0746 0x3d424082c10d4e) (w 0x6c01380a112aa 0x1a6435180dd0236 0x4643bd84550b1a 0xf5c21e84f08077)) (q (w 0x97c34f803a84bf 0x154201dc0dd0232 0x1a64351864516e6 0xb041ea850d0a22) (w 0x255426480f50902 0x120416086448233 0x3d41d18529108e 0xe4a15bc9550992)))) (q (q (q (w 0x1094149861d023e 0x15044d0893308b6 0x24ec32288470a52 0xffc15b86a70922) (w 0x464279869907b2 0x6c34f81b30372 0x46c050825f004e 0x3d424082c112aa)) (q (w 0x7c01d80dd0992 0x45406e8d908233 0x168c665411f803e 0x257446d8957121e) (w 0x191417cca59056f 0x6e40d984810582 0xec08c811f0d32 0x2f2c2d3403b803e))) (q (q (w 0x26c208cc8a10bc6 0x151c08c83230e66 0x2fdc42388530a52 0x1a9c49d84810582) (w 0x6bc0968955084e 0x30c426480f5036e 0x97c278851109ee 0x37400f803b021e)) (q (w 0x37401d810d1b22 0x12743c6403b803e 0x120416085330936 0x1e3208cc59b0076) (w 0x120416083351f7e 0x132407a811912aa 0x2ba401d85950b36 0x329a08cc01f01ba)))))))) (q (q (q (q (q (q (w 0x47e00f811902da 0x15041d1845b180d 0xb0432288470a52 0x97e24e84c90902) (w 0x97c27986b91a71 0x211c29485410746 0x45408689550c8a 0x1a6424d86a3023e)) (q (w 0x132407a84810582 0x16240d5803b01ba 0x2b3408c801f02ba 0x7c06e811902da) (w 0xf5435183fc8233 0x14cc06e811909e2 0x2c841dc4027804e 0x168409789ac823f))) (q (q (w 0x6c40d989cf12c6 0x1204160878d1142 0x116c6de412f9276 0xb043c687bf0b36) (w 0x12740978c310902 0x2ac34c869f0936 0x46401d80270d4e 0x4540f9415d803e)) (q (w 0x132407a815d194e 0x464618801f01ba 0x7c353812e82bb 0x304c34c869f16ee) (w 0x57427a850f07ae 0x126a097c0dd0232 0x9c097849d13d6 0x57427b81150076)))) (q (q (q (w 0x7e00f80dd0232 0x258c013c4b103f9 0x25744ad895711b6 0x46678788da8077) (w 0x4be2f38e9b1c29 0x13ec0678c3b09b9 0x24c1f08bd3066a 0x5762c18729009a)) (q (w 0x169446485071c2d 0x116a0d5cbd7045e 0x32f20f9c5410b36 0x60403a41fd8a5e) (w 0x1e743db80bb033e 0x19b440d87970c8a 0x103428085ff0cde 0xf7400640758526))) (q (q (w 0x67c05e8015018e 0x1e7c0918277030e 0x1d444d87d9143a 0xf414981f10772) (w 0x1f5c3ce80ba801b 0x86c4fe89d70096 0xec400640158526 0x31b2006c07f002a)) (q (w 0x33dc68040158b6e 0x130a01ec51d08b6 0x17345d5404b8a82 0x23c0a7819e80eb) (w 0x60607b82988247 0xf212fc14b1929 0x14ec367403d8082 0x82c2c942998c16))))) (q (q (q (q (w 0x2740d6420b89be 0x5bc191c115063b 0x122c555848286d3 0x16546f8817486e7) (w 0xdfe6f782e282eb 0x12d21cccb950a51 0x2e4a1cecafd192e 0x32644ae43a19bda)) (q (w 0x152447c43af935e 0xa4414687248763 0x200c49443bd8496 0x2c221e1c9af0da2) (w 0x1db21e2c5e7012a 0xa444b089590946 0x15e21eec95d12a6 0xfc6312860b0806))) (q (q (w 0x21c0f0816f092d 0x2504192887b0272 0xe8c07540878d36 0x102619288f887f7) (w 0x25542a4869701d5 0x13e2206c69b0812 0x258c3fc8c811d1e 0x129449d808b004a)) (q (w 0x7844a0816f0582 0x104634b869510f6 0x369c36c86bf0791 0x104420fc02500ae) (w 0x216c44e86970416 0x236c25284810342 0x5bc04382c10372 0x21ec34d81e11282)))) (q (q (q (w 0x21c20f4411881a 0x10344a0816f0416 0x1a5c160848110f6 0x10442ab896103c2) (w 0x63a206c69b0812 0x1a5418389431972 0x10341c48e6b03aa 0x1a6c4a080870c92)) (q (w 0x258c501890e881b 0x21ec0d98a9f12c2 0xf241af8e6b0812 0x2504043840d057a) (w 0xfec4aa44118d36 0x744192871306f6 0x5bc20886df0d2e 0xaf473581e1128e))) (q (q (w 0x1a6c0438941081a 0x11144af432590f6 0x3ac4aa86b70252 0x1b7c1928a8d0a82) (w 0x1a544a386970822 0x74432482c10902 0xaf473581e102de 0x1a6c0438941081a)) (q (w 0x280c4b0408790f6 0x2ecc30e835f0e72 0x16cc57b8ca9010a 0x15c4b1890f09f2) (w 0x5bc160808b0526 0x10244a0895d1276 0xb0424083c10366 0x308c0dc88db010e)))))) (q (q (w 0x13e403f8da281d7 0xe2454c8d1f05c6 0x25040b7813901d6 0xb0424081b90782) (w 0x11a0e8cc23010e 0x6e40e880478706 0x21c61189410272 0x1b24264804283a3)) (q (w 0x240e1889d0222 0x330c235830902e2 0x236c0ea8a991abe 0xac415686e51972) (w 0x380c7358bb5050e 0x1a8464080571ca2 0x93435280870712 0x21c1d10052))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,220453289410566),(6,43223267497312795102535697),(10,626472924366164547869290889416),(15,14161666199),(16,139102784815219),(18,14698602610),(19,4612194984015260155921),(20,118210050777247),(22,82209907568657337927475207),(24,516155),(25,370242004494155684002153376734995344924686),(26,109412029908202684592807978),(29,9298240005717674295344),(30,76473745654661374050680946),(31,139102583791803),(32,995415378846400626),(33,66196621593150187191033919),(35,72542670462364499905462416),(37,940931153109499728501597020219),(43,1777779),(44,1139516821147607199),(47,193530153795676),(50,1058466321438490655),(51,69521167673662054769836182),(52,75264487744113822135902359),(55,7342801794834034060705374474338346),(56,15503835217),(57,13208386729564038815782),(58,623992510040907897224212086940),(60,138551351279677),(61,139104932995265),(62,16108019793),(65,1103501218133999731),(66,508963938672181296),(67,16174817343),(68,9150512881256066441231),(75,23575750664013640577925126),(79,579412764798972886142470701171),(80,995413179554685074),(83,14563901555),(86,87420772081710),(88,12953313296),(90,119307481538623),(92,9664602193),(105,9335110968168697782387),(108,225331988959537450160681533446),(115,69521389070625237620080840),(117,623987975609727533247521251391),(118,309521584107542003042698534952),(119,6936818041062712983666),(120,134700644655253),(121,7932942212246935855218),(124,842269348257161331),(126,12618117929806504124441),(127,299615645461887267889878343702),(130,23287529552),(131,3172948079714691530758),(140,16107307089),(142,105562915332159),(143,75263601827462591728549968),(145,10551947481162824540171),(146,963876433800913035),(147,936862531476611143),(148,70730241089747271422132338),(149,106113543315537),(151,7600707110802758688810),(153,827020117203327869744820748302),(154,128655343083563),(155,7896075761091853148299),(156,118209916428351),(161,1585335796432035869),(162,14362591295),(169,869298094323687600),(170,616559425727757102134346514479),(171,75264635254997320633229446),(172,27202970889757340920266758),(174,282281462117727569248419831830),(175,4280162589091381624882),(176,1288063580369010710),(180,9335038901779036364947),(186,66499000662538279307149450),(187,76473192036149335736828076),(188,9298086840439994327101),(189,1121525513992953970),(190,66526628151358),(192,1841989291702673418),(194,9187464955233519591538),(195,1288063580368977934),(196,9298086840444423700542),(197,6936818046560271220851),(198,5111781310923889613309658511425596),(199,5132046387552089907998960790126707),(200,1116976274834178096),(205,9335133493863415980146),(206,1540279456911474758),(207,1288063580369010702),(208,23623041104),(209,1441214007528095791),(212,34155991682703462462791694),(213,309521281802300121991927545916),(226,1135012671697158205),(230,222104838832168),(232,8080642284319218229311),(240,16913219647),(241,626468389160139866903793770670),(242,76473745650166568704155762),(243,5111642646223656232253288860467334),(248,193521630511121),(249,1139547602573566041),(252,1072180602568011019820156330043),(253,1925198),(254,1035947225468428422),(255,9335174029561348759733),(256,927827294809628700),(261,8486488680436583743642),(271,17531121683048928624328710),(272,76473745632143375913828466),(275,4243237584543737692202),(279,4612194984015327379516),(281,37783175123059703584112682),(284,569518308771681508285745709098),(285,66526359715902),(289,131955422773392),(291,4169428079254237208601),(292,5760432135305891039584357900853274),(294,16912728127),(296,1020100375767538236669171064861),(298,193528878473295),(299,193522167382096),(301,481918149437308975),(302,11585073224685896048666),(303,123616022718818663056662538),(304,1139547609687761010),(305,138553096110160),(306,235852828213327),(330,37783396339850307527122961),(332,61484056442545548688442607980019204146),(333,117277610963797497260507153),(335,990912328102273181),(337,10603864127),(338,33851841631294956146851856),(340,70730646877534465519370282),(341,8634004027399043792938),(343,788223404620783751),(345,9187347846801613226030),(346,9335174029558597247157),(347,1585399024860758160),(348,12323073621712030973966),(349,1121515066619011186),(352,639039),(353,1558296054712582170),(355,104579868404599722252656671),(356,9298194954321929101383),(357,4612194984015327518780),(361,20605366681673887102344423472401563686),(366,788217356300238993),(367,1017931725836279922),(369,98968060182643),(370,134704335896755),(372,7822351843439678726283),(376,4612082370932885618717),(377,1012672735236750103585969545256),(379,126034796609696959604080660),(380,1932176196168286352),(382,355818458577100826),(384,34760565286481620881547311),(386,108203325485551235583762470),(387,132503701987442),(389,4746626127258277433900390650372234),(393,4464512927989814886425),(394,292768063793995801),(397,515043206896254627164032450700),(398,716157013214765191),(399,12416393279),(401,968361341395017863),(404,8486470661086043594866),(405,1121530463137374361),(407,1139543209829310579),(408,7464223873909382567510261274902572),(410,391858252256100374),(415,626472923443615653558299287615),(417,777460801270952862130324717608),(418,1414163272303001626),(419,1414163272302936090),(420,1414162721943142426),(425,1695790),(436,8080642281019676958855),(441,396360752975921166),(444,72542633564357355064770608),(445,1099002568590942322),(446,1058466323049701515),(447,1139531664017473651),(454,1657386792527921231),(457,508963937866727472),(458,33853944816841031007215656),(460,56826383301802037027020098710056026118),(461,9335174026808475754610),(462,626472924144713527747822157938),(463,414381199403401290),(464,76473745587107379774406770),(465,136353804386393),(466,76169411027718040785748122),(467,68723839295536),(468,1441231049958326319),(469,4612231004564197179423),(470,13651644583309495656498),(471,1080969468047720495),(472,10201276503),(473,986394433817034909),(476,23623073872),(477,960756330244797690802749292604),(478,37480722140570882396266543),(479,1441187619047669808),(480,131955220938833),(481,1080969468047753263),(482,2914878331709970309151),(483,508955141706694726),(485,4169428079804328435734),(486,2361439975203838165016),(487,9150666037730405482558),(488,216059672625224),(494,74962256289203557772017711),(497,309519770386672096487546535967),(504,113652235457531251960594505),(508,8855364976076176875535),(515,113262650056719),(516,11677458456),(519,1823999082314743823),(521,3431504264859693957126),(522,76473745587108479151587442),(525,1139516821147631786),(526,522480784197009458),(529,1139531115805499549),(532,1837518681048334361),(533,129203219849231),(536,4464472389545183354897),(540,228706002632783),(541,32039854998553744164143110),(547,7600896314770914394139),(552,15975443379912662442013),(553,134155586650226),(555,131955220480062),(557,1139547609688113266),(561,37480722275687667310362664),(564,120410617782426),(571,1139544861982597307),(580,100953386305342292135370766),(581,1504246261309063182),(582,1504246261309030414),(583,1504245711217672206),(585,10551947471814895312910),(586,1139531116342476954),(587,842274846822055999),(588,1925222),(597,579383444399789070069419859982),(602,1139547610493157490),(603,279249568330498086),(604,117658348617751),(606,132505379938449),(607,12323478996806590398478),(609,940931153109909574209830920251),(610,38884361234499808922979440944944898186),(611,193521630543951),(613,409868252181946387),(616,134155586125907),(620,916177787583101432530488442964),(621,626472622282310626644432740504),(625,120410819158130),(626,1139513521673158771),(629,8634067138824708964486),(630,120410684416114),(631,981902380739747955),(633,963886882650996851),(634,981901281160478835),(636,8080619744874296107022),(639,921139219441970303187357696050),(642,66196621656182437750923407),(644,868398),(645,7637668203528969142410),(652,15705333875),(653,23623073880),(654,139104933027954),(656,414381199336103967),(661,1540279456911376406),(667,139104664330354),(677,8701381527835383251056709337325594),(684,8855473096552094556231),(685,36271058496239748084465688),(687,119311441690777),(696,37481165033591828967522366),(703,37781330218942909485654042),(704,124523824041323385426788400),(705,34086941016078),(706,3394597262068055244848),(709,1693419988130267192),(711,68725584298046),(722,35738289143864),(724,9335043406478376927403),(726,21542699088),(730,37480131907821365445066780),(732,121510733349021),(738,981886983951859726),(743,1058467423098429554),(744,106394770402106484743864407),(745,8855301948774091194429),(747,827014676889565655717609332750),(748,12765628834750780792858),(750,12322888959833724805134),(751,123623216985053249499414538),(752,43433863667734),(754,544999332492329016),(755,3539006),(756,4464621029226627850288),(757,3440702),(758,3407934),(759,34154847912501202261254158),(763,37783101309053562094321711),(764,134704335839346),(766,15436898419),(767,1657386792527724592),(769,126449676312647),(771,1017933926738583666),(772,1017933926738903154),(775,1657386792527921232),(778,7018337710537631101633530939990094),(780,1657386792527921200),(790,50031738740765),(793,297139463225581012236298698758),(794,75264635367604908268863694),(801,8855486620552029077654),(802,3506238),(810,1711436585663037500),(814,1711436585662906428),(819,136905641074802),(825,14020088509751536082989),(828,1657386792259289136),(831,76473561187221736735260878),(839,1441187618913476656),(859,986406529451376754),(867,109412029908191688335450154),(872,3383358),(874,396364601333694486),(875,3473470),(876,9298280537014675341427),(877,6174736446),(880,9335070435223637811314),(881,15237492522483032907790),(886,563012081130389533),(888,414381199000584218),(889,827042477460455760500823244872),(892,931043344219167655751412285492),(897,1139547610761887858),(898,9335169523761758765171),(902,138548934844507),(903,414381199403401242),(907,123624987840968476690931730),(909,32438948806682),(910,517290344743233387603466977292448157933625),(912,1139534964968824946),(913,124259646742642),(916,34086941048854),(918,193521630511183),(919,1121520566459342962),(922,1121530463204868153),(927,846853145309220565352855535686),(929,7707625170669437038695704552898632),(930,986407080079966322),(932,8855301933380122673182),(933,9335174018015335997554),(941,76473708738656327737770163),(942,1695856),(943,8117553798412569755763),(944,193522167414871),(945,1504253408134668358),(946,826972057051852366034575286295),(947,4612208498113751253054),(948,68725382823965),(949,1441220604597854264),(950,4464621029225822404656),(952,76472675203001665288912952),(953,76473745654661923538010226),(954,34155991687204314250936368),(956,213856219643910),(957,117657945956491),(958,216055242899462),(959,218254266155014),(960,213308745809960),(961,220457719136328),(962,222652312666118),(963,224851335921670),(964,224853617901608),(965,4169450592853186543663),(966,6174670910),(967,3547451),(968,9003029041347177382002),(969,100948589850123809736286222),(970,13577348635934797389872),(972,4612194984014454939677),(974,3514641),(975,3547409),(979,55497418989722276008234279252146061382),(980,3383355),(981,3514653),(982,13355924648408021327914),(984,4464526432741718720537),(987,3514655),(989,4612194984015730008106),(990,216057524879400),(991,5906235454),(992,37783211917445566705401904),(993,3186983),(994,990912328437547147),(995,3186987),(997,37783396492999086156791868),(999,126035128894303908177338399),(1000,2398346971951317467150),(1002,3481903),(1004,3547439),(1006,986407080079450226),(1007,3186995),(1010,3350835),(1011,3285329),(1012,128103306305670),(1014,4612194984016132833342),(1015,3416379),(1016,1974318),(1017,1288061931101593614),(1018,4243233078742872473638),(1019,103366643605651),(1020,136347831410803),(1026,911200040096166714917453103134),(1030,3547457),(1031,222656742391880),(1033,94909310753730187271462938),(1034,68725584363582),(1035,106115288629401),(1036,193522435842136),(1037,224306009833544),(1039,32342566113845914806902846),(1040,1441187618846343197),(1044,26901403531150036876476422),(1046,287236849679589296934451019839),(1047,3481935),(1048,3514703),(1051,63145794036037720617211347521329856569),(1052,3187027),(1055,36573880323514957748928556),(1056,3383639),(1059,3514711),(1062,13356005721448725102666),(1064,522480785270915134),(1065,3514715),(1067,1040449725516685447),(1068,34760417753075723381891134),(1081,3481959),(1084,1139543211641364653),(1086,3416427),(1088,129661463334018364190367758),(1092,1630433370859986986),(1094,1053958323832209555),(1098,1441187619047702576),(1099,4464634545523806371902),(1103,8670811975195317854323),(1104,138553096110173),(1105,986406526230118514),(1111,35737886384145),(1113,4612231017211466842174),(1114,4612231017210392854588),(1116,4612194984014522073136),(1117,34156139261156903927382064),(1119,508963938403483665),(1120,8080646800015688802418),(1121,32989308665882),(1122,563012080190840879),(1123,8634062630277010899082),(1124,35738289143856),(1125,50033148256285),(1126,1441187618846318617),(1132,6604650535400697315462),(1136,1017933926738862194),(1137,292768063793913873),(1139,1080990364070625361),(1141,1121520564580032626),(1142,1049459124130234482),(1146,7121285479051029528691),(1147,842269347921617011),(1151,963883580156223566),(1155,5756032738067560767504),(1161,4243233078743140909098),(1170,68725651472446),(1175,7505105637502890508614596360028190),(1177,684626314170916880),(1182,50032946954266),(1183,1058449279075737739),(1184,1523775),(1187,1974499),(1188,1925232),(1189,414374601393823761),(1190,134705007009907),(1203,32989308600346),(1205,1974350),(1213,846816881224440323224990384150),(1218,4746623651378383082843009983168538),(1225,8338914712448710787186),(1226,7505070978810781986970028349177906),(1232,1080981568514555993),(1234,8597218685024632193230),(1235,1135024764043100249),(1237,579425459663488706752232800306),(1244,12987642854854590390352),(1250,9298239943588489093232),(1255,1080969473349263407),(1256,1504246261309063238),(1257,121510196109427),(1258,14832836817),(1259,11142342353119804121105),(1260,126451958292585),(1261,12987624833859011608668),(1263,116560246309013),(1264,846779544618819698),(1265,3449209),(1268,70729060313450380912541810),(1271,4169450597800854544401),(1272,1080983771161509969),(1273,35738087718941),(1274,62126769537071),(1275,1585315452715278367),(1279,508963938403475473),(1280,11806208973589243486237),(1282,4169432578454475628561),(1283,1504245711217238030),(1284,788217356300263559),(1285,1139547610090455154),(1287,193522435817501),(1290,12886196287),(1291,106394770402113085169139856),(1292,116562259992721),(1294,3547423),(1295,869297544769167533),(1296,6775032974612055878588699829854225),(1297,544992735422562360),(1298,1441214007528063023),(1299,1080983767806247005),(1300,8043464980325101428760),(1302,508963938403745840),(1307,11142315338119512449038),(1308,36574175408367542557196336),(1309,563013731203350588),(1310,9335169523759611019379),(1311,4206091864026900660247),(1312,118211527385238),(1313,626472622134709627167352127603),(1315,626472622134709627167352168563),(1317,1139547605325471858),(1318,842269349062525062),(1319,62128313196606),(1320,1139513522008596634),(1322,1053959970750283865),(1323,9298280536463375671411),(1324,3514721),(1325,4169360520860639100975),(1326,1121511768487010418),(1327,8670960626972531286130),(1328,50031738740758),(1329,11142887365091176865806),(1330,1288072927291629590),(1331,3383643),(1333,8080583716077814079510),(1334,1017928976990093426),(1335,3099395317540793450536),(1336,1139531116141191322),(1337,1504264403250921486),(1338,36574286084320138648584248),(1339,986404327542382734),(1340,927820692236525594),(1341,3449175),(1342,986406527370879090),(1343,9335174027361318928498),(1345,139103053766856),(1346,16644751449),(1348,3416445),(1353,213310893555784),(1354,1139547609419415666),(1355,9150454358104304099480),(1356,1139516821147631770),(1357,8633923006042299809964),(1358,102815008776326),(1359,1121528811319795827),(1360,986391133402873998),(1361,842269348257251467),(1362,986391685037899935),(1363,1139531116678127770),(1364,9003065053099081228402),(1365,3383631),(1366,2892111),(1367,396364600662540310),(1368,3416411),(1369,1540347076876484630),(1370,1139547610493419634),(1371,594281946773462707135102566431),(1372,1062978718233084019),(1373,10551893428619366809617),(1374,1139547609687883890),(1375,76473745650164369412464754),(1376,100953275899579284265820174),(1377,1053963273782313099),(1378,1139531664151781490),(1379,8486340030308973068315),(1380,8338910223695174844530),(1381,3481969),(1383,3383659),(1384,1139547610694869106),(1385,1139547610694828146),(1387,846779546363838579),(1388,3449203),(1389,224306345377817),(1391,126456253759655),(1392,76472638732920062094139546),(1393,37783211921949166332739613),(1394,1139531115805270173),(1395,76473192009122789901680778),(1397,9187523502581048737944),(1398,13577366650333239771216),(1399,7932816108707785031814),(1400,118208171532426),(1401,102816753819802),(1402,8633918497494601515146),(1403,1135041810433212531),(1404,1918659564040838266886),(1405,32340684347767820887670790),(1407,3416435),(1408,91277847263391892178780174),(1409,7895922620561037049995),(1410,13651153631026661179442),(1411,9298145413631751454874),(1412,15975173128199684218894),(1413,226506979254320),(1415,990912328639144095),(1416,9187564034978970435768),(1417,12322785372643577421855),(1418,1121502422705234089),(1419,193520154042445),(1421,9335169526510470668403),(1425,8080637785666051260531),(1427,1139531116342493384),(1428,986406529451647123),(1429,8043748803866770071667),(1431,990912328639144083),(1432,3481963),(1434,990912328974811250),(1435,9187514494833447780466),(1436,103915862507635),(1437,134702188085363),(1438,986391134678106271),(1439,1116978479696125980),(1440,186372858675272),(1441,1049465171377447046),(1442,69823546729544850863652978),(1443,1139544860908855483),(1445,8855220860884947025980),(1446,1017933926738837618),(1447,14020088508102268911676),(1448,623997044287575774020696080499),(1449,13577366650333239574576),(1450,3449191),(1451,7969961830324536705174),(1454,4243165518152533000218),(1459,842266599142604915),(1460,70730241085226080816947315),(1461,579422134970316159343226077299),(1462,846779546699382899),(1463,136903694032953),(1464,35738289111088),(1465,9187577558973267247304),(1466,869297543829495962),(1467,9335151511563212128460),(1469,1859759),(1471,569518312498392242719450267763),(1472,136905573728361),(1473,869297544030929050),(1474,139104060383445),(1476,1121530462131003561),(1478,986407080079573106),(1479,1139539913039519898),(1480,136901546647641),(1481,76473745587107379573063794),(1482,28110587807869520008265734),(1483,136905573990569),(1484,118211594494102),(1485,95667175546895),(1486,8154384215269987958920),(1487,134702725243050),(1488,409861654910853134),(1489,626472622134709627167687671923),(1490,7464798281412636652810498506170447),(1492,27506161805062804009533446),(1493,8634067138824709456076),(1494,9335174018562608398450),(1495,11806479192865823457309),(1496,1139513522008613021),(1498,9335151511563211866284),(1501,1139547610090717298),(1504,1288061931101593622),(1505,1558314196654440474),(1506,27808651554915339658027039),(1508,1657386792527913033),(1510,193522167308361),(1512,264937304471315608136696676370),(1513,3800425643785434152982),(1514,481917599077490714),(1515,4612208498113751007292),(1516,35738154893343),(1517,508955141706661902),(1518,11806479219254303776797),(1520,118761685926023),(1522,481939041164967978),(1523,8486475169637500305608),(1524,990912328102273183),(1525,13577312604387052888111),(1526,1117012564556595289),(1527,136901614207129),(1528,5906235451),(1530,13208413754460270772294),(1531,28724166703),(1533,927828394320977935),(1534,8080367507011749265430),(1535,94904624852840169098043423),(1536,4612095893826395660319),(1538,9187460449436949430387),(1539,9298122869241979469886),(1540,1058466873409683661),(1541,981904029939548275),(1542,8634062628076712550547),(1543,34155954825249060804501518),(1546,8154397743114857177230),(1547,76472712537912401219207283),(1548,1121530461929537689),(1549,986403780672577675),(1550,1842040971433844776),(1551,12322934004626561294410),(1552,12618608822715979284559),(1553,11678236735),(1554,98416425255046),(1555,10551893428619366842385),(1556,1121520566325100658),(1557,9335174018565024350322),(1558,4612167953620597465105),(1559,842260551761551502),(1561,8043708243432174190654),(1562,9335174016363585175666),(1567,12765664862997775466522),(1568,1139540462862344379),(1569,8855148803289835233310),(1570,1139531664957284466),(1572,1121502422705283248),(1573,4169450600000951689263),(1575,9150638968849547518027),(1576,4169378535259148582959),(1577,307042983687456023622700843014),(1578,1139544860908806301),(1580,87420973490319),(1581,1666466560019808338),(1582,198463056855046),(1583,36574175408367542557196305),(1585,1080977170870444062),(1586,1139531664487506066),(1587,13577312604387052888081),(1588,1139547609419292786),(1589,1837662170402979919),(1590,76473745650166570851860680),(1591,120960977551387),(1592,120960976511003),(1593,9335174027361318961352),(1594,6936809416135599331503817682403334),(1596,1414190210337841178),(1597,123323420500377219753041949),(1598,986406525491798130),(1599,136352327991353),(1600,128658296430691),(1601,207997805689110650529914150922),(1602,911200040096166714914433204272),(1603,139103053611165),(1604,13429788193594314154028),(1605,76473745564587181741637746),(1606,75264635318065312367788238),(1607,120410617364555),(1609,481918149437284378),(1612,508942496181977135),(1613,626472924403049029917168238768),(1614,50582836985873),(1615,544997682688041007),(1616,103367400792108542871592982),(1617,986403781007851659),(1618,130305953980587),(1620,116010557792371),(1621,61147003124512628533347499552801423432),(1622,1630361895557636173),(1623,76171477238713925323776114),(1624,48383813730321),(1625,50033148280861),(1626,1585335795895197775),(1627,1058466873409495179),(1628,134702188298408),(1629,66526292607038),(1630,1035947225669755014),(1631,1139516821147566234),(1633,1139531114798792861),(1635,1918668573440592896006),(1636,1040450275608019079),(1639,8855274911783164182555),(1640,118207768879242),(1642,111225787599529898595065903),(1646,9335174029561348718773),(1647,1058452027854921882),(1648,1139540460647653546),(1649,118761684885527),(1650,120960977158219),(1654,968361341193699466),(1655,139100906021032),(1657,972895730904850567),(1658,121510397894811),(1660,136905573728345),(1662,12765628834200420999194),(1663,12618090908207934595091),(1664,136903762043084),(1665,104580717454789895864901658),(1666,136903761952921),(1667,9298280541962477576307),(1668,222659493994568),(1670,14020088512500852293692),(1671,616564265785070719723181252782),(1672,1139540462862344349),(1673,28110587807869519404285958),(1674,1139539913106481325),(1675,1139547609687875765),(1676,9335110971468977643707),(1677,224306345467980),(1681,465561775549407417097021457150760446427167),(1682,17531343052985563827470346),(1683,68724845953053),(1684,121510666248348),(1693,130306826453197),(1697,986403230916870298),(1700,9335174029561080512725),(1701,213310893596689),(1702,113809252556943),(1703,921139219441970303187357958226),(1705,27918860446),(1706,1121523865060548665),(1712,1842034374364004401),(1714,121510599155912),(1719,2140056527769685803014),(1720,1666430276136091730),(1721,28723126303),(1722,8634062628076712738963),(1724,65289410679054060817121415),(1725,13355924648406880313355),(1730,1139513521471742109),(1731,8486430102296889712670),(1734,11806479223652350410805),(1744,12322780866295170981919),(1745,6936818032266620067982),(1749,579418808948415062281202778248),(1751,1139513522210095258),(1754,134155586912370),(1755,16912195613),(1756,120410953375858),(1757,103916398944347),(1758,136350113390681),(1759,124258908258418),(1762,14362026009),(1763,56220363837385567984287809),(1764,119853948723275),(1765,1842004685268148230),(1767,113648177664781274600841272),(1768,1747432393037717551),(1769,129205167022126),(1770,111225640025577860217970735),(1771,1819489987075645487),(1772,986403780672577695),(1773,102816485294234),(1775,986394433816969373),(1778,9335174025712856965339),(1780,12618608887587232473170),(1781,981904030141407378),(1783,139102986346675),(1785,8855401038960740999249),(1786,12618036865563303231567),(1793,1139516820946280621),(1796,102816350888050),(1797,103366643761299),(1799,1892430),(1800,269898132273184108093777444874),(1804,986407629500252314),(1805,986406526565638286),(1809,8486470663288824971398),(1812,917550),(1814,117660697419921),(1819,1040449725651321031),(1820,7969961829221736317074),(1821,31131758528153741401669642),(1823,9335151499467107565724),(1825,224308761436232),(1827,36271648864101102483046444),(1831,12886327359),(1832,10604118079),(1834,995415378779332754),(1835,9335151508261589835914),(1842,1441187619047702584),(1843,1139531114798727325),(1844,1378133375638200343),(1845,1139516821147680944),(1846,1139547610761617589),(1849,11806461178467313852433),(1851,990912328639144093),(1853,9187460452737296728210),(1854,13355929156955920621615),(1855,116010960453811),(1860,8523364151432687272074),(1861,136349643120727),(1862,1121514518809747640),(1864,1135022565288525917),(1865,16107814993),(1866,85765866643483),(1867,2089234281818527575651939109789706),(1870,119311374590104),(1871,12322888959833657434129),(1872,6774919088359793276237139554197518),(1877,138546049294443),(1880,134155183833151),(1881,1892398),(1882,1751932692720738310),(1884,1925166),(1886,12322888959833657188366),(1887,9187577559522083152025),(1890,13872496542763753201720),(1892,891425031574052344718489354278),(1895,1823983689688825871),(1899,936862535235256395),(1900,614090803521155615093397389368),(1902,1139547610761625714),(1904,1135043460169924701),(1905,981870490338172944),(1906,842271545871089778),(1907,1121524412400894064),(1909,936862535503691847),(1911,6789090952341407989849),(1912,1080977173152145472),(1916,102816485367922),(1917,981897974504890385),(1918,13024437192337589420111),(1919,9187577548526832779416),(1920,113260301246479),(1922,226513220673624),(1923,1139547609419391129),(1928,136905573605465),(1929,12322906976431257542670),(1931,7600923328665922953231),(1932,7600923335263932358715),(1934,15906685155),(1937,1053939631262097546),(1938,119859249930267),(1939,25390246441301327309316143),(1940,224306613780509),(1941,32342123337931203065126926),(1943,299609599688991978583224606749),(1947,1558361475721683018),(1948,1630361895557537869),(1949,4612104892779514535976),(1950,138544572727358),(1951,8634112156672665083962),(1952,9187564034979037544632),(1955,15717659162145441464860687),(1957,1135035763588415581),(1958,1824007880823758854),(1959,34759827421229969580310534),(1960,981890282352779328),(1961,12765628834200219279389),(1962,31133049944363984213950481),(1963,139101173907568),(1964,1932087675817869326),(1967,9335151511563211907253),(1970,1932092624492707862),(1971,15680867498409660645424),(1972,1080963428250927248),(1973,9298194926832661831741),(1974,76473745668169972097417368),(1979,1135043455740772441),(1980,1135043456009175133),(1981,1135020366264770638),(1983,1135039057962598493),(1984,1035911484024758359),(1985,9298240005716868702286),(1989,9298239962828331688015),(1999,963856092365529116),(2001,6774938895399978805198602399047727),(2002,932332544376094859),(2004,708177872841365309530366246959),(2007,12175837419852752576522),(2012,1117012562409136157),(2015,932356183070220359),(2017,1585329197348937757),(2018,1139531116342124698),(2020,34457559077345613054541847),(2021,15089729419809256800296),(2023,34456304550111119189278738),(2028,986402128519151755),(2032,990912328303599755),(2033,1049465170840576134),(2035,279807396055062016701030105128),(2040,932332544376094855),(2041,968387730009702535),(2043,856730678146176996341057290266),(2044,118761685377159),(2046,113259361591311)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2573142 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ed45d18303067d 0xe240438b6d044a 0x10c0e1c029049a 0xe32021c1d10d42) (w 0x746334874d1702 0xc60188043129d 0x4e4735809f03c5 0x21c0ff833f1846)) (q (w 0x39a021c9410712 0x308c0d98d29016a 0x10c350869d01a6 0xb044a080310902) (w 0x2b5a021c03103c2 0x3da451e8a470cb2 0x308c09c81b91cd6 0x7840218389010e))) (q (q (w 0x1eb204fc0311282 0x19e4108888f159e 0x290c5da8287173e 0x256c6408a1f1cd6) (w 0x2564350861f0386 0x7841c480870582 0xc44ab82a31ca2 0x250404f802912c2)) (q (w 0xc604f86a50086 0x73c701831f0665 0xc401f89408087 0xc2c1418a76813f) (w 0xb0424088c716d6 0x5144a0813702de 0x3aa05ac6a10062 0x5bc05a8497008e)))) (q (q (q (w 0x25040dc809f010e 0x27c0f08031028a 0xb0477e81a08063 0x16cc335811e808f) (w 0x26847cf89a714aa 0x132402385410746 0x7840b78137118e 0xf0402c81b3036e)) (q (w 0x6e404382c10902 0x1a84352802912aa 0xc344f18ec4808f 0xab43078e6b1126) (w 0x10c4b081d50c3e 0x2af462286e50cd2 0x1044ac8eb11882 0xa8c1c480250d4a))) (q (q (w 0x11c1268e51028a 0x10e01882c10902 0x258430f8557117d 0x4e47358287157e) (w 0x21c4ae8031007e 0x308c0dc88db0812 0x24ea023c04312b2 0x27e30f855713fe)) (q (w 0x13e44aa84c9048d 0x5bc49d808b004a 0xc44ac804703c2 0xf0446d840912ba) (w 0x6e404382c10902 0x9ca023c0431846 0x21d432587c303be 0xbc34e863112b6))))) (q (q (q (q (w 0x17bc1b980bd005a 0x22c14989ef145a 0x236c204895d1276 0x1e7c3ec80470c02) (w 0x12041e081a110ce 0x308c0dc80870582 0x7941e4402d8086 0xfc1c48ad10272)) (q (w 0x10c6118031010e 0x946e2402f808e 0x1c5401781e1005a 0xb602184090062) (w 0x255c4b18025007d 0x1a744ad84bf16a6 0x2574018808b0526 0x216c555804711b6))) (q (q (w 0x155c12b88611596 0xf04204802d12c2 0x6e404382c10902 0x10c49d80431846) (w 0x2a8450a402d9282 0xf2a017c941005a 0x255416e80f50a92 0x1a6c4ae816f0052)) (q (w 0x28544a086a512b2 0x2aca018c02d1c9e 0x109c0178dd901ea 0x21042ee89d100fe) (w 0x129c633888f1556 0xf8434d895d12a2 0xa44aa86a512b2 0x25040168a151c9e)))) (q (q (q (w 0xc447c40438582 0xc60168a15036a 0x2dac0d4807f185d 0x1cdc54a861d01f2) (w 0x5bc2408541150a 0x2554352895907c2 0x254415082c10052 0x236c021866b12c6)) (q (w 0x250434d895d0062 0x285472786a112b6 0xba023c02d063e 0x2f6c1e5807f01ea) (w 0xf8434d895d008e 0xa44aa86a512b2 0x25040168a151c9e 0x131408e402f8582))) (q (q (w 0xb042408aa31542 0x393c4a086a102de 0x722023c02d142a 0x2dac4b08edd0722) (w 0x3d4606877b01fe 0x258c01788f9008e 0x236c02186690cd6 0x257435289590062)) (q (w 0x5bc350869b12b6 0x25544a882c10902 0xb450a8e4f0052 0x1a45dd402f9282) (w 0x393c0148a848063 0x10e4a0802d142a 0x10bc4ac83e1078d 0x1a6c4ad895d0d4a)))))) (q (q (q (q (q (w 0xa44aa82c10d42 0xbc4ab8a151c9e 0x10c023c02d1282 0x1b9418f87328087) (w 0x128c2a4882d11f2 0x1a944ac8d491726 0x1a6c4ad895d16f6 0xa44aa82c10d42)) (q (w 0x7844ab8a151c9e 0x10c4a0802d005e 0x2672016c0470a82 0x1294499402f9f02) (w 0x10e0168c070312 0x179a023c54704ad 0x15240d04069805a 0x32742bd8a06810f))) (q (q (w 0x2d601686451062 0xb44c185d30b49 0x7d47a387f2817b 0xde43db82d1047e) (w 0x1ca44618967017a 0x247c4b889350c8a 0xd0a05ec02d0ba6 0x1e3c3478e6503ea)) (q (w 0x146a069c02d101a 0x333c05e40e79342 0x3ae2f989be817b 0x3fe4d08a270a35) (w 0x9da085c10b0a71 0xb413a411d805a 0x4e60168270823f 0xefa0a2c02d04f1)))) (q (q (q (w 0xb444a41a9805a 0x58601681608387 0x67a0c3c02d030d 0xb4732419f805a) (w 0x786016858083bf 0x1b6a0f1c02d0b05 0xb42c241e5805a 0x91e0168a7483ff)) (q (w 0x2052126c02d175d 0xb43684257805a 0x9ce01685e484e3 0x17b213ac02d0bd5) (w 0xb43224277805a 0xa8e01686d684f3 0x1ca2156c02d0bbd 0xb461342b1805a))) (q (q (w 0xb060168858857b 0x363216ec02d0f61 0xb42494309805a 0xc7e01687be8617) (w 0x1fd2192c02d0fd9 0xb44284333805a 0xd0e016878c867f 0x22d21b9c02d112d)) (q (w 0xb411d4379805a 0x5f6016817c8477 0x23221dfc02d1171 0xb448943c7805a) (w 0xfee01689248797 0xbc2204c02d096d 0xb449e42f1805a 0x10460168f2a881b))))) (q (q (q (q (w 0x1d9a20fc02d0ae1 0xb45024421805a 0x10fe0168a22885b 0x1dd2220c02d0ed1) (w 0xb45274443805a 0x1136016876c8893 0x2b8a22ac02d0ee1 0xb43784465805a)) (q (w 0x11c60168b5c88d7 0x2dc2239c02d1575 0xb4459447f805a 0x12460168a388907) (w 0xa6a249c02d1ce5 0xb45e9429b805a 0xf8e01683e2892f 0x2f92253c02d17ad))) (q (q (w 0xb469344af805a 0x12ee016881e896f 0x2aba25fc02d17f9 0xb460044c1805a) (w 0x6260168188898b 0x303a20ec02d0839 0xb43e044cf805a 0x135e0168ab689ab)) (q (w 0x29e226ec02d1865 0xb44c244e1805a 0xf3e01683ce89cf 0x1692278c02d1695) (w 0xb462f44f7805a 0x143601688ba89fb 0xeea289c02d1741 0xb418a43bb805a)))) (q (q (q (w 0x145601688e2862b 0x26aa28bc02d1931 0xb42144527805a 0xe4e01683928853) (w 0x15fa294c02d1961 0xb47aa452d805a 0x132e01684ca8a5f 0x32ca299c02d0dd9)) (q (w 0xb4169453b805a 0xa56016829485a7 0xbca17ec02d05f9 0xb465d42f3805a) (w 0x158e0168a208aa3 0x6422b5c02d0f95 0xb40974191805a 0x8ce0168232825f))) (q (q (w 0xcd22b6c02d0b89 0xb42c74335805a 0x8be016822e8adf 0x8e2113c02d044d) (w 0xb45804239805a 0xaae01682aa8ae3 0x632180c02d0601 0xb422b418d805a)) (q (w 0x576016815c88af 0x48a0d5c02d0355 0xb479e4123805a 0xf1601683c48ae7) (w 0x57a1eec02d07b9 0x59c4f0402d805a 0x20e181808282bf 0x2f520c7c389031d))))))) (q (q (q (q (q (q (w 0xcf408f430385aa 0x20343ec819f0386 0x15de5fb80690f6e 0x14d22bcc13f12cd) (w 0x2a0c1f48c150832 0x371c4ae441993a6 0x15fe4a8895b12c6 0x17a2c0ca850339)) (q (w 0x290424d45838b36 0x1664287801f15c2 0x296402f45858b2a 0x1a642ca859b04f2) (w 0x275424d45878896 0x12e419a458d997a 0x9e442385808b1f 0x7141e1818c8b03))) (q (q (w 0x94c5ce80450382 0x11ec0368235039e 0x2c1c17481fd16a2 0x143c2dc8a830d46) (w 0x24ec22580030f8a 0x1a7c35385870d32 0xde44e040459946 0x271a036c963045e)) (q (w 0x1b603689c906f2 0xb340c6cc810d9d 0x166c036835f06ae 0x7f45a8827515b2) (w 0x350c3518a830936 0x328c26480450b2a 0x1a7c34c844b0006 0xba41f48b22808b)))) (q (q (q (w 0x112c003804507aa 0x6ec2c740458b0e 0x165426485cd12aa 0xf4c1ed801f1fb2) (w 0x1a8c35b800307fa 0x1142cc84e305d2 0x1602036c44b0b0e 0x16641ed89550992)) (q (w 0x2d0c0368ab50d6e 0x1a8c271858d05d2 0x11435b85990b2a 0x11622580030b0e) (w 0x25744ad84b10019 0x24ec34c892711b6 0x114055809b0d4e 0x12dc49c400d8d3e))) (q (q (w 0x2e6c0cf40459216 0x3409e82790f6e 0x27cc4a8406d8d4e 0x704487894f050e) (w 0xff420b84b90186 0x138c50c82e90562 0x1c001860914da 0x1840b1813d0896)) (q (w 0x17ec036816d00b6 0x16e00681730d3e 0x12bc413866d086d 0x4d44a787871cfa) (w 0x404640895b12ba 0x1d62036c27710fa 0x258c334835f0832 0x204c4a78e7d068e))))) (q (q (q (q (w 0x4f4640895b026a 0x1a43c7806102c6 0x340b9827710fa 0x2554353893b0d3e) (w 0x1edc0cf800f00da 0x120402d82790562 0x24ec09e80490aea 0x5cc34f86990d4e)) (q (w 0x340b68927001a 0x258c1b78966801b 0x12609a890f129e 0x1a8c006405b9276) (w 0x15142a185b4801b 0x20bc1a189f70ec6 0x186138885b0546 0x164a036c4870a55))) (q (q (w 0x91410f409b9b72 0x2ae21787ad0c9a 0x58e147808b023d 0x1ce03988730545) (w 0x11fc1ba83170f01 0x9c44018309078e 0x71637284d082db 0xbda0fec4331af5)) (q (w 0xc4437a80e9059e 0x1df41e887bd06c2 0x1be2074c1dd0f92 0x22b4113864f0c0a) (w 0xd841db8789077a 0x7761518b3106ce 0x140473e865d0cf9 0x1bd42c582730c0a)))) (q (q (q (w 0x38ec4428a930622 0x96c64980cd0ef2 0xa8c5988271117a 0x2ad46348642846b) (w 0x94e1698226848b 0xf1a167c57d1ae1 0x9e2169c3770a5a 0x391a174c3e11eb2)) (q (w 0x6a439682ef0816 0x6a6401885b0386 0xd0c5ec854b078d 0x115217bcd7303ca) (w 0x97c15843fd8b36 0x48c214818103c6 0xd0a12fc2790f6e 0x20c424f848b08ba))) (q (q (w 0x93c0d4441784f2 0x77a20cc6790bfe 0x112e16b830f05d6 0x122c00984030825) (w 0x48c0a5857b13a2 0x11ee2b28f068827 0x121e29e8c0b0a7d 0xf62268c56b12c5)) (q (w 0x38427a450f9732 0x14ae2b2845a81c3 0x1c0a296c01f0a69 0xf6c29e454b8d06) (w 0x112424685410af7 0x9e441889791de2 0x1cdc1048aea8b03 0xf0c4a845878fd2)))))) (q (q (q (q (q (w 0xa4458480688b1b 0xac4671846a8b1f 0x13a408985388b2f 0x16960498dca8b3f) (w 0xcca2d3c14b0561 0x12ba008c0110026 0x4e2029c05300aa 0x1c5a09cc1f503de)) (q (w 0x24ea0f7c1010a46 0xf840174225844a 0x116c6f28ab48b6b 0x255c16089588b6f) (w 0xff40f242c192a6 0x16e61b1868e87fb 0x794139874109ed 0x211c03645c18632))) (q (q (w 0x1b618f827903c6 0x4c02684610731 0x78c0f288470802 0xc7c13c84c10562) (w 0x1362718c288027 0x16ac2508b410e7d 0xc7c53d882f0ec6 0xe6613a82a303ca)) (q (w 0x13060098d870981 0xba2271c7091ed9 0x3d3c047819f00aa 0x20bc3b184a11bea) (w 0xc7c0818a1d14f6 0x1a413a82a303ca 0x3af224bc3e1092e 0x17164ac88db1ffa)))) (q (q (q (w 0x128c2a185450f4d 0x172660f83e1098e 0x131c251845d1a45 0x125c4a945cb983e) (w 0x263c22489b68ba7 0x10cc64185dc8bab 0x128c2e5876319fe 0x10ce26383e1183e)) (q (w 0x12b418f45cb92a6 0x17562e985d48bb7 0xf8e4ad83e312ad 0x243a2efca8508ad) (w 0x17964ab894f0c5a 0x25822f3c547083d 0x25742f5c959083e 0x17be1b381aa8bdb))) (q (q (w 0x243c4ad879912b9 0x1122fac953129e 0x16fc562460598c6 0x265c23988ee8c37) (w 0x9e42a887b7126e 0x265c044848c8c4b 0x15444188523126e 0x22613c8625063e)) (q (w 0x15a4682868314fd 0x11cc50e8068891b 0x148e0f78d1a88e7 0xa2406946259062) (w 0xd0c24282c281a7 0x256c16385388587 0x132c3bc42c780ae 0x48c4ad8a93085e))))) (q (q (q (q (w 0x16745e682790f6e 0x296458b82c312c2 0x9e43db819f0126 0xb6476787e2890b) (w 0x18a617580c90997 0x18ae03480d3074d 0x18b615084b103c1 0x6a625181a90cf1)) (q (w 0x40440d8fcb17a1 0x2984206859d095a 0xc5c4ad85210aa2 0xee2317c1510622) (w 0x31aa318c49f0b5e 0xc3c3c4864195b6 0xe9c4b146438c62 0x20c42a085628c8b))) (q (q (w 0x1a413c831f143a 0x6a644781a88ac7 0x216c6e586311a35 0x1b413882b10126) (w 0x16e40d4464983c6 0x12942b141a99006 0xa9618b82a48ac7 0x25742518c9f1d65)) (q (w 0x16e634b896112a6 0x2f3440d854d18d5 0x16e44a8464b8c62 0x1b1c5ea45b98d46) (w 0x1254593813d084e 0x12fa326c4c90432 0xac232bc2b1027a 0x163a2d2c1e30b4a)))) (q (q (q (w 0x3c646494665812a 0x8e4154467b85fa 0x254c79284848473 0x1a5413c885312ae) (w 0x15e61b28578890b 0x2f340ee81db0469 0xa2414682190ae2 0x105c2bb891d1242)) (q (w 0x254563813f029a 0x216c2dc819705fa 0x1a43ec82711162 0x2644223867a83bb) (w 0xa920eec1dd032e 0x9742bc823f057a 0x7744f9813f1402 0x1edc1388803121e))) (q (q (w 0x254c034878f04f2 0xd045e841dd92c2 0x19a45ec8227062e 0x1b943ab875306be) (w 0x1b3c36482d505a2 0x7742df8bab0992 0x25644b0895b1902 0x1a5413a8ad9129e)) (q (w 0x1aac2dc84851636 0xb5408341dd8d32 0x115c5d2895c846b 0x2584152c95912a6) (w 0x223c42d81dd0e76 0x67a15ec5b904e2 0x154c6554447811e 0x32aa242c88f0a9a)))))))) (q (q (q (q (q (q (q (w 0x11242638bcd0a9a 0x1cec15245798946 0x216c0ee89610c8e 0x16e44a787a9111e) (w 0x7744ae42a58d3e 0x32b41f280e88cf7 0xa5c14e81fd0c16 0xc14248861f0be6)) (q (w 0x128c22484c712b2 0x2f344a782bd0cf6 0x216c1ee895312c2 0x21f413a8b5504e2) (w 0x16e40ee81971aa6 0x18bc18c823481d3 0x24ec28b8bff011a 0x15b453080110d4e))) (q (q (w 0x65c4ad895912ae 0x25844ae80690f1e 0x16e415280e9129e 0x234708401183ba) (w 0x37540ec84af06c2 0x24ec09a83c30b1e 0x256c64083050d4e 0x25641388481111e)) (q (w 0x25742dc827516aa 0xa94074894f12c2 0x46008857503ba 0x3a632a83170729) (w 0x162a0eec01112c5 0x22f42a685530e3a 0x9c41b9888f1162 0x25dc4b6861f0dce)))) (q (q (q (w 0x1c7211ac97512e2 0x16ac4ae83730aa6 0x13dc4ac888f117a 0x1b9c1b382710756) (w 0x16e411a896312c2 0x12ca14bc6950022 0x120c1a18671052a 0x1f9c684864b02da)) (q (w 0x1f843f187e50fbe 0xfc436580d105ae 0x22c45aa8ad90612 0x9d4355880d14b2) (w 0x1b9c13c833f04e2 0x25b479f823500d2 0x8d64ba896f12ee 0x15dc44282890cf9))) (q (q (w 0xa5617e80951d6a 0x22f42d7831101d1 0x9c41d383ab09ee 0xfc453740e986ce) (w 0xc5c3398c8112b2 0x2d542d785ab0622 0x13dc07488b1117a 0xd9c13882750756)) (q (w 0x1aac0ee89610dce 0x16e40088297046a 0x19ac5e48e4281d3 0x27044e38b4f05e6) (w 0x9c445e888f1376 0x3b607689be83bb 0x26dc53785f307e1 0x16ac12580ed0ad6))))) (q (q (q (q (w 0xc241d586550b5e 0x1dac0fa81dd0dce 0x2d544b18367074e 0x9d440188b1117a) (w 0x16e411a80e904e2 0x12ba008c2970022 0x13fc19c864f1912 0xd8c3c4888b115a)) (q (w 0x3a613a8ad906c2 0xac40cf840f095d 0x13fc16a833b0672 0xd8c3c481cd115a) (w 0x2b6413c87b706c2 0x93c23140ed84ea 0xc5c1db87950cf2 0x183a0eec61f0622))) (q (q (w 0x254211acf390cda 0x104c26340118022 0x12ca127c4a30497 0x6741b183df0536) (w 0x132441a87811bea 0xc4418b85931d6a 0xff42cd84610206 0x151c2a88761097e)) (q (w 0x4f44ac802512aa 0x211c138885b1006 0x442dc86ab04f2 0x132407e8954852f) (w 0x258414b896281fb 0x245214bcf25129e 0x79426385411182 0x3f1424a859b123e)))) (q (q (q (w 0x9c442d8db90136 0x25542a385ec8537 0x253c4b0813f0536 0x16e40088f25027a) (w 0x6ec478429b852e 0x26f420f862d1eee 0x6640ae42a59392 0xa9449142bd85d2)) (q (w 0x258413882970536 0x442dc894f027e 0xa6e18681de852f 0x9e442985a30585) (w 0x256c67e8952854b 0x29b426482d592ae 0xca434a85fb05af 0xac413c80f510a6))) (q (q (w 0x10345e68c7485e7 0x254c1f0808f150a 0xbcc4aa895712b2 0x3c423827110b6) (w 0xac413c87b7033e 0xbce34c85b90022 0x216c4ae857912b1 0xcee4a98271111e)) (q (w 0x3d4429832905ad 0x191c2fd82b104f2 0x442dc833b0bbe 0xb5e14b896105e6) (w 0xd8c38d8317147d 0xf0c09a851706c2 0x1a7c4ae86a71276 0x253c4b082f30022)))))) (q (q (q (q (q (w 0xb5e14b82b105ae 0x37a40478bcd1a25 0x118434c876112a6 0x40454285510ec2) (w 0x211c42d802512aa 0x9e43db819f001e 0xa5c158827112c2 0xa5e2dc801105ae)) (q (w 0x25544ac85e712b9 0xb5c4b08297004a 0x297a14bc5b90022 0x1cb426385410b36) (w 0x324027810685af 0x1dac46189670632 0x67c007894f06ce 0x200c3db8f250562))) (q (q (w 0xa5c28f827104f2 0x4047e742f392c2 0x3c9415888c312ce 0xd9c322876b062e) (w 0x9c44018309129e 0x444b082f312aa 0x165a179c2970e76 0xc662d082570a82)) (q (w 0x5642cd83770775 0x31c08185950ef2 0xaf40ae842700aa 0x9c445e88030aea) (w 0x375c0b642bd827a 0xc240468ecf0ef2 0x123a0b6c2711006 0xca608185dd0876)))) (q (q (q (w 0x132472184010339 0x166c0cc8593055a 0x2a143b08551097e 0x216c09e814d12c2) (w 0x9c413c88470f6e 0xbcc4a7802512aa 0x3f3a179c011052e 0x259c15883110192)) (q (w 0x7d417989611186 0x253c1b383a709ee 0x2d5a008c011052e 0x444a841f58abe) (w 0x1124242817c8023 0x10bc174417d84e2 0x255c255894e852f 0xa4434e8953012a))) (q (q (w 0x1c44ae86a51276 0x10429542f38d2e 0xd8e1f28da08677 0x3a5a1cac5e30985) (w 0x18746aa43ab829a 0xd9c19284a70ed6 0x28745608186864b 0x61e42d8aab10ce)) (q (w 0xeee2a58d0108b5 0x258a1d0c3a108b5 0x2ea218cc1510632 0x2dfc4e880c507fe) (w 0x14f429c83db09ea 0x128c22485411a92 0x20c4161859d12ba 0x54434a827910a6))))) (q (q (q (q (w 0x3c07a80110632 0x3164a98a610a26 0x150c08080d912a5 0x3c4aa8c3f0baa) (w 0x29842898151018a 0x214c34a894f12ae 0x10e2062c2f304f2 0x258c1b385a10f9e)) (q (w 0x1041dd895312ba 0x115c2a0845a81b3 0x1314290859b12c6 0x255c4a780d912aa) (w 0x31600880c50d2a 0x3d413c8853058d 0x340c4aa895314c2 0x255c13c885302a2))) (q (q (w 0x7e206cc0c5129e 0x2f1442a8a670a82 0x258c21785a11786 0x253c0a8895b12a6) (w 0x7e62fd8041082a 0x14842cd83a112c5 0x253c0fc8955098a 0x31406c89570bf6)) (q (w 0x1642062c2f30022 0x158468740d98b36 0xb1e3a585b683f3 0xf4c1ea85611689) (w 0x158431d8c9a85e7 0x15745f343199506 0x158468343a189be 0x103e68d84968803)))) (q (q (q (w 0x78c0cf81031b96 0x104e13c87b7082e 0x103c0bf849f00c1 0xf8467f8197017a) (w 0x18205ec279108e 0x216c05e84a318f6 0x103a030c3e104e2 0x23c3c380610c62)) (q (w 0xf8467f84130126 0x9e4423827110b6 0x166c3ee84ea80c3 0x112426382d70a82) (w 0x1d2c31a40bd9b72 0x323216bcdb90a3a 0x104e6dc851d0e96 0x10e639b8b111349))) (q (q (w 0x36841ed80570a79 0x12f418c8595084e 0x4f407a820b11b6 0xf1417e85e1050e) (w 0x25ac13c88310ac6 0xa52105c69b1276 0x178420b8e7d0206 0x1a54780895b1902)) (q (w 0x253c4b5869b1276 0x1aac39d820b12aa 0x31434b8d5310fa 0xc6a105c011032e) (w 0x1dc31e8fe30046 0x15c48786d90a7a 0x4fc07a88db097a 0xf1417e85e1050e))))))) (q (q (q (q (q (q (w 0x253c2b1869b1276 0x254c20083a107b2 0x372c22387868047 0x192468d8cff0206) (w 0x258c2e983e10c62 0x1edc138885b12b2 0x253c4a98279108e 0x1a5c105802312aa)) (q (w 0xf1a011c0c50022 0x1de138888f0832 0xa4404a86e30351 0x1a744ad86a51276) (w 0x4438a895312ba 0x6a6011894f0c02 0x2f9c5b984c918b5 0x156c0c085a48417))) (q (q (w 0x7f410583ff1036 0x1a844ad8c81195a 0x1994263893b0a02 0x253c02b845712ba) (w 0x9c442d871512a6 0x60628f827515b2 0x13245bb8d3b0ea5 0x7f636586cf0dca)) (q (w 0x354c43e80230301 0x60600881970352 0x253c4ac806112a5 0x15d40d4818112aa) (w 0x148a011c023018a 0x115c74986490c62 0x216c4a9894f12c6 0x18613c883104e2)))) (q (q (q (w 0x60601180250189 0x322c487830d1401 0x7420d4c5bf0b76 0x2af4381835f0536) (w 0x21844068acb0352 0x16dc2a0872d10ce 0x254c4a7895d00c2 0x3140c0869712aa)) (q (w 0x31920c0c0110046 0x6a45dd8a0b09da 0x7ba0d4c025129e 0xe6468d8541072a) (w 0x15d40d489630c62 0x200c0128955129e 0x20c413888bd10b6 0x57403285fb04f2))) (q (q (w 0x254c012895507c2 0x23e2032c57512b2 0x6fc7fe415d8382 0x253c4ab85e50a26) (w 0x36845418ce48353 0x38da0e8c3db07da 0x7be29c853d09be 0x2c4a14ac5470cad)) (q (w 0xf6c352893b00e2 0x20c402b89530a7a 0x236a14dc0f504f2 0x12e42a884a50382) (w 0x254c0cb829b12aa 0x6fc487429b92c2 0xa6c0f18bc11ffa 0xa6e4a782790f6e))))) (q (q (q (q (w 0x28742cd8c6f033d 0x2c4c0c388330772 0x1114352893b1e02 0x14e41ed84e90012) (w 0x65c66481ef0a7a 0x1d920f7c07112a6 0x9e41a1831f1062 0x6a407a81ef12aa)) (q (w 0xc66038805712a6 0x4841f3800b022d 0xf442ad84e9103a 0xf6c201845d0a6a) (w 0x20bc2808b130916 0x61c3da83b90342 0x1a9449d8f0114ca 0x18040cb851f03de))) (q (q (w 0x1c5402b89530352 0x2e18c829b00e2 0x11cc2a4815d11b5 0xc64005895500da) (w 0x105c312400b92a6 0x3c0413c831f0bc2 0x255403886a51276 0x6a44a9800b004a)) (q (w 0x3062005c6a3032e 0x1eec4b1406d8cce 0x32044ad895d026a 0x45e2df8d1080e3) (w 0x12e403f8c170b09 0x2f043f98a8301ea 0x45c0e0890f02ea 0x275c334842711b6)))) (q (q (q (w 0x32044ae82270ca6 0x9e43db821912b2 0x9dc43e80690fb2 0x340cb800b00e2) (w 0x45c487412192b6 0x3c0411387f30cd2 0x48410c819712b2 0x256c03882790f6e)) (q (w 0x1e143fe41218016 0x23406482d10702 0x2ffc6498c790122 0x15b4113817f14c2) (w 0x25642f289571e4a 0x1e3c10c8197076a 0x1cec090800b00d2 0x4864ad800b00e2))) (q (q (w 0x236c0df8e9500b5 0x256c10c895d13ae 0x16e03487d91276 0x2eec50584ed05c1) (w 0x66c0aec5e712c2 0x25644ae805b0e76 0x24ec090860912aa 0x165202dc00b0bf6)) (q (w 0x45e2df81171112 0x29845ea86291925 0x3c944ab81970ada 0x16c49d812112b6) (w 0x2d3c26480d880b7 0xd0419e84270d9e 0x25646408233109a 0x1a9c03040d9827a)))))) (q (q (q (q (q (w 0x256c06c860912aa 0x9c445e895d00b6 0x9dc43e827515b2 0x1864b1800b0bf6) (w 0x1a9c7fe81bf0be9 0x258c030819f00b6 0x7c2030c2790f6e 0x10745a68a0b150a)) (q (w 0xd0437282e511b6 0x45c3ab81bf0992 0x243c2df83971f8a 0x9c442d813d027e) (w 0x79206cc27710fa 0x1d643c3859b1a36 0x19a422f835f00a2 0x48611389670796))) (q (q (w 0x149417a8bf50df5 0xd1436786cb099a 0x346c45f809682eb 0x1cc11a81ed081e) (w 0x5d416887810c46 0x85c3bc8787114e 0x223c0808121043a 0x9d456c8b5504e2)) (q (w 0x9dc43e80690f1e 0x1edc0cf800f0e76 0x79204bc2b104f2 0x1d64083859b1052) (w 0x117c064835f00a2 0x1c6c4b386530cd2 0x3c13b887d044e 0xac413c87b7033e)))) (q (q (q (w 0xbd43118af880a3 0x1b3c36582990196 0x9d456c8b55068a 0x48607a80690f1e) (w 0x2f44311857b0c15 0x48406482d10672 0x2554028821d042e 0x99c6408057012e)) (q (w 0x9d45aa800b12b2 0x1edc0cf800f01ea 0x2552028c2b104f2 0x144304819b02ba) (w 0x17ec030873b01b2 0x2c4ac805b12b6 0x6f447c405192ba 0x236c0f880811052))) (q (q (w 0x103442d800f037e 0x9c42f2856d14c2 0x3c944ab895d032e 0x16e350805180a2) (w 0x254c7808489098d 0x65c09e8f250d3e 0x154c2ed40619276 0x25e17e81fa8103)) (q (w 0x9e442d883100c2 0x16c4ae893b0f52 0x16e34d805180a2 0x15c4030c6991e01) (w 0x41a06cc93b032e 0x1784635840f1052 0x209c08b843712c6 0x5247928dcb121e))))) (q (q (q (q (w 0x4f409f8151029a 0x89c22f87a910b6 0x9dc43e821912b2 0xbf44b541218016) (w 0x1f6406c81db0242 0x8646408069095e 0x36600589591276 0x16bc6a58d1b063d)) (q (w 0x96c176865d0b56 0x40c1d58eb506d6 0x78c2b882ad0516 0x24ec46d8b9b14c6) (w 0x9c445e814d12b2 0x1a43ec82790f6e 0xdb416c825a8243 0x1f6c3f182a70396))) (q (q (w 0x15c475a878503b2 0xed40cc810314c6 0x25540a4814d12b2 0x258c03487d9004a) (w 0x2c13b887d022e 0x86409e813f121e 0x29944b541499e4a 0x258c09080b70292)) (q (w 0x9dc3db887d022e 0x243c012895504f2 0x1aac09e813f1e4a 0x36449d82190016) (w 0xbac265819e8017 0x324c15887b70192 0x364005827917aa 0x1444ad805b1276)))) (q (q (q (w 0x29ca005c0510d2a 0x146047819f00aa 0x7d2005c00b129d 0xf641f4855f0a5a) (w 0x16e4eb88da80ab 0x23e4ab84d712a5 0xb44180857d0691 0xc0a05bc0690f1e)) (q (w 0x2dc0e68e3b1e9a 0x89c329866f086a 0x76413b887d1902 0x9a05bc95903b6) (w 0x13a408540278526 0x42e143812e81b3 0x45e22481f30685 0x1cec08b817d12c1))) (q (q (w 0x4fe12b83988243 0xbe01788e7063d 0x52618f84b71eed 0xdbc2208b910cb9) (w 0x53613888bd0b66 0x5465058e7f1775 0x23fa0aec6170e89 0x12ba021c1890086)) (q (w 0x2b6436784c9191e 0x14a448a417584ea 0x276a0bec8d5167e 0x6240be8f770b66) (w 0x5fe252834282fb 0x7a20cbc4c91841 0x99c059419984ce 0x66e13382368167))))))))) (q (q (q (q (q (q (q (q (w 0x24ea0d0c22d1275 0x28c49d40a98152 0x6a6141893a8147 0x24ea0e5c27f1275) (w 0x99c35441d984f6 0x7b6140893a83d3 0xb120f7c27d1275 0x99c56f41f384ce)) (q (w 0x85e133888c83eb 0x2b9a10cc8f71275 0xabc49d421d84ce 0x8d658a893a845b) (w 0x3da211bc2671551 0x2a8c49d425b84ce 0x9f61338af484f7 0x2da213fc26713d1))) (q (q (w 0x79c49d428184ce 0xa0e1338a9a83cf 0x3c8a145c2671ae9 0x282449d429984ce) (w 0xa9e13384f08537 0x63a156c2671b55 0x99c0bb418f84ce 0xabe526893a82ef)) (q (w 0x24ea142c2851275 0xa449d40ef81de 0x4de09b893a8053 0x24ea07cc0f91275) (w 0x99c04f405980b2 0x7e613381f8813f 0x23e44a4809f0931 0x6e446d8eb9036e)))) (q (q (q (w 0x1e2204fc00b124e 0x2204109878f04ba 0x4bc034812115b6 0xa4c18f841704f2) (w 0x25644ae842d0c46 0x27c4b0869d00f6 0x1a7c4a984a50116 0x6cc487894f1d72)) (q (w 0x6dc47c81b911b6 0x27e4ad800b124e 0x1a7c090c17f12a5 0x243c04f89630b66) (w 0x249c0dc88db0366 0x2204fc95b0016 0x15044aa859f19e6 0x257409581f1010e))) (q (q (w 0x34138885b0d32 0x6dc47c81b911b6 0x3d5a095c00b124e 0x232c0f284b10aae) (w 0x243c09589570b46 0x23e40dc88db0366 0x253c0058927036e 0x8bc0248e2882ff)) (q (w 0x16cc1b7809f0c8e 0x255c0a3817f12c6 0x249c0d9890f0256 0x1362024c94f0016) (w 0x32046a781fd0d8a 0x9403d88ab1072 0x25544b0880f1526 0x15242ab859b0b62))))) (q (q (q (q (w 0xd0c56c854f0aaa 0x6cc48782750a52 0x27c32381b711f2 0x236c0248953094a) (w 0x15d400589270372 0x60c1a3407b8e76 0x296444080bb098e 0x1f4c3eb87ef0f3a)) (q (w 0x22c4ae8293146e 0x1ec7598697026a 0x191c4a781b3121e 0x1244a984a5013e) (w 0x2c49381b911b6 0x1ec25b896280f7 0x254c25281b3121e 0x249c0dc88db0092))) (q (q (w 0x4142ec407b8016 0x1ec4ab81470b46 0x27c0248953094a 0x6cc0dc890f11b6) (w 0x2e005894f124e 0x30d2024c35f078d 0x10203dc39b0576 0x2af204fc3bb0826)) (q (w 0x152a05dc59b06be 0x1ee03d8d050b86 0x2624778856f12f9 0x16840258256820b) (w 0x12e13888bd1006 0x4ae682806d1e81 0x340468383a107b1 0x60e148861882ff)))) (q (q (q (w 0x520f8c00b12a1 0x159406c401587aa 0x26442bc89b481b3 0x223c42d89bf1382) (w 0x3ac4db41fd84e2 0x26d426788e881d7 0x133c47842139322 0xcc2117c9bd1332)) (q (w 0x31b212ec66b06ea 0x3372133ca8314e2 0xa4e505815105f6 0x10840f285030ded) (w 0x296412a8702858b 0x68c3c5880b0cd2 0x166c3348c4a84ab 0x9541af8abd1dba))) (q (q (w 0xb467b2827884ab 0x54216cc54707f9 0xb5c01e42e18c36 0x4fe1f0813e807b) (w 0x5216bc01f0489 0x12c42bf401587ae 0xb964ae800b11b6 0x145c138888f03b9)) (q (w 0x6c446d41dd8786 0xd94487862d05db 0x258449383c304e2 0x444a8894f12ba) (w 0x49a180c3530016 0x92428d4127893a 0x20842d181470a76 0x29643d5836513e6)))))) (q (q (q (q (q (w 0x51e138880304f2 0x4e2124c6990601 0x27d428b80ed0fb2 0xa4c4ad8c8100d2) (w 0x254412487150bf6 0x4d44ae894f0016 0x2314351896306a6 0x249c4a789510d3e)) (q (w 0x1a641a9895d0016 0x35bc45584fe81db 0xc06048808d1d9e 0x2a24181c7430a35) (w 0x224425684a914b2 0x21630c80851132 0x216c45e8b0b0605 0x976177825c8607))) (q (q (w 0xc666f58e5508b5 0x18aa18dc35f0fa1 0x2b944ab433186ce 0x12bc48780b7084e) (w 0x256c14889f30812 0x25746408071026a 0xd4c076800b12a2 0x258a038c94f0d3e)) (q (w 0xa4c4b140b7918a 0x25444a7895d118a 0x1c412483530016 0x1a64351869f0bf6) (w 0x2544011892680e3 0x192011c0710016 0x249c00880c50302 0x8c038800b12a2)))) (q (q (q (w 0x8e31b81f88023 0x155c46d81b511f1 0x258413884570c5a 0x7c4008807112ba) (w 0x13241868e8c80cb 0x22a46b08d4f08fe 0x156c40d8783119a 0x3204656820b07fe)) (q (w 0x256c02b895d0e2a 0x1ea440185010a3e 0x21f413a8ad9129e 0xc94759807104ee) (w 0x115c3d483431006 0x256c02b894f00ca 0x25740388e931d72 0x6c42fa40c583e2))) (q (q (w 0x44038896305ca 0x255c213875e81db 0x25646a484bb183e 0x258c759805712ba) (w 0x200c418859b064a 0x255413882790686 0x3a4c75c895b018a 0x253c4ae805712a6)) (q (w 0x19603281f100e2 0xa4428b8b6f0725 0x3a4c64f896100ae 0x2c4a8807100ca) (w 0xbb4487406592ba 0x4422b853b09fa 0x944ab80711d26 0x3160f8896100ca))))) (q (q (q (q (w 0x10404f85fb0829 0x3b47598071004a 0x31603280c51d72 0x25842f7811712c5) (w 0x3a4c75c895b0aa2 0x194038894f12a6 0x316062895503e2 0x3b67498c9f12c1)) (q (w 0x45e06281f100e2 0x253c4a98255016d 0x3140f8806500e2 0x375a032c95d022e) (w 0xc241b38d0d1a12 0xa2432140b7874e 0x192062c3a70ed6 0x18c432041178d2e))) (q (q (w 0x7c63f880648303 0x27cc0fcc3110779 0x255c572890f1042 0x194c01a845f084e) (w 0x32044ad81351cfa 0x2f3405b89630d2a 0x200c42d88bd1662 0x25644b087a90546)) (q (w 0x2c4a8894f12a6 0x440f8807100ca 0xb0205bc0650d2e 0x3af448142498a92) (w 0x240a149c8fd11a6 0xb0647e89011942 0xf1a172c1af0021 0x3a4329845f077a)))) (q (q (q (w 0x32044ad81351cfa 0xc5446680c50d2a 0x216c59882e511f2 0x1aac13882a31006) (w 0x253c00589510e2a 0x1c44a98065016e 0x316032869703e2 0x32044ad864d0d91)) (q (w 0x1b9431d89630d2a 0x255c3998737029a 0x2cc402b8065028e 0xc3413a8ad90546) (w 0x314487836509ee 0x25440f880b7129e 0x11044cc40b78016 0x45c05b40c5922a))) (q (q (w 0x10c4019823a816f 0x12940b18361023a 0xea4045828f0926 0x1e6c401896111b6) (w 0x6c403487d904e2 0x254c4a7800b12a2 0x460f8801100e2 0x27cc27b8f2f03c9)) (q (w 0x2a145f884a106ca 0x7c40388953004a 0x2544008890f12c2 0xce05b894f0016) (w 0x2c4a8814712ad 0x444878033129e 0xcc417089628023 0x254434a8135128e))))))) (q (q (q (q (q (q (w 0x443f8894f0016 0x192019c065016e 0xbec0a840e98d2a 0x19a42f88a0b1dba) (w 0x12c15584af12c6 0x2c4a880b70022 0x254c4ad842f129e 0x2ec28d401180e2)) (q (w 0x4d4008404b83be 0xcc4ab81f101d2 0x1a406989f28023 0x3a43f8813506ca) (w 0x2c4a880b700ca 0x2e008890f129e 0x2a008c3191775 0x7bc7354033866e))) (q (q (w 0x2c1c482251746 0x1c659d8bb480cb 0x194272841b1c16 0x290a032c00b0712) (w 0xe4466185bf1bde 0x131c4a940b78016 0x19a438280bb8b36 0x2564138885b044e)) (q (w 0x157c6bc40d3954e 0x166c2dd83cf19a2 0x109c2648705164e 0x89c25786c90cd2) (w 0x84413a8ad90be6 0x1b9438580f112b2 0x2e8c5da8a430012 0x2574069834f02e2)))) (q (q (q (w 0x177c0058211016e 0x1d6a05bc73b03fa 0x330c2df8fc5194a 0x2c0b283910846) (w 0x3ae41a980b681a7 0x2de00581a1044a 0x13dc14e8311198d 0x338456b835f078e)) (q (w 0x3a600586690cde 0x64074838d12a5 0x223c30f830517ea 0x17cc151887304e2) (w 0x25444ae896112b2 0x3ca2074c73b03fa 0x20418881e11ac2 0xd4c074411784e2))) (q (q (w 0x2de75c8065016e 0x3a64dd82331395 0x263a09ac23312c5 0x4d40a3c9bd0a66) (w 0x3a44e3413592ba 0x258c119895881d3 0x3ac4e2833e829b 0x59446384c9029a)) (q (w 0x256c0748135121e 0x8440d083530016 0x377c00540e98016 0x31c029821e82a3) (w 0xa1403f819f03c6 0x75c00c8287047e 0xc145fa8805190a 0x9c444785f30c3e))))) (q (q (q (q (w 0xa8c4398069143a 0x257409a81470066 0x271c7bc84c68033 0x5444878019132e) (w 0x9c442d895b06a6 0x4d675c80b701d2 0xd7c1ac816500f1 0x2c4ad80e909a2)) (q (w 0x2dc09a895d12c2 0x17cc0ba40799d72 0xecc0df82cd005e 0xbe0058165037a) (w 0x2c15a83890565 0xc7c0c58cf8816f 0x8d41e084e91972 0xecc0df802f118e))) (q (q (w 0x8444ad8165070e 0xbe00581a1044a 0x8cc4c785331235 0x257410880e992c6) (w 0x256c11280b7005e 0x2c1a980791d72 0x2c27280b6805f 0x86465488c6816f)) (q (w 0x4d60058ddb06ba 0x2574487853312a5 0x54405b814792c6 0xbe03c8353005e) (w 0x53205bc14d12b9 0x5364ad895d0422 0x2a0ebc2db0015 0xe0c00541e19df2)))) (q (q (q (w 0x7c61c5800a83df 0x2a10cc22b0015 0x374c005422b8462 0x8ce772800a8463) (w 0x2a0b9c1730015 0x594005417182e2 0x5be0b7800a82cb 0x2a0b5c16b0015)) (q (w 0xd34005423b86a2 0x56e0ad800a850b 0x2a0b3c1670015 0xd64005428f86aa) (w 0xaae1ad800a853b 0x2a159c3570015 0xd7400542b58722 0x88e019822285b7))) (q (q (w 0x2a112c2250015 0xe2400541a18342 0xb961c2800a85c3 0x2a176ce090015) (w 0x8a400542fb8696 0xc7e1c7800a8453 0x2a192c34f0015 0x2bcc0054331953a)) (q (w 0xce65c1800a866f 0x2a19eccb70015 0x34640054217842e 0xd0666f800a867f) (w 0x2a1a2cd150015 0x1b8400543479a2e 0xd2e6dd800a8693 0x2a1a6cb2f0015)))))) (q (q (q (q (q (w 0x3104005434f9c16 0xd5660d800a86a3 0x2a1abc8eb0015 0x32fc005435991ea) (w 0x87610e800a86b7 0x2a10fc033043d 0x2a94005435d9326 0xd96735800a86c3)) (q (w 0x2a1b3cc2f0015 0xcc734418b8316 0xdb6736800a86d7 0x2a1b7ce770015) (w 0xdf400543819cce 0xe0e3fb800a86fb 0x2a1c2c0331a49 0x2974005438788ee))) (q (q (w 0xe2e6d7800a8713 0x2a1c6c41b0015 0xcc0ac4237846e 0xe3e677800a82b3) (w 0x2a1c8cfe10015 0x136c005427b84f6 0xe561d2800a8727 0x2a13ec27d0015)) (q (w 0xa7c005427f84fe 0xe5e56b800a853f 0x2a1cccb470015 0x3034005439b961e) (w 0xe965f4800a8743 0x2a1d3cce10015 0x2dd400543ab9b0a 0xa0e141800a8767)))) (q (q (q (w 0x2a145c28b0015 0x227c0054307860e 0xef649f800a8777 0x2a1e5cdd90015) (w 0x368c00543d7952e 0xfa65b3800a87cf 0x2a1f6cbb10015 0xb7c00543fd89ca)) (q (w 0x100e62a800a85bf 0x35ba204ca990015 0x21e4005440f8066 0xfe01f800a8827) (w 0x2a0c7c18f0015 0x2cf400544159bb6 0x5de0bb800a882f 0x2a157c2af0015))) (q (q (w 0x3cc00540ef81de 0xa6014800a81e7 0x2a09bc1370015 0x16400540f981f2) (w 0x1066594800a80b3 0x2a1b4c3690015 0x108c005441b9542 0x2ae01980aa883b)) (q (w 0x2a0afc15f0015 0xcc225400b94a2 0xaf601982bc8847 0x16a2019c0330601) (w 0xc0615a841d0b7e 0x2a0c3a78d011711 0x10762ca82b30b76 0xac43ac80f5182d))))) (q (q (q (q (w 0xb8c20e813d064a 0x1d7a20cc36d0832 0xdb40ea84190176 0x89c2578669084e) (w 0x844138885b0be6 0x54284822512b2 0x2ee1a980791d72 0x109c3ac83250b29)) (q (w 0x89c2cd84af0cd2 0x24ac49884c70be6 0x844138885b0176 0x2ee4ae850906a6) (w 0x131c213859b053d 0x258c33582a90ca2 0x2cc4138885b01d2 0x2ec4ae80e98546))) (q (q (w 0xd4c1088eb90a12 0x14f41f7820a8177 0x2b640108c810012 0x5c40b9838104ea) (w 0x4d409e82b101ea 0x15142a185ca8043 0x9c442d85d512b2 0x9e442382a3105e)) (q (w 0x17fc1e38ef08417 0x223c337823f0482 0x32c0c642a984e2 0xaa410f40c98192) (w 0x844aa404f809e 0x25741a985750416 0xd7c11687488043 0x166c1a3839703aa)))) (q (q (q (w 0x24d44958009098e 0x4d40b981710042 0x9c442d83fd06a6 0x247429989908043) (w 0x13c07440cb9386 0x3c0b280210196 0x3240348a1d033e 0x2b6409a813d0562)) (q (w 0xb4c48f404f84ea 0x1812065c9831392 0x4f40b280cb009e 0x2ec0108353026a) (w 0x8675c8079005e 0x25844b18143121d 0x2d3411d8128805f 0x6841a985df009f))) (q (q (w 0x1e675c85fb0042 0x147450582fb1769 0x156457682c88177 0x3d471683350782) (w 0x18fc10683f70056 0x242a087370c3a 0x36fc26484ed1bd2 0x8d40d481ed05f6)) (q (w 0x7544aa895b064e 0x223c11280bb06ae 0x13c13c884704e2 0x3cea074c5fb0342) (w 0x115c0d584c70a8a 0x25744a9896312b6 0x3a4138885b12a2 0x1c540d0804f12aa)))))))) (q (q (q (q (q (q (w 0x2ec1ab81d503d6 0xd4c03c85fb044a 0x22027c0211d72 0x1e66dc8607195e) (w 0x9c442d80bd12a5 0x2ee2fd895d0c0e 0x30d467a831f0539 0x13246f4854108b6)) (q (w 0x9e41ab8bbb108e 0x17ec05d89550bbe 0x13c1a980211d72 0x2c9c23787588177) (w 0x2f65cc850f1506 0x2af2074c0210049 0x2b0a0a1c2850b12 0x36e403c87130e46))) (q (q (w 0x51a03cc8e106f6 0x6ac4a8414782a2 0x51c4ae896312b6 0x51e38a829d06be) (w 0x58427081c10971 0x5460348a1d124e 0x258c4a882d3121d 0x51c09e816502a2)) (q (w 0xd4c05d80e90bbe 0x860108eb9009e 0x32044b187f90d91 0x863f88020809f) (w 0x89415781d71485 0x131c08b89b08177 0x243c4a98f530946 0xad449381df12ba)))) (q (q (q (w 0x216c034880d06be 0x1bc13c885304e2 0xa8c598873b03fa 0x3a405d82b281d3) (w 0xd4c75c80650422 0x1403840bb8042 0x3a415982250176 0xd4c75c80650422)) (q (w 0x1441c240bb8042 0x8fc4ae89530622 0x254449381c303be 0x7541af81eb01d2) (w 0x258420a829d07fa 0x287441880650176 0x3ae40348279101a 0x257205dc02106a6))) (q (q (w 0x2dc4ad40e989a2 0x2ec75c814c816f 0x6f40df8a16822f 0x8e4755895c828f) (w 0xd7c14e415192b6 0x256c4b080e902e3 0x2ee05d81171d72 0x243c1a5814105ed)) (q (w 0xad44a8892712ae 0x15045f0411786be 0x257413885f91e0a 0x102401f80ef176a) (w 0x636112823105c2 0x15042a38be112a9 0xacc72b85f91e0a 0x8c40d0811701de))))) (q (q (q (q (w 0x844ae8271031a 0x2ee4b083530176 0xa74010835b022d 0x15bc4b140bb8176) (w 0x2ec0c6ce9312ae 0x254a05dc3530042 0xd64ac8957006a 0x8c40a8873b03fa)) (q (w 0x841518b310422 0x51c487415186a6 0x66138885b0032 0x271c4cb8ee1098d) (w 0x216c4ad80650032 0xd4c75c815104e2 0x1c414740198042 0x5441fe8117069e))) (q (q (w 0x63400c80211d72 0x3f2200cc3530042 0xb542f3854d081a 0xac44ac845712ae) (w 0x20413c88530e76 0xd4c4b0895d124e 0x2ec09e8eb90032 0xd4c010818d0042)) (q (w 0x2c16784ae8033 0x2b644c889150be6 0x92c224406584ea 0x216c0348a1d0946) (w 0x1c613c883104e2 0xa744c7821100c9 0x2572032c915056a 0x255c0a0806500e2)))) (q (q (q (w 0x2c48a40bb9d72 0x165c29c85a31952 0x3d447e856508f6 0x2e0348a1d02c2) (w 0x352429c83ff16fd 0x11242ce85410ab6 0x214c38a800b0586 0x3d40cf851f04f2)) (q (w 0x10340348a1d02c2 0x51e12f8952822f 0x48c07580ab137d 0x255c0a3800b022e) (w 0x5840cf80c9001e 0x1a450e8eb90176 0x9d456c82a31662 0x26b421989a88017))) (q (q (w 0x93c4ae40ab931a 0x150c055814100ca 0x25542ea8d030a8a 0x20c442388530016) (w 0x9c413c8a1d10b6 0x2e1a98eb900d2 0x255c217834b073d 0x30ac2a0895312b6)) (q (w 0xc640208abd04c2 0x282c5dd82ed0992 0xd4c75c85fb0016 0x2e0108019124e) (w 0x19629c8d4901c1 0x340c07a895500ae 0x1a450e813d02c2 0x3ae4493827910a6)))))) (q (q (q (q (w 0x10455e40ab86a6 0x2eec52582850632 0x17ec00580ab1416 0x6401083531d72) (w 0x66120821e8017 0x256c254866b0e85 0x172439640ab92ba 0x24c0a580188177)) (q (w 0x48c7898bc30ca2 0x28745558a67159e 0xee4165886710b6 0x128c335842f0b42) (w 0x254c4ad896312ae 0xd4c4938eb912ba 0x2e3f880210016 0x664c88f4b098d))) (q (q (w 0x177a010c5a308e1 0x2c1a980290fe2 0x3862d185d88127 0x245a075c109055d) (w 0x267c4cd898b01c2 0x26340108914822f 0x231c0d48a768043 0x5bc09a80f9055e)) (q (w 0x48e1a98eb90016 0x6bc0968a9503cd 0x46c2a08417036e 0x3d41d084bf055e) (w 0x3bc01489550836 0xabc20b412d82de 0x2a4463823309da 0x5bc0498123025a)))) (q (q (q (w 0x48e1a98eb90016 0xcd425f85b511fd 0xc041c0412d92aa 0x132407a812c826b) (w 0x2b414d88c70836 0xd4c75c81230006 0x48e005816f0052 0x13bc28881570275)) (q (w 0xa8477140d781ae 0x84c33c83b900de 0x187431e895d0782 0x7540728131041e) (w 0x6bc0d6807f0716 0xf02037cbef0422 0x7542eb86e51d7e 0x75c072c9950a4e))) (q (q (w 0x2fbc06b806f059a 0x89415781cb03b2 0x1fc04980590052 0x1be00581ad0146) (w 0x10541fe82cd01c9 0x13742a0806f05b6 0x216c4aa8093035e 0x9e44188271111e)) (w 0x9d456c82a31662 0xa409183531d72 0x2c0d680a300fe 0xdf)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,220453289410566),(5,15436333102),(6,14698537099),(8,76473745587107379572523122),(9,48384350347286),(10,9335174029561348972757),(12,106394770339062690385633386),(15,14161666199),(16,65894057930180427984257050),(17,9187519004480523280431),(18,14698602610),(19,4612194984015260147729),(20,14429708334),(22,522480784801194034),(23,1585405623943790679),(24,5132066196407472433720588131033202),(25,61479310120983581590534884029987176463),(26,109416273159295822887477290),(29,9298240005717674295344),(30,9335174030109829611634),(31,16980295873),(32,995415378846400626),(33,76170222770012481041596503),(34,1134993977985597470),(35,193522167373904),(36,12684107824),(37,871606511057650844145277214776),(38,1121520566727778418),(39,111834936590387714158649426),(40,12323713132859117264907),(41,58830448975883),(42,968390482010407065),(43,1777779),(44,139101174226990),(45,11142482000992471957535),(47,193530153795676),(48,132501754732559),(50,42041886280970013881882146140840968307),(51,69521167673662054769836182),(52,432),(54,1121513417552896114),(55,626467178795316568194397659182),(56,508956790973784091),(57,517972787999858726),(58,623992510040907897224212086940),(59,36271944012010681358884912),(60,76171477274748770261327986),(61,9335174026807401980018),(62,16108019793),(64,8121098313),(65,134704738541683),(66,309521281802300122544300851248),(67,193519885615129),(68,9150512888954258907216),(71,72544183235002225487118367),(73,16644882478),(75,129195770634266),(77,990912328974418034),(79,76473745627646373356224626),(80,995413179554685074),(81,87420906364974),(83,14563901555),(84,87420772114478),(85,63143198157482102108985547149445570632),(86,87420772081710),(88,12953313296),(89,7600707155339020124207),(90,409870998612090894),(91,9298240005718479364138),(92,9664602193),(93,871610737132287133914820698191),(94,76472638732920062295376022),(98,1135020366264729678),(100,13651644583309427793939),(101,9298239982623769100314),(105,9335169514414970069149),(108,1121516718168154259),(112,12765628834200219263002),(115,12987588809460038893660),(116,9298239943588354809916),(117,6309502629672192622638),(118,9150666037727788015663),(119,846761401334513710),(120,134700644655253),(121,968361341395034226),(124,87420503482414),(126,12618536832744187748377),(127,106394327545145124940087408),(130,9298239996920776360000),(131,3172948079714691530758),(133,927838839681441834),(139,856725237389674905754703413274),(140,16107307089),(142,1360113478899384334),(143,1360113478899417102),(144,13825179665),(145,15436832814),(146,963876433800913035),(147,932323193627697223),(148,70730241089747271422132338),(149,9187564028380088311922),(151,927820691297132586),(153,827020117203327869744820748302),(154,139102919442589),(155,963876433800814638),(156,1360118426701742121),(159,4612199485415663263823),(161,76473745555578331541495922),(162,1360112928808026126),(163,113255804821529),(164,1135043455740411933),(166,9298240005718479822963),(169,869298094323687600),(170,616559425727757102134346514479),(172,3320540048901900681222),(173,10671595675),(174,8523418199580246466674),(175,103364764524658),(177,11142189240628413808657),(178,14698127515),(179,10671579283),(180,9335038901779036364947),(181,10671579275),(182,309521582225676827065682354182),(183,14698143899),(184,11409768509),(185,14698111115),(186,66194370739048437453832234),(187,9335106449724656681007),(188,9298086840439994327101),(189,1121525513992953970),(190,106394770402106484743930000),(191,5111783787106052186673450977951859),(192,1837662170402906137),(193,13577312604388730609711),(194,9187464955233519591538),(195,106695673542748772845740046),(196,1135020366265188440),(197,846778445107183731),(198,138554573013198),(199,76473450475217250927140911),(200,136349642924080),(203,12618608890336011542607),(204,126455045472303),(205,1053936882281431087),(206,1540279456911474758),(207,157232243359758),(209,1441214007528095791),(213,37783359595007339110342716),(225,175926223011888),(226,124252666609747),(230,222104838832168),(232,55500400845644456337817044060641550367),(235,12148170899),(238,4868253711332651516857282621612079),(239,175926223011896),(240,12148170866),(241,2080555022),(242,753752),(243,5111642646223656209727593202630702),(244,1080992568866095151),(247,12953559221),(248,16980091061),(249,8855234387083904811055),(250,126456253702191),(252,307045703770550168085833588783),(253,1925198),(255,414379548592275504),(256,927827294809628700),(267,128657021624367),(268,15772000427),(270,9335106441476708581423),(272,76473745632143375913828466),(273,1342130966025822218),(274,11611234350),(275,517973337956999210),(276,11611234443),(277,15771984011),(279,623991300635166644618685767694),(281,98415552807026),(283,1099006961804787759),(285,12013887643),(289,131955422773392),(290,626472924366146531821647741042),(291,4464634531777360658488),(292,8486484171882576404505),(294,1441220604597829661),(296,1020100375767538236669171064861),(297,307043890308155370335036063782),(298,76473745082646487886209071),(299,8389353560),(301,1080963428250681391),(302,61147023404446352143336132103339712560),(304,1139547609687761010),(305,138553096110160),(306,235852828213327),(307,626472924366164547868888203418),(312,413),(313,66528238829624),(314,420),(315,416),(316,428),(317,87421241876526),(318,1053940179675463727),(319,8633769856713981050927),(320,70730241085224981237751855),(321,1053945678844493871),(325,1053962723153567791),(329,827013467078005049492532035598),(330,986354844686344214),(331,3948067152569081389070),(332,1053939631060500527),(333,716157013416009774),(334,12617859226),(335,120960977551517),(337,424),(338,409870998746382351),(339,1080943079768686639),(341,103366039781530),(342,579418808837617502599097942063),(343,94018043166766),(344,2080587798),(345,12617924762),(346,16980091037),(347,1585399024860758160),(348,12323073621712030973966),(349,1121515066619011186),(350,4442157222667723448065891112312859),(352,6937153602761000472082443011293206),(354,921065172587917931864058986548),(355,9335174024612539981938),(360,48384350765078),(363,5132066196407472388682942389018738),(364,1139477232017219640),(365,11946770586),(366,544986136809275417),(367,124259243548786),(368,16980123837),(369,98968060182643),(370,12953559213),(372,463918595677175822),(374,12013690994),(376,562998336295469085),(377,9187519000632232583282),(380,1932176196168286352),(382,43433863667738),(385,8356662277986290514788811025219632),(386,108203325485551235583762470),(387,16174719090),(388,1441220608355999797),(389,1288079523287638030),(393,4464512927989814886425),(394,35737282355225),(396,76473745551076383328977010),(397,6973162020229423120398),(398,716157013214765191),(399,16980091053),(401,968361341395017863),(402,12684976283),(404,3724368744993824620565539639617852106329964558),(405,1121530463137374361),(407,1139543209829310579),(408,10671579270),(409,517972787932479526),(411,12416622746),(412,106114483306650),(413,76473745551076932749303922),(414,129207382007947),(415,1139539913509396685),(416,129205569691802),(417,753744),(418,139103993299117),(419,139104932823221),(420,1139534965237260402),(422,120960977617043),(424,139104060408001),(425,1695790),(426,120410617757835),(427,136904365744242),(428,869288196906827891),(429,139101174317210),(430,1017933921571094642),(432,120409141100703),(433,100949106322925775902466055),(434,139101174431920),(435,87421443268750),(436,986406526565621895),(437,168229104672791),(438,139104932954293),(439,120960977617053),(441,544999334170386520),(444,563016481593065532),(445,1099002568590942322),(446,129207314825355),(447,1139531664017473651),(448,139102919147677),(449,12617703571),(451,139104597409985),(452,136903292002418),(454,139101174382762),(455,16980091048),(456,120960977576075),(457,76473708774696121416556696),(458,9298023803246062305434),(459,103366173999219),(460,139104597278913),(461,120960977617055),(462,626472924144713527747822157938),(463,414381199403401290),(465,136353804386393),(466,120960977551519),(467,139104060088490),(468,1441231049958326319),(469,139099630723229),(470,13651644583309495656498),(471,1080969468047720495),(472,10201276503),(473,106114281873562),(476,23623073872),(477,1058433333942378611),(478,129205234032779),(479,563012083009585200),(480,131955220938833),(481,1080969468047753263),(482,355820107911782431),(483,4362567728),(485,120410617757855),(486,2361439975203838165016),(487,1117024662808887388),(488,216059672625224),(491,1116998822406758552),(494,9150666050928168673327),(497,70730203790885125263843359),(499,846764151456030862),(500,93468824322163),(502,139100167594141),(504,113652235457531251960594505),(508,8855364976076176875535),(509,8389361752),(510,139099832139891),(512,9298280541962410467443),(513,139104597278877),(515,113262650056719),(516,139101174382746),(519,234215219377815558),(520,3948013102772724670478),(521,139104395952301),(522,12148097178),(523,120408470012063),(525,120407194779790),(527,4575337528514627559512),(528,563013732679901276),(529,11807294344397639065618),(532,224306479620121),(533,129203219849231),(540,616566985831226327944771764408),(543,66527433523256),(544,8389328925),(545,4169432579004432842800),(550,544997684231667760),(552,15975443379912662442013),(553,134155586650226),(554,9335043359741414219832),(557,1139547609688113266),(562,4612208486566060294173),(564,120410617782426),(565,50583642456090),(568,517964540790104090),(575,4362534960),(579,8043748798918967836787),(582,76473745627640326176055410),(595,563013732679901244),(599,58830449360938),(602,1139547610493157490),(604,117658348617751),(606,132505379938449),(607,986372986695770134),(608,8486430102296956952598),(611,193521630543951),(618,4612208486016304513072),(622,981897978934591576),(624,113259361591322),(625,76473745533047689356681368),(627,579421832443650278667359617050),(629,8634067138824708964486),(633,963886882650996851),(635,4362567736),(636,8080619744874296107022),(639,921139219441970303187357696050),(642,66196621656182437750923407),(645,7637668203528969142410),(646,4169450593402942357552),(647,968390482211733654),(650,35737282273297),(651,62126769504303),(652,15705333875),(653,23623073880),(654,139104933027954),(663,3800421135784538718225),(665,68727060684829),(667,139104664330354),(677,9335174026811630264434),(680,8120885328),(687,119311441690777),(689,118202801840145),(695,8389353552),(697,16912179288),(704,594276206220710150237466394638),(705,193530154426512),(707,9187451431790186668166),(710,131954280726575),(711,508942495175139342),(715,7969961764346052993050),(719,986407080079646867),(723,50029859618835),(726,21542699088),(731,9335174024612539990130),(736,563016479780904985),(738,100953792367916136396349471),(743,1058467423098429554),(744,106394770402106484743864407),(748,12765628834750780792858),(752,43433863667734),(755,4575337528514627559511),(756,4464621029226627850288),(757,9150620956651605074008),(763,37783101309053562094321711),(764,134704335839346),(766,15436898419),(767,1657386792527724592),(769,126449676312647),(778,7018337710537631101633530939990094),(793,297139463225581012236298698758),(794,75264635367604908268863694),(801,871547569503648999651615768601),(810,1711436585663037500),(814,1711436585662906428),(818,508950192964624415),(819,136905641074802),(831,76473561187221736735260878),(859,986406529451376754),(874,396364601333694486),(889,827042477460455760500823244872),(897,1139547610761887858),(902,138548934844507),(903,414381199403401242),(912,1139534964968824946),(918,193521630511183),(919,1121520566459342962),(922,1121530463204868153),(942,1695856),(944,193522167414871),(953,76473745654661923538010226),(957,117657945956491),(959,218254266155014),(962,222652312666118),(963,224851335921670),(968,9003029041347177382002),(969,100948589850123809736286222),(987,3514655),(995,3186987),(1002,3481903),(1004,3547439),(1016,1974318),(1020,136347831410803),(1030,3547457),(1035,106115288629401),(1036,193522435842136),(1047,3481935),(1048,3514703),(1051,63145794036037720617211347521329856569),(1055,36573880323514957748928556),(1056,3383639),(1059,3514711),(1062,13356005721448725102666),(1065,3514715),(1067,1040449725516685447),(1081,3481959),(1086,3416427),(1104,138553096110173),(1105,986406526230118514),(1111,35737886384145),(1132,6604650535400697315462),(1142,1049459124130234482),(1155,5756032738067560767504),(1175,7505105637502890508614596360028190),(1187,1974499),(1189,414374601393823761),(1190,134705007009907),(1205,1974350),(1213,846816881224440323224990384150),(1234,8597218685024632193230),(1244,12987642854854590390352),(1255,1080969473349263407),(1258,14832836817),(1260,126451958292585),(1263,116560246309013),(1265,3449209),(1272,1080983771161509969),(1274,62126769537071),(1285,1139547610090455154),(1287,193522435817501),(1291,106394770402113085169139856),(1292,116562259992721),(1294,3547423),(1298,1441214007528063023),(1299,1080983767806247005),(1300,8043464980325101428760),(1302,508963938403745840),(1309,563013731203350588),(1310,9335169523759611019379),(1313,626472622134709627167352127603),(1323,9298280536463375671411),(1324,3514721),(1325,4169360520860639100975),(1330,1288072927291629590),(1331,3383643),(1333,8080583716077814079510),(1336,1139531116141191322),(1337,1504264403250921486),(1341,3449175),(1342,986406527370879090),(1345,139103053766856),(1346,16644751449),(1348,3416445),(1354,1139547609419415666),(1359,1121528811319795827),(1365,3383631),(1366,2892111),(1368,3416411),(1370,1139547610493419634),(1372,1062978718233084019),(1374,1139547609687883890),(1380,8338910223695174844530),(1381,3481969),(1384,1139547610694869106),(1385,1139547610694828146),(1388,3449203),(1397,9187523502581048737944),(1399,7932816108707785031814),(1400,118208171532426),(1403,1135041810433212531),(1405,32340684347767820887670790),(1407,3416435),(1409,7895922620561037049995),(1410,13651153631026661179442),(1411,9298145413631751454874),(1412,15975173128199684218894),(1417,12322785372643577421855),(1425,8080637785666051260531),(1429,8043748803866770071667),(1432,3481963),(1434,990912328974811250),(1435,9187514494833447780466),(1436,103915862507635),(1446,1017933926738837618),(1447,14020088508102268911676),(1450,3449191),(1465,9187577558973267247304),(1467,9335151511563212128460),(1474,139104060383445),(1478,986407080079573106),(1479,1139539913039519898),(1482,28110587807869520008265734),(1483,136905573990569),(1494,9335174018562608398450),(1498,9335151511563211866284),(1501,1139547610090717298),(1517,508955141706661902),(1518,11806479219254303776797),(1523,8486475169637500305608),(1525,13577312604387052888111),(1526,1117012564556595289),(1527,136901614207129),(1530,13208413754460270772294),(1531,28724166703),(1533,927828394320977935),(1538,9187460449436949430387),(1540,1058466873409683661),(1546,8154397743114857177230),(1550,1842040971433844776),(1552,12618608822715979284559),(1554,98416425255046),(1558,4612167953620597465105),(1562,9335174016363585175666),(1569,8855148803289835233310),(1570,1139531664957284466),(1572,1121502422705283248),(1575,9150638968849547518027),(1576,4169378535259148582959),(1577,307042983687456023622700843014),(1580,87420973490319),(1582,198463056855046),(1588,1139547609419292786),(1590,76473745650166570851860680),(1592,120960976511003),(1593,9335174027361318961352),(1598,986406525491798130),(1599,136352327991353),(1600,128658296430691),(1603,139103053611165),(1605,76473745564587181741637746),(1615,544997682688041007),(1618,130305953980587),(1620,116010557792371),(1626,1585335795895197775),(1640,118207768879242),(1642,111225787599529898595065903),(1646,9335174029561348718773),(1654,968361341193699466),(1658,121510397894811),(1664,136903762043084),(1665,104580717454789895864901658),(1666,136903761952921),(1668,222659493994568),(1702,113809252556943),(1705,27918860446),(1714,121510599155912),(1724,65289410679054060817121415),(1744,12322780866295170981919),(1754,134155586912370),(1755,16912195613),(1756,120410953375858),(1758,136350113390681),(1759,124258908258418),(1764,119853948723275),(1767,113648177664781274600841272),(1768,1747432393037717551),(1770,111225640025577860217970735),(1771,1819489987075645487),(1780,12618608887587232473170),(1785,8855401038960740999249),(1799,1892430),(1804,986407629500252314),(1805,986406526565638286),(1809,8486470663288824971398),(1820,7969961829221736317074),(1821,31131758528153741401669642),(1823,9335151499467107565724),(1825,224308761436232),(1835,9335151508261589835914),(1853,9187460452737296728210),(1860,8523364151432687272074),(1861,136349643120727),(1864,1135022565288525917),(1865,16107814993),(1870,119311374590104),(1871,12322888959833657434129),(1872,6774919088359793276237139554197518),(1881,1892398),(1884,1925166),(1890,13872496542763753201720),(1892,891425031574052344718489354278),(1895,1823983689688825871),(1899,936862535235256395),(1900,614090803521155615093397389368),(1902,1139547610761625714),(1905,981870490338172944),(1907,1121524412400894064),(1909,936862535503691847),(1911,6789090952341407989849),(1917,981897974504890385),(1919,9187577548526832779416),(1920,113260301246479),(1928,136905573605465),(1931,7600923328665922953231),(1934,15906685155),(1939,25390246441301327309316143),(1947,1558361475721683018),(1949,4612104892779514535976),(1960,981890282352779328),(1967,9335151511563211907253),(1971,15680867498409660645424),(1973,9298194926832661831741),(1974,76473745668169972097417368),(1981,1135020366264770638),(1983,1135039057962598493),(1985,9298240005716868702286),(1989,9298239962828331688015),(1999,963856092365529116),(2001,6774938895399978805198602399047727),(2002,932332544376094859),(2004,708177872841365309530366246959),(2007,12175837419852752576522),(2012,1117012562409136157),(2015,932356183070220359),(2017,1585329197348937757),(2035,279807396055062016701030105128),(2040,932332544376094855),(2041,968387730009702535),(2043,856730678146176996341057290266),(2044,118761685377159)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2573142 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bc03f80a30525 0x92413c8831035a 0xa44aa812306a6 0x3ac16d406f8016) (w 0x1bc07a8c250582 0x92413c884701f2 0xa44aa812306a6 0x1fc41e0406f8016)) (q (w 0xa4c0d788a10686 0x20c40d6807f0146 0x48c1a9824904f2 0x1bc005802912aa) (w 0x42415783e880df 0x92403780f50582 0xa413c884712aa 0x1be005812306a6))) (q (q (w 0x257437284a70031 0x28c50584530266 0x9ec0d6823300fe 0x66077835f0fe2) (w 0x4dc05481af03cd 0x4241578ac90466 0x3746df40a38052 0xc4051811b05da)) (q (w 0x1bc3f880ef0032 0x9c413c885b1062 0x3ae42fd80290126 0x66005812306a6) (w 0x1c32018c2490581 0xf044f881e50362 0x1fc400889b91be6 0xa6c0d680f50062)))) (q (q (q (w 0x216c4238005015a 0x17ec13882790032 0x255404983531d72 0x66091800b0052) (w 0x2fbc01b8eef09b9 0x3f0c4804037836a 0xdc037c0ff11e6 0x33745da81d501e2)) (q (w 0xc94138885b02b6 0x3d40868030806f 0x8943f880368063 0x9240ad813d0042) (w 0x9e442383310062 0xe5a01bc02912aa 0x289c1a382a10092 0xf041a1859b1dc6))) (q (q (w 0x1240da806e8093 0xdc3f8827110b6 0x84049805909ce 0x3ae4124815b027a) (w 0x2554091801906a6 0x239201bc00b0052 0x1662528901036a 0xdc450834308e2)) (q (w 0x48c4aa80210492 0xd4c00c815b027a 0x37ca01bc00b0052 0xd0c0f283c1036a) (w 0xdc3f880111142 0xa40498eb90bf6 0x640b3815b0246 0x256a005c3530016))))) (q (q (q (q (w 0xb8a00cc211006a 0x752014cb3902a6 0x3a44ad4035882a 0x2eea01bc35f12c2) (w 0x2572037ca0b0286 0x641f440939b9e 0xac200cc2a31662 0x9e43db819f001e)) (q (w 0x2e759800a801f 0x249a01ac3fd0069 0xf8c4a9408f811e 0x5042cb40a392c6) (w 0x16c4ae40a98a82 0xa8c3ea812f1886 0x395c041836480b7 0x14e4711869f0532))) (q (q (w 0x32a406d8005000e 0x102401f82e105c6 0x3e2c7bd40838016 0x16a056c3cf0292) (w 0x243a06bc211037e 0x16c0e080d7015a 0x20c108800b0d3e 0x2b60418211016e)) (q (w 0xac47cf85491451 0x70425c89270026 0x2dca009c955037e 0x2c1c57b83d300ae) (w 0x2bdc4d240d78b32 0x4c02b8b970e6e 0x16c0df866301ae 0x8640ea83270d3e)))) (q (q (q (w 0x2b404182110016 0x16e1088083016e 0x70425c83a30981 0xb6c06d8e2312aa) (w 0x20e34f83e9000a 0x3e8c2cd8379045d 0x2b65fd895d069a 0x3ea4750830b125d)) (q (w 0x214c56c80ad0c2a 0x9e413a87b71062 0x25540418bfb121e 0xb3465480db1c46) (w 0xb6c34f835f000a 0x2c1cb83b307d2 0xeb2041c05b06b6 0xaac16689630ff2))) (q (q (w 0x2b6402d835b006e 0x3bfa01bc08304ea 0x704009834d129a 0x18fc70c4013864e) (w 0xd344a68731172e 0x1b947888de88107 0x1854750802d09a6 0x9e4418884710a6)) (q (w 0x25540098bfb0106 0x32a406d83271c46 0x1a7c0ea8005059a 0xe5c1d983e905b6) (w 0x258a009c35b0682 0x256c748895d169e 0x85c1af8271117a 0xd6c1d9839707d2)))))) (q (q (q (q (q (w 0x2c02d80370026 0xb62c6800a8027 0xde00583dd12a1 0x25444b081dd12b1) (w 0x2c00986470e76 0xd7c2c6405b92ba 0x28f412c8a428107 0x2c02d8083015b)) (q (w 0x1a7c01b405b8026 0x16c10880b70026 0x16e0098950806f 0x2c4a881710785) (w 0xa7201bc0370026 0xf140fd40838422 0x249c005805b0522 0x844066817481af))) (q (q (w 0x169c14e82b112ae 0x32044ad80330192 0x1cec01b87151612 0x4c6a98aff00d2) (w 0x27d428b82ef06be 0x35c005805b0522 0x163a019c95d124e 0x249c01bc9510856)) (q (w 0x1fc0938f0080b7 0x3354426826f0666 0x320405b895b0b1e 0x21f44ac896312a2) (w 0x249c138888f1aa6 0x2c019895d00b6 0x1c0cd40138026 0x102419782e30d2a)))) (q (q (q (w 0x1a54009403386b6 0xf1c0fc81de80b7 0x19a422f8a3d06be 0x200c39d8227095e) (w 0x9a458440cd84e2 0x108c36540d784de 0x408386eb0fc2 0x32400b83e115f6)) (q (w 0x9ac34c81e312a6 0x9d456c82711006 0x189c308895b0436 0x320403480d70c1a) (w 0x36e4ac82a310e6 0x33406d83c512d5 0x2564640896112b6 0x16c4a889270016))) (q (q (w 0x33600580130066 0x12bc0ed845f18a5 0xa8c3ea8145044e 0x3b241f28c5c81b7) (w 0xa2406d82690666 0xf140638053051a 0x25ac17e85e1012a 0x1aac4ac8c8112b6)) (q (w 0xa8c43987150e76 0x33434a8951124e 0xce009800b0066 0xde432a84671729) (w 0x256068840f05d6 0x2540ed80170665 0x1edc0f1819f00a6 0x2b6436588bd04f2))))) (q (q (q (q (w 0xa8c43983f104ea 0x18404ac2711162 0x32044b087f912b6 0x2564493804f12c6) (w 0x2c02d827515b2 0xaca02dc0330026 0x77c4a880cd85ca 0x1b2c166836b05d6)) (q (w 0x200c11e8e3b0dde 0x1f8413a8ad904e2 0x18ca000c1db0002 0x47400b840503ee) (w 0x13da039c33300e6 0xc345848dd706e2 0x3b9c54f873712a2 0x76c000878503aa))) (q (q (w 0x67c064805300e6 0x258c38a86ab03c6 0x9e43db806900ae 0x9d456c82a30faa) (w 0x1844ad8c8112b2 0xcc02d89270d2a 0xe1a000c0130016 0xc4c1e640138cb2)) (q (w 0x13ec41b86750cee 0x2c1476283730272 0x1ccc4b087f90c3e 0xb3417f801312c6) (w 0x105419b82b30422 0x223c17383b503de 0x1f5413888bd1162 0x15c13a8ad90546)))) (q (q (q (w 0x249c4ae803712ba 0x4e005800112b2 0x74c0bb82ff1ebd 0xcc04180b68067) (w 0x3b5c257403783de 0x113413783db093a 0xa8c439830517ea 0x3bac199405b80fe)) (q (w 0x213406b849d084e 0x33744b180b719aa 0x1fc780805b12c2 0x27d42c7829106be) (w 0x32044ad803712a2 0x4c4ac892712ba 0xa8c034888f1662 0x4e000800b04e2))) (q (q (w 0xde15187d5023d 0xf22041c1ef1891 0x4a068c1ef066e 0x32471d40d78d2a) (w 0x4740f1821b042a 0x2b6415187d5006e 0xa2471d40db84ea 0x1c54041807312a2)) (q (w 0x1ce14386ab05ce 0x258402787f90129 0x36c064805300e6 0x258c03081e3033e) (w 0x1f5413c87b705ce 0x256413a8ad90546 0x13e4ad8c81124e 0x2564173806101b5))))))) (q (q (q (q (q (q (w 0x1842030c95b124e 0x14c3c28e3b002e 0x1edc0f1819f0192 0x2b64151887304f2) (w 0x94c308405384ea 0x375c029826d04d6 0xa1c06889510512 0x256c027873b00c2)) (q (w 0x21cc4ac89271902 0x2c00980d70546 0x25a000c00105ce 0x249c0058001027a) (w 0xa435e83a68027 0x63c06f823b05c6 0xbbc02d84fe809f 0x28944fa829106d6))) (q (q (w 0x9d456c82711006 0x256464089510eba 0x1f8c17e895312b6 0xac40648ecf1156) (w 0x4f40cf827515b2 0x2c0348a1d0002 0x14e39d89270026 0x89c032845f1f5d)) (q (w 0xe5c10880ad095e 0xfc02782e10066 0x256402b8c8100a6 0x209407a82fd12b6) (w 0x2b6415880c90efe 0x28740cf808d04ea 0x2c493800f00d2 0x3e0098001027a)))) (q (q (q (w 0x17fc2138fbf0c21 0x19ac426826f04d6 0x9c4447895d016e 0x9dc43e827516aa) (w 0x1fc4ad89591902 0x254c007869912c6 0x287449382fd033e 0x4009813d00d2)) (q (w 0x37246d040018016 0x2c29e83db03a2 0x4e34b8000801f 0x254409e800f007d) (w 0x163c17e883101ea 0x254c005827903c6 0x1a8c4ae895b00ae 0x3e49380010026))) (q (q (w 0x2c00786a31e01 0x8ac55c400f8002 0x1a740074013889e 0x3340ea400f8002) (w 0xdc14380830052 0x13e14583590422 0x14cc038805102b1 0x14613c88310f6e)) (q (w 0x109c2cd829f121d 0x20cc53984c70b66 0x5c589405390ce 0x31c13c80511062) (w 0x14c50e8a65033e 0x257400589531d26 0x3a4c0c38cb4802f 0x5c4ab80a312aa))))) (q (q (q (q (w 0x254c4b1805712ba 0x2c78086970d3a 0x1a8c00789270002 0x34c1c040018002) (w 0x4c3a8829c801f 0x4e115833d02e6 0x53c3c38429020d 0x223c12e4017818e)) (q (w 0x14e138851713ea 0x77a02dc1f119b9 0xa241468643183a 0x88c0a240618302) (w 0x1ce048816c80e3 0x23606383e10651 0x374471d87c700e1 0x1c63ec8b090512))) (q (q (w 0x2564d888191395 0x2204bc2290501 0x25541b48d010b3e 0x1ac1d240a38002) (w 0xda454183e90012 0x4005816f0516 0x25e47a884c6815b 0xa442d18154818f)) (q (w 0x254c4a8890f12ae 0x3264ae800b00ae 0x2c28c8023015a 0x121a056c9550d3a) (w 0x4c05140cd87ea 0x4e000816f171e 0xd7c4ae89f50b01 0x6b4071807f0566)))) (q (q (q (w 0x22051c11300ce 0x2c1dd80a30646 0x29c03240d18002 0x344032c331022a) (w 0x2c4aa81e90026 0x4e00081b1015a 0x2a0c004839107b1 0x324005828b002a)) (q (w 0x1a7400585190046 0xb8c10e401592aa 0x54053c003000a 0x5634e805b0016) (w 0xcc41fa8115090d 0x1d62056c16f02ce 0x3540ca8c6d08fa 0xfb415a8c8705c6))) (q (q (w 0x255401180ad002a 0x1a7402d85190016 0x28c1f440158002 0x8c0b780648047) (w 0x255409782110756 0x2c0098015139e 0x26458140138002 0x8e0048015836a)) (q (w 0xdc1af8211072d 0x1fc063829113ea 0xa2c10e8c25035a 0x2c011800712ba) (w 0x40d8827914b2 0x340a032c00b014e 0x4032813d02de 0x19613c88530a3e)))))) (q (q (q (q (q (w 0xd7c01b82a71e2d 0xb8c1f482b30422 0x2cc46c40a3939e 0x87400280a78016) (w 0x400580a3000e 0xfe403b8020815b 0xd7c1cb8211006e 0x5bc0ad84e7054e)) (q (w 0x273c1e080ad027a 0x326005800100ca 0x322068c07f006d 0x1c54300869d00b6) (w 0x9944a940c98026 0x70c2cd80d39016 0xe0c06e835f0736 0xc6a06ac00b0522))) (q (q (w 0x105c15980d78422 0xc34628895281b7 0x198c01a863f041e 0x32a41cd83cb0b36) (w 0x36c0eb829101b6 0x6b403f80bf0182 0x5a44a8829101aa 0x2c0cc800912ba)) (q (w 0x2e3c00083bb0192 0x257406981a2806b 0x13cc1af839b0b36 0x31cc17183d50566) (w 0x2c8c4a88ca506da 0x2e3c01a800507d2 0x4c28f80010016 0x24018831c806b)))) (q (q (q (w 0xc613c88470002 0xa741f3821101a1 0x68c060c35f017f 0xc44ae80c70522) (w 0x9e40348a59101a 0x4c00583bb006a 0xd600081b10192 0x196009805b00c9)) (q (w 0x255c12482a511e5 0x31e148803712a6 0x31c10884e3072d 0x68c28b835f061a) (w 0x20340da80ff12a2 0x5bc13c806914b2 0x6c40328035027a 0x4c28f80010016))) (q (q (w 0xd9c0e440138192 0x29c059800907da 0x4ba01ac00b0002 0x14032c3e90422) (w 0x400583bb006a 0xd402d80ac806b 0xd60058013139e 0xd0c10880491ea1)) (q (w 0xd40b7815b025e 0x2c00989cf0782 0xddc2fb40138002 0x25744ad80358b66) (w 0x1a744a8890f12c6 0x4c000800b0362 0x2b60e9819a8093 0x31e13e83e905c6))))) (q (q (q (q (w 0x2cc57740c9800a 0x41dd80d18016 0x346068800081a7 0x3c5c2ff80771f05) (w 0x9c401b888f07f2 0x9f201bc3c1139e 0xda03bc00b014e 0x1dc00383e90422)) (q (w 0x180400987150002 0xde005869d0092 0x141f480ad0145 0x12434e80370006) (w 0x3044fa40378016 0x2574024c9510522 0x5e405d8f6a80ef 0x9e452c883113ea))) (q (q (w 0x28c7bf80e68147 0xc42ba827914b2 0xc8c4aa81b112a2 0xeec03b8009036a) (w 0x4c000800b0c8e 0x5341f44031806e 0x2c009800100ee 0x29a018c0370062)) (q (w 0x8441f482db000e 0xc44e78001025e 0x273c03240378016 0x2c0188037000a) (w 0x27d426381788063 0x41413c80cb14b2 0x4f40b7815b1142 0x4c000800b0062)))) (q (q (q (w 0xb2018c6a30027 0x16c17182b306be 0x532016c0130d3e 0x400483e90776) (w 0x2a016c02d0062 0x4016895d0092 0x9f402d82e2805b 0x1a7c05b40378d3e)) (q (w 0x1401b83e90422 0x2c018802d0006 0x454595402d8026 0x25f47a884708063) (w 0xab400e8c14806f 0x1c1c12c8a190eb2 0xc347b68283072e 0x3fc4fa851706be))) (q (q (w 0x56c0b5800b036a 0xb8c0b78031015e 0x40b3869f00b6 0x9642c18758803b) (w 0xa9c1af8283072e 0x9e452c8037003a 0x4f434f805b05c6 0xc44aa816702b6)) (q (w 0xb40b7800b0662 0x246200ec0010026 0x11c44fa89b306ee 0x7445080cb006e) (w 0x4f4009803112aa 0xb4198816f02b6 0x9e2009c00b0002 0xeec004401d85f2)))))))) (q (q (q (q (q (q (q (w 0xde52d8952805b 0x1c0da80b306cd 0x257407689508093 0x1de009800b00cb) (w 0x44c051c5051c35 0x29e000800d0012 0x31fc056c51712b9 0xada057cfa5021e)) (q (w 0x64405280b7835e 0x25740898291035a 0x9e452c80af0012 0x4c000800b014e) (w 0xf0a052c95100ee 0x244ae82910182 0x29e000800b001a 0x3e9400a80b70ef5))) (q (q (w 0x2fa057c27914b2 0x2bc004895d0522 0x29405383c306be 0x1dc000800b12a2) (w 0x211c25f897a814b 0x3a2c63f83af04f2 0x3fcc07a810d12aa 0x2c03b80a51fe2)) (q (w 0x3ee203bc0130002 0x296448783b9193e 0x289c1dc40a584f2 0x29613c8a59014a) (w 0xa440c881b50171 0x56c4a880a512ba 0x4005807702de 0x8441b040138026)))) (q (q (q (w 0x1f640d1811f06be 0x1afc5754077901a 0x5fa053c0c3057e 0x2be34b81350b7a) (w 0x2bc0e484bd014d 0x14c426f810f0b0e 0x2c8c2cc83a5035a 0x24035805d00c6)) (q (w 0x176009800107d2 0x2434b83bb0031 0x17602e80130002 0x23f446984a51371) (w 0x19c34a8216814f 0xa2a057c1130d2e 0x2c009805d0d2a 0x2e612488f8816f))) (q (q (w 0x2bc05b869712aa 0x4005805d0092 0x36f40f2405d8026 0x18c1d281ad0b36) (w 0x41f4800900d6 0xb6016800080c7 0x6205bc6970025 0x2dc02e8063005a)) (q (w 0x17634a80128033 0x2dc34a828b0171 0x12400980af12aa 0x6600580010032) (w 0xc005805d018d 0x4c34c8019000a 0x34612827c8033 0x5bc06640638016))))) (q (q (q (q (w 0x256a057c11502ce 0x254c487895701c2 0x17413c8853016f 0x640b7815b027a) (w 0x152402c40198002 0x146c08b84710042 0x9e452c88530772 0x4c34c80188043)) (q (w 0x40dc80d28027 0x6cc0dc80428033 0x4c4aa803f0002 0x2c01680490032) (w 0x102200cc0130002 0x752016c03305c6 0x295c019c1f30106 0x6e41e0834280b3))) (q (q (w 0x2403583a50b36 0x176009800106b2 0xca02cc22900b1 0xce52b80590672) (w 0xcc13c8a59142d 0xb402e81b901a2 0x40db80190016 0x2016c6970026)) (q (w 0x7a400540338372 0x42a02cc02d0032 0xd6c01482110372 0xa6000800b031e) (w 0x13e0058407009d 0x75409782870105 0x2f9a02ec2110452 0x7541908c0500ae)))) (q (q (q (w 0x13c004805d0672 0x6e40148401153e 0x4c016801900b2 0x5f2016c00b0002) (w 0x9e452c80010366 0xa40dc802d0026 0x40db801900b2 0x6e405940298026)) (q (w 0xa40038113035a 0x1e00980010016 0x2c1ac80970011 0xb601f818c8053) (w 0x1a5c12481b7014d 0x4014802d0066 0x2554138885b007e 0xa60098019000e))) (q (q (w 0xa2c0c686970171 0xfc4aa80290092 0x40058019000e 0xcfc0c440078026) (w 0x667fc85411a02 0x62c1e4825b05c5 0x5f2014c2e10812 0x9e400e8a590032)) (q (w 0x17f40d983230052 0x31c08a81ad0d3a 0x6dc00580050006 0x1a540098001000e) (w 0x14001800b018e 0x6cc0214003800e 0x6dc0018955007e 0xe00080130372)))))) (q (q (q (q (q (w 0xada002c0010662 0x9e452c815b0d2a 0x4c0dc800302de 0x166c2ec40078002) (w 0x63c1bf895712a6 0x9e4429813d03d2 0x236c2358efa8033 0xd0c2a085390992)) (q (w 0x644508ff707f6 0x214c0dc800712b6 0x2c057811504f2 0x59c0ad813d0026) (w 0x14000800302de 0x11c41248900800b 0x1c34e8020800f 0xfc4aa88a1036e))) (q (q (w 0x4f40b7815b000a 0xe00980010006 0x28c00440058d3e 0x747f9800d00c6) (w 0xc0d981b9000a 0xa003c0010026 0xcc2003c0070d32 0x4003816f0062)) (q (w 0x4947d240078006 0xc00380090033 0x79200ec0010026 0x85c74889550762) (w 0x14005803f0366 0x4c00e81b7000e 0x1400c80c90002 0xc00980010016)))) (q (q (q (w 0x15245074003800e 0x216c4d989191202 0x22840db827108e2 0xc09e816f02b6) (w 0x4003803f12aa 0x241c47840018026 0x2572001c8af09ee 0x33d415540058842)) (q (w 0x1d540f083890cb6 0x31a422d838f065a 0x1e569851d152a 0x3b62009c0010049) (w 0x1a740058c7f07ba 0x2c332895c8033 0x764a8892712a6 0x8647c806112c5))) (q (q (w 0x2eb2014c5e10015 0xb628e839d1dfe 0xa625c802912a5 0x255a018c001058d) (w 0x447c8025028e 0xe92014c9270052 0xdf467640338b36 0x5bc6dc80f31146)) (q (w 0x258c65a89568087 0xd7c0d1880b14b2 0x35a024caf1077a 0x6b415982db00fe) (w 0xa44033817b0016 0x1a74005895112ba 0x243a027c0010052 0x258c263886708a2))))) (q (q (q (q (w 0x124027815b1142 0x27c4ae89510016 0x401480430d3a 0x5ec20b404992a6) (w 0xeac2e3816f0b32 0x198474e8b850e06 0x2b4c003865f1e3a 0x180c36a400795a2)) (q (w 0x255447c84a30a92 0x15e4ae80f5009f 0x128c02787930e59 0x1dc433883312aa) (w 0x106c03f800b0522 0xa44a8805712ba 0x634024869d12a6 0xa40008049000e))) (q (q (w 0x27413f40078032 0x80c06181a70132 0x18e41e084b50412 0x75423e84750a1a) (w 0x1d5c1308b7706be 0xc411080410cd2 0x2574148851d00b6 0x314200cc00b0002)) (q (w 0x166c6b286670e6a 0x26c476846907b2 0x5bc6dc86b705e6 0x25740c680010016) (w 0xa44a880070032 0x64c1b0401992a6 0x4a4234806b00ea 0x5bc6dc86b70136)))) (q (q (q (w 0x2c00c81e88063 0x131c0734019800e 0x166c405895314b2 0x3a741af8b7703be) (w 0xcb40e78c69176a 0x147402d802d061a 0x1c00c800112a2 0x21c7b388608093)) (q (w 0x254c47c84a30522 0x644aa804912ba 0x66003800b12a2 0xe945f68c9f189d) (w 0xf4440e86f3084e 0x166c23385010816 0x31445f5872d0886 0x2aac148851f0946))) (q (q (w 0x2b2c4058a591006 0x18044a98a251012 0x1c00589510052 0x7a44ae801918fe) (w 0x2572003c0070016 0x31fc00383a3006e 0x1e4a8800b0032 0x1b945338f370c69)) (q (w 0xbc423288030a82 0x135200cc5a1049a 0x10e437284591e4e 0x15042a785550e66) (w 0xe7c0e28a3a806f 0x64186830f006e 0x236c0d8890f06ee 0x255c21785a11296))))))) (q (q (q (q (q (q (w 0x2c4ad88f912c6 0x1a5c59b8031128e 0x254c0008695007a 0x203442d804a8033) (w 0x150461088491082 0xc3419684c918d2 0xb64aa802d1776 0x25644b18549027d)) (q (w 0xc1c4a3802d11f2 0x254400c869512aa 0xa400380010d2e 0x29f4094401992a6) (w 0x1152016c16f06c2 0x23e44b080210aae 0x216c401847f12a6 0xd7c016804104e2))) (q (q (w 0x434a800b09ee 0x31fc00389510052 0x1a5400340218032 0xbd441f89bc8063) (w 0xa2423085070e82 0x1544139843f0ec2 0x216c04a84f708fe 0x19fa01bc00b04e2)) (q (w 0x1b942cd8841032e 0x77c12382dd1006 0x106c00d82ac8093 0x316400a8023097a) (w 0x1241af83610392 0x17ec4b1800f0692 0x23e44b086970b82 0x40b7828b12a6)))) (q (q (q (w 0x255463f800712a2 0xc400580190746 0xda007c0290042 0x3c4b0869705b2) (w 0x31fc01089550746 0x1e4a880070032 0x278c049400f8d3e 0x31fc4a88a25100e)) (q (w 0x1a8c003401592ba 0x168c201890e8033 0x321c71f401b8b36 0x6c0ff835f157a) (w 0x15844a8829112ae 0xdec00f82450a82 0x2c003851d1776 0x642fd872112ba))) (q (q (w 0x2542010c001001e 0x8463f800b0a2e 0x86003869912ba 0xcb4634854114d5) (w 0x29c45bb8c8b0142 0x2eec176831900de 0x255402d851d1416 0x6400785fb0972)) (q (w 0x540108001000e 0x56010800b0032 0x5600a8699000d 0x10f424d89d51669) (w 0x8cc68083f318fa 0x36e416f8b4d1c72 0xb12010c00d0002 0x73445686211a12))))) (q (q (q (q (w 0xc3c1ba8c1d0306 0x2b418a89f5111e 0x256c4b1866b04e2 0x254447c895d12b2) (w 0x54000800b001e 0x1c34c80190e2a 0x78c2d380728047 0x4c4ab896112c6)) (q (w 0x8c4a880150016 0x67c0a780708063 0x1a427b8a1d06e2 0x258c07d80f702da) (w 0x255c47c895912c2 0x2c3238031004a 0x644a88c7f002a 0x95a018c0010046))) (q (q (w 0x23e44b089630aae 0xc42fd807912ae 0x40118019002a 0x244067816c8063) (w 0x258c0f182b105a2 0x255425c89610746 0x254400a800b0062 0x142a00ac9270046)) (q (w 0x142a011c16f001a 0x6c387813d1f4a 0x4412289570a82 0x8dc264801f0046) (w 0x17ec005851d1776 0x256a00dc0010d32 0x1b942cd8963000a 0x3fc400f8db50736)))) (q (q (q (w 0x2c0b7800d04fe 0x6c00086990bf6 0x1c00a8019001e 0x188472180aa800b) (w 0x33540c18c1d0ae6 0x257418a866b0356 0x25644ab896312b6 0x9c444788bd11f2)) (q (w 0x434c800b0e2a 0x644a8801b000a 0x160078007002a 0x254463f80ad0015) (w 0x160038699000a 0x5944aa84b9097d 0x11044ab890f004a 0xa2003c9630ae6))) (q (q (w 0x39ec122400f8d46 0x845dd8479003e 0x1a641708abd1dba 0xfc34f85fb05be) (w 0x5da00ac001000a 0x66002800b07ae 0x15044ac837312c1 0x1b9400c85f91c72)) (q (w 0x17ec16f80150726 0xfc34f869912ba 0x3c01480050002 0x1684055856e802b) (w 0x15544aa802112ae 0x1a6438a80070a92 0x258c47c800f0bf6 0xa434f8271117a)))))) (q (q (q (q (q (w 0x3f2003c001002a 0x243c4ab836f004a 0x79422082570b36 0x258c13a8a7b0aae) (w 0x1c49388f912c2 0x14fa003c001002a 0x241f781a50bf2 0x14dc1ec835b071a)) (q (w 0xef41cc86830cb2 0xb842e7815f0eb2 0x3e0008043000a 0xb8428e837b1c7d) (w 0x252c05840158e5e 0x1a8c4ad8953085e 0x255c2d1800b0d3a 0x40d9890f004a))) (q (q (w 0x1a54007818c8033 0x400380250d3e 0x254c217894a801f 0x9c4ae86990037) (w 0x544b181b911b6 0x944ab85a30016 0x5600081b3121e 0x544b0855703c9)) (q (w 0x64007895b0bf6 0x23e401289570b46 0x400381b3121e 0x1524220400f800a) (w 0x3c01f895512c6 0x1c0d9890f11f2 0x1a1476e4005800a 0xaec6348c35071e)))) (q (q (q (w 0x1234003c0050002 0x3342007c0050002 0x15946dc8b8d06fa 0x7200ac001000a) (w 0x2e3200cc6950d3e 0x36e41be800519a2 0x2340cf401d8002 0x219c42d8a1d1556)) (q (w 0x157c2dd8c088043 0x140008db9003a 0x16cc2d68bdc803b 0x14000807a8047) (w 0xcac2dd8bac804f 0x16c2db851d1a0a 0x1732014c0050002 0x8cc275835508da))) (q (q (w 0x6146dc80d9169a 0xc6000804d000a 0xa4401bc05312c5 0x256c38a895d0052) (w 0x254434b86010016 0xac6a681c68093 0x35e41f5803903ea 0x99c00f835d0ad2)) (q (w 0xbb44ef8953001a 0x282c5dd806f04aa 0x2c487803512c6 0x1344ad8951000a) (w 0x257400080190bf6 0xad42df8abc803f 0xc0c3118f3a8057 0xefc44784ad0306))))) (q (q (q (q (w 0x258c33581ab04e2 0x2574148801f0056 0x644ad89510e2a 0x7e00089590016) (w 0x1dcc2b4863b1569 0xae00280011776 0x1a644a982bd05f9 0x256400f802b12c6)) (q (w 0x944aa80490bf6 0x64000800b12a2 0x159416b833a803f 0x282c5dd82ed0022) (w 0x236a01cc0050002 0x144a98c2d0376 0x954707404992ae 0xdc005895d0002))) (q (q (w 0x254438a895d0522 0x1804005801912b6 0x9c418140378d2e 0x168433580850c42) (w 0x257401c829112c6 0x2c4ab87150002 0x1a6419d404b92b2 0x450582ed0022)) (q (w 0xa5c4a9404d800a 0x1044487404f9e02 0x2c78089530092 0x1344b1869912ae) (w 0x256c01b85fb0096 0x249c00c801f12a2 0x257403e8c9e803f 0x7c4a8803792c2)))) (q (q (q (w 0x31c2024c6970016 0x79417482fd0b36 0x25640058f0112a6 0x9454289550092) (w 0x1d72025c01f0002 0x2564542804b083e 0x439d8961004a 0x3422012c01f0092)) (q (w 0x13246eb819d07be 0xc24039836f1612 0x200c080859b121e 0x1a41fd8441108e) (w 0x2a1413c8271052a 0x25444b0896312b2 0x4012807912aa 0x12400c800b0bf6))) (q (q (w 0xd8c00b4025803e 0x254c0cf81e3085e 0x5e151882f1e02 0x17ac6ea854d1fcd) (w 0x116418b83110102 0x1a6402a80ad12ba 0x428f8721002e 0x256c39d85fb000a)) (q (w 0x223c4ac895712c2 0x13a00bc00b04e2 0x5c4aa85e70eba 0x255c4ac8bf70f6e) (w 0x1cec4a8895b12c2 0x12400c800b0002 0x243a00bc025003e 0x236c2a982510376))))))))) (q (q (q (q (q (q (w 0x258c4ab851504ae 0x5c138895112c2 0x7c002800b004a 0x109c0194017924e) (w 0x20cc4338a730772 0x12c4045829100ee 0x7e0868ff08033 0x184c23c8d051569)) (q (w 0x98418f80111dba 0x8dc35181d50676 0xa428e805b0656 0x9600080050016) (w 0x256c4b18035121d 0x3400f827e8053 0x2544014800a801b 0x1a740128005035e))) (q (q (w 0x2a00fc95d002e 0x7e4a8801f006e 0x4005816f0019 0x1a5c00f400d800a) (w 0x273c0ff8950803f 0x38fc2cd835f036a 0x150468285670a96 0x2c013800f000e)) (q (w 0x428e8017000a 0x7a40068038800f 0x5c00580070bf6 0x6d400b4007803e) (w 0x168c2f4400f800a 0x255c4a9890f12b2 0x6bc021895d12c2 0x273c00b80050002)))) (q (q (q (w 0x28b2012c00b003e 0x273c4b0854713b2 0x1c01289550782 0x9600f800f0016) (w 0x2572013c1af0009 0x192012c69f004a 0x1132014c00b000e 0x261c4c188df0962)) (q (w 0x292019c9cf12fe 0xa400680330232 0x1c0138025001e 0x1e00f800b002e) (w 0x6bc48a801911a9 0x6340058023000a 0xf044a8801712c6 0x664ae8007001e))) (q (q (w 0x1c01d40238d3e 0x2c00789cf0046 0x1c0068018800f 0x42003c0170046) (w 0x1a006c0010056 0x8dc00640118d2a 0x4005803d0a3a 0x256c00d8956801b)) (q (w 0x15945c688a111b6 0x3c002810f035e 0x17ec00680010016 0x5c0038011003e) (w 0x1ccc2a081888033 0x5bc1ca84690bf2 0xddc74f88d48037 0x1b9432e81791ed6))))) (q (q (q (q (w 0x6c03688a10f22 0xc34544882f0256 0x254400182770546 0x41ab800b000a) (w 0x3400c896312aa 0x5c00380110bf6 0x140d7800f003e 0x17e42874003802e)) (q (w 0x104c3ac82830d12 0xd7c0168e3f0082 0x1a440689510752 0x14000810f0e42) (w 0x442fd800b001e 0x5c0138007003e 0x3a7c5568046801b 0x237c4bc8987094a))) (q (q (w 0xb64477401992fe 0x1f540978163076e 0x1a440683a90546 0x4f405b401b8016) (w 0x6c1088361053a 0x2ac440683a906be 0x644a9827700d2 0x5c013800d12aa)) (q (w 0xc008800b001e 0x48446d400d803e 0x140d780791142 0x44001800d0bf6) (w 0x400b801f001e 0x255401385d08023 0x34138885b0022 0x1a6400780170006)))) (q (q (q (w 0x29f41ad4003800e 0xc01f800102e6 0xa2c6dc8e89000f 0x434e80050016) (w 0x23a006c003007e 0x1a5c34e800d037a 0x3600180050382 0x223c55582b912a5)) (q (w 0xa1c21285ff07b6 0xf641b28207040a 0x1a0c40b81d50abe 0xd1462285370cd2) (w 0x742e7839906a2 0x1a541e0824312ba 0x2c5fd803f0002 0x3e00280030382))) (q (q (w 0x2d3405e81110465 0xb840028db9000e 0xc01f80010e42 0x6f405a80b6800f) (w 0x2ac44a988db12ae 0x3c2fd800704ee 0x7040058bfb001a 0x140db8003000a)) (q (w 0x6f415b400d8006 0x1c34c827110b6 0x3434f86a30bf6 0x1e00280030382) (w 0x239446a80a903c9 0x574018400d91ae 0x1400081bd0aca 0xa007c0070006)))))) (q (q (q (q (w 0x112008c0050382 0x5e1e0800709c2 0x254c4ae805112c5 0x1140f181030202) (w 0x6f40078955002e 0x2fec34e8007000a 0x1a5c00883c10016 0x13e44a9400f8006)) (q (w 0x36e442b800902e6 0x2fec34e828b000a 0x1a5c00883c10016 0xf0404440098002) (w 0x44007800912aa 0x8402f40098d2e 0x2564487852f0b66 0x2554493895311b6))) (q (q (w 0x6f434a801512c6 0x15d40038003000a 0x2c0088bfb0012 0xf845ed400f8c8e) (w 0x254c4ae8959150a 0x4c4aa800f17f6 0x2e004800b0022 0x3e00181bd0009)) (q (w 0x254a005c6950015 0x20c449380138b8a 0x6f4018895504f2 0x17ec0088007000a) (w 0x56001800b0012 0x9c442d800f005d 0x17ec00a807912aa 0x1c00580010012)))) (q (q (q (w 0x314054898c8003 0x1c0c640099142 0x158c004400b8002 0x2284131800d0402) (w 0x1c0008011037a 0x2552000c003000a 0x20c449380010026 0x44005869704f2)) (q (w 0x60018005036e 0x29644878db700bd 0x6f4008800704f2 0x2001c0050006) (w 0x30d32 0x0 0x0 0x0))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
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
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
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
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h27 h59 h61 h80 h91 h95 h112 h119 h125 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u55 := (R u119 Z2806 119)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u119 Z3257 119) 127)
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3983 u27 27) u91 91)
  have u81 := (R (R Z3984 u27 27) u91 91)
  have u33 := (R (R Z4036 u27 27) u91 91)
  have u97 := (R (R Z4037 u27 27) u91 91)
  have u48 := (R (R (R Z4041 u27 27) u91 91) u112 112)
  have u50 := (R (R Z4042 u27 27) u91 91)
  have u114 := (R (R Z4043 u27 27) u91 91)
  have good : Claims4 f s2573142 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3613,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R u82 Z1000 82),(R u34 Z1800 34),Z2594⟩,⟨⟨Z302,Z3806,Z302,Z302⟩,(R u119 Z1168 119),Z1958,Z2782⟩,⟨⟨Z525,Z3930,Z525,Z525⟩,(R u82 Z1325 82),(R u34 Z2128 34),Z2995⟩,⟨⟨Z680,Z4074,Z680,Z680⟩,Z1526,(R Z2299 u61 61),Z3323⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3654,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1046 u17 17),(R u98 Z1840 98),Z2653⟩,⟨⟨Z333,Z3837,Z333,Z333⟩,Z1202,(R u48 Z2016 48),(R u127 (R u119 Z2847 119) 127)⟩,⟨⟨Z565,Z3959,Z565,Z565⟩,Z1433,Z2174,(R Z3093 u59 59)⟩,⟨⟨(R Z749 u16 16),Z4120,(R Z749 u16 16),(R Z749 u16 16)⟩,Z1550,(R u48 Z2332 48),Z3422⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3716,(R Z189 u66 66),(R Z189 u66 66)⟩,(R u18 Z1081 18),Z1882,(R Z2694 u114 114)⟩,⟨⟨(R u80 Z387 80),Z3875,(R u80 Z387 80),(R u80 Z387 80)⟩,Z1228,(R Z2058 u112 112),(R Z2911 u128 128)⟩,⟨⟨Z622,Z4022,Z622,Z622⟩,Z1464,Z2223,Z3196⟩,⟨⟨(R u80 Z820 80),Z4160,(R u80 Z820 80),(R u80 Z820 80)⟩,(R Z1632 u16 16),Z2374,Z3493⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3761,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1120 82),(R u34 Z1916 34),(R u119 Z2739 119)⟩,⟨⟨(R u65 Z450 65),Z3906,(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R Z1282 u81 81) u91 91),Z2093,(R Z2963 u125 125)⟩,⟨⟨Z652,(R (R Z4048 u27 27) u91 91),Z652,Z652⟩,Z1501,Z2257,(R u63 Z3246 63)⟩,⟨Z949,Z1763,(R u63 Z2402 63),Z3559⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3617,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R u82 Z1010 82),(R u34 Z1811 34),Z2610⟩,⟨⟨Z309,Z3816,Z309,Z309⟩,Z1184,(R Z1979 u55 55),Z2793⟩,⟨⟨Z539,Z3939,Z539,Z539⟩,(R u82 Z1334 82),(R u34 Z2137 34),Z3004⟩,⟨⟨(R Z695 u16 16),Z4078,(R Z695 u16 16),(R Z695 u16 16)⟩,Z1530,Z2309,Z3328⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3680,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1057,Z1854,Z2657⟩,⟨⟨Z340,Z3847,Z340,Z340⟩,Z1210,(R u48 Z2025 48),(R u119 Z2855 119)⟩,⟨⟨(R Z590 u16 16),Z3966,(R Z590 u16 16),(R Z590 u16 16)⟩,Z1439,(R Z2193 u59 59),Z3112⟩,⟨⟨(R u80 Z755 80),Z4127,(R u80 Z755 80),(R u80 Z755 80)⟩,(R u63 Z1562 63),Z2339,Z3451⟩⟩,⟨⟨⟨Z194,Z3724,Z194,Z194⟩,(R u18 Z1088 18),Z1892,Z2707⟩,⟨⟨(R u1 Z420 1),Z3882,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1233,Z2064,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z630,Z4030,Z630,Z630⟩,(R Z1473 u61 61),(R u48 Z2230 48),(R Z3201 u61 61)⟩,⟨⟨(R (R u80 Z829 80) u112 112),Z4164,(R (R u80 Z829 80) u112 112),(R (R u80 Z829 80) u112 112)⟩,(R (R Z1654 u95 95) u128 128),(R Z2378 u112 112),Z3500⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3773,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1130,(R u34 Z1924 34),Z2753⟩,⟨⟨Z469,Z3913,Z469,Z469⟩,(R u18 Z1290 18),Z2103,Z2968⟩,⟨⟨Z657,Z4054,Z657,Z657⟩,Z1506,Z2269,(R u63 (R u48 Z3267 48) 63)⟩,⟨(R (R Z969 u81 81) u91 91),Z1777,(R u48 (R Z2458 u16 16) 48),Z3582⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3632,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1023,(R u98 Z1826 98),(R (R Z2620 u55 55) u59 59)⟩,⟨⟨Z317,Z3827,Z317,Z317⟩,Z1191,(R u119 Z1987 119),(R Z2801 u114 114)⟩,⟨⟨Z547,Z3945,Z547,Z547⟩,Z1407,(R u98 Z2151 98),(R Z3016 u114 114)⟩,⟨⟨(R u80 Z709 80),Z4109,(R u80 Z709 80),(R u80 Z709 80)⟩,Z1536,(R Z2324 u111 111),Z3341⟩⟩,⟨⟨⟨Z159,Z3686,Z159,Z159⟩,Z1069,Z1867,(R Z2671 u50 50)⟩,⟨⟨Z346,Z3858,Z346,Z346⟩,Z1216,(R u48 Z2031 48),Z2875⟩,⟨⟨(R u80 Z602 80),Z3975,(R u80 Z602 80),(R u80 Z602 80)⟩,(R Z1443 u91 91),Z2200,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R u80 Z805 80),Z4131,(R u80 Z805 80),(R u80 Z805 80)⟩,(R u63 Z1573 63),(R u48 Z2344 48),Z3462⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3738,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z1095 18),(R Z1900 u97 97),(R (R Z2724 u55 55) u61 61)⟩,⟨⟨(R u1 Z426 1),Z3886,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1242,Z2074,Z2946⟩,⟨⟨Z634,(R (R Z4035 u27 27) u91 91),Z634,Z634⟩,Z1490,Z2239,Z3223⟩,⟨(R u82 Z907 82),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u63 (R u48 Z2388 48) 63),Z3536⟩⟩,⟨⟨⟨Z249,Z3787,Z249,Z249⟩,(R Z1151 u55 55),(R u98 Z1938 98),Z2761⟩,⟨⟨(R Z510 u66 66),Z3917,(R Z510 u66 66),(R Z510 u66 66)⟩,(R u18 Z1302 18),(R Z2112 u97 97),Z2977⟩,⟨⟨Z663,Z4061,Z663,Z663⟩,Z1513,(R Z2274 u112 112),(R u63 Z3271 63)⟩,⟨(R u18 Z973 18),Z1789,Z2488,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3639,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1038,(R u98 Z1836 98),(R u119 Z2633 119)⟩,⟨⟨Z328,Z3831,Z328,Z328⟩,Z1198,(R u119 Z2003 119),(R u127 (R u119 Z2840 119) 127)⟩,⟨⟨(R Z561 u91 91),Z3951,(R Z561 u91 91),(R Z561 u91 91)⟩,Z1413,(R u98 Z2160 98),Z3086⟩,⟨⟨Z735,Z4113,Z735,Z735⟩,Z1545,(R (R Z2328 u111 111) u125 125),Z3385⟩⟩,⟨⟨⟨Z176,Z3697,Z176,Z176⟩,(R Z1074 u81 81),(R Z1875 u33 33),Z2682⟩,⟨⟨Z354,Z3866,Z354,Z354⟩,Z1224,Z2043,(R Z2883 u55 55)⟩,⟨⟨Z611,Z3980,Z611,Z611⟩,Z1452,(R (R Z2219 u111 111) u123 123),(R Z3123 u128 128)⟩,⟨⟨(R u80 Z811 80),Z4155,(R u80 Z811 80),(R u80 Z811 80)⟩,Z1628,Z2362,Z3467⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3756,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z1109 82),Z1905,(R u119 Z2730 119)⟩,⟨⟨(R u65 Z443 65),Z3900,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R Z1259 u17 17) u27 27),(R Z2086 u33 33),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z643,(R (R Z4044 u27 27) u91 91),Z643,Z643⟩,(R (R Z1497 u95 95) u125 125),Z2243,(R (R Z3227 u125 125) u128 128)⟩,⟨Z924,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u63 Z2396 63),Z3543⟩⟩,⟨⟨⟨(R Z294 u66 66),Z3800,(R Z294 u66 66),(R Z294 u66 66)⟩,(R Z1155 u55 55),(R u98 Z1948 98),(R Z2776 u50 50)⟩,⟨⟨Z516,(R (R Z3923 u27 27) u91 91),Z516,Z516⟩,(R u82 Z1316 82),Z2117,(R Z2990 u50 50)⟩,⟨⟨Z667,Z4067,Z667,Z667⟩,Z1519,Z2283,Z3317⟩,⟨(R u18 Z985 18),(R Z1794 u97 97),Z2525,Z3601⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3614,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1007 82),(R u34 Z1801 34),Z2597⟩,⟨⟨Z304,Z3808,Z304,Z304⟩,(R u119 Z1171 119),Z1959,Z2787⟩,⟨⟨Z530,Z3934,Z530,Z530⟩,(R u82 Z1329 82),(R u34 Z2131 34),Z2997⟩,⟨⟨Z691,Z4075,Z691,Z691⟩,Z1527,(R Z2300 u61 61),Z3324⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3661,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1048 u17 17),(R u98 Z1841 98),Z2654⟩,⟨⟨Z334,Z3839,Z334,Z334⟩,Z1203,(R u48 Z2019 48),(R u127 (R u119 Z2849 119) 127)⟩,⟨⟨Z574,Z3960,Z574,Z574⟩,Z1436,Z2179,(R Z3094 u59 59)⟩,⟨⟨Z750,Z4121,Z750,Z750⟩,Z1551,(R u48 Z2333 48),Z3424⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3719,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u18 Z1082 18),Z1886,(R Z2696 u114 114)⟩,⟨⟨Z402,Z3878,Z402,Z402⟩,Z1230,(R Z2059 u112 112),Z2912⟩,⟨⟨Z625,Z4024,Z625,Z625⟩,(R Z1469 u61 61),(R u48 Z2224 48),(R Z3198 u61 61)⟩,⟨⟨(R (R u80 Z825 80) u112 112),Z4161,(R (R u80 Z825 80) u112 112),(R (R u80 Z825 80) u112 112)⟩,(R u80 Z1644 80),Z2375,Z3495⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3762,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1121 82),(R u34 Z1917 34),(R u119 Z2742 119)⟩,⟨⟨(R u65 Z452 65),Z3907,(R u65 Z452 65),(R u65 Z452 65)⟩,(R (R Z1285 u81 81) u91 91),Z2096,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z653,(R (R Z4049 u27 27) u91 91),Z653,Z653⟩,Z1502,Z2258,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63)⟩,⟨(R (R Z964 u81 81) u91 91),Z1764,(R u48 Z2446 48),Z3560⟩⟩⟩,⟨⟨⟨⟨Z88,Z3618,Z88,Z88⟩,(R u82 Z1011 82),(R u34 Z1813 34),(R (R Z2615 u55 55) u59 59)⟩,⟨⟨Z310,Z3817,Z310,Z310⟩,Z1185,(R Z1982 u55 55),Z2794⟩,⟨⟨Z542,Z3940,Z542,Z542⟩,Z1337,Z2140,Z3010⟩,⟨⟨(R u80 Z699 80),Z4103,(R u80 Z699 80),(R u80 Z699 80)⟩,Z1533,Z2311,Z3335⟩⟩,⟨⟨⟨Z139,Z3682,Z139,Z139⟩,Z1058,Z1855,Z2664⟩,⟨⟨Z341,Z3848,Z341,Z341⟩,Z1211,(R u48 Z2026 48),Z2859⟩,⟨⟨(R Z591 u16 16),Z3969,(R Z591 u16 16),(R Z591 u16 16)⟩,Z1440,(R Z2195 u59 59),Z3113⟩,⟨⟨Z761,Z4128,Z761,Z761⟩,(R u63 Z1563 63),(R u48 Z2341 48),Z3456⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3726,(R u1 Z199 1),(R u1 Z199 1)⟩,(R u18 Z1089 18),Z1893,Z2710⟩,⟨⟨(R u1 Z421 1),Z3883,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1234,Z2065,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z631,Z4032,Z631,Z631⟩,Z1478,Z2233,Z3220⟩,⟨⟨(R u18 Z894 18),Z4167,(R u18 Z894 18),(R u18 Z894 18)⟩,(R u34 Z1719 34),(R Z2379 u112 112),Z3517⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3774,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1132,(R u98 Z1932 98),Z2755⟩,⟨⟨Z471,Z3914,Z471,Z471⟩,(R u18 Z1293 18),Z2106,Z2969⟩,⟨⟨Z658,Z4055,Z658,Z658⟩,Z1507,(R Z2270 u112 112),(R u63 Z3268 63)⟩,⟨Z970,Z1779,(R u48 (R Z2459 u16 16) 48),Z3586⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3633,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1025,(R u98 Z1827 98),(R u119 Z2621 119)⟩,⟨⟨Z318,Z3828,Z318,Z318⟩,Z1192,Z1988,(R Z2802 u114 114)⟩,⟨⟨Z551,Z3946,Z551,Z551⟩,Z1410,(R u98 Z2154 98),(R Z3017 u114 114)⟩,⟨⟨(R u80 Z713 80),Z4110,(R u80 Z713 80),(R u80 Z713 80)⟩,Z1539,(R (R Z2325 u111 111) u125 125),Z3352⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3688,(R Z165 u2 2),(R Z165 u2 2)⟩,(R Z1070 u81 81),Z1868,(R Z2673 u50 50)⟩,⟨⟨Z349,Z3860,Z349,Z349⟩,Z1217,Z2034,Z2878⟩,⟨⟨(R u80 Z604 80),Z3976,(R u80 Z604 80),(R u80 Z604 80)⟩,(R Z1444 u91 91),Z2211,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨(R u80 Z806 80),Z4132,(R u80 Z806 80),(R u80 Z806 80)⟩,(R Z1574 u27 27),(R u48 Z2345 48),Z3463⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3739,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1103 82),(R Z1901 u97 97),(R (R Z2726 u55 55) u61 61)⟩,⟨⟨(R u65 Z437 65),Z3895,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1245,Z2076,Z2947⟩,⟨⟨Z637,(R (R Z4038 u27 27) u91 91),Z637,Z637⟩,(R Z1494 u95 95),(R u48 Z2240 48),(R (R Z3224 u125 125) u128 128)⟩,⟨(R u82 Z910 82),(R u98 Z1735 98),(R u63 (R u48 Z2390 48) 63),Z3538⟩⟩,⟨⟨⟨Z261,Z3789,Z261,Z261⟩,(R Z1152 u55 55),(R u98 Z1942 98),Z2762⟩,⟨⟨(R Z511 u66 66),Z3918,(R Z511 u66 66),(R Z511 u66 66)⟩,(R u18 Z1303 18),(R Z2114 u97 97),Z2978⟩,⟨⟨Z664,Z4062,Z664,Z664⟩,Z1514,(R Z2275 u112 112),(R u63 (R u48 Z3272 48) 63)⟩,⟨(R u18 Z974 18),Z1790,Z2499,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3641,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1039,(R u98 Z1837 98),(R Z2644 u123 123)⟩,⟨⟨Z330,Z3832,Z330,Z330⟩,Z1199,(R Z2006 u111 111),(R u127 (R u119 Z2841 119) 127)⟩,⟨⟨(R Z562 u91 91),Z3955,(R Z562 u91 91),(R Z562 u91 91)⟩,Z1414,(R u98 Z2161 98),Z3087⟩,⟨⟨(R Z746 u16 16),Z4114,(R Z746 u16 16),(R Z746 u16 16)⟩,Z1546,Z2329,Z3392⟩⟩,⟨⟨⟨Z185,Z3703,Z185,Z185⟩,(R Z1075 u81 81),(R Z1877 u33 33),Z2690⟩,⟨⟨(R Z377 u16 16),Z3868,(R Z377 u16 16),(R Z377 u16 16)⟩,Z1225,Z2044,(R Z2884 u55 55)⟩,⟨⟨Z615,(R (R Z4017 u27 27) u91 91),Z615,Z615⟩,Z1453,(R Z2220 u123 123),Z3177⟩,⟨⟨(R u80 Z814 80),Z4156,(R u80 Z814 80),(R u80 Z814 80)⟩,(R Z1629 u16 16),Z2363,Z3488⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3758,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z1113 82),(R u34 Z1906 34),Z2733⟩,⟨⟨(R u65 Z446 65),(R (R Z3901 u27 27) u91 91),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1267,(R Z2088 u33 33),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z647,(R (R Z4045 u27 27) u91 91),Z647,Z647⟩,(R Z1498 u125 125),Z2247,(R Z3228 u125 125)⟩,⟨Z936,Z1746,(R u63 Z2398 63),Z3545⟩⟩,⟨⟨⟨(R Z295 u66 66),Z3801,(R Z295 u66 66),(R Z295 u66 66)⟩,Z1158,(R u98 Z1949 98),(R Z2778 u50 50)⟩,⟨⟨Z517,Z3925,Z517,Z517⟩,(R u82 Z1319 82),(R u34 Z2119 34),(R Z2991 u50 50)⟩,⟨⟨Z668,Z4068,Z668,Z668⟩,Z1520,Z2285,Z3318⟩,⟨(R u18 Z986 18),(R Z1795 u97 97),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3602⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3615,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1008 82),(R u34 Z1802 34),Z2598⟩,⟨⟨Z307,Z3810,Z307,Z307⟩,(R Z1176 u95 95),Z1962,Z2788⟩,⟨⟨(R Z533 u27 27),Z3935,(R Z533 u27 27),(R Z533 u27 27)⟩,(R u82 Z1331 82),(R u34 Z2132 34),Z2998⟩,⟨⟨(R Z693 u16 16),Z4076,(R Z693 u16 16),(R Z693 u16 16)⟩,Z1528,(R Z2302 u61 61),Z3325⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3665,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1051,Z1850,Z2655⟩,⟨⟨Z335,Z3840,Z335,Z335⟩,Z1205,(R u48 Z2020 48),(R u127 (R u119 Z2850 119) 127)⟩,⟨⟨Z585,Z3963,Z585,Z585⟩,Z1437,Z2185,(R Z3096 u59 59)⟩,⟨⟨(R u80 Z751 80),Z4122,(R u80 Z751 80),(R u80 Z751 80)⟩,Z1552,Z2335,Z3439⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3721,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u18 Z1083 18),Z1887,(R Z2697 u114 114)⟩,⟨⟨Z406,Z3880,Z406,Z406⟩,Z1231,(R Z2061 u112 112),Z2922⟩,⟨⟨Z627,Z4028,Z627,Z627⟩,(R Z1470 u61 61),(R u48 Z2228 48),(R Z3199 u61 61)⟩,⟨⟨(R (R u80 Z826 80) u112 112),Z4162,(R (R u80 Z826 80) u112 112),(R (R u80 Z826 80) u112 112)⟩,(R u80 Z1646 80),(R Z2376 u112 112),Z3496⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3763,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1126,(R u34 Z1918 34),Z2745⟩,⟨⟨Z455,Z3908,Z455,Z455⟩,(R Z1286 u81 81),Z2097,Z2965⟩,⟨⟨Z654,Z4050,Z654,Z654⟩,Z1503,Z2259,(R u63 Z3265 63)⟩,⟨(R (R Z965 u81 81) u91 91),Z1765,(R u48 Z2456 48),Z3561⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3619,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u82 Z1012 82),(R u34 Z1814 34),(R (R Z2616 u55 55) u59 59)⟩,⟨⟨Z314,Z3823,Z314,Z314⟩,Z1187,(R Z1983 u55 55),Z2799⟩,⟨⟨Z543,Z3943,Z543,Z543⟩,Z1394,(R u98 Z2145 98),(R Z3013 u114 114)⟩,⟨⟨(R u80 Z701 80),Z4104,(R u80 Z701 80),(R u80 Z701 80)⟩,Z1534,Z2320,Z3337⟩⟩,⟨⟨⟨Z146,Z3683,Z146,Z146⟩,Z1063,Z1860,Z2665⟩,⟨⟨Z343,Z3849,Z343,Z343⟩,Z1213,(R u48 Z2028 48),Z2871⟩,⟨⟨(R u80 Z597 80),Z3970,(R u80 Z597 80),(R u80 Z597 80)⟩,(R Z1441 u91 91),(R Z2196 u59 59),Z3117⟩,⟨⟨(R (R Z776 u95 95) u111 111),Z4129,(R (R Z776 u95 95) u111 111),(R (R Z776 u95 95) u111 111)⟩,(R u63 Z1568 63),(R u48 Z2342 48),Z3458⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3733,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z1093 18),Z1894,(R (R Z2721 u55 55) u61 61)⟩,⟨⟨(R u1 Z423 1),Z3884,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1235,Z2067,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z632,Z4033,Z632,Z632⟩,Z1479,(R u48 Z2235 48),Z3221⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u34 Z1720 34),(R Z2381 u112 112),Z3524⟩⟩,⟨⟨⟨Z244,Z3784,Z244,Z244⟩,Z1135,(R u98 Z1936 98),Z2756⟩,⟨⟨Z472,Z3915,Z472,Z472⟩,(R u18 Z1297 18),Z2109,Z2971⟩,⟨⟨Z659,Z4059,Z659,Z659⟩,Z1509,(R Z2271 u112 112),(R u63 Z3269 63)⟩,⟨(R u18 Z971 18),Z1780,(R u48 (R Z2460 u16 16) 48),Z3589⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3635,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1027,(R u98 Z1828 98),Z2623⟩,⟨⟨Z320,Z3829,Z320,Z320⟩,Z1196,Z1997,(R u127 (R u119 Z2834 119) 127)⟩,⟨⟨Z556,Z3949,Z556,Z556⟩,Z1411,(R u98 Z2157 98),Z3071⟩,⟨⟨Z722,Z4111,Z722,Z722⟩,Z1541,(R (R Z2326 u111 111) u125 125),Z3357⟩⟩,⟨⟨⟨Z173,Z3689,Z173,Z173⟩,(R Z1071 u81 81),Z1872,Z2678⟩,⟨⟨Z352,Z3861,Z352,Z352⟩,Z1222,Z2040,(R Z2880 u55 55)⟩,⟨⟨(R u80 Z609 80),Z3977,(R u80 Z609 80),(R u80 Z609 80)⟩,(R Z1445 u91 91),(R (R Z2217 u111 111) u123 123),(R Z3121 u123 123)⟩,⟨⟨(R u80 Z808 80),Z4153,(R u80 Z808 80),(R u80 Z808 80)⟩,Z1606,Z2354,Z3464⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3741,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1107 82),(R Z1903 u97 97),(R u119 Z2727 119)⟩,⟨⟨(R u65 Z440 65),Z3896,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1254,Z2077,Z2948⟩,⟨⟨Z638,(R (R Z4039 u27 27) u91 91),Z638,Z638⟩,(R (R Z1495 u95 95) u125 125),(R u48 Z2241 48),(R (R Z3225 u125 125) u128 128)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1736 98),(R u63 (R u48 Z2392 48) 63),Z3540⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3793,(R Z272 u2 2),(R Z272 u2 2)⟩,(R Z1153 u55 55),(R u98 Z1943 98),Z2767⟩,⟨⟨Z512,Z3919,Z512,Z512⟩,(R u18 Z1306 18),(R Z2115 u97 97),Z2981⟩,⟨⟨Z665,Z4063,Z665,Z665⟩,Z1515,Z2276,(R u63 Z3273 63)⟩,⟨(R u18 Z981 18),Z1792,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3644,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1043,(R u98 Z1838 98),Z2647⟩,⟨⟨Z331,Z3833,Z331,Z331⟩,Z1200,Z2011,(R u127 (R u119 Z2843 119) 127)⟩,⟨⟨(R Z563 u91 91),Z3956,(R Z563 u91 91),(R Z563 u91 91)⟩,(R Z1415 u27 27),(R u98 Z2163 98),Z3091⟩,⟨⟨(R Z747 u16 16),Z4118,(R Z747 u16 16),(R Z747 u16 16)⟩,Z1547,(R u48 Z2330 48),Z3397⟩⟩,⟨⟨⟨Z186,Z3706,Z186,Z186⟩,Z1076,Z1880,Z2691⟩,⟨⟨(R Z378 u16 16),Z3873,(R Z378 u16 16),(R Z378 u16 16)⟩,Z1226,Z2053,(R u119 Z2889 119)⟩,⟨⟨Z618,Z4018,Z618,Z618⟩,Z1455,(R (R Z2221 u111 111) u123 123),Z3194⟩,⟨⟨(R u80 Z815 80),Z4157,(R u80 Z815 80),(R u80 Z815 80)⟩,(R Z1630 u16 16),Z2364,Z3489⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3759,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z1115 82),(R u34 Z1910 34),Z2736⟩,⟨⟨(R u65 Z447 65),Z3902,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1268,(R Z2089 u33 33),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z648,(R (R Z4046 u27 27) u91 91),Z648,Z648⟩,(R (R Z1499 u95 95) u125 125),Z2252,(R u63 Z3235 63)⟩,⟨(R (R Z938 u17 17) u27 27),Z1751,(R u63 Z2399 63),Z3546⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3803,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u119 Z1159 119),(R u98 Z1950 98),(R Z2779 u50 50)⟩,⟨⟨Z519,Z3928,Z519,Z519⟩,(R u82 Z1322 82),(R u34 Z2122 34),Z2992⟩,⟨⟨Z669,Z4069,Z669,Z669⟩,Z1521,Z2294,Z3319⟩,⟨(R u82 Z997 82),(R Z1796 u97 97),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3603⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3616,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1009 82),(R u34 Z1810 34),Z2604⟩,⟨⟨Z308,Z3813,Z308,Z308⟩,Z1182,Z1965,Z2789⟩,⟨⟨(R Z536 u27 27),Z3936,(R Z536 u27 27),(R Z536 u27 27)⟩,(R u82 Z1332 82),(R u34 Z2134 34),Z3003⟩,⟨⟨(R Z694 u16 16),Z4077,(R Z694 u16 16),(R Z694 u16 16)⟩,Z1529,Z2307,Z3327⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3670,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1052,Z1852,Z2656⟩,⟨⟨Z336,Z3842,Z336,Z336⟩,Z1208,Z2021,(R u127 (R u119 Z2852 119) 127)⟩,⟨⟨(R Z588 u16 16),(R (R Z3964 u27 27) u91 91),(R Z588 u16 16),(R Z588 u16 16)⟩,Z1438,(R Z2191 u59 59),Z3111⟩,⟨⟨(R u80 Z752 80),Z4123,(R u80 Z752 80),(R u80 Z752 80)⟩,(R u63 Z1557 63),Z2337,Z3445⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3722,(R Z193 u66 66),(R Z193 u66 66)⟩,(R u18 Z1087 18),Z1888,Z2700⟩,⟨⟨(R u1 Z417 1),Z3881,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1232,(R Z2062 u112 112),Z2932⟩,⟨⟨Z628,Z4029,Z628,Z628⟩,(R Z1471 u61 61),(R u48 Z2229 48),(R Z3200 u61 61)⟩,⟨⟨(R (R u80 Z827 80) u112 112),Z4163,(R (R u80 Z827 80) u112 112),(R (R u80 Z827 80) u112 112)⟩,(R u80 Z1649 80),(R Z2377 u112 112),Z3498⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3764,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1129,(R u34 Z1922 34),(R Z2751 u125 125)⟩,⟨⟨Z460,Z3912,Z460,Z460⟩,Z1288,Z2102,Z2966⟩,⟨⟨Z656,Z4053,Z656,Z656⟩,Z1504,Z2265,(R u63 Z3266 63)⟩,⟨(R (R Z967 u81 81) u91 91),(R Z1770 u33 33),(R u48 (R Z2457 u16 16) 48),Z3564⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3620,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1021,Z1824,(R (R Z2619 u55 55) u59 59)⟩,⟨⟨Z315,Z3826,Z315,Z315⟩,Z1190,(R Z1984 u55 55),(R Z2800 u114 114)⟩,⟨⟨Z545,(R (R Z3944 u27 27) u91 91),Z545,Z545⟩,Z1406,(R u98 Z2148 98),(R Z3015 u114 114)⟩,⟨⟨Z704,Z4108,Z704,Z704⟩,Z1535,(R (R Z2323 u111 111) u125 125),Z3339⟩⟩,⟨⟨⟨Z158,Z3684,Z158,Z158⟩,Z1064,Z1866,(R Z2670 u50 50)⟩,⟨⟨Z344,Z3854,Z344,Z344⟩,Z1214,(R u48 Z2029 48),Z2872⟩,⟨⟨(R u80 Z598 80),Z3971,(R u80 Z598 80),(R u80 Z598 80)⟩,(R Z1442 u91 91),Z2198,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R u80 Z804 80),Z4130,(R u80 Z804 80),(R u80 Z804 80)⟩,(R u63 Z1569 63),(R u48 Z2343 48),Z3460⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3735,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z1094 18),Z1898,(R (R Z2722 u55 55) u61 61)⟩,⟨⟨(R u1 Z424 1),Z3885,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1241,Z2068,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z633,(R (R Z4034 u27 27) u91 91),Z633,Z633⟩,Z1481,(R u48 Z2236 48),Z3222⟩,⟨(R u82 Z906 82),(R u34 Z1723 34),(R u63 (R u48 Z2385 48) 63),Z3525⟩⟩,⟨⟨⟨Z247,Z3786,Z247,Z247⟩,Z1141,(R u98 Z1937 98),Z2757⟩,⟨⟨(R Z507 u66 66),Z3916,(R Z507 u66 66),(R Z507 u66 66)⟩,(R u18 Z1299 18),(R Z2111 u97 97),Z2972⟩,⟨⟨Z660,Z4060,Z660,Z660⟩,Z1510,(R Z2272 u112 112),(R u63 (R u48 Z3270 48) 63)⟩,⟨(R u18 Z972 18),Z1781,(R u48 (R Z2461 u16 16) 48),Z3591⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3637,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1032,(R u98 Z1829 98),(R u119 Z2632 119)⟩,⟨⟨Z323,Z3830,Z323,Z323⟩,Z1197,(R u119 Z2000 119),(R u127 (R u119 Z2837 119) 127)⟩,⟨⟨(R Z559 u91 91),Z3950,(R Z559 u91 91),(R Z559 u91 91)⟩,Z1412,(R u98 Z2158 98),Z3085⟩,⟨⟨Z724,Z4112,Z724,Z724⟩,Z1542,(R Z2327 u125 125),Z3380⟩⟩,⟨⟨⟨Z175,Z3692,Z175,Z175⟩,(R Z1072 u81 81),(R Z1874 u33 33),Z2681⟩,⟨⟨Z353,Z3864,Z353,Z353⟩,Z1223,Z2041,(R Z2881 u55 55)⟩,⟨⟨(R u80 Z610 80),Z3979,(R u80 Z610 80),(R u80 Z610 80)⟩,Z1447,(R Z2218 u111 111),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨(R u80 Z809 80),Z4154,(R u80 Z809 80),(R u80 Z809 80)⟩,Z1617,Z2361,Z3465⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3745,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1108 82),(R Z1904 u97 97),(R u119 Z2729 119)⟩,⟨⟨(R u65 Z441 65),Z3897,(R u65 Z441 65),(R u65 Z441 65)⟩,(R (R Z1256 u17 17) u27 27),Z2080,Z2958⟩,⟨⟨Z639,(R (R Z4040 u27 27) u91 91),Z639,Z639⟩,(R (R Z1496 u95 95) u125 125),(R u48 Z2242 48),(R (R Z3226 u125 125) u128 128)⟩,⟨Z917,(R u98 Z1739 98),(R u63 Z2394 63),Z3542⟩⟩,⟨⟨⟨Z288,Z3799,Z288,Z288⟩,(R Z1154 u55 55),(R u98 Z1944 98),Z2768⟩,⟨⟨Z513,Z3922,Z513,Z513⟩,Z1311,(R Z2116 u97 97),(R Z2989 u50 50)⟩,⟨⟨Z666,Z4064,Z666,Z666⟩,Z1516,Z2281,(R u63 (R u48 Z3274 48) 63)⟩,⟨(R u18 Z983 18),(R Z1793 u97 97),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z3649,(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z1044 u17 17),(R u98 Z1839 98),Z2652⟩,⟨⟨Z332,Z3835,Z332,Z332⟩,Z1201,(R u48 Z2013 48),(R u127 (R u119 Z2846 119) 127)⟩,⟨⟨(R Z564 u91 91),Z3957,(R Z564 u91 91),(R Z564 u91 91)⟩,Z1432,Z2170,(R Z3092 u59 59)⟩,⟨⟨(R Z748 u16 16),Z4119,(R Z748 u16 16),(R Z748 u16 16)⟩,Z1549,(R u48 Z2331 48),Z3399⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3708,(R Z188 u66 66),(R Z188 u66 66)⟩,(R u18 Z1077 18),Z1881,Z2693⟩,⟨⟨(R u80 Z384 80),Z3874,(R u80 Z384 80),(R u80 Z384 80)⟩,Z1227,Z2056,(R u119 Z2892 119)⟩,⟨⟨Z621,Z4019,Z621,Z621⟩,Z1459,(R (R Z2222 u111 111) u123 123),Z3195⟩,⟨⟨(R u80 Z817 80),Z4158,(R u80 Z817 80),(R u80 Z817 80)⟩,(R Z1631 u16 16),Z2365,Z3491⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3760,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1119 82),(R u34 Z1911 34),(R u119 Z2738 119)⟩,⟨⟨(R u65 Z449 65),Z3903,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1280,Z2091,(R Z2962 u123 123)⟩,⟨⟨Z650,(R (R Z4047 u27 27) u91 91),Z650,Z650⟩,Z1500,Z2253,(R u63 Z3236 63)⟩,⟨(R (R Z941 u17 17) u27 27),Z1754,(R u63 Z2401 63),Z3553⟩⟩,⟨⟨⟨Z300,Z3805,Z300,Z300⟩,Z1167,Z1955,Z2781⟩,⟨⟨Z521,Z3929,Z521,Z521⟩,(R u82 Z1323 82),(R u34 Z2125 34),Z2994⟩,⟨⟨Z671,Z4073,Z671,Z671⟩,Z1525,(R Z2297 u61 61),Z3321⟩,⟨(R u82 Z998 82),Z1799,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3610⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
