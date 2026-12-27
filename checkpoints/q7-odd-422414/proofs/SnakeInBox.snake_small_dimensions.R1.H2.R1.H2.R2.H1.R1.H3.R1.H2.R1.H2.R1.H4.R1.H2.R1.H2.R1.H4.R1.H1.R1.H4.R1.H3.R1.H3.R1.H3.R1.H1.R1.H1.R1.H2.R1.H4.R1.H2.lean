import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2520897 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 12550774955) (lf 14832836821) (lf 3547567)) (node (lf 6420178585566483398790) (lf 1466419) (lf 53332555800657) (lf 123154966773776)) (node (lf 6789122479188201341064) (lf 1414163272302936090) (lf 16980484269) (lf 15435874339)) (node (lf 123705863954577) (lf 14430036103) (lf 139104664527069) (lf 138553498501216))) (node (node (lf 10134610055) (lf 11879686285) (lf 972895731106496662) (lf 3440993)) (node (lf 1812111379) (lf 16443154611) (lf 827491) (lf 15369175064)) (node (lf 10671579275) (lf 68723839311925) (lf 132507057856721) (lf 136351119769646)) (node (lf 1859747) (lf 6241787981) (lf 3482023) (lf 1859747))) (node (node (lf 2885902347) (lf 96768768688294) (lf 136904298930389) (lf 3482023)) (node (lf 1237015) (lf 12416639155) (lf 128108608413863) (lf 1875996)) (node (lf 88521357615247) (lf 35738222010417) (lf 8389566517) (lf 123157785346106)) (node (lf 88859811084653856798556166) (lf 53331750363153) (lf 3490079) (lf 88859811084653856798556166))) (node (node (lf 87420906365067) (lf 106114751783081) (lf 1810525) (lf 3391869)) (node (lf 100615985504407) (lf 94300641436780481642561560) (lf 8855486620552901755048) (lf 126454441230366)) (node (lf 53328528793617) (lf 811075) (lf 66528306077785) (lf 15435874371)) (node (lf 12416524455) (lf 132505178546321) (lf 3522871) (lf 12416524455)))) (node (node (node (lf 1204363) (lf 12550758539) (lf 14832803989) (lf 3293509)) (node (lf 82209907429036952849072136) (lf 102816619602099) (lf 1585320401054597152) (lf 136349106503696)) (node (lf 7969822190145161576584) (lf 103366643826858) (lf 925799) (lf 16643981347)) (node (lf 123708011454617) (lf 5436416009) (lf 139104597410012) (lf 16108003440))) (node (node (lf 13355901063) (lf 1433647) (lf 66526963769431) (lf 3162467)) (node (lf 10403094675) (lf 12685058197) (lf 1908965) (lf 138548666662936)) (node (lf 837756402512576650) (lf 68723570745373) (lf 132506990739632) (lf 12214362166)) (node (lf 1417379) (lf 14832771277) (lf 3457297) (lf 1417379))) (node (node (lf 11476787339) (lf 96218677297294) (lf 123709622395033) (lf 3506547)) (node (lf 47832447000599) (lf 828762948696850582) (lf 15503777959) (lf 16912449564)) (node (lf 87971601793166) (lf 1441187618644951072) (lf 1135043461982748884) (lf 138550948364346)) (node (lf 127005875364007) (lf 14027432081) (lf 3227941) (lf 127005875364007))) (node (node (lf 96216999387271) (lf 132504104607919) (lf 68725718556701) (lf 3539325)) (node (lf 100615985488019) (lf 106115288719513) (lf 1933538) (lf 11677319203)) (node (lf 53328528777241) (lf 1745097) (lf 1693419988130136120) (lf 123159664394326)) (node (lf 11879653513) (lf 12470386349580669698066) (lf 3391803) (lf 11879653513)))) (node (node (node (lf 1105927) (lf 3288702989) (lf 1540279456911474710) (lf 3408215)) (node (lf 114910844559501) (lf 837768498751226002) (lf 123709823844560) (lf 10939990040)) (node (lf 32437539397651) (lf 102816283967642) (lf 1974385) (lf 105564793733166)) (node (lf 1008911880453079184) (lf 15638012103) (lf 3162371) (lf 16913309820))) (node (node (lf 92919001325703) (lf 3288719375) (lf 66526963769417) (lf 3342697)) (node (lf 12013756563) (lf 31339772796967) (lf 7047274595) (lf 11677319196)) (node (lf 85837127663781805736280076) (lf 139100906021045) (lf 7852417075) (lf 15369420854)) (node (lf 1876137) (lf 14832738445) (lf 3375389) (lf 1876137))) (node (node (lf 24740957921293) (lf 35737416622097) (lf 8265118743802991411352) (lf 3408249)) (node (lf 30238650327047) (lf 35737953558553) (lf 66528037642313) (lf 100066161770526)) (node (lf 18144022470681) (lf 106115288670369) (lf 2040039) (lf 12885729344)) (node (lf 8486322021408760414342) (lf 16175079633) (lf 3309863) (lf 8486322021408760414342))) (node (node (lf 11745239183) (lf 132503030833297) (lf 15101305037) (lf 86871082516496)) (node (lf 118209782210711) (lf 136901614280857) (lf 1851562) (lf 12483584058)) (node (lf 35736342700049) (lf 1876181) (lf 16712016057) (lf 131955757547606)) (node (lf 15637749897) (lf 117661972979858) (lf 3522875) (lf 15637749897)))) (node (node (node (lf 4765048839) (lf 12684992683) (lf 14430134471) (lf 3244381)) (node (lf 7674638256168252850316) (lf 7852204085) (lf 1013430876934635680) (lf 105563317338136)) (node (lf 10404224881745549475850) (lf 68723570860085) (lf 7584161873) (lf 11677769774)) (node (lf 811043) (lf 14027399305) (lf 3326211) (lf 136355548954736))) (node (node (lf 900812294115631238) (lf 11142049619144025096206) (lf 123709622509769) (lf 3162479)) (node (lf 10182981059645284720658) (lf 1396146674501828646) (lf 15638257891) (lf 548892)) (node (lf 1288047087694594062) (lf 864795044787683500) (lf 203416228479026) (lf 138550679928886)) (node (lf 1026919682631073954) (lf 13960265870) (lf 3359007) (lf 1026919682631073954))) (node (node (lf 17043571204107) (lf 62126769446929) (lf 14765670554) (lf 3539321)) (node (lf 87421443301523) (lf 66524816023605) (lf 132506789404841) (lf 117658348077086)) (node (lf 18144022437905) (lf 106115489988768) (lf 1892535) (lf 136352327729216)) (node (lf 7046832169) (lf 123709085556881) (lf 3359031) (lf 7046832169))) (node (node (lf 96217938911367) (lf 132504104607889) (lf 139103322218709) (lf 102264245534736)) (node (lf 1253401) (lf 9150418326558640242840) (lf 16980517101) (lf 14362001443)) (node (lf 88521357598865) (lf 15503794375) (lf 1711436585663037532) (lf 15369764960)) (node (lf 32438747488267) (lf 7852433429) (lf 3440961) (lf 32438747488267))))) (node (node (node (node (lf 1138823) (lf 102816082649227) (lf 16443449557) (lf 3178821)) (node (lf 1187857) (lf 3691421747) (lf 1585320401323098192) (lf 15369109520)) (node (lf 7969714099905612644488) (lf 1414162721943142426) (lf 139104396091597) (lf 15436374118)) (node (lf 123708011454623) (lf 15503777927) (lf 139104664527037) (lf 15435874405))) (node (node (lf 11208351879) (lf 15906250925) (lf 1777753) (lf 3490145)) (node (lf 1812127763) (lf 12685090997) (lf 860261) (lf 126454038577176)) (node (lf 12550660251) (lf 68723839311917) (lf 132507057856689) (lf 138550143057966)) (node (lf 368681) (lf 7315529805) (lf 3514795) (lf 368681))) (node (node (lf 9597722763) (lf 792729753094504590) (lf 123709622493337) (lf 3359091)) (node (lf 17044108140563) (lf 100617327796375) (lf 15504007367) (lf 15435874332)) (node (lf 87421577519247) (lf 1441187618913452080) (lf 139104933028053) (lf 126456320278586)) (node (lf 100617059377319) (lf 62128917192721) (lf 3522847) (lf 100617059377319))) (node (node (lf 96216999387275) (lf 97318524493969) (lf 68725987057749) (lf 3416479)) (node (lf 118208171548823) (lf 106115288719541) (lf 9150634525732254580904) (lf 131951999451166)) (node (lf 53330676293663) (lf 630857) (lf 66528305946681) (lf 16107044931)) (node (lf 11342766217) (lf 132506252353681) (lf 3211577) (lf 11342766217)))) (node (node (node (lf 1335435) (lf 6862972516324592599178) (lf 1761367) (lf 3342661)) (node (lf 88520417992841) (lf 102816485367955) (lf 12986944727638820388896) (lf 138548129792016)) (node (lf 7969822190145161560200) (lf 103366643826842) (lf 925743) (lf 16644333688)) (node (lf 123708011454609) (lf 7047159881) (lf 139104597409980) (lf 16643981413))) (node (node (lf 13356032135) (lf 26941189349415) (lf 53332287348761) (lf 3309923)) (node (lf 14161191059) (lf 16443220149) (lf 1941733) (lf 10603446300)) (node (lf 33537319477275) (lf 106115557187765) (lf 132506990543024) (lf 117659958689846)) (node (lf 1482915) (lf 15906513101) (lf 3277077) (lf 1482915))) (node (node (lf 11476885643) (lf 1450033) (lf 136904298930329) (lf 3539315)) (node (lf 30238650327059) (lf 1515577) (lf 1044962122311188646) (lf 10603487262)) (node (lf 87971601760398) (lf 106115557171377) (lf 1135043461982748852) (lf 12885450816)) (node (lf 127005338427527) (lf 15101206729) (lf 3309861) (lf 127005338427527))) (node (node (lf 9731956871) (lf 132503030849681) (lf 68725718491165) (lf 3383707)) (node (lf 118208171532435) (lf 136902151184567) (lf 15839543466) (lf 11678277678)) (node (lf 35736342732817) (lf 1876169) (lf 1693419987324829752) (lf 14362124374)) (node (lf 15637815465) (lf 14430150867) (lf 3440955) (lf 15637815465)))) (node (node (node (lf 1543626759) (lf 7315267629) (lf 1540279456911376406) (lf 3424599)) (node (lf 114910844690577) (lf 1482805) (lf 123709823844512) (lf 95667712540696)) (node (lf 32437539397643) (lf 1548349) (lf 7584194665) (lf 11677491246)) (node (lf 1008911880453030032) (lf 13490512009) (lf 3187075) (lf 131956831289446))) (node (node (lf 92919001391241) (lf 3154468903) (lf 66526963769369) (lf 3244397)) (node (lf 14161240211) (lf 31339772796951) (lf 57731273482279) (lf 12214255644)) (node (lf 1302559) (lf 139100906021037) (lf 203417436569682) (lf 126456051843126)) (node (lf 1482925) (lf 1704134) (lf 3391773) (lf 1482925))) (node (node (lf 112711552868493) (lf 62126769446959) (lf 9150562459341049888920) (lf 3424633)) (node (lf 47830836371463) (lf 66524816023607) (lf 108807456308923179341512744) (lf 102265185058846)) (node (lf 18144022470673) (lf 869298094524989600) (lf 2040023) (lf 15369502784)) (node (lf 1384489) (lf 15101206673) (lf 3244331) (lf 1384489))) (node (node (lf 96217938911371) (lf 106114751733905) (lf 16980386013) (lf 10939924496)) (node (lf 7895918115861830975622) (lf 106115288604825) (lf 1941613) (lf 12885426211)) (node (lf 53328528744465) (lf 125358554317000) (lf 1121530463204868280) (lf 136353804124246)) (node (lf 8560118009301034123400) (lf 6241853525) (lf 3350935) (lf 8560118009301034123400)))) (node (node (node (lf 9597689991) (lf 11611234445) (lf 118211661586583) (lf 3318163)) (node (lf 7674638256168252850312) (lf 12416622771) (lf 1859683) (lf 10201096216)) (node (lf 102815008776339) (lf 33539064438813) (lf 7584161841) (lf 15369355310)) (node (lf 1368227) (lf 15638143177) (lf 3350935) (lf 138554572243056))) (node (node (lf 900812294652502150) (lf 97318524510351) (lf 136904298930391) (lf 3285391)) (node (lf 99516071190675) (lf 1396146674501828630) (lf 128108608643271) (lf 14362001436)) (node (lf 1288047087694561294) (lf 1135011022429913260) (lf 2007157) (lf 105565599039546)) (node (lf 1368103) (lf 1622158) (lf 3408159) (lf 1368103))) (node (node (lf 25840603766799) (lf 106114751783085) (lf 14765670554) (lf 3187075)) (node (lf 100615582834835) (lf 66524816023593) (lf 136905372803273) (lf 123155906297886)) (node (lf 35736342749209) (lf 106115221553312) (lf 1761463) (lf 138551351017536)) (node (lf 3825541129) (lf 132505178579089) (lf 3408183) (lf 3825541129))) (node (node (lf 10671480967) (lf 7084346957107568115856) (lf 139103322218701) (lf 105562780467216)) (node (lf 48932092846103) (lf 1531963) (lf 16175177933) (lf 14362632278)) (node (lf 106113677910169) (lf 13490512007) (lf 1711436585663037500) (lf 126458870415456)) (node (lf 10994466657705893576714) (lf 14564368595) (lf 3473729) (lf 10994466657705893576714))))) (node (node (node (node (lf 1204359) (lf 12550791339) (lf 14564368533) (lf 3227973)) (node (lf 26939175854093) (lf 3959873587) (lf 1585320401323098144) (lf 126453501706256)) (node (lf 7969822190145161576596) (lf 103916399583387) (lf 139104396091565) (lf 16107044899)) (node (lf 106113677861009) (lf 1035945575462789254) (lf 139104664395965) (lf 15436914790))) (node (node (lf 13355835527) (lf 12684992653) (lf 53332287348821) (lf 3514795)) (node (lf 5570453523) (lf 12416622741) (lf 893029) (lf 131951596797976)) (node (lf 12550627475) (lf 68723839311901) (lf 132507057660081) (lf 102266795671606)) (node (lf 10773348927599370633250) (lf 5436448781) (lf 3547567) (lf 10773348927599370633250))) (node (node (lf 10403029131) (lf 96768768688270) (lf 136903762026649) (lf 3391859)) (node (lf 30238650343447) (lf 12282388631) (lf 15504007335) (lf 16107044892)) (node (lf 720663361889681550) (lf 1441187618913452064) (lf 139104933028021) (lf 131953878499386)) (node (lf 127005338443943) (lf 15101206733) (lf 3178789) (lf 127005338443943))) (node (node (lf 9731956875) (lf 132503030849705) (lf 68725987057741) (lf 3441021)) (node (lf 100615582834823) (lf 101717107974297) (lf 9150666052578913616040) (lf 136350046027806)) (node (lf 18143888220177) (lf 11953940565911115726914) (lf 1693419988130267224) (lf 16643981379)) (node (lf 15637749927) (lf 8855446076609772716176) (lf 3277113) (lf 15637749927)))) (node (node (node (lf 1335443) (lf 3288703019) (lf 48934106587159) (lf 3162451)) (node (lf 97316511015049) (lf 102816619585683) (lf 123709890961617) (lf 10200776728)) (node (lf 1269787) (lf 103366643761306) (lf 843823) (lf 16912769148)) (node (lf 864779649745617040) (lf 14027399367) (lf 139104597278908) (lf 16644874360))) (node (node (lf 1122313) (lf 3288719403) (lf 66526426882073) (lf 3342691)) (node (lf 10403111059) (lf 9002857885867424759956) (lf 2007269) (lf 286748)) (node (lf 51129505521691) (lf 106115557187757) (lf 132506722107568) (lf 123157516910646)) (node (lf 1417385) (lf 14027432077) (lf 3522841) (lf 1417385))) (node (node (lf 765696608578928779) (lf 35737416622125) (lf 136903761928345) (lf 3252619)) (node (lf 47830836371475) (lf 35737953558581) (lf 1908841) (lf 10940039198)) (node (lf 87421510402190) (lf 106115557171361) (lf 1117027413064843444) (lf 117660629778496)) (node (lf 6715398561535624495238) (lf 16174948553) (lf 3326245) (lf 6715398561535624495238))) (node (node (lf 96217938927759) (lf 106114751766673) (lf 12839366271999003951132) (lf 83572547584016)) (node (lf 100615985488007) (lf 106115288703129) (lf 15839543466) (lf 12214255651)) (node (lf 53328528777233) (lf 1745101) (lf 16712114409) (lf 15369683030)) (node (lf 12416524425) (lf 14295916691) (lf 3473723) (lf 12416524425)))) (node (node (node (lf 2617368583) (lf 7315365933) (lf 1540278906820018198) (lf 3490135)) (node (lf 6493974569610265067656) (lf 4094107701) (lf 123709823778976) (lf 100065759117336)) (node (lf 32437673615379) (lf 35738222026781) (lf 7584194641) (lf 117659421818926)) (node (lf 319523) (lf 14564335817) (lf 3227907) (lf 136354877866086))) (node (node (lf 110511187435657) (lf 3154468879) (lf 123709622509781) (lf 3309933)) (node (lf 14161436819) (lf 31339772698647) (lf 6913024071) (lf 12482723868)) (node (lf 10551681742394114621454) (lf 139101174472885) (lf 203417436569650) (lf 131953610063926)) (node (lf 1876141) (lf 13960265870) (lf 3490077) (lf 1876141))) (node (node (lf 112161729912970) (lf 62125695688721) (lf 14832787611) (lf 3449251)) (node (lf 47832447049751) (lf 66524279136297) (lf 136905372803303) (lf 105563719991326)) (node (lf 35736342749213) (lf 106115490054320) (lf 2039991) (lf 126456722931776)) (node (lf 3825541159) (lf 16174948497) (lf 3309867) (lf 3825541159))) (node (node (lf 10671480971) (lf 132504104607913) (lf 16980353237) (lf 95667175669776)) (node (lf 7896026202252887867526) (lf 136902151184553) (lf 68726792233005) (lf 12886237248)) (node (lf 53330676293657) (lf 1630279) (lf 2072701) (lf 138552827412566)) (node (lf 1400875) (lf 5973385237) (lf 3375425) (lf 1400875)))) (node (node (node (lf 11208302727) (lf 15906218155) (lf 14430134423) (lf 3375457)) (node (lf 7674638256168252833928) (lf 12685058227) (lf 13060754226330580041762) (lf 117657945423896)) (node (lf 10671579283) (lf 68723570860077) (lf 7583965233) (lf 126455514972206)) (node (lf 1400995) (lf 14564270217) (lf 3416479) (lf 138555109113976))) (node (node (lf 1006739467) (lf 97318524477583) (lf 123709622509721) (lf 3342703)) (node (lf 117110136316053) (lf 1396146674501730326) (lf 128108608643239) (lf 15033171996)) (node (lf 1288046537603203086) (lf 1135012671898681516) (lf 8389599349) (lf 12482797626)) (node (lf 30239724216359) (lf 1712209) (lf 3440927) (lf 30239724216359))) (node (node (lf 25840603750411) (lf 97318524526737) (lf 1802394) (lf 3219847)) (node (lf 118207768879251) (lf 66524816023577) (lf 136905372803241) (lf 10604027934)) (node (lf 53328528793625) (lf 581699) (lf 136354878636214) (lf 14362001475)) (node (lf 7046897705) (lf 132506252353737) (lf 3424567) (lf 7046897705))) (node (node (lf 11745222791) (lf 8855234388183685070992) (lf 1135030266232471756) (lf 9664225296)) (node (lf 84628054252200188107210772) (lf 1414163272303001642) (lf 16175177901) (lf 15033172003)) (node (lf 123705863954585) (lf 127007083520135) (lf 1711436585662906428) (lf 131956428636256)) (node (lf 102816082665643) (lf 14832804051) (lf 3506497) (lf 102816082665643))))) (node (node (node (node (lf 1335431) (lf 11745452171) (lf 16443482325) (lf 3260741)) (node (lf 82209907429036952849072140) (lf 3691405331) (lf 1585320401323032608) (lf 131951059927056)) (node (lf 7969822186296669536392) (lf 846779546229620890) (lf 9298240007367613317292) (lf 16107462768)) (node (lf 123705863905425) (lf 5973352521) (lf 139104127525053) (lf 16107044965))) (node (node (lf 11208417415) (lf 15906349229) (lf 53332287348809) (lf 3539297)) (node (lf 10134659219) (lf 16443187381) (lf 1876195) (lf 136349643374616)) (node (lf 12550627467) (lf 68723570810909) (lf 132506990739664) (lf 105565330604086)) (node (lf 1384611) (lf 7315628109) (lf 3383707) (lf 1384611))) (node (node (lf 10403045515) (lf 96768768655502) (lf 136904298930377) (lf 3424627)) (node (lf 47830836387863) (lf 12282290327) (lf 127008828350631) (lf 16643981340)) (node (lf 87971601793174) (lf 1441187618913386528) (lf 139104664330421) (lf 136351925076026)) (node (lf 100617059360903) (lf 16174948557) (lf 3195173) (lf 100617059360903))) (node (node (lf 87420906365063) (lf 106114751783057) (lf 68725987057693) (lf 3506557)) (node (lf 118207768879239) (lf 106115288719529) (lf 15906660523) (lf 138549069316126)) (node (lf 35736342732825) (lf 1679561) (lf 1693419988130267192) (lf 16912449603)) (node (lf 12416589993) (lf 1728595) (lf 3359035) (lf 12416589993)))) (node (node (node (lf 89070240874630) (lf 7315234859) (lf 1540279456911474758) (lf 3359063)) (node (lf 97317584773263) (lf 819754100241744018) (lf 123709890961569) (lf 86871619387416)) (node (lf 32437673631771) (lf 846779546229620890) (lf 201218144911406) (lf 100067235512366)) (node (lf 1008894837821472912) (lf 14564270279) (lf 139104060407996) (lf 16912449637))) (node (node (lf 84122371432583) (lf 3288719399) (lf 66526963769429) (lf 3178857)) (node (lf 14161207443) (lf 1499191) (lf 1892455) (lf 1335324)) (node (lf 85837127663781805736280084) (lf 139101174472891) (lf 1085497268139327664) (lf 12214640694)) (node (lf 1482921) (lf 15906611405) (lf 3244315) (lf 1482921))) (node (node (lf 15944059559947) (lf 35737416622121) (lf 9150593986187843240136) (lf 3375481)) (node (lf 47832446984211) (lf 66524279136309) (lf 66528037642343) (lf 95668115193886)) (node (lf 1318945) (lf 106115557105825) (lf 1135041811574325428) (lf 123158187999296)) (node (lf 8486285992611741450374) (lf 14027399313) (lf 3211559) (lf 8486285992611741450374))) (node (node (lf 10671497359) (lf 132504104607917) (lf 15101305045) (lf 9663905808)) (node (lf 118208171532423) (lf 136902151184565) (lf 1933482) (lf 12215148598)) (node (lf 53330676293661) (lf 1876173) (lf 16712114361) (lf 126458199326806)) (node (lf 15637881001) (lf 14430134419) (lf 3506491) (lf 15637881001)))) (node (node (node (lf 2617434119) (lf 11879686315) (lf 14564384979) (lf 3539287)) (node (lf 7674566190327676371080) (lf 3825639445) (lf 123709555343520) (lf 102264782405656)) (node (lf 32437673615371) (lf 68723839311931) (lf 7584194609) (lf 123156980039726)) (node (lf 352291) (lf 15638077641) (lf 3293443) (lf 138553901154406))) (node (node (lf 110512261177481) (lf 3154436111) (lf 119311441764505) (lf 3342701)) (node (lf 1220629) (lf 30239992635415) (lf 6912794663) (lf 12885426204)) (node (lf 1288047087694594070) (lf 139101174472877) (lf 203417436438578) (lf 136351656640566)) (node (lf 1876149) (lf 1704078) (lf 3522845) (lf 1876149))) (node (node (lf 1171471) (lf 35737416605713) (lf 1802450) (lf 3506553)) (node (lf 47832446984199) (lf 66524279136281) (lf 132506789404873) (lf 10603749406)) (node (lf 53328528793629) (lf 106115490054304) (lf 1892567) (lf 131954281152576)) (node (lf 3825606697) (lf 132506252353741) (lf 3457327) (lf 3825606697))) (node (node (lf 11745222795) (lf 132503030800529) (lf 16980353229) (lf 100065222246416)) (node (lf 7896026205551422750854) (lf 136902151184537) (lf 13429734148748914294828) (lf 1335363)) (node (lf 53330676293649) (lf 14430052551) (lf 68726792364093) (lf 15033213024)) (node (lf 32438747504683) (lf 6241820693) (lf 3408193) (lf 32438747504683)))) (node (node (node (lf 13355786375) (lf 12685025453) (lf 14430036119) (lf 3408225)) (node (lf 1543675923) (lf 12148170901) (lf 126459139874978) (lf 123155503644696)) (node (lf 102815008776331) (lf 68723570860061) (lf 13577312604388730732592) (lf 131953073193006)) (node (lf 1466531) (lf 15638012041) (lf 3449251) (lf 1466531))) (node (node (lf 1812062219) (lf 96218744414351) (lf 119311441666201) (lf 3457393)) (node (lf 116560313360530) (lf 1396146124410372118) (lf 15638257863) (lf 827420)) (node (lf 88521357615255) (lf 1581121) (lf 8389566549) (lf 117660227125306)) (node (lf 30239724199943) (lf 53331750395921) (lf 3473695) (lf 30239724199943))) (node (node (lf 25840603750407) (lf 132503030849709) (lf 1720474) (lf 3375485)) (node (lf 87421443301511) (lf 94298575369917379513745432) (lf 132506789159081) (lf 15369224222)) (node (lf 35736342749201) (lf 680003) (lf 2039929) (lf 15033172035)) (node (lf 11879653543) (lf 123709085524113) (lf 3506487) (lf 11879653543))) (node (node (lf 11745353871) (lf 8855301943827363070096) (lf 1843297) (lf 117657408552976)) (node (lf 84628054252200188107210760) (lf 1414163272303001626) (lf 16980484301) (lf 15033720928)) (node (lf 106113677910161) (lf 15503909063) (lf 1711436585126035516) (lf 136354475212896)) (node (lf 11745468587) (lf 16443416787) (lf 3522881) (lf 11745468587))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x95612a82590e21 0x95433a82530cf5 0x1c74038868484a7 0xdca12ac5090a16) (w 0xe341db479f872a 0x142c38e47a18776 0x143438f471d8f26 0x16e238ec71d0a12)) (q (w 0x1e8e2fa85b98cd6 0x10cc35147a5826e 0x1ea63d183468f4f 0xeda3d5c0490101) (w 0x1ebe03887ad8792 0x1dea2ffc5a50bfd 0x17f23d3c7950f4e 0x1ec62e083490b46))) (q (q (w 0x17e43d9c6550ca5 0xd243dbc5670f6b 0x15a42d286588f73 0x10fc1b947bb8b86) (w 0x194c32a86208f7b 0x15a43e0c4890f7f 0x1f162dc861c8f87 0x179a3e3c66b0c9d)) (q (w 0x1f2630e85e78cd6 0xf0c34247cb8602 0x1f1c2ec47cd8f26 0xf241e783728f8f) (w 0x170e2d285c28f9f 0x16fa3e8c2050491 0xeea3e9c5d70c82 0xc5436247d586ea)))) (q (q (q (w 0x1b3c10286d28faf 0x1f6e06f814a8fb3 0x1f761e181730911 0x1f7e0b1815f0d01) (w 0x1f8633f837f0d09 0x138a3f1c2d30571 0xd0a3f2c3910982 0xf1c1b947e7862e)) (q (w 0x31409d47e9871a 0x179c2fa47eb82ba 0xd143f7c2fd0fdb 0x52a3f8c163062e) (w 0x13e429347f38306 0x1fde27c84e88feb 0x1fe61a387a30275 0x181a3fdc2ed0371))) (q (q (w 0x187a2d5c5ab0c76 0x125a3fec6610cc6 0x38c0a347ff87a2 0x200e071814a9003) (w 0x3a402c07f0291 0x202603988078df6 0x188a405c5a70cbd 0x203e2fe880d8c4a)) (q (w 0x9d41ad4811890e 0x20561ee84969027 0xaf42eec59f0bb9 0x20663e28486902f) (w 0x206e33086630bed 0x16ec2f4c6630bd1 0x20464088346903b 0x3a40fc70d001d))))) (q (q (q (q (w 0x1bfc00746f58dea 0x1bc6378800e8dff 0x2e61b285ab0171 0xd6c2d5c21f0675) (w 0xf2c1b9482186ae 0x125c23d84791047 0xdfc1d948258926 0x208e2388822904f)) (q (w 0xdcc23d83c50929 0x20a641284490886 0x20ae23d847906e5 0xcdc2c7822306b1) (w 0x1fee17987fa905b 0x1ef2417c47708b9 0x203c1a347bd886e 0x175e2d085d69063))) (q (q (w 0x1762419c3c506e5 0x1ed42b448358cd6 0x20e641a85f4906f 0xaf441dc5a30bbd) (w 0x12b42c4483d8b82 0x1954309483f8956 0x104c420c5bd0c27 0x183e335860e9087)) (q (w 0x17742de48458c9e 0x212605680f6908f 0x402377c6ef001d 0xd62425c2e901c2) (w 0x1dca426c33704b6 0x213e3a6872b05a6 0xafa428c47706e5 0x10a439b4853850a)))) (q (q (q (w 0x187242ac72d0e56 0x198c33048578c1e 0x17062d185c090b3 0x1cb43a782d30efd) (w 0x178c32e85c690b7 0x188c243485d834a 0x9840dc45a38b46 0x1db437d87150656)) (q (w 0x522311c21f0e7e 0x91242fc11f00ea 0x1bec0dc486180fe 0x180c1b246fb8eda) (w 0x6740cf830890c7 0x12ac256858a90cb 0x219643287fb10cf 0x1c363c8870d0371))) (q (q (w 0x21a6285850d09a5 0x166e0d2859b0b99 0xa5e1b282970c16 0x173610180770491) (w 0x46c435c0d9028d 0x21be197830a90db 0x532438c32f0619 0x81412048738246)) (q (w 0x21de10284ee90eb 0xd5243cc07f0299 0x17a42ed487b84d2 0xafc43fc2ff10fb) (w 0x220e14282fe9103 0x3a4442c11d028d 0x222608e800e910f 0x222e3b884d50edd)))))) (q (q (q (q (q (w 0x223603f83c5076d 0x223e19b826f06b1 0xaa4448c409017d 0x2256421813a9127) (w 0x224a44bc3c50765 0x42424980a7814e 0x2a405f48938216 0x224c0a384050552)) (q (w 0x6241ab80e11096 0xc54364440585d2 0xc54361484b862e 0xc9439148938e86) (w 0x1ec409d48998d62 0x226e375800e8f63 0x14b244ec0a91121 0x66c0e747e98fd2))) (q (q (w 0x14a41cb84e2839f 0x43c361489f8a56 0xc22450c7430dc2 0x14b2451c32b0512) (w 0x18fa452c3950736 0x10a439045a18b42 0x89c277463f8e2a 0xeac28348a78432)) (q (w 0xdb41f248a98956 0xe0c1dc48ab86d2 0x6b40d982f8915b 0x191e32a8646915f) (w 0x19ac32146558bd6 0x22c629e857c8cd7 0x17dc2cec59d0cc2 0xd12459c3450cc3)))) (q (q (q (w 0x22de2be88b59036 0x190a45cc3ef08bd 0xe041dd480b9016 0x122e3df848a9177) (w 0x199245ec2a30675 0x167e329857d0b3e 0x194e14d82a30615 0x164245fc8590ca1)) (q (w 0x42e288c18cb6 0x10cc2b448c3834a 0x231e29e86e4918b 0x193a322c6630c89) (w 0x92c29548c98cd6 0x14f42a887729197 0x14d2466c7750ede 0x17d414085a70c86))) (q (q (w 0x233e1ce80388c87 0x23463ca85570ee5 0x234e2a885530edd 0x231c37348d191a2) (w 0x164c2c88000918f 0x164e1c683848b23 0x3d41dd83b70ab2 0x4840a680030012)) (q (w 0x235e29e853691ab 0x236617e887d057d 0xeda46dc11d0dfd 0x11f22c9c3bb0b26) (w 0xa1415d48dd87fa 0x17d42d385d911bf 0x176618b83450b4f 0x238616882d30d4d))))) (q (q (q (q (w 0xd52471c7ed0601 0x6b40d782750676 0x1c3c169871091cb 0x23a61e6837291cf) (w 0xfac1d783b30a0e 0x23ae22f845d0832 0x17c2476c2850605 0xb5c46245a58b4a)) (q (w 0x122e219848b0be3 0x23160d084a7093d 0x52a477c5e70cbd 0x119c2bc48f180f6) (w 0x23d602584f091e7 0x216c16b817b0d3d 0x23aa47bc77f055e 0x231427884e9043a))) (q (q (w 0x12427848eb8aae 0x23ee169834891f3 0x14d247ec4f909d5 0xac12348ff8a76) (w 0x240e10282449203 0x241629d83130b19 0x1b52483c4f90b11 0x154c395490985a6)) (q (w 0x161c274490b8aaa 0x243e1428538921b 0x244602580490291 0x127a489c551093d) (w 0x11d442849158ab2 0x22e248bc45710a3 0x3742104919824a 0xddc42840dd8f7a)))) (q (q (q (w 0xbf2210c3bb08ae 0x87c12247bd90fa 0x77c122487d8432 0xb5c0bd869c9237) (w 0xfc248ec2af109e 0xb9c1aa491f87fe 0x248e1e683b89243 0x163a492c4d70a4d)) (q (w 0x196c3064927880e 0xfa4494c6030c1b 0x14ec2b4492b86ca 0x24be0c18146925b) (w 0x125c411c46f1045 0xf4424849318926 0x1ec03f889a9267 0x51c023811d126b))) (q (q (w 0x1ec3ed49378296 0x24e6197858c8fb7 0xe4e1c9839103e5 0x94c38f82510d0d) (w 0x24f616b87589277 0xdca49fc37f0775 0xc7c35b494188e2 0x251620083729287)) (q (w 0xeca4a3c07f076d 0x6cc13f494986ee 0x14ac0f584e29297 0x10e41b9494d8a4e) (w 0xf44295494f886a 0x111e223837292a3 0xeea465c4f31195 0x11bc4a0495380f6))))))) (q (q (q (q (q (q (w 0x255e216856892ab 0x81c12449598a7a 0x20ce1e5883292b7 0xeca4aec07f0775) (w 0x1a44007495f87a2 0xd6c15183588d23 0x4460860292c3 0x69c00748c186ca)) (q (w 0xd5c0f382f8834f 0xf741b9496386b2 0x259e030814892cb 0x25a624b83a90925) (w 0x25ae1b3836d08a6 0x25b60a480ad0fe5 0x522201c4030b11 0xdca4b7c0610302))) (q (q (w 0x121201bc1b1006e 0xf0c24448319062 0x25ce0be886c92e3 0x19da4bac4730b19) (w 0x4da4bbc70f00b6 0x131c4624979818e 0x25f640e813892f7 0x25fe0c583d90929)) (q (w 0xc0224fc557093d 0x43c4bc8981903a 0xaec423813a9307 0x261e1928344930b) (w 0xc2a41bc8370689 0x9d429449898246 0x104c42b84889317 0x1124221837290af)))) (q (q (q (w 0x92c266852c931b 0xb741a4856b131f 0x111e22084469323 0xc221ebc3d712c9) (w 0x12224b2c2a10556 0x265609c89938f8a 0x15aa4cbc10f026d 0x1f0626784330f82)) (q (w 0x266633681530d19 0x27404c801b0075 0x246e48d82489337 0xe24cec047076d) (w 0x13fc274499f83da 0x268e0bc814a9343 0x18524d2c14f0689 0x211c15d483b9076))) (q (q (w 0x4ea4d4c137134f 0x4da4d5c4111082 0x210c09b49939326 0x1ac24d6c0d51087) (w 0x9cc1ad49af82d2 0x182e30583649363 0x121a40dc81b0afd 0x53c0a349b3877a)) (q (w 0x18563128614936b 0x17823fdc7fb06b5 0xef41d945e18c02 0x941d949b786ea) (w 0x7bc1ad4025876e 0x924dcc2750a5a 0x6241ab49bb87a2 0x26fe13a8354937b))))) (q (q (q (q (w 0x270633a806f0d9d 0x270e1d980250709 0x4da4e2c7c50271 0xeac24849c781aa) (w 0x196c30149c9875e 0x1fea301c3650c52 0x1c4433a869304f2 0x53c0b1816102ba)) (q (w 0x1042375c71b0dd6 0xd923fdc6210c26 0x11c422b46058c0a 0x182630483649397) (w 0x27024b4c18312d1 0x1ac24e0c16302ee 0x24a41b249cd82de 0x273e093845e9253))) (q (q (w 0xd524e8c0d50575 0x100424b49d38626 0x11bc22b49d5892a 0x2766266856493af) (w 0x149a4edc8ef0af9 0x67c14849dd89aa 0x7360cd81cc8523 0x15322a4c4ad0a91)) (q (w 0x12b42a7454d895a 0xa3e0cf828e8a9f 0x742105c19d0415 0x12a43f241d18336) (w 0x152e256854a8fcb 0x1392270c4a909c1 0x12ac28344e58952 0x138e25484e28a0f)))) (q (q (q (w 0x24d249dc33f1275 0x684489493580ea 0x24560d089149227 0x7ea24fc1a1093d) (w 0x128c26941fb832e 0x13de25284f689a7 0x7021f4c35f07d1 0x66424e41c1832a)) (q (w 0x128e2518868893b 0x1dca434c07312b5 0x1c2c444491d923a 0x235603a88d49113) (w 0x22cbc5970001 0x165400045998b32 0x16562e281a48003 0x6922e2c5c70349))) (q (q (w 0x172c0d245c78b92 0xd963038364834b 0x143a2e4c63d0a1d 0x198c2d9450f8c72) (w 0x16a632085a88b67 0x16b22dac6250b69 0x18042db45ad8c02 0x172e32d86288b6f)) (q (w 0x1712287c65b0a1d 0x193400045c58cba 0x171e32685c68003 0xd92300c64d0c09) (w 0x186c2cb43658c76 0x181630d86088b2f 0x3a2ccc5f30b31 0x6ac007419b8336)))))) (q (q (q (q (q (w 0x6860d0800e8357 0x3a0cec19d001d 0x6a4007419f833e 0x17ce37b800e8353) (w 0x3a303c6cd001d 0x1c1c00746098e06 0x1896357800e8c37 0x3a314c70b001d)) (q (w 0x1c0dc400f8ce6 0x2e00581b8800f 0x1272006c00d0371 0x1f920dcc4a106c2) (w 0xcbc432449d83ca 0x18ee0a889828c73 0x67a31ec8ef0af5 0xd12320c00b000e))) (q (q (w 0x2114208464d862a 0x4e4367465b8ad2 0xc8e191859a8cbb 0x1c44349842d1321) (w 0x19ce40d83468cc7 0xd1a357c5990c59 0x1ed42b546cd8496 0x92c26686f78692)) (q (w 0x226a381c52b0a4e 0x1c1e005800d000e 0xd6417982ed04de 0x163a385c71b06ae) (w 0xb2c4e947e5865e 0x211618983589037 0xdca432c4f30af1 0x196a477c71b08de)))) (q (q (q (w 0x154438e465b8192 0xbbc17a87069307 0x13cc27449918e36 0x26a24efc49b13a7) (w 0x87428349a9850a 0x278627484f10a0f 0x10424f1c5570e39 0x8c0cd49e58192)) (q (w 0x196e16b865a93cf 0x15a22cfc59f0ad1 0x17fc3278345120a 0x18d2482c6170c1e) (w 0x6e231ac4f70c0a 0x19c0a546af8d5e 0x14cc4ef857a93d3 0x17d42fb866b10b2))) (q (q (w 0x53c29e8325068e 0x33402c86ae93bf 0x4dc09c853301a6 0x142428f810d0ac2) (w 0x16e433585a108ba 0x13cc1a385f50bf6 0x1c8c4ba85890626 0x115c1f383ff13be)) (q (w 0x94c33a86cf0d62 0x6240c3817d0e22 0x1ba4389842d0d26 0x1c7c477871b06e6) (w 0x115a066c3bd029e 0x23bc38d837307d6 0x147e02b83ba81a7 0x103c08683750272))))) (q (q (q (q (w 0x17d42dc860f08ba 0x1c8c4ba8313068e 0x1c4412986cf13be 0xf4c0a7818902fa) (w 0x1c7c22b83e70d62 0x1686086845c8ac3 0x104430b85c312f2 0x1f5420745fb818e)) (q (w 0xb744ef8723120a 0x60c49a871104a6 0x158434985fb0d9e 0xf9c1ff83ed0d62) (w 0x1c5406683d308ae 0x124c248814f01a6 0x1c7c477871b06e6 0x2674012889a819b))) (q (q (w 0x336066872081a7 0x94e15d85310ad1 0x3322b0c039020d 0x115a066c8ef1266) (w 0xdcc06685fb87f6 0x226a066c8ef0e36 0xd62482c121023a 0x260a4bcc26f065a)) (q (w 0x33422088ef1266 0x1622066c71b06e6 0x13f429448ef8a86 0x277e155858e933b) (w 0x16242c782ab0a99 0x1c1e38d87068b13 0x1c1a4f5c1dd09a5 0x27b619a835b05e6)))) (q (q (q (w 0x1624201c4010805 0x2734385871093df 0x18ce31984f693e3 0xd62375c6eb0d9d) (w 0x6e429a49f384f2 0xbcc176870693eb 0xe441c6852693ef 0x14ac1cb852893f3)) (q (w 0x27f613c852c93f7 0x19d413c89ed0e15 0x53c0b7816d0e22 0x15a24f6c9af0d26) (w 0x1c1a4f5c56513d6 0xd6c4ffc33504e6 0x1c4433a882d06ae 0x28060a7816f02da))) (q (q (w 0x14dc15985590e1d 0x14cc05283e88567 0x13ec27440a58a6a 0x280e13c835a87d3) (w 0x280438889f70d25 0x27aa4fbc16f02d2 0xacc208436386c6 0x27ae3fe84848567)) (q (w 0x203c2424a018afa 0x53c4f84a05868a 0x24a405249f1890e 0x281e46284e89253) (w 0x1172504c4f90aae 0x1fec2424a0b824e 0x283614e828e8ff7 0x28461888a0f861a)))))))) (q (q (q (q (q (q (q (w 0x1fd2509c819026d 0xfc250ac3950736 0x272c50bc45d0166 0x286e1b68a1988e2) (w 0x42a50ec3d70929 0x29e1ab8109014e 0x13a427883af0a0d 0x171c2e981fa8a0f)) (q (w 0x121c3fe857e8ba7 0x287e233831f0ffb 0x27dc0b7882d0e21 0x1134222837293ef) (w 0x113617b835a888b 0x1e7e20083a90f3d 0xd1250bca1708ad 0xc5c1a34a21862e))) (q (q (w 0xc34058828e9447 0x31c42b4a258612 0xaac2a7485782ba 0x289e10b827a8a9f) (w 0x28a61b4836d0199 0x4da515c3bd0a55 0xea41b94a2d818a 0x28c623085a0945f)) (q (w 0xd52519c5050b15 0x5b43584a35865a 0x285a51cc675146f 0x28f62838a3b86da) (w 0x1bc0a44a3f93c2 0xecc1c789c29483 0x1e7c2fd83729487 0x1c741f48a43072a)))) (q (q (q (w 0x1c6c2a885531226 0x15c49a865c948b 0x434482865c948f 0x15c20783e708be) (w 0xecc1db802506ea 0x241610e820a8cbb 0x292603580651135 0x162a4e6c9cd0e21)) (q (w 0xffc22b4a4b8a02 0x10ac4f24a4d880e 0x2144477837293cb 0x19ce44c867291df) (w 0x46c15082ab0615 0x9d404085730e0e 0x293e44d89fd1322 0xe14014801f020d))) (q (q (w 0x1fa4527820a803f 0xda426d84fd0092 0x13c41d983b7004a 0x293e38d89c309d2) (w 0x2d4185858708f9 0x285c105812508be 0xd9c1b480491136 0x8744e183b7004a)) (q (w 0xd12528c4f109d2 0x121c31385ff1132 0xb2c4c8871102ee 0x19d41b98a4d0ae6) (w 0xf541e684f90a42 0x29441de83ab1306 0x154427484f1043a 0x291438d89130aa6))))) (q (q (q (q (w 0x144c2bc48998e2e 0x16224c8c53d0aca 0xeda522c37309fe 0x17ea528c4f10092) (w 0xde41d945fb8802 0x285c227879f14a7 0x1ecc4c84a558bf6 0x120c30f862110b2)) (q (w 0x103c52487d49323 0x29141f380b31156 0x1c6c428845708ba 0x15ac28d834894af) (w 0x82c48c889a94b3 0x13c410e8a51004a 0x2cc069489b89d2 0x1f52069c45708ba))) (q (q (w 0x434059840f148e 0x291e22b845d07ce 0x1c1a3dfc7bf0909 0x9b44ff4a5b866a) (w 0x296a4ffc35b06ae 0x127c44d4a5b866e 0x1fdc3914a5d8e36 0x21943914a5f8a7a)) (q (w 0x297c50484e910cb 0xef4241861f10b2 0x1c842ab871d14ba 0x1c6c24f87171132) (w 0x27fe0c289fe94bb 0xbb452d8a4b0e0d 0x297e4ff870785e6 0x1c8429e89d30af1)))) (q (q (q (w 0x82c18289f094c3 0x13c41de88f509fa 0x203444d88eb09d2 0x127c3918a610cce) (w 0x10cc3498a090e36 0x22643908a5d13c6 0x22fc2b2489b8e2e 0x264428a85190af2)) (q (w 0x26bc24245158a7a 0x22fe2f88657101a 0x117c367810d0271 0x29c1f3805702f6) (w 0xde41cc82b30776 0xb2c32e8a4714ae 0x29544ff8675146e 0x1ecc2b482cb11ce))) (q (q (w 0x18842e1860f0cd6 0x1c8c38d86270c3a 0x1c3c45f86930a2a 0x18fc38f871d0ab2) (w 0x2264390889b0e2a 0xde442842b38e2e 0x120c1de80d30766 0x1c8c38e871b0566)) (q (w 0x226c31f871f0a2a 0xace38b88990e42 0x279445fc5310575 0x189c2f080c905ae) (w 0x4ea4c8c61d0c1e 0x5ec36789e381aa 0xe641dd80a700ae 0x19745238a5706f2)))))) (q (q (q (q (q (w 0x297c33a8a37014f 0x1c8438b82cb11ce 0x29a473c5590e1e 0x29e1a487110e0e) (w 0x29c4e68a5f1471 0x1a4c473856b0a36 0x183c3d98a551322 0x187431085ff0b86)) (q (w 0x1c54390871b0c4e 0x1c5c44c889b0c7e 0x1c742ac870f0e3e 0x297c4e640a78a76) (w 0xf0c33a89af0d26 0x14ec05384850906 0x1c7c28a87230566 0x226444d863f0e42))) (q (q (w 0x219429340a78e2e 0x15941de84cd0fea 0x1874327865f0906 0x231425785c88567) (w 0x85414a84e90b36 0x1c642bc857d09e6 0x187c42c85110dd2 0x1ecc2b4856503ba)) (q (w 0x2934483451b8c42 0xf341b988510b93 0x1c8c3fa8675878e 0x1ecc2b284cd0a36) (w 0x1baa28dc71b0c42 0x1c2c06088a7126e 0x27041ba87110826 0x26bc1db83b30d26)))) (q (q (q (w 0x120c1de86e9829e 0xacc307851b090a 0xf34374865c8567 0x18742e1860f10a2) (w 0x1ac228dc71b0c4e 0xef4295821f13da 0x162c28d84850906 0x14f439184f9120e)) (q (w 0x1c8405382b30a76 0x226444d863f0e2a 0xbac1ab40a78e2e 0x120e1e388e88567) (w 0x270a28dc3cd1291 0x100c1b9465d86ce 0x113a201c4f9142a 0x262a227c36706da))) (q (q (w 0x10a424446e989b2 0x1c1e04680388dd7 0x1ac2385c3830775 0x1c8c38b80a708ce) (w 0x170c3078a468e33 0x1c5c24486270c3a 0x29c23080d3077a 0xdb428185888e3f)) (q (w 0x1c7c2a8863e8b13 0x18fe2ab87150e2e 0x1c7238fc1df0399 0x231438c84e909f2) (w 0xeac1b9463f8c7e 0x1ac40a789f690cb 0x18fc05384610e2e 0x14f441b40a78e32))))) (q (q (q (q (w 0x1c6607481468c7f 0x28a441988270e39 0xfa241bc71b014e 0x209c41b8899918a) (w 0x29c5148833129e 0xe3c1d948378e36 0x29a473c0cd1137 0x28a441988e71436)) (q (w 0x20de41b871b014e 0x11c40668a530e39 0x28a441988370922 0x2522473c0a70e36) (w 0x33438d8a291066 0x1c42474c0a708e2 0x293c279824b0ce6 0x136c46285270a5a))) (q (q (w 0x198a339c7230aa2 0x60c0be85ff0f66 0x15e43d586690cca 0x14b427984f1011e) (w 0xde41c889f9118a 0x20cc01283b3076e 0x14f40a7871b1452 0x23a438a86730e42)) (q (w 0x118423880cd11ce 0x20dc24b8491029e 0x1c6c0538a291066 0x10ec50c40cd8e46) (w 0x20ac5224663888e 0x33423980d28ce7 0x29c38d8a291066 0x33652d8356814f)))) (q (q (q (w 0x24ca069c0c51309 0xa9c1ab471b88e6 0x16762ce861e8e43 0x119c5004723890a) (w 0x119c0b68a00906f 0x23a64f5857891cf 0x52a4a4c0e10295 0x81c277499180de)) (q (w 0x2706101830c935f 0x8441d283f5052d 0x846098812f03ae 0xc4214bc2dd0e6d) (w 0x12c0ce49cd840a 0x27ae0fa824493cb 0x1cda4f6c2090621 0xb7450249f18a7a))) (q (q (w 0x45c2cc49f78866 0xa642be4115822a 0x9341278594822f 0xc5c4718a228b33) (w 0x28260ab86b293ff 0x936126824f0349 0x93e186829d0621 0x1cc4006800b0ddd)) (q (w 0x28a629e85329433 0x1c7a1cac3951135 0x239a11ec023047a 0x1c50c471f863e) (w 0x286611e83b89137 0x13ba51bc10d0601 0x17ec1b94a398476 0x291e1358244948b))))))) (q (q (q (q (q (q (w 0x13c2527c2050619 0x295e1028a55918a 0x1c3a52dc5250489 0x1cd403e870f8a16) (w 0x11c05983c70dde 0x115c22e83bb06e6 0xecc3cf83950bf6 0x97c12245fb8e62)) (q (w 0x297603b83ba8f3f 0x297e48d81d10491 0x131c2784a61840e 0x29961038a638492) (w 0x1cd2533c29d0b19 0x226639985091132 0xf1c27d84bb0a4d 0x130c2744a6987d2))) (q (q (w 0x13fc2618a3e94d7 0x2264534837f14d6 0x1cc41ca8a450bf6 0xe561ca8a4486ff) (w 0x25022fdc02b0491 0x2cc22b48998802 0x31c44a494188ba 0x29161358246912b)) (q (w 0xee2534c3170c7d 0x11842424a6b80fe 0x226e398889a94db 0xd6a537c3d30929) (w 0x29ce1398a7185e6 0x52c06c81210ddd 0x1b4453ac06f0292 0x1acc0b481570d2a)))) (q (q (q (w 0xbb41ab4a77829e 0x1f6c50486d094f3 0x1cd2504ca77029e 0x29de133870f8e1e) (w 0x282434a81690d65 0x29ee1bf84969413 0x28243968a7d87a6 0x242c39b4a09829e)) (q (w 0x91a53fc4330856 0x154c2714a8180e2 0x12fe25f83911386 0x266a264c4c903a1) (w 0x266e04e81f1073e 0x107e014841f01e9 0xd6a541c1e503a1 0x7141204a8582fe))) (q (q (w 0xc340588308950f 0x2a2e10f852a9513 0x2a3617682f31135 0x20be417837906e5) (w 0x1aaa547c66b0a71 0xa1429a4a9182da 0x2a561e683b29527 0x2a5e0d6825f113d)) (q (w 0x1bfa54cc8c90a65 0xff45174a9b81de 0x2212517c45f08ba 0x66c124488581d6) (w 0x9a40c94a9d833a 0x2a8603a83ba953f 0xd1a551c2850571 0x236a552c31502d6))))) (q (q (q (q (w 0x241427448db8242 0x22ac50b490589e2 0x2aa61e1867e954f 0x2aae34e80eb0d21) (w 0xeec1db838d145d 0x2ab60908148871b 0x14da557c3e70a71 0x23142764ab18caa)) (q (w 0x2ad61d483e49567 0x12861b084a11185 0xae251ac26f1469 0x153a55bc5f5106a) (w 0x2a642b2454f8b0a 0x474057814c8b0b 0x11741fe83f09533 0x117a4e7c9cf1573))) (q (q (w 0xdec4914ab99572 0x248e1c883b886f7 0x22b255dc3cd0709 0xe441c24abd80f6) (w 0x2b0614e8290957f 0x230e02780511185 0x19ea561c4db0a4d 0x2b163a786d502c2)) (q (w 0x1d14371810f0d89 0x2b262338484958f 0x2612565c4fd09d5 0x96c0034acd81aa) (w 0x96c3204acf84c2 0x1e40a54ad184c2 0x4744354ad381be 0x6740cd824090d7)))) (q (q (q (w 0x279a56ac00b000e 0x279e1228241008e 0x279a2cec59d090d 0x3456a4ad79512) (w 0x2b5e56b830c95ab 0x1b7c003800b0c0d 0x153256cc6df001a 0x2b6e2c7858b080e)) (q (w 0x1c005800d0de9 0x1e437a4add8ea6 0x1cc03c81aa95bf 0x2b7e0398ade95c3) (w 0x117a3dfc7bf0ad1 0xa8c1844ae3816a 0x79c0f0824095cb 0x2ba60bc89e895cf))) (q (q (w 0x1532575c3331449 0x7fc1244927924e 0x7fc28084ea95db 0x2b9614d8ae495df) (w 0x52a2a5c9270a95 0x5a4349492782fa 0xf5c2964af18d62 0x1f061e187c095e7)) (q (w 0x3a57ac4f90a51 0x2bde03c806d00e6 0xc3257cc0790299 0x14f43454afb8246) (w 0x26c1d6805495fb 0x81457243ad812a 0x2c060f4810095ff 0x34195828b060d)))))) (q (q (q (q (q (w 0xc1e11d825b04c2 0xd6a581c20509e1 0x108c2494b0585ea 0xd5a583c56908c2) (w 0xd0a57fc32b15fe 0xf7c1b94ab7956e 0x9c1234b0987b2 0x97c56c4b0b8042)) (q (w 0x14343674b0d84ca 0xcbc1aa4b0f8dc2 0x13e44ef89069623 0x2c4e428858e93bf) (w 0x2bd258ac4d50a51 0xf5c2484b1789ba 0x1b7c48987f69633 0x2c7627c858a9637))) (q (q (w 0x196a58fc3e106e5 0x2504303465b885a 0x20cc03b807d08de 0x2c8636f83b30776) (w 0xf4c591c071076d 0x2c9e0c18496964b 0x2ca639b842d0d29 0x1a7a272c39709c9)) (q (w 0x1dfa595c429085a 0x2cae59586a70856 0x2cb63b484330d39 0x2cbe13082e706b5) (w 0x2cb65958b2d0ee5 0xd52598c80b0af5 0x902599c25b066e 0x72444f40498092)))) (q (q (q (w 0x6b410c82270482 0x1260248246966b 0x2cde1b3898d1029 0x1b6a516c1511459) (w 0x1f7e3ef867102ee 0x226e13682731135 0xdca59cc94f092d 0x5bc4084b3b8a8e)) (q (w 0x129c4894b3d862a 0x245625389149227 0x153a24fc4a7093d 0x1c4524454f880e) (w 0x2a361748a8c9493 0x29ca3efc7df1589 0xac2644ac5830a 0x190600686408993))) (q (q (w 0x2ba2561c3cd1585 0x7fc3cf4ae981be 0x6660cc84a08f3f 0x198a250c42b10ad) (w 0x6d454b44418882 0x215e0ba89f68cc7 0x1b224fbc4c51189 0x4a254bc78102ae)) (q (w 0x22da59fc003000a 0x13045414b41864a 0xb8c1aa44c18056 0x251c55d895c9507) (w 0x2d0e29e88e69577 0x2d1625484ab0a51 0x73e0d78559039d 0x140108ac10591))))) (q (q (q (q (w 0x2d1e0b486b69583 0xb7a5a4c04b13cd 0x2d0a16fc5c50bc6 0xcd456c45e3863e) (w 0x2d3607081469697 0x27d62ca85cb13e9 0x2a725a7c34b0b15 0xb225a8c0e901da)) (q (w 0x1dc30342918522 0x3454e4b5380fa 0x2c006860896ab 0x2b3e130825b159e) (w 0x2d5e0e380ed0591 0x1c005800d0c51 0xc2c94b598f1a 0x2d7629e877496b7))) (q (q (w 0x2b5a5afc52509d1 0xf440c74b61840a 0x12741dc4b6387aa 0xcac56a4b65848e) (w 0x13e43f24b67865a 0x248613a892096d3 0x28ce282854b1465 0x1e363c6853d0f21)) (q (w 0x34314853d103d 0x1e363c680070016 0x1c005800d0341 0xa243204b6b894e) (w 0x2dbe29e879a96db 0x240603e89010775 0x159a5b8cb290e55 0x2b8c1854b73899e)))) (q (q (q (w 0x1f43854b75824a 0x22a426383b48e17 0x131e1e18486876b 0xcb4195827315b1) (w 0x5b4338835706b6 0x2dde0b786d5029e 0x28925bcc0690491 0xf0c3e14b7b95ca)) (q (w 0xc44023887c96fb 0x2e060e3824896ff 0xc22586cb0d0481 0x9845434b7f96fe) (w 0x142c3ec86cf1707 0xbcc3474b858dc6 0x2b64355816916ee 0x1b825bbc32d0656))) (q (q (w 0x2e163718b850a12 0x143436782051619 0x1b3e0f284d90dc2 0x14b427983bd0ff9) (w 0x2e1413a86cf0a52 0x2b6418982fb16ee 0x1b6c233832d0656 0x1b3e355832f0dce)) (q (w 0x2e0a3fec12513cd 0x6241ad4b0d840a 0x123c2b94b7785e6 0x2cc429a448f8a9e) (w 0x198633083468a9f 0x2aae20580ef1555 0x1a84005800d0d21 0xc0a5c2c6a1000e))))))))) (q (q (q (q (q (q (q (q (w 0x115c08683e71562 0x1c0ce4ab188ba 0x67447e4b87801a 0x3400580071713) (w 0x2c74256854516d6 0x26fe1aa826f137e 0xcd419b8b6b1711 0x9a428680cc9713)) (q (w 0x3365a28785069e 0xcdc19a8551000e 0x3dc0804b8b937e 0x123401c84511542) (w 0x15cc2938279069e 0x2d1441f8385017e 0x12b41b884a90956 0x15445c4800b06d6))) (q (q (w 0xcdc19a85550aa6 0x3205fcb8b137e 0xcdc2a880bf019a 0x2c5a05fc9bf066a) (w 0x14a205fc0bf04ea 0x15c42b784f9169e 0xcbc18440bf817e 0x11462868608819b)) (q (w 0x2b52246c32f0b15 0x7d4120456f968a 0x31434e45718376 0x14343b749bf81aa) (w 0x2c5e28686a29543 0x1bfa5a7c50d0f29 0x2e26005800d000e 0x2e2e312816d001d)))) (q (q (q (w 0x2e360b681690cd9 0x26fc34a80c70e55 0x5640ae8680937f 0x2e46005800e971f) (w 0x18225c4c7791711 0x1e14005800d000e 0x2e5619a83569727 0x28b25cbc3d50a59)) (q (w 0x35415e47bb8f76 0x2e6e0878a2c9733 0xd125cec17f06b1 0x7ea5cfc2d102b6) (w 0x7ee17e82ff0082 0x1fd2476c5e911d9 0xeca5d0c5490906 0xdcc1f48ba38976))) (q (q (w 0x120c5d084f9124a 0x99c1ac49258a92 0x291e0368a469743 0x2c9a5d2c26d06b1) (w 0x26a2593ca6b071e 0x4e24d4c72b137e 0x60c0a44ba780b6 0x4d448a89be9753)) (q (w 0x1eac36c84f1021e 0x1d3413481830312 0x19a42ff85c31446 0x26ec35d831f0afe) (w 0x92c4fc84f300ae 0x23c0a78b1908c2 0xe44296838f092e 0xf5c1db895f06e6))))) (q (q (q (q (w 0xefc24341358eda 0x199c0d2880d0c0a 0x10bc45b857d05b2 0x18120d2c1770862) (w 0xc8419147ab88c6 0x1194231860a8643 0x182e23287aa8647 0x5c0fd81a30381)) (q (w 0x20d446f82851546 0x5c0e047ab8bce 0xb54167859a9633 0x2dfe1018b7e9757) (w 0x115a5d6c941100d 0x7d41814baf88c2 0xccc19886fa9763 0x2a4e5ae8a929767))) (q (q (w 0x522456c06b1159 0x81c1224bb580da 0x2ee60e58806976f 0x91a5ddc4670d75) (w 0xbf25dec07d038e 0x24a232ac5350caa 0x10bc21884650cd6 0xd1431f88b70bea)) (q (w 0x2efe03283b69253 0x213c5ae8b071161 0x270a583c5750ee6 0x15cc27484db0a42) (w 0x14243b883e9088a 0xb4c489855111a2 0x1a743b687f1109e 0xbf42f385f5173e)))) (q (q (q (w 0x2f06395874d062e 0x2c1a2e3c5c70c65 0x18ce3a6884f134a 0x2f024d2c10f0d75) (w 0x2c1e3a687f10596 0x53c2bf88cb068d 0xf44499849708c2 0x1dbc18b85090ee2)) (q (w 0x2e7c34e855d0896 0x232e39583170db2 0xc5c46585510c65 0x14a43b846338e9a) (w 0x23442bd850909e6 0xb4c29d824b0ada 0x1fc45838347109e 0x197c319876902c6))) (q (q (w 0x17ac2f387b30bea 0xc5c395828505fa 0x15b60fa86d90e9a 0x18ce132825f0df5) (w 0x4d22b6c56d0e7d 0x4d61e889c306d2 0x1bea3f8c4fb09dd 0xe441d948cb89fa)) (q (w 0x6e408a862c960f 0x237c17f8a93002e 0x20d42f3866b0fc6 0xc5c2ba86f90eba) (w 0x145c31a4b9f850a 0x84c1f9838b074e 0x15a42b388b10af6 0x17d4327865f0fce)))))) (q (q (q (q (q (w 0x1dcc4278b5d173e 0xc5c2ba876b0eba 0x1eaa109c72b0e9a 0x1042cb85d10baa) (w 0x126c557845e8a2f 0x19ac17f810d09e2 0xf4c24b47ab8bce 0x12bc2a88212955f)) (q (w 0x24ca109c6d914aa 0x2e7e45b842308c2 0x2f062ba8b5d0c7e 0x84e39f856d0425) (w 0x21e22b6c1550d75 0x237c17f80c1021a 0x2f0e14288350bce 0x91c58580ad0335))) (q (q (w 0x53c125814b0292 0x2f0c2fa83450fce 0x24020cdc07f062e 0xedc55d84e90a4a) (w 0x5f424b4bc580fe 0x2f143b84bc787a2 0x2f163b788c50a12 0xbf405180170a2d)) (q (w 0x179c46f8aa305fe 0xa141a285f5106a 0x2f262a8884e8a2f 0x1cac37c875d0a2e) (w 0x145e257874d062e 0x52443484c511e9 0x2f240a7807f0336 0x8a43958bc50a2e)))) (q (q (q (w 0x5ac35d419b8e9a 0x2f16036867f0a2f 0x1cfa5e4c04b100d 0x2f220cdc2130336) (w 0x84e05682451616 0x2c2e1a28bc30be9 0x4e4180805713d5 0x2f0e0f086fa93d7)) (q (w 0x24c60c4898d1261 0x27aa5e4c1bb0481 0x1aea4f5c5c30b4a 0x21f445e4bcb863e) (w 0x28e25e6c35906b6 0x23342a783bb09e6 0x1dbc51f849b0986 0x15d413487710a12))) (q (q (w 0xbf42b888529473 0x16ec2de85e90bba 0x7d40dd88d8979f 0x15c46cc245048e) (w 0x1a744df8bcf0fd6 0x27c05c4bcf8e56 0xe1c29f85410746 0x15f42bf812f026e)) (q (w 0x16d42e08487090a 0x27ac2f786270cd2 0x1aec087846705fe 0x2f3c3b5875d01f2) (w 0x2f3205cc72b050a 0x4e44df80570312 0xbfc2f785c1026e 0x28e405c8769134a))))) (q (q (q (q (w 0x1cfc39582850aea 0x2e636c873f1796 0x22f415c82191791 0x14fe1ac835b0596) (w 0x1aea05cc0b90335 0x207409e454182ae 0x54c35d49a58602 0x2f26133867f1473)) (q (w 0x1aec29f810f10fd 0xd64189873f0aea 0x2f2439f872b050a 0x66c05c814f0db2) (w 0x201c0dd88688173 0x30406c831f1102 0x1f6c0a586bb021a 0x14fe03f817b100a))) (q (q (w 0x21fe3b48b2d16f9 0x1fcc07ac70b01e9 0xb5c43f818312da 0x2344466853f0d3a) (w 0x1dbc2ba872b0aa2 0x2e43b8807f0a12 0x66c133867f04d2 0x25b639f872b050a)) (q (w 0x177424280fb1545 0xbf42f785eb101a 0x91c46c81f50376 0x119c18f807f048a) (w 0x5ec3b486bb0d3a 0x2f0a07dc2850306 0x258403f824710fa 0x3ec46cc35906b6)))) (q (q (q (w 0x2e40cd872b0e7e 0x2b407a40fb92da 0x1fc0a4814b0a7e 0x9a43b885090ede) (w 0x1cfc14288d90e56 0x53c05c819b0e56 0xf144c640b981f6 0x4c1c388c081eb)) (q (w 0xe9401e83f9013e 0x4dc24284870afa 0x197c098812f0272 0x179c2da85c1101a) (w 0x43c23382ff0bde 0xa6c37d4013863e 0xd641ab826104b6 0xa7414d887a813f))) (q (q (w 0x66e26c8af481f7 0xfe61cf83990a59 0x414080801d119d 0x1dc229fc2a30552) (w 0x7943b7850915ea 0x14243b741e5838a 0x25b61d5898c91b3 0x2df632781d90acd)) (q (w 0x1bea5e1c8330921 0x1dc412f826513be 0x2f3e28488d0979b 0x1d325e8c5090371) (w 0x13241dd46cd8d9a 0x1dd412381e50993 0x4e402b8bd38172 0x17042f385f50d9a))))))) (q (q (q (q (q (q (w 0x1cac14282ff0bde 0x1d3435d8315021e 0x1aea366c6d90e7e 0xf42c84bd5862a) (w 0x265c09c80cb01a2 0x136c579403d821e 0x1b642b686cc8b23 0x364404456d8e9a)) (q (w 0x15b2366c1470292 0x4345d848099616 0x52c109814895e7 0x9fa585c07f0427) (w 0xce40d782ab120e 0xaae05c8775043e 0x21e422d80d9123d 0xa1417f810d0b1a))) (q (q (w 0x17d42f383150e56 0x92c0bc867f154a 0x1dd415586bb0e9a 0x1cfc2b681790172) (w 0x116e08688828557 0x15b43958ad30d9a 0xd1c2fa85e70556 0x1d3439f86bb062a)) (q (w 0x110c58442ab8496 0x1da4366c493092a 0x53c28b816f0cfe 0x1aec3a6876d0556) (w 0x1cfc18a88088557 0x1a740b3872b05a2 0xaae35d874d0556 0xaac2b6807f17a5)))) (q (q (q (w 0x2a8c2b882fc8557 0x189c2d288828ae3 0x1db44fd88509013 0x1fc0bc82129763) (w 0x203424383c30cfe 0x215c1a2869d0bfa 0x84e3a68773109e 0x27ea5e9c55f179d)) (q (w 0x251c2b649fb89f2 0xaac2308b3d077a 0x1d3439f86bb0ed2 0x2e43ba84730496) (w 0x13e45d84bd78556 0x5bc1098bd98ee2 0x15b405c87750ed2 0x1aec18a82ab08c2))) (q (q (w 0x11cc5eb874d0e7e 0x84e15580b90eea 0x2e43ba8bd317b1 0x84e1098bd70556) (w 0x1634155c547142d 0x96c13086fb066a 0x1e8455a83b68a8f 0x43c09c80570adb)) (q (w 0x121c31385c30d76 0x1da41e1854708c2 0x9a43b882670cfe 0x6244d443c39792) (w 0x163419a82a706ae 0x62434e4547866a 0x2ad616582d706ae 0x2f2435d810f0a8d))))) (q (q (q (q (w 0xcd436c83c3156a 0x1dcc12d82610df6 0xbb44de45478e56 0xf0c2398546937b) (w 0x247443f43c38db2 0x14ec153835702f6 0x1dcc35d816d0b1a 0x151e33f8769066a)) (q (w 0x151c5e4c07f0ad9 0x99c12d82610df6 0x2c9a2a3c2690ee2 0xa9c2c6882b0796) (w 0xf0c2a3818306ae 0x98412d86fb066a 0x1dd4395873f0eda 0x2bd21e1c2130172))) (q (q (w 0x14ec2c6454783de 0x21fe2a3877110fe 0xd5416582ed1351 0x26cc2954b27866a) (w 0x2a0455484869367 0x27ae4f581e50c4e 0x124123807d1759 0x2c9c19b86fb03ca)) (q (w 0x1aec3b48541021e 0x2e43ba82130786 0x140437d41e58e7e 0x1a7459687ba9553) (w 0x163c29d8aa905e6 0x2c9c3b9872b0b1a 0x1da42a086bb021e 0xb2c39f80b90eea)))) (q (q (q (w 0xf0c0f2821306aa 0xd54153858c83cb 0x241c3ba47bb866a 0x28ac3e14b278172) (w 0x2cb4593853b0b06 0xd6c0a7817b123a 0x1bec3b987690a8e 0x1dd410987bb066e)) (q (w 0x25c22a3c72b0172 0x5ec33f8b2d1012 0x1684585876902fe 0x160e3b883130e56) (w 0x160a2d0c17b14e1 0x1a740b4873f0a8e 0x1eec19b86fb0b42 0x1aec1e181e50db2))) (q (q (w 0x1da410980b90eea 0x19fc43f82f88a8f 0x2e740a7817b123a 0x1eec2a3835906aa) (w 0x1dd439581e50db2 0xf0c3b982130172 0x1cfc08789a883cb 0x1a7416b86bb02a2)) (q (w 0xcd419b86fb16ee 0x7941e180b90eea 0x1b6439587730426 0x1dcc55a89a88a8f) (w 0x43c0c4814f0e56 0xf0c2a383590d76 0x1cfc36c81e50426 0x160e03f82468a8f)))))) (q (q (q (q (q (w 0xd6419b86fb03c2 0x151c0c1896106b6 0x84c05c877503ca 0x43c4f541e58786) (w 0x2ec43b887690a82 0xcdc2c386fb0d76 0x1dd439f8313066a 0x79423083c30172)) (q (w 0x2e6c35d45478426 0x2cb424286270b86 0x1da4230872b0d3a 0xbcc5548ada8f77) (w 0x151c1aa87bb05da 0x2e43ba873f0a82 0x1da40f283c30426 0x1dbc0e285828a83))) (q (q (w 0x13344c58771099e 0x121431087b30ad6 0x1a7459682d702d2 0x161c37d86bb0b42) (w 0x1da42308335066e 0x2bd45e444cf8ee6 0x18843d9856b099a 0x5ec48e8b2d090a)) (q (w 0x133c1ac8b9d029e 0x1cac3b485410db2 0x1dcc10980b90eea 0x11cc0f284610786) (w 0x79605c877503ca 0x79405f8bd30ee1 0x2e605c87750426 0x218a0f2c3370df5)))) (q (q (q (w 0xfd401e83a5070e 0x4bc0988485090e 0x43c2da85c1101a 0x84e28688d0807b) (w 0x84c38a43a58abe 0x119430142138abe 0x22dc218842f0372 0x1aea1e1c63f1252)) (q (w 0x2d741e143f582de 0x14343ba876b0eba 0x1dd418b87690e2a 0xf0e3b483f50e7e) (w 0x2e43a68773109e 0x167a267c0b90426 0x125c24a842308c2 0x213c5ae8bc1029e))) (q (q (w 0xf443ba874d0ee6 0x14343b8876f0aa2 0xdca2a0c7150a16 0x151e29588a5075e) (w 0x133a2c1c99b0a5d 0x2e43a683170a82 0x17ba267c73f0eea 0x43c2338301007a)) (q (w 0x15063de82b8807b 0x128a2cfc72b050a 0x159c31784a38862 0x6e43d985cb0ad2) (w 0xa1417e86550bd6 0x1cac2cf81bd119a 0x1c5428687690e7e 0x18d22cfc7730172))))) (q (q (q (q (w 0x15ec218842f08ca 0x193c32f85691162 0x7dc46682850f56 0x1dac3ae859f03ea) (w 0x1dd43b4873f0e56 0x2e438a850d0a16 0xf435d459f8ee6 0x1be43b5875d029e)) (q (w 0x32c2cb403d8ed2 0x8e415f805d00be 0x17ac31585d70bba 0x195417e81b90bda) (w 0x1be43ae8b5d050a 0x1c54286873f0e56 0x2a4a02fc7730172 0x454323862d0372))) (q (q (w 0xad417e89a50bd6 0x17c0df82370562 0x143439f86f90eba 0x1b642cf80b90e2a) (w 0x15f202fc72b0ee6 0x19ac27b865f08ca 0x2d7454982850a9e 0x2eac31686370372)) (q (w 0x1dac2cf805f03ee 0x1da439f872b0df2 0x1c54286850b0eea 0x159a02fc7730172) (w 0x19ac32785690946 0x18b431881b91526 0x143437c876b0b36 0x2d743ba8319063a)))) (q (q (q (w 0x1dd45e5805e822b 0x344357405f8e7e 0x191409e8a930196 0x1d742ef85db0b82) (w 0x2f2c01e42b58df2 0x45201ec7750e56 0x2a8c2a0883516fa 0xa145ae822f045a)) (q (w 0xb2c01e835a8633 0x17c125822d0632 0x133c39f872b0ee6 0x2e438a87690db2) (w 0x17e13c8b96807b 0x19fc0b080130d75 0x1cac142876900be 0x1d743b586f90eea))) (q (q (w 0x14343b8803d1116 0x2e438a873f0a16 0xae201ec6d9099e 0x276218cc2d5037a) (w 0x13cc49985270846 0x197c458857b08c2 0xbf42f585e70f66 0xb540cc44a387a2)) (q (w 0x32c0688a93059e 0xad444086471546 0x8cc0fc81f70bd6 0x43c2518883046a) (w 0x1dcc5ae86bb063e 0x1dc428686d90eea 0x84c14287150a16 0x2e439f803d0e56)))))))) (q (q (q (q (q (q (q (w 0x1aec596871e807b 0x1da40bf817b0cfe 0x17c43e388de81a3 0x201c06c869d05ae) (w 0x524060802100ea 0x2eac08a4199828e 0x18b45d788b1063a 0x2a4c29b81b907ce)) (q (w 0x1774323865f0632 0x1be43b585eb0bce 0x14341428b5d0eea 0x4545e58882822b) (w 0x3443b48199021a 0x1cac3ba877316ba 0xf439f80b90e2a 0x2e438a83a5099e))) (q (q (w 0x456223849681a3 0x2a4c2ca85cb0371 0x178433582930632 0x9bc334865f0df6) (w 0x11842a388b104ea 0x128c4ea849503ee 0x142c3b883d10ffe 0xa1437c876d0ed6)) (q (w 0x14340c18b5d0eea 0x1dd20ccc7730e56 0x34410981991796 0x1c5439f84cf007a) (w 0x143438a403d8172 0x8b42a040d18172 0x1cac39f8285156e 0xd0a0ccc0b90e2a)))) (q (q (q (w 0xa1411782330fde 0x1c54395873f0332 0x6663a6884f0172 0x1dba0fbc5430905) (w 0x2f5406881990aa2 0x792068c74d0e7e 0x101c4924199866a 0x1ba40cc858f0b16)) (q (w 0x1db4285877109f2 0x34401e80b90e2a 0x2e438a850d0ede 0x7e6285871483cb) (w 0x79405f87710172 0x14aa01ec0d1007a 0xf8c24a40b989f2 0x26fc36c40d18302))) (q (q (w 0x84e200854683cb 0x27ba116c4230921 0x11cc24a849312da 0xad61e8852c8527) (w 0x252216ac82b0925 0xe9634e814f178a 0x159c31584b10371 0x17e421887b30c16)) (q (w 0xd1445b863f1252 0xe9445b44a382c6 0x1cfc18b876910ae 0x1b643b48bbb007a) (w 0x1cfc3b483170946 0x2d741e1875d0ed6 0xe321d2c7730eea 0xf0e27888f90096))))) (q (q (q (q (w 0x2d9403e8abf0765 0x14743b8852d0ab2 0x92c4068487077a 0x1da445886610cce) (w 0xf43b9873f062e 0x128e3b481631776 0x12140dc842f0149 0x19ac40685cb0c1a)) (q (w 0x198432f86670b32 0x1c542868bbb1162 0x1be43b581630946 0x1dcc39f83170ed2) (w 0x239c12b81a4885f 0x2eec0bc86610cfe 0x1fc1fa814b0d76 0x1da437c876b0eba))) (q (q (w 0xf4070873f062e 0x14342ac876e834b 0x1b640d2871507eb 0xb6434e8b5d085e) (w 0x1dcc1d282dd05b6 0x13ba0d2c775007a 0x2c7a10bc2170446 0x13cc4d943a587b6)) (q (w 0x9c437d43db8afe 0x15540d2427184ee 0x1fda0d2c74d007a 0x128e01e842f922a) (w 0x12c615382a30b15 0x6960d284a30ee1 0x69401e855911b1 0x128e27c8a06834b)))) (q (q (q (w 0x133e26b83e10a59 0x6941e8865d0269 0x1dc209ac7750e7e 0x15643b781350a12) (w 0x13e44a84135807a 0x2f343b785090ee2 0x1564239876f0a12 0x4d601e8135034a)) (q (w 0x4d438a83f50079 0x6960c386cc826b 0xb2226bc5170e99 0x13de14e81af0a7e) (w 0xb9c37d81991749 0x145e01e813505c6 0xd5c1ad82730331 0xd1228bc1350a2e))) (q (q (w 0xb4c359453f85a6 0x151e12888fa8a83 0x9222a7c8471731 0x13645cb459580fa) (w 0x166e0dd87d08b33 0xc2c18882190679 0x42d781188b3f 0x18141d1857e8003)) (q (w 0x1b1208cc2cd049a 0x91a126c6c30a12 0x1e8c09c43a380fa 0xd741af84148b5f) (w 0x172e26e852c8b6b 0x271a2f6c205014d 0x246a301c0d5134e 0x14343cb460580ee)))))) (q (q (q (q (q (w 0x18de02d87f88c5f 0x2c52323c20516f1 0x18da32ac227043e 0x10a4242463784a2) (w 0xe7e1cf80388cc3 0x1b8a357c50b014d 0x9dc29646cd8a16 0x91237cc3d509ba)) (q (w 0x142c352471f84ba 0x238414b86948f57 0x238449e8698852f 0x26fc064868e8f77) (w 0x70c12347bd8816 0x2e1a404c2630fdf 0x142c3ab48478016 0x1f4e3e989e290af))) (q (q (w 0x21fe28584f90dc5 0x220636283250f35 0x2812445c3bd0e05 0x1dea47dc42905a6) (w 0x8bc40b491b8a1a 0x205e09d87b10b7a 0x2476003800d1721 0x19ba13bc2770b31)) (q (w 0x1dba2ccc16f02ee 0x36c30349258852 0x100420481029253 0x15062a086c6927b) (w 0x2c003800d0c49 0x1c006861a9293 0x197c45849518016 0xf54295496d8bce)))) (q (q (q (w 0x26ce3e584849353 0x1c463aa850d0e21 0xb824ecc50d0ea9 0x55c35b485d90ba) (w 0x14a6113852893d7 0x28ca4f7c1570d69 0x43c09c4a05866e 0x13860d784e09457)) (q (w 0x29c619b833516d5 0x2a4e0ab81610cdd 0x29e254bca970dcd 0x6cc13e4a79866a) (w 0x6145014aa9835e 0x2a4c54886709407 0x2a4e0ab89969523 0x2ad630485090c35))) (q (q (w 0x2e9255bc1530d79 0x142c3be4b0b865a 0x2c7e28686e0962b 0x2c9e0b1815d0d31) (w 0x2d960b181750d1d 0x2dde0ae81570d19 0x2ddc34781690d55 0x2df627c86e896f3)) (q (w 0xd5c1aa8279031d 0x25463c48950970f 0x3325c8c26d1739 0x1a0c48e40cd908e) (w 0x1a340b9866e923b 0x5a44a44b8d971a 0xcdc5c84b9b970a 0x2eb65dd87749723))))) (q (q (q (q (w 0x2ec63ce84670d8d 0x2e9e33f8ba70db1 0x2f060b081730d1d 0x2f04338815d0cd9) (w 0x2f1617388129783 0x1b125e4c42b0d45 0x1b025e5c6a502d2 0x2e6e5cd8b8502d2)) (q (w 0x1dd43b98b5d0af9 0x24545288904979b 0x15643704bd38452 0x2f4a5ebc50d17ab) (w 0x156438e4bd3877a 0x10441f3845697b3 0x122430e860f018e 0x2f4e2308bd317ae))) (q (q (w 0x2f4e5e9815d17ad 0x187430787d50825 0x31c09d8057090a 0x2f4c24286270b86) (w 0x10ac07c8b7917ae 0x28160d98a0497a7 0x2f625edc8f916b5 0xcac5c34bdd885e)) (q (w 0x12ac27e884705c6 0x11fc48a84e909e2 0x28fa5efcbd301f2 0x102c5ef8be1922a) (w 0x211c1718b8697bf 0x2fc5028b6d0612 0x2f7c5ec832f10ce 0x3e423f822917a6)))) (q (q (q (w 0x27f426f89c2940b 0x15641ad8b63031e 0x11fc5f082e704ea 0x137e502840b01f2) (w 0x137c588827517b1 0x8a450282e717a6 0x27f62ad83f489bf 0x28162ad85550ee5)) (q (w 0x1e625c3c2290e39 0x137c4fe4bd38a16 0x27f619b8a4a89bf 0x140619b85010a96) (w 0x1a1436185e30f29 0x152e28687430f2e 0x152c28689250f29 0x152e2aa85590ab6))) (q (q (w 0x152c58b8a030e39 0x152e2ac84df0452 0x13f429583bd0b39 0x119c18f87ab04de) (w 0x1aa43538b770d1a 0xb9c5c2868f0d2e 0x152c17182e905d6 0x9cc4a4454b89be)) (q (w 0x178e1148bdc8b3b 0x156458b454b8a96 0x2d3a26fc4df124b 0x13c2525c5590aaa) (w 0x274c4794b17833a 0x10a4242861f10b2 0x1b0c3b784670a7a 0x2314525850d0f2e))))))) (q (q (q (q (q (q (w 0x25224e9c55b0ab2 0x10a447349498d82 0x1b0c342876f0a7a 0x117a525c50d0f2e) (w 0xc1446ec45d11ba 0x2a444e94b4f89e2 0xcac196859c96ef 0x55c360835706b6)) (q (w 0xba44e9814f16ee 0x2f5c2f1854b09be 0x152e46a890489bf 0x156c2cec8c50452) (w 0x1dc246ac55909be 0x82a4e9c6a50856 0x8a45ec49119222 0x2ab60308aac96ef))) (q (q (w 0xd5c1ad84f70b55 0x52c03780e102f6 0x137c46a817b01c2 0x9bc294835889ef) (w 0x2641cc803a8a53 0x167426f403b812a 0x156c2ac84f705d2 0x13de03a814c8733)) (q (w 0x2aaa2cec07f16a5 0xabc3de45ab81c6 0x23563c28ace8f7b 0x2b02280c1b30a01) (w 0x2d1444f4aab8046 0x28ce0d98a32913f 0x171a31ac4a50c69 0xda42c845c7894a)))) (q (q (q (w 0x18de0af86368b23 0x4a3f4cb450fd1 0xdac59b401382ae 0x84e5a282129583) (w 0x207a51ec3e91479 0x189400786291686 0xc2c1898209159f 0x2cb40bf82c50622)) (q (w 0x4fc0bd847f0aaa 0xe6426f80e901da 0x2dd40cf830a827f 0x23e451e8b4f00f6) (w 0x53423f8559118a 0xe6426f8123027e 0xc242558640827f 0x14ba162c8a309d6))) (q (q (w 0x4fa26fc3af0752 0x292c5ac413f8ab6 0xc4c195827504f2 0x228e4bc835706b6) (w 0x20344a48b9b1591 0x1e3459685690cae 0xb8c546870d16b2 0xabc45182cb05ce)) (q (w 0x25e423f85550ab2 0x4fe2ad8399027e 0xe6607680e90339 0xc4209fc13f16ed) (w 0x273c1cc8657833e 0x5240a387190042 0x87442343998246 0xb061608308843b))))) (q (q (q (q (w 0x4fa066c6410199 0x162459d413f8bc6 0x19060db88510b1a 0x1dea386c2e31729) (w 0x156448d478d8a12 0x23e609f81831147 0xeca48dc13f1145 0x16c44ac89506ea)) (q (w 0x156434286a307a2 0x292e5bb850d17aa 0xfd4525842d1249 0x24962ac879487eb) (w 0x62c0c483f50a1a 0x23e647c814f1236 0x15364ba8a4d0a99 0x23e2217c42f0e39))) (q (q (w 0x31c4cb48f98aaa 0x2cde4ea84529497 0x3b44784b3b892e 0x249c046835a9687) (w 0xe407082e9080a 0x2b0420289270036 0xb22046cbc501c2 0x1fca0e7c29d039e)) (q (w 0x2cda3f9c0ed1556 0x48422f48a5914a 0x249e4ea83f10356 0xfec0d5812108b1) (w 0xf5a229c49308a6 0x249c1ee845308de 0x1fcc10f833b036e 0x221c046835706b6)))) (q (q (q (w 0x8a45b5854a87af 0x14bc1cd8b3a87bb 0xd6411383d1092e 0xf5c17183dd04de) (w 0x2ddc5e2808d0732 0x19ba046c8f91236 0x2664347439982b2 0x1b8c0a886c48737)) (q (w 0xf764c6849687af 0x19c4355816507e9 0xe62229c08d0d1e 0xfd41ccc39b02a2) (w 0x2872046c453011a 0x1dea1fac4930886 0x229424b44538ab2 0x249222cc3e304f2))) (q (q (w 0x4fc4518459011a 0x2362868b7711f2 0xf4432e87851319 0x4fc22985590ffe) (w 0x2ddc04688f90a1a 0x1d72046c5e30aaa 0x14243ca413f8b6a 0x21d222cc79908a7)) (q (w 0xa340cf452f8386 0x178e3c6877c8a97 0x1d02162c2050589 0x28fa39fc73f0852) (w 0x10b4352478d918a 0x10b435147f38ee2 0x1b12443c5090ede 0x228e35286e31496)))))) (q (q (q (q (q (w 0x227c5a284fd15a9 0x29c43d826905c6 0x15640468be11242 0x23e62978b66914b) (w 0x2f8404680a7168a 0x29a48dc8a5069e 0x2d5c04689259576 0x164a493c08d014e)) (q (w 0x71c0c7899980e2 0x3ec493818f1502 0xd3c44f82270676 0x246c472808d014e) (w 0x15645f088a5069a 0x36c56786fe924f 0x91c02482c91556 0x8fc52a49d58626))) (q (q (w 0x15644ea81c70b26 0x189408789a493ab 0x30406d86070de2 0xb240fa80571556) (w 0xc4c12082470092 0xe61fc80388093 0x71c01c82c7020d 0xaa44ea84230092)) (q (w 0x227c113833b01f6 0x249c0c2817b11ca 0xd3c48d80a70ab2 0x2f8404688a5069a) (w 0x2b540fe82c08093 0x2d14490887b1506 0x9a45a288f904d2 0xb1e55f852c81f7)))) (q (q (q (w 0x91c555895f16c6 0x14b424e83b287f3 0xd342ac83f916c6 0x29c13480fb114a) (w 0x2f8402481890306 0x295c0534049811a 0x1a0455b86da81f7 0x89c559434d9522)) (q (w 0x142446a43f98432 0x2d6a452c26112a2 0x25842b748d580ee 0x15be5e280a704d2) (w 0x9bc1ac8b35014d 0x1245f0856f036a 0x292c3704049811a 0x1dbc3a186a30d86))) (q (q (w 0x1dc44518744811b 0x1e0421487748adf 0x23e6214877a9147 0x1af21ebc3d70d49) (w 0x156c024491b82a2 0x24860fa83008093 0x249e559823b076d 0x257e3a285090e85)) (q (w 0x26963cd85090f2d 0xbfa4eac5091725 0x2a0e18f8a1d821e 0x14ba217c42f0091) (w 0xcbc28082c504c2 0xb16024842f118a 0xe6c35581650ce1 0x15b455343998732))))) (q (q (q (q (w 0x60c0bf807f076e 0x22941ad439b97b2 0x124599839b0e1a 0x7d417e439b97b2) (w 0x2e243e08682885f 0x25445ac8ad51726 0x2f640248501170a 0xb9c17482e30596)) (q (w 0xd440bf8183029e 0x27544a8452f8736 0xb9c297884d0f83 0x2f64024839b05c6) (w 0x2e1431d89488737 0xcd40cc81f515b2 0xd5440482450626 0x14be0c7826700e2))) (q (q (w 0xdd42e1851f0275 0x31c3ee84a10c4e 0x1b843bd86850f9a 0x1286284876f0d46) (w 0x257a31dc3e7175d 0x14041cd82c50a5e 0x1f02297c04917b2 0x140429782e305ce)) (q (w 0x1e841f242e38092 0x26843e6c3b70a5f 0x189c2e1813900ae 0x1dec450868512e2) (w 0x202646285090dc2 0xd5430d85871281 0x13a43e6823b00fa 0x2f6c40489a109e2)))) (q (q (q (w 0xba45ec88c50736 0xb140a782e3030a 0x10a43be42e38092 0x1e52174c7990ee2) (w 0xba4284876f11f2 0x11cc22b42e385c6 0x31c3e6c41107ce 0x2342de86130d46)) (q (w 0x6240a785090dc2 0x184c3e6408d91b2 0x1b8c35285bd018e 0x53c04687710ade) (w 0x1241cd82c50312 0x221c229408d85c6 0xb143f98798858b 0x2361718189011a))) (q (q (w 0xd6a162c73f0e8d 0x2cbc3e042e384c2 0x124046870d109a 0x124251855b17b2) (w 0xe6e19b8ba4811b 0x2eda046c5590119 0x86c01d445380c6 0x2d9436a421b848a)) (q (w 0x5cc33d456f964e 0x1d5428487568e1b 0x2b7c0bb8af68e7f 0x1f360ba86908f83) (w 0x1e323f9c5090d45 0x88c454478d8ab6 0x1dc1228ab3076e 0x1f040a54887840e)))))))))) (q (q (w 0x268a3e0c14f01c2 0x141c4a048a580da 0x23e60b786c491b3 0x268e214855b0269) (w 0x6724eac9eb0da9 0x27ae186830b051a 0x1fea494c0e11251 0x117c22e83e708c2)) (q (w 0x118444988308ff7 0x1c3638686989063 0x2a9e0a78b4d12ce 0x1a443038929028d) (w 0x3840b486989557 0x11c0a7814b0d6e 0x2b3e070868c956f 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,163425615864559321056148537350),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(9,2535548817783202240660741470543901),(15,569517707961641409315949715604),(18,1704071),(27,954875282531164297),(28,8892123369431062618246),(29,435805674616520401644369838214),(30,117660227911766),(36,138555109679287),(47,132506721984657),(70,16644579511),(79,64684652639370260715405398),(82,13652112894997371207764),(83,1425454),(92,139104395854000),(95,139104932995265),(102,76472970675220451356410024),(104,1085491220019667089),(105,16926990841650492131713038),(110,68916704763853643288092819),(122,1026944424662933657),(125,15436570670),(138,9187505493131415617696),(139,14020088496554242416693),(140,2329486767356351424437063343924869841002446768916767563810),(154,117660630597718),(159,188030850195478),(204,9335016377732847435862),(205,1139543212379472041),(206,94018043199622),(207,98416089710726),(208,124804368777350),(210,1026944424863801489),(211,92918531571846),(212,95117554827398),(213,99515601338502),(220,23757373539),(224,10847144907794660253702),(230,819750800968704134),(231,57128534202868602909147270),(232,1035927981128999046),(242,7896026205551489368087),(251,9335174032310597877969),(252,117659422040150),(253,94911671369464737698267180),(261,837765199746654346),(264,212523165492200682788326650029407069528578917757329434),(265,1085489020795486384),(267,1450157),(269,3570137421548684402711922130141318),(270,1067478468093370536),(278,123709823778905),(286,100067437764751),(294,16108011548),(295,102816485294234),(297,931024605758134528723592339478),(298,126453434687504),(312,8892294512816187121750),(315,132506654679185),(327,100067639189650),(328,56221839838157080735432850),(329,9335169519364047372441),(331,1116992773347090489),(341,1139545410664841397),(345,1121502422705299616),(346,132506722246832),(352,846779546699489450),(354,9150593984536695742522),(355,72846267097939996992471174),(362,9335079445721628868768),(367,2028399433919380983149711151349784),(369,869295894897696928),(372,9150666047630171045977),(387,564558995484809328130700501135),(396,11437526291494759424041),(400,123617277192009961460531234),(401,123315045737123898500644930),(422,123155906691105),(433,931039717331005828323848421453),(434,14794739153262386675778),(445,132504641192071),(447,14564114486),(454,15302082702),(457,7416487435123968778406),(458,15302598860),(460,86871620321313),(461,1139516820207960209),(463,1049431081818857606),(465,96768768655495),(466,1085492868750647441),(470,53199082463660704275710088),(474,623994324093805683558004875406),(481,15302672523),(491,1080950782188978209),(493,7708187232019566117512123920121888),(494,8412728721890614706329),(500,16175087821),(506,8892357587952867737753),(508,15436587181),(513,1139543212178481356),(514,8301904128513366237320),(527,896316391606640786),(528,1139536064480428174),(535,1414224295265525810),(544,136904500322521),(546,1121521666105114777),(547,1121521666642092236),(550,1121502421899804825),(551,1117015867454570701),(552,1035908187906162735),(553,96768768483467),(556,136355549855864),(557,1414215499172503607),(577,132506453704913),(581,299616551934913576221182001177),(582,1139544861982597307),(583,75264192573692292235722913),(590,136355079839911),(591,1859799),(592,39881505382418137032367219099860402208),(593,16980517094),(600,139104060121269),(607,128107064909992),(608,128106460790951),(611,12987016787981905428497),(612,100066833784974),(615,1085494517279621265),(617,13282160193960348811304),(619,963875879145185297),(623,1085495068377850032),(624,1080992019110232245),(625,1117020816129196200),(626,1117024664621293736),(635,87421510402187),(640,139104865493165),(643,138554573078749),(647,213862528630830),(650,4612231016111217016920),(651,9335016373882610393174),(653,16174997705),(655,1622031),(660,1085495066498539680),(663,8855446076609772257422),(671,11806461178467179749408),(672,1116992767508553756),(675,96718529974000387191210001),(676,138555110105300),(677,842273747645841542),(678,1139547060267614388),(679,10588822942266880737311),(688,4381495706021261461097490666356870),(694,1080987070703468686),(695,864778000075071521),(696,6369444191570174142607773384761394),(705,596758433233548811791408177292),(706,4464634540575668502610),(708,1139547061341618381),(712,9187564041576979701936),(713,126458199654534),(714,96218677297287),(715,14942159955973048975366),(716,79171347292193),(717,102816082411559),(718,96217066496030),(719,9298023807094487400602),(720,869291496448450713),(721,1932097572630560800),(722,3547451),(723,1445687919737495574),(724,3481873),(725,968361341193633816),(726,3547417),(727,1445673074652561422),(729,3416349),(730,188022327369750),(731,3547421),(732,3383583),(736,3514655),(737,3547423),(738,14499591230488700059682),(739,33853944681719847509622818),(740,139104395952341),(741,1121528812326486185),(742,102816082608267),(745,247603725590029681966163705866),(747,3481903),(748,37781330205429911982964758),(750,3449143),(752,3547447),(753,131956832206944),(755,3383611),(756,3416379),(758,12550758446),(760,13872496542762679066649),(761,80273610948675),(765,896312544523829383),(767,3547457),(768,14647165200672710262850),(769,26296202859679909463449626),(770,96218677321867),(771,711649014735487006),(772,1035908187906162790),(773,122408351372412926619615298),(774,3187027),(775,3383639),(777,3449175),(778,3514711),(781,1080944184179867760),(785,64684652643872754857623598),(786,80273610948636),(788,1116972981198831736),(791,138553901154351),(793,8892294512816187367510),(794,33853944717761840547381292),(795,2398346971400487747601),(796,9334921798841869369497),(797,761939),(798,1418702609883955260),(799,37783396371375504784556064),(800,9335169526509195460789),(801,176483629695074),(802,3416435),(803,842269348726972551),(806,11806208973589243494429),(809,102816753819802),(810,1121528813870096557),(811,6899847980176219652230),(813,4464634531228745654297),(814,126458200195277),(816,12987052816778924843040),(817,9150670557827942441133),(821,3383667),(825,9335169519364047798472),(826,139104396017873),(840,684627416971264024),(855,1425521),(870,131951998918686),(871,8265010643666361106462),(884,1085497268072095913),(885,12987052816778589241376),(887,819735405792378934),(888,837749804301860922),(890,864771402066083904),(891,36573843362462369216593952),(892,136905372278929),(893,963869287847886934),(895,1008886590141939808),(897,596758433233301074223644999712),(899,7379494858986439647366),(901,15503581319),(902,7084234350619175419937),(903,131953610571830),(904,126456723521600),(908,824246703410593939),(909,139104395993304),(910,16108011694),(911,788225053955334286),(912,1103488024195801248),(913,37783396411922746716946464),(927,131956831944768),(966,138554573111479),(975,132502896615566),(976,1646734),(977,2629919),(978,1445673074652561430),(979,9150621011629736509529),(980,1292568831210160160),(981,131951596265496),(982,13758505102),(983,13758750865),(984,19647110820264355939139598),(985,3449209),(986,3088705),(987,1445722008624889912),(988,36574286156377732283760672),(989,1116998270905163831),(990,711652309847171095),(991,36574286124867380446691360),(992,475424289898909977107539697697),(993,36574286124865180886564896),(994,2892063),(995,3088695),(996,2892091),(997,1589803657770385434),(998,45944568216195854194188321),(999,125358554357905),(1000,102816082608270),(1001,11179118752074287013902),(1002,1163335),(1003,1080925487582650427),(1004,770202401591640094),(1005,87971601784967),(1006,12987016787981636935697),(1007,1008911880251637793),(1008,896295497529737232),(1009,11437526296992653131814),(1010,1139540462862344379),(1011,11806479192865622130736),(1012,1085495067773821104),(1013,10551974489564368805902),(1014,2629947),(1015,824255500577480846),(1016,16174915754),(1017,126454038667288),(1018,139104396050640),(1019,16980517090),(1020,19647258394216945615552526),(1021,5682034072250747191318),(1022,842269899086971035),(1023,132506252411040),(1024,968361891486449817),(1025,968361891486441614),(1026,96218006151322),(1027,963850593868234838),(1028,42041703714522965661558434642554191904),(1029,3121523),(1030,3514721),(1031,2892097),(1032,29319845686888028388589600),(1033,1085473625417785504),(1034,1085491219751575712),(1035,160949132097927575430135726094),(1036,1292586425543950368),(1037,106114683740217),(1038,2580767),(1039,1134987379708313724),(1040,9298028310144627409056),(1041,125359426871505),(1042,1139536065151565984),(1043,15503909072),(1044,1139536065151107225),(1045,1139536065151606984),(1046,1139531664957218976),(1047,9335092958169509978266),(1048,4665501434556062520358213310087200),(1049,125359426797777),(1050,3383607),(1051,37783211944479808718897181),(1052,2629943),(1053,2810167),(1054,1292563883072208918),(1055,16980418780),(1056,2810143),(1057,26599578080260235488083990),(1058,106114684551229),(1059,1026919682631098536),(1060,7896026205551691227270),(1061,138542827675707),(1062,1139516820342284448),(1063,9150548936445525671993),(1064,139103523545288),(1065,1396148323769171990),(1066,9150593984536427307062),(1067,131954280759343),(1068,3416445),(1069,9150593972441799458873),(1070,2434136759790973803798492227059736),(1071,102815075917963),(1072,96768768688287),(1073,14315123807345938333762),(1074,1067478470241165512),(1075,16980418748),(1076,96218408804491),(1077,87971601784979),(1078,842261101920067731),(1079,1139516821147631770),(1080,1139516821147566234),(1081,102815008735374),(1082,102816149790886),(1083,15839223983),(1084,96217939001494),(1085,1085473625686343855),(1086,103915594293390),(1087,1139541008456212510),(1088,1135039055009423421),(1089,1414163272303042586),(1090,118208238706835),(1091,1135039062929170571),(1092,9150301218122102784120),(1093,596758430023418982762189094944),(1094,123708816875679),(1095,1139543209829310624),(1096,121508115685522),(1097,1035930175722233917),(1098,62867389638748451813662734),(1099,15101173958),(1100,1026944424931434696),(1101,7121262966551994310710),(1102,121508115734677),(1103,9150670557827942449320),(1104,1035930179480633371),(1105,9298167937122211668057),(1106,788217356233130129),(1107,1548461),(1108,1135039063399211180),(1109,1080987070167130256),(1110,127007552839815),(1111,1116994424628682904),(1112,1711436585998450748),(1113,37783396389389903294038048),(1114,1715907196183052320),(1115,37783211921949166198521888),(1116,14429667475),(1117,14429569159),(1118,1135011022429954220),(1119,11437508292489815449622),(1120,2028448957264014187361744988487686),(1121,16616688715103144019930474951534026758),(1122,1884387),(1123,1135043456143368222),(1124,3088755),(1125,8892398114299515830358),(1126,1135024761694109782),(1127,977373487780929670),(1128,8053899350),(1129,16710942806),(1130,126458199924875),(1131,1666400589724663858),(1132,138554573078675),(1133,1008893738108371040),(1134,138553499156634),(1135,1396148323836420118),(1136,1116976274834137143),(1137,1445688469694529562),(1138,9298244486775166140585),(1139,37783211944479808718872593),(1140,37783211994024354570240032),(1141,138553767682202),(1142,1878033483897847834),(1143,9335174027361922941128),(1144,87971601760391),(1145,14020088509751603503133),(1146,15167873163),(1147,74961665682618988334882871),(1148,1080925489730166817),(1149,299610809352780439751368302624),(1150,139104396001450),(1151,203426093613106),(1152,11812593799),(1153,102816149790862),(1154,124257297612938),(1155,139104597450972),(1156,7084261359569871495198),(1157,16710811702),(1158,139103389327549),(1159,1666385743700254775),(1160,6862972516324592582815),(1161,2040035),(1162,1859767),(1163,139103523455176),(1164,14429937811),(1165,1008859095303970841),(1166,810742502202146832),(1167,134704537428114),(1168,1414224295265525786),(1169,128107064926350),(1170,8892366589100714672174),(1171,1062975969856725167),(1172,6752197464743073595422),(1173,247614002861624614445631684626),(1174,1693488158186602552),(1175,1013416029702013078),(1176,1026944423790387353),(1177,132506252443864),(1178,87420973473838),(1179,87971601760302),(1180,1139544860908855483),(1181,1080959577744744497),(1182,8154420235271450837128),(1183,15503909006),(1184,1802387),(1185,864759852227338299),(1186,1026942225639637192),(1187,13960077471),(1188,98967590600732),(1189,8855301946026721869968),(1190,74962293209726508034818248),(1191,1026944424662982860),(1192,1080962878159519856),(1193,13288857735),(1194,125359426871496),(1195,13872496542762007986201),(1196,13872514559909296537625),(1197,96218408665227),(1198,13288988831),(1199,131956831895610),(1200,106115020226720),(1201,74960522106096258303393944),(1202,134702725243050),(1203,720663361889640587),(1204,1013428677173059743),(1205,9150598488137598763160),(1206,1418702610219368508),(1207,1013397337668722827),(1208,12987016787981636993041),(1209,1013412731167121555),(1210,139104597319868),(1211,6715398548333900587023),(1212,1085473625619144864),(1213,15235342503),(1214,1418651476888338446),(1215,1013430876196315281),(1216,1292566082363932698),(1217,16712073390),(1218,16926990841650492131688462),(1219,11806479192865420607517),(1220,103366643826847),(1221,1085497268139204777),(1222,1026944424662892697),(1223,132505110650929),(1224,87971601760401),(1225,29319698112917294823981078),(1226,29319698112917294823981070),(1227,10551803340134145040406),(1228,1035945573784625286),(1229,70427603630808318149271692),(1230,132506721845421),(1231,900821639964467334),(1232,16980394189),(1233,7084387494448593641561),(1234,138554573111420),(1235,1292563883072307222),(1236,132506990280849),(1237,26599578134303431016497166),(1238,26599578080272879938953242),(1239,15839125643),(1240,869295894494970001),(1241,240188176162112115190383509530),(1242,87421510402081),(1243,663623),(1244,1085481872358973600),(1245,16175079559),(1246,1013416031648391321),(1247,963870386016215063),(1248,846779546028163211),(1249,126458200195272),(1250,1589788262728417294),(1251,10551929453568162258970),(1252,130307229155533),(1253,15101214925),(1254,102816284008602),(1255,963873134930444427),(1256,11437373169657520209951),(1257,8855401009271242760281),(1258,864777996383813665),(1259,15101239506),(1260,126456722620463),(1261,1418702609883824188),(1262,1121528814205984976),(1263,139104395952309),(1264,138554573078732),(1265,10551929453568162258958),(1266,94018647244934),(1267,792729753094414482),(1268,720663361621205127),(1269,6936818045460759527558),(1270,102816283836555),(1271,837722860897443871),(1272,1116992771535577142),(1273,1085473625686147217),(1274,7504778786271530248286716805054498),(1275,1859751),(1276,132506990485703),(1277,139104395796656),(1278,139104597057709),(1279,37781330205425513064038426),(1280,37783211944482009621430304),(1281,1085473625417654417),(1282,12281905238),(1283,1933542),(1284,100065289355297),(1285,14765482123),(1286,103916064104594),(1287,6899902037117254189202),(1288,842273197286178962),(1289,29319845686869884500394006),(1290,139104395927753),(1291,14765703380),(1292,936857586359476391),(1293,15101247693),(1294,11584825526706189361181),(1295,37782916796570231252451357),(1296,11806479192865622130720),(1297,11806479192865622065184),(1298,846779546498138282),(1299,7084346957107501006992),(1300,1666400589724794962),(1301,10551803340134145040398),(1302,10551785325185745502233),(1303,125358352957594),(1304,761883),(1305,1139547061341356205),(1306,1085473625619234989),(1307,1414215499172503594),(1308,963817601472126993),(1309,14765703373),(1310,138553633456333),(1311,138554573078742),(1312,87971601793169),(1313,126458401571024),(1314,1085463728604979342),(1315,1085463728873529489),(1316,80274080784430),(1317,86441406101644783734988825),(1318,2007253),(1319,103366643802266),(1320,15168307339),(1321,15503851721),(1322,1884330),(1323,15436570799),(1324,931027628072796158036596424736),(1325,8892398111550401233038),(1326,13288988811),(1327,8486322025257252274310),(1328,8486322025255373201542),(1329,1040440927074992270),(1330,1040440927074762891),(1331,1139544860908757171),(1332,37783396371375504717447200),(1333,114362498277535),(1334,1585388571379564576),(1335,123709823385745),(1336,1139535513248047272),(1337,869287647553724561),(1338,55012028466725677628964918),(1339,8855306450176104865846),(1340,1139516820744831129),(1341,1013424277582774326),(1342,1013409982455095350),(1343,819708464468508697),(1344,96768768655505),(1345,11585118260681968443421),(1346,869295894964723857),(1347,1040428282691272873),(1348,103366643761299),(1349,1085497266528559277),(1350,869296444452053046),(1351,227055728476210),(1352,86871083065377),(1353,10551974491763392094230),(1354,16174883014),(1355,1135030262003892257),(1356,116009148244110),(1357,67707778714526292569571424),(1358,788210208669253766),(1359,72846045570359781772951696),(1360,126458199195695),(1361,1396148323836420134),(1362,11806208973588706598929),(1363,475424289308591641050827194401),(1364,1080963428250927248),(1365,453134417093488541903500853272),(1366,87971601719435),(1367,123709554950289),(1368,990855693655752746),(1369,15839576234),(1370,1080990364205138054),(1371,475424289308596144650454564897),(1372,14362558610),(1373,8892366589101788618886),(1374,127007552954503),(1375,1049465171377447046),(1376,1085491218744606873),(1377,136905372827849),(1378,106114214731921),(1379,1080966175754420251),(1380,12987070831177165439005),(1381,132506319167658),(1382,26296202859679909463449614),(1383,824246153116876824),(1384,68915892971992665942253714),(1385,788217906391621767),(1386,8412526042313250930856),(1387,846779546095444138),(1388,810742502202261534),(1389,1139547061005811892),(1390,864790096045736000),(1392,815247750492995727),(1393,12013748371),(1394,102816753819818),(1395,101716571013289),(1396,87421443252359),(1397,9334894774494990540970),(1398,96218878623886),(1399,139103388950701),(1400,783709904556113953),(1401,1414224301640867890),(1402,139104396050608),(1404,788217356300238983),(1405,103366643761311),(1406,1134986279055695888),(1407,869297544567840928),(1408,55617118610871343442477204),(1409,15168135343),(1410,1121502421899878560),(1411,15638069449),(1412,1026944424327389329),(1413,869297544030847121),(1414,1040437629345456297),(1415,126455515430942),(1416,1139516821147680944),(1417,1139540463399272636),(1418,131956428505135),(1419,124254612963462),(1420,10847144907794660253719),(1421,1139547611096924190),(1422,139104597450940),(1423,126454440779806),(1424,1013418779554856990),(1425,13960077457),(1426,15100928145),(1427,864774697848676383),(1428,9150404799260976144438),(1429,1117015863091470423),(1430,1117015867252736089),(1432,1670904189016703036),(1436,8412728725739174199456),(1437,74961702814824861019668632),(1438,29319845686888028321480733),(1439,102265185853575),(1440,37783211921949165929889821),(1441,100616052662407),(1442,16175112368),(1443,864744459064320025),(1444,792729752087707787),(1445,76471679385112646035685406),(1448,6752296548333794738314),(1450,564555066033151200969620537478),(1453,126458199654539),(1454,1135024761962668118),(1455,132506319462577),(1456,103366643810479),(1457,1085482419967213720),(1459,68915893012529460567990440),(1460,1139543211641413819),(1461,124806650757288),(1462,8412557571359201657000),(1463,1135039055613829232),(1464,9150548930945954291766),(1465,13872496542763753201720),(1466,12617998483),(1467,16107626543),(1468,86871619936289),(1469,846779546699481258),(1470,1139543212379611305),(1471,842270998598623371),(1472,824254950485901447),(1473,1040437628540108969),(1475,16108011567),(1476,1008905284121591904),(1477,5387097863744826122273),(1478,83572548182049),(1479,1008885483583037465),(1480,1139516820207952017),(1481,1035926881885814886),(1483,132506721845393),(1484,11437373169657520111647),(1485,6641602578040524382241),(1486,869298093987979409),(1487,4888617825280942901733359482241056),(1488,869298093920878737),(1489,128108608643280),(1491,708166385832406592823859871770),(1492,1013416029702013070),(1493,123617129618052973334986786),(1494,1135024760351858774),(1495,1720413),(1496,1135043453593067613),(1497,9335016375533689962582),(1498,788217906391629969),(1500,69823362077430136337154134),(1501,963839046244343894),(1502,100617126535303),(1503,13959831691),(1504,711652313672720417),(1505,1026944424864317652),(1507,1085491219751231641),(1508,8486186877131357364311),(1509,1080947480969617441),(1510,114857251139413282717876284),(1511,8053989462),(1512,23757463651),(1513,136355548954671),(1517,126459005550731)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2520897,get4 s2520897 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2520897 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2b7e05689290d21 0xf9257bc0330015 0x1e8402684ff0122 0x2acc03b8245076e) (w 0x81c278404d840e 0x13623f804c8123 0x295227fc71d0f1a 0x13fe27f8ab38096)) (q (w 0x2cbe102828d0621 0x36c07489990941 0x1c440440db88fe 0x11fc06d8879071a) (w 0x36e59785090f0a 0x18842ff87b314b1 0x146437b44a18c4e 0x128625084890a3a))) (q (q (w 0x2cbc4d1855b01b5 0x1c743c6808d156a 0x49455a40db89fe 0x95228ec0db09fe) (w 0x115c2c9883104b2 0x36c55a80b31346 0x23427f85090eaa 0x1aaa06dc55b0a3a)) (q (w 0x9564ea816f02c6 0x13fe3aa81630dc1 0x40228ec1751555 0x1b0a37bc105119e) (w 0x14243c2c75502de 0x1f3206dc08d01b6 0x21e23e0c6f50f82 0x1e34026861b01d2)))) (q (q (q (w 0x186a3e6c0db0e3a 0x36c3e68121023a 0x186c597871c8f9b 0x2b1c4e2480981b6) (w 0xe342308057090a 0x134404878908ba 0x1c7406d87cd0dc6 0x156c174404d8f1a)) (q (w 0x36c23f804d1013 0x2712418cab3009b 0x11843d0848500ae 0x2cc4048457122e) (w 0x1e3423f88310c36 0x36c3e686e30f12 0x1d5c47c804d021a 0x13622c808d01b6))) (q (q (w 0x195a06dc653039d 0x13b20e7cb2f040a 0x81c03b83b714b6 0x195e27e866289db) (w 0x273a331c50d014d 0x27044f5478d8012 0x2cbc4e781ce8f9b 0x1e363c689ea839f)) (q (w 0x14f4500846108b9 0x29c3c683130c5e 0x2a820e7c55b039e 0x73c053855b0852) (w 0x1320e7c8c51606 0x73e0e788c50fee 0x1e5c3c6c3170e45 0x1174230850d0e86))))) (q (q (q (q (w 0x2340e78711014e 0x202604681cf1346 0x1174279846111d1 0x20c6462853d09d2) (w 0xfbc24182c70765 0x117440f823b07fa 0x13b41c6845f09e2 0x202446288310f22)) (q (w 0x73c04689a3009a 0xb1e1508a66839f 0x13446287f7039d 0x13b624183b2839f) (w 0x1e463ad84670d6d 0xc9423384290e45 0x156c40f86f5100e 0x23447a81250c4a))) (q (q (w 0x2d6a404c8c5039e 0x231458b481f808e 0x233e18f87229063 0x1e463ad86b70f22) (w 0xc9441b48e98e76 0x212c5d78a00906f 0x20de29e88370d6a 0x13c423081f51365)) (q (w 0x20dc3a4884b08ae 0x43441880b311d2 0x20244d188c511ea 0xb220e7c1cf011a) (w 0xa8c19c48098596 0x23143fb81ce9063 0x5d433641cf809a 0x3844b3883782ee)))) (q (q (q (w 0x1bd2070c14f154e 0x1c640a380e10a3a 0x13fa070c14f0266 0x29c070851d8a1a) (w 0x2b3a38cc1cf011a 0x2adc0a5816f02ea 0x2642474c14f008e 0x5dc0ba800f15be)) (q (w 0x23a4099814f0dea 0x5dc037866e91f3 0x2b40a589d902de 0x2340e7814f11f2) (w 0x29a38cc719014e 0x73c04687190a3a 0x1c661ea8bbe8a3b 0x23e637a816f0c49))) (q (q (w 0x73c070808d04a9 0x5b433d40e1811a 0x1b44b3c5990d6e 0x23a43e080ad0296) (w 0xd41c247c1829e 0xf541dc809b070b 0x9ac2b7814f00e2 0x1f042ad847f0fbe)) (q (w 0x14740e7808d01c2 0x28bc1d9404d809a 0x73e4718aa481c3 0xeec48283831189) (w 0x48427b451d8006 0x238e03f8a9c8f83 0x273a101c2030621 0x235a474c009024e)))))) (q (q (q (q (q (w 0x12ac29349998cd6 0x22d42bd44a98952 0x253c20b89ca916b 0x253427d894e882f) (w 0x10e64998439104e 0x2020f2c7bd03c9 0x9bc42347bd8476 0x29443de84f0908f)) (q (w 0x268e0b5866c8f7b 0x19ba4d9c0ef13d1 0x1a324e0c16702e2 0x5c435249a39346) (w 0xc9445949c58d0e 0x272e0d08b169167 0x25c04d822100a9 0x273e0be84928443))) (q (q (w 0x275608d811f0c35 0xd6c1ac88af1179 0x22f608f896e915f 0x3bc0a6c07b0299) (w 0x27a61d584e892df 0x1c9a4d1c9c11345 0x55433747bb8f76 0x2e3c36d49c182be)) (q (w 0x1b52500cbc10d3e 0x296635b869902a2 0x1a0252dc15b0d19 0x20de41b869f02e2) (w 0x2b62533c2751609 0x14b429584dd09fa 0xea41d7894c954f 0x2ace13c89609557)))) (q (q (q (w 0xec61d483b11335 0xbf24cdc15514b5 0xbcc1714a5b8502 0x2ade1ef849685c7) (w 0x2b3e1ef8187092d 0x1d3c35e81550db5 0x20f409b425584aa 0x133e13584ce907b)) (q (w 0x1c3641b870d0e9d 0x1d5a41bc18b156d 0xa5c1a447d78fae 0x1a3c0b386aa956f) (w 0x2b5a4cdca591336 0x29661a2824b0626 0x2b7e1ef8181092d 0x2cbe355816b0ce1))) (q (q (w 0x1df252cca590691 0x211a599c6c502de 0x13e4589484784ea 0x2cba59bc867166b) (w 0x25b417f49c19382 0x15c0dd824292db 0xd2409d82bd0496 0x90e2ff85c30bc2)) (q (w 0xb0c0cf80210491 0x845c04b2f851a 0x26fc0f286d0969b 0x10ec1e88a4283cb) (w 0x21064208414937f 0x742521c9550921 0xbbc56a40238046 0x16bc55242ef85ea))))) (q (q (q (q (w 0x28446045af821e 0x141454543f787ee 0x2a2e2338b409183 0x30c07e80a1026d) (w 0x30e13a82128143 0x2d224f6c11f13d9 0x15540244b418012 0x2d3e0bd81469693)) (q (w 0x1f425a9c4330909 0x1dc0cf4b57838e 0x2b41884b598b2a 0x1343ac4b65851a) (w 0x2a3e547861c9703 0x180a5c2c8410279 0x2c6c3724603821e 0x2a6654c83f0971f))) (q (q (w 0x13c4047823b144d 0x1c5aa4b95876e 0x1e7e3cf8b558016 0x120c1b989dd0cb9) (w 0x92405349dd9586 0x8541078300974b 0x85614b87ba841f 0xb5214bc47b0b11)) (q (w 0xb522c4c18115be 0x136c29642d5902a 0x205628687428f77 0x23ba5d7c8510b19) (w 0x154c32e84f91586 0x7da32ec4a90aa2 0x20420fbc907095a 0x118418981770496)))) (q (q (q (w 0x1de44338683168a 0x21420bbc753107e 0xf541e88177079a 0x5de32e81f7077a) (w 0x1c7a0fbc20514b1 0x2b8c18844ad83fe 0x1b6409c810d026a 0x1d341a385f50b72)) (q (w 0xa1c495465d80ae 0x14cc234846b0716 0x2f3431f85670a6a 0x1dcc3ae876b16ba) (w 0x21642fa866b0eea 0xd0c2fc87b30bee 0x1aec0b5824b0626 0x126c10283090662))) (q (q (w 0x9ac33f82690e9a 0x232c4d443438c66 0x1da2138c27704e2 0x14b415a83bd090e) (w 0xcb413a8b6a88d3 0x12e42a3874d08d2 0x9c433f85590e56 0x12f44ce86fa88d3)) (q (w 0x8143198241150e 0xf444dc8b6a88d7 0x5b43a68769065a 0x53c138867f02d6) (w 0x9c6235871508d2 0x1a6034802f0135 0x9e41ad82eb0091 0x53c09a803d0a2e))))))) (q (q (q (q (q (q (w 0x34406184968093 0x5443b486d907c6 0x1aec179869d02d2 0x2c2c4b0835b0df6) (w 0x30e024814f04f2 0x25cc57488bd100d 0x554175c7690db2 0x30c3a6804902de)) (q (w 0x1d3435d81670d3a 0x242c04640498186 0x7e2061c03d055e 0x1243b8896104ce) (w 0x1bc5d44049829e 0x5a43b481510db2 0xd6c179869d0d76 0x2c2c02486fb04e6))) (q (q (w 0x252234c14f0186 0x46c02a880700ce 0x1b644b58469023e 0x1a740b481510ed2) (w 0xd6c17981ed0d76 0x12437d8273160a 0x1260a780c31616 0x5bc0aa82eb0d39)) (q (w 0x1243a6813502ce 0x5b435d40498d76 0x19e024867f0ed2 0x1aec0a987db0db1) (w 0x30e024867f029e 0x1aea159c2b30119 0x30c175c69d02ca 0xbaa061c0490cfe)))) (q (q (q (w 0x19c024867f080a 0x53c173835b03d2 0x19c51c86d880cf 0x2d22033c0490cfe) (w 0x53c15980670332 0x21b442f880680cf 0x54c0b286d90d3a 0x53c033803d0d76)) (q (w 0x135c06180490cfe 0x26a024c0490cfe 0xcb437d406787aa 0x8c12040c38656) (w 0x5f44144023848a 0x7a63e783b68333 0xa3a159ca5306e5 0x1124567428f816a))) (q (q (w 0xbae0d2882b05cf 0x1d3439582d3179d 0x11a619286ba880b 0x12442c685431065) (w 0x49c3858806897b 0x72c2ca44d7824a 0x1dbc26b89cc8a2f 0x20d415c85090502)) (q (w 0x101402481f70bea 0xf40fc872b0e9a 0x13c458688c4880b 0x1b6226bc2050186) (w 0x2b842e185478272 0x14d43e8864b00ae 0x126c02488cd098a 0x293c0868a89095e))))) (q (q (q (q (w 0x81427883090502 0x81451284f1118a 0x101401e81f909ae 0x5045dc82488c67) (w 0x13143e8411f823e 0x187426387688c7f 0x15c09c85b908e6 0x1b64230810d0092)) (q (w 0x1a0c31f84f08d07 0x99c33f8a89023e 0xc2404f8a4f15ae 0x18cc1638a55040a) (w 0x81426b8309144a 0x27e01e81f9080a 0x2a240238595100d 0x1f441208623149e))) (q (q (w 0x7e411482fb040a 0x47e04f81bb007a 0xf4102891309e1 0x1fc32e42c783f2) (w 0x47c0248313141a 0x814120824b0fa2 0x7e404f81bb007a 0x6cc323827e880b)) (q (w 0x28940238807035e 0x47c2888a4f1512 0xf410282410fa2 0x135e0fc809f0376) (w 0x4e440380790db1 0x28344e6810d008e 0x27c0dd87d100ae 0x213c0fb85f50b72)))) (q (q (q (w 0x7e408f874d058e 0x1e626b803d0092 0x124086811b0a8d 0x151c20289cc8a8f) (w 0x1f4402b84d700f2 0x17d42dc809f0376 0x1d34163884f03ee 0xf402481f9023e)) (q (w 0xcc44b2858a80f3 0x47e2588ada813f 0x261a0fbcb030079 0x1243a6884f0f6e) (w 0x190c1a141f98abe 0x9a43a6884f0692 0x1dc439580490496 0xb1e01e849b00f2))) (q (q (w 0x2b5c14e87fd1399 0x15443b98b5d058e 0x1e43b888c508d6 0xa7601e81f7040a) (w 0x81414e84f9013d 0xf40fb88c508d6 0x13ba04fc0790ee2 0x7de03c877109f2)) (q (w 0x2c4c1d2827b13f5 0x92c26687b8853b 0xa74163c52b0a4e 0x1bec2a28773109e) (w 0x14ec3a6876d0092 0x13e42c5858f080e 0x2b6a14ec0790ee2 0x23140d784f90aa2)))))) (q (q (q (q (q (w 0x121c23085c88687 0x20341e884830ed2 0xd0c18983470bfa 0x12426c87f5077a) (w 0x92c3a688c50eda 0x1bec198829c8687 0xd0c0cd429d807a 0x1e43b8809f053a)) (q (w 0xf40fb8201118a 0xa763b6848283ef 0xa741a1c4b90a4d 0x7dc3f2848d080e) (w 0x1e43b8803d09f2 0xd0c3b841f7918a 0x2e9a14ec8c500f2 0x14d432585c315f6))) (q (q (w 0xa0413c877316ba 0xc241aa8551021a 0x1242738b7b061a 0x27c38a80790ee2) (w 0xf40fb88c50936 0x10165dd87688687 0x5ec185810d174d 0x280c29a83570502)) (q (w 0x1a742e1866b05da 0x121c24586270c3a 0x2d741e88769080a 0x23441de87750092) (w 0x1c543958343053a 0x1e43b8849b013e 0xf40fb88c5095e 0x139c37486fa853b)))) (q (q (q (w 0x1dc414e8a250402 0xa7601e88c500f2 0x9c415a84670ed1 0x19a433385ff101a) (w 0x13cc3b98b5d0af6 0x1ba42a882750d76 0xc4c061832b09b2 0x1e43b8803d053a)) (q (w 0x9c60fb8775118a 0x1241698b5d1169 0x2a2c35d429d8eea 0x1dc402483d10ed2) (w 0x1cac169877500f2 0x7dc5ae82710e9a 0x13cc234829c8687 0x213c5ae8343058e))) (q (q (w 0x1dc439580490ee6 0x1d340fb877500f2 0x7de462855104e2 0x143427988cd0af1) (w 0x21643ba809f0e2a 0xef402484870c3e 0x1e43b883d10ed2 0x1da427484f9175a)) (q (w 0x7dc03c877107a2 0xa7650c84ca84e3 0xc2c08d87bd076d 0xa741c188070516) (w 0x9d437d80c314a2 0x149c11181f700be 0xf403c87710a5a 0x108c49984048237))))) (q (q (q (q (w 0x1ecc2bc856908c2 0xd242fb85f910b2 0x1243b98b5d109e 0x1d343ba80790ee2) (w 0x1dbc3fa811b0aa2 0x14b4279824b0a1a 0x1c5403c87710a4e 0x162a08dc271013e)) (q (w 0xb1c29d8b5d1766 0x7e435d42238092 0x88c27c877516ba 0x9c401e874d109e) (w 0x13543b984d9099a 0x7e603c87710236 0x1da40c58183174d 0x1bec3298bbb021a))) (q (q (w 0x170c42c857909fa 0x2d742b386590ca2 0x27c38a80490eea 0xd6426a8773099a) (w 0xb2c138852b09e6 0x46c26c80c306aa 0x13e401e80790ee2 0x9c403c87710a56)) (q (w 0xf429184e8807b 0x1dc40fb811b03f2 0x1bc1dc403d80f2 0x1c5401e8aa080f3) (w 0x13e4258403d813e 0x21542338722813f 0x1acc39c87370e5a 0x46e24f89c28187)))) (q (q (q (w 0xeea0fbc10f0d65 0x1fc43c81f98052 0x1cd428487328447 0xa7603f81f884e3) (w 0x73e3938315039d 0x15b44558a9908ad 0x19dc0e782690306 0xedc35983810126)) (q (w 0x7d412587250776 0x4342ca82470fa2 0x1fc14e814b0446 0x73c01583ba839f) (w 0x298c52f41cf80fe 0x73c03f83bb00fe 0x81c08e86ee8447 0x1cc41c681cf0446))) (q (q (w 0x84c24a41cf80fe 0x88e1b487e88427 0x218a14ec37f0925 0x19321a1c3bf0782) (w 0x72452a43bf82aa 0x273418284f08783 0x70c3c48b6d122a 0x1f321fcc1c907f2)) (q (w 0xf02202c3f9038e 0x12c18441fd83fa 0xf04092861a8783 0x70c3c481fd16da) (w 0x7f60e3840507f2 0x904573821f12a1 0x7f42e643c18546 0xb0616082c887f3)))))))) (q (q (q (q (q (q (q (w 0x186c0fe807d0fa1 0xb02146c3f9051a 0x7f414682c90782 0x275410141fd840a) (w 0x7f407480ed0c36 0x2d34023861a8407 0xd1a146c1fd0492 0xcac3ab81550f4a)) (q (w 0x21f44f38b550496 0x43437183130f12 0x71c30d80470d8a 0x80c188828d0386) (w 0x70e0fe8b650182 0x1d5c371815f0ff1 0x92c56880730d0e 0x904597805700c6))) (q (q (w 0x70c14482c30492 0x2d9406087890626 0x11c597406383fa 0xc2418682c30492) (w 0x18e10281fd00c6 0x70e3a382d30e75 0x2abc0d282e71131 0x80e593874e83fb)) (q (w 0x283a144c9cd014d 0x232146c9ed0412 0x141444f408d8aaa 0xdf426542c1835a) (w 0xc3640e8a828587 0xdf6209883b11bd 0xfe621683c18192 0x10164b08aff1551)))) (q (q (q (w 0x152234c4fb13b9 0x26c04e80438086 0x2e40f587f488d7 0xb4406287b08917) (w 0xb440ad80d2891b 0x4141ce894481a7 0x22c08244d58202 0x1124339408b820e)) (q (w 0x61404e44438886 0x35442089e2813b 0x1dec0ae86a28893 0x56c10144d78dc2) (w 0x15bc34f86db0407 0x1a1419286368a47 0x15163aa87970d86 0x1a122a3c9d30ef9))) (q (q (w 0x16563aa86e10c6e 0xd6a2e4caf10e2d 0x28ac37345cd82f6 0x1af2311c7490d92) (w 0x256a319c5e91506 0x10a456446378392 0x53c136835a8c7f 0x53c5598a008c87)) (q (w 0x1976133835a8c8f 0x32420946678316 0x2014056814a8ce7 0x130c08d467f80fe) (w 0xdb41f483c709da 0x18dc46a411b86ce 0x18de03f80f116a2 0x5fc1338b411009))))) (q (q (q (q (w 0xc3618689968d07 0x264234ec50b0e89 0x285441546e982fe 0xf442548825092a) (w 0x1bee03883b88ddf 0x103a271cb0709c5 0x6cc575471587ce 0xda42a18bae8367)) (q (w 0x1cae035837a8e3f 0xd4a10ec4ab0439 0x19ea3a6c27305e6 0x270435b86d502a6) (w 0x1dae07289288ed3 0x80a0bbc0bf02ed 0x804565420381f2 0x1d360c2874c8edb))) (q (q (w 0x292a1b5c36b0b21 0xdc438f459182a2 0xebe1d78a3a86e3 0x12320c3c18703f9) (w 0x12a44a641fd82b6 0x12a64d08a3c891b 0x2aaa21cc3d10871 0x65c2e9471f86ce)) (q (w 0x16be0aa85ae832f 0x110a1fcc2d707f1 0xdbc08d44438896 0xa36004828c8237) (w 0x46210dc1ad0435 0x1bc1db41198682 0x1322e9c3d30897 0xdbc38f404d8abe)))) (q (q (q (w 0x86e12e821a86df 0x16c12887a90271 0xbcc176800684bb 0x157e30e8a6c800f) (w 0x29a38fc0df15f1 0x10a43df477390c2 0xccc1988b6a8eeb 0x1e2648486d08667)) (q (w 0x1e963d08865076d 0x89611282270b05 0x33619788670199 0x1a7a2c1c4670d69) (w 0x1b923d4cb791236 0x8a3dbc6db16a6 0x1e2437241ff83fe 0x70e0e187248f73))) (q (q (w 0x1cd43ab82d30f31 0x1f361698a208f7b 0x212c35a83250e91 0x201e5ac82488ffb) (w 0x876274821d09e1 0x2046090811d0de9 0x1f2e0fa87cb090d 0x1d6c124874f063e)) (q (w 0xef401584611046 0xeec22b87a1122e 0x1fc3a9814f076e 0x1adc091873b021a) (w 0x7e4478482588be 0x117a412c07f104a 0x2782412c8251022 0x6bc462833912ea)))))) (q (q (q (q (q (w 0x20cc1e2827f07fe 0xf9213fc7531376 0x149450343c59476 0x24c13f83c507cb) (w 0xe0c015824715da 0x251c3d083bb0702 0x48c408882508aa 0x1fc3a9838d00fe)) (q (w 0x52c0fc881084ff 0x9fe03f827f0292 0xf1639980d50dc1 0x4d609a808d0079) (w 0x1af43a7816b0d01 0x6c0a543ff92ce 0x1f7a00dc14f01be 0x172a22ac14f05c6))) (q (q (w 0x8340cb45cb84ca 0x83617f82fd0082 0xa4a108c3870421 0x115450042938312) (w 0x11565d0899a870f 0x1f660f087d90481 0x1b84412c5090dc5 0x20ee5bc86da9053)) (q (w 0x99c33387d915b1 0xbec114832b065a 0x53c22a883b1336 0xcac1968ad885f7) (w 0xcb613382e306b2 0xbec1968b2504a9 0x26fc52142fb829e 0x115613482b4865b)))) (q (q (q (w 0x40a3ecc6df12a9 0x20aa084c109054a 0x10c04d42a58ea6 0x9cc01b846a8087) (w 0x237c40d8882806f 0x16f42ee85bb0bd2 0x66e132819a88d7 0x206e37181550d89)) (q (w 0x20fe372842d0d1d 0xa14427c5590d65 0x23435b485f91ae 0x218616b82dd0d66) (w 0xd1424382110909 0x16cc2fa861d068e 0x84618a85bb0b72 0x10422d9c8610d19))) (q (q (w 0x21863078835117e 0x1eea234c36d08d1 0x1a623ddc3730906 0x2196346869f02de) (w 0x1cea436c1670d79 0x22cdc0570b36 0xaf446f8015007e 0x17843f581370142)) (q (w 0x15a432c85c30b5a 0x1fd43ad853d1592 0x1bcc3a58489077a 0x31423f82030866) (w 0xaf446f859a8003 0x3142e185e10fd6 0x19ec4a08a48807f 0x43ab87dd076e))))) (q (q (q (q (w 0x15ac1de8461099a 0x189c32c8489090a 0x1d642198229007e 0x11fc10182150e4e) (w 0x14643ab40018d32 0x14f4266875b0fea 0x10cc32c85f10ad6 0xe241fb403f877a)) (q (w 0x3f415e801500ba 0x17843f5813701fe 0xe8401f85c30b5a 0x1d2c3a88489090a) (w 0x11fc10184330de6 0x8dc15e4015818a 0x189c2e185e10fd6 0x31400080a7002a))) (q (q (w 0x85439387590d32 0x564ed83008003 0x291c56980d913c9 0x9ea01fc8a5176a) (w 0x29a02ec0b90916 0x7c41cf40a180fa 0x1a1c0af86e281fb 0x4341c640ff8eae)) (q (w 0x4dc101c05703e3 0x9ee06a875313c6 0x532000c0010da9 0x15641f240ed81da) (w 0xedc1dd83830e7e 0x1bd403e81c7048e 0x2343884389811a 0x2d5a1c4c3890ab2)))) (q (q (q (w 0x48c076439f80fa 0x974192879681db 0x1c7434286c30cea 0x43401280a70a1a) (w 0x13a42558ab91382 0x29c2ac8b1f118a 0x3b60768389073e 0xc144288a4d0b19)) (q (w 0x13c451f84ab0f4a 0x2ae446283d509d2 0x1ac2ac83b70f42 0x1400180ed000a) (w 0x9765de80a681db 0x1dea1cfc429081d 0xe863b787950dd6 0x117a1f2c3a90049))) (q (q (w 0x1b02056c0af015a 0xfde3a986df02aa 0x1da44cd818704a9 0x252a219c08d07ee) (w 0x15c224448b835e 0x1340e844ab86ea 0x1b0a0f1c01d03c6 0x163628485198aae)) (q (w 0x17642fa840d1331 0x2345d586b28b37 0x13bc49086b48b5b 0x15de279857710ee) (w 0x1ff418e85ad0d6d 0x15d435686bf0d6a 0x81428b86248b5b 0x13442c245f19416))))))) (q (q (q (q (q (q (w 0x18b419181b90862 0x15dc2bd43238a7a 0x196432885a510b2 0x144c598885e89a3) (w 0x15de28486c30a7a 0x1616214858d0d75 0x16b426885770ac9 0x17c435a83230b0a)) (q (w 0xf9c22e8941021a 0x142435886c308ae 0x14f435c86bf0a16 0x155c51f432388c2) (w 0x115c1f385330936 0x9342b4864f0cd6 0x1b1c29e85750a22 0x19ac5e880a489a3))) (q (q (w 0x193c5b98518814b 0x218c315860d014a 0x10a421886bb0c16 0x118c232832309a2) (w 0x14f435c86bf08c2 0x1b1a052c6bd0d8e 0x29428a86bd0b0a 0xaca052c6c70d7a)) (q (w 0x14cc1f389d71066 0xace50d8a3f0936 0x15e432f866b0b1a 0x144436085650a26) (w 0xaca191c53d0aea 0x19ac2ab84318d82 0x144412683230c9e 0x1b1c29e80a50aea)))) (q (q (q (w 0x17fc51186b48647 0xacc1f6864b0be2 0x53c0c486b704b2 0x15d428883fd0926) (w 0xf4c33786c11066 0x1ac4360883313ae 0x1a3428486c30a16 0x108c2c686bb085a)) (q (w 0xc8c36380a50a7a 0xecc1bc895484b3 0x1b0c36082590922 0xc8c05284230a12) (w 0x16cc4ac868c84b3 0x1adc16989d08567 0xacc0be81890d56 0x192c33585e10c9e))) (q (q (w 0x14f42ba84308647 0x125407a82b28863 0x19ac191864f0926 0x1aec36082850862) (w 0x1b0c28886b5109e 0x27dc40342b38a12 0x8141848a8909e2 0xacc4a085f08647)) (q (w 0x142435886c30b1a 0x29412c84610a16 0x3d424940a58d8e 0x38c5a740f5892a) (w 0xace5e4877a84b3 0x31451682d7134d 0x118e1de80248863 0xfd6560895507e9))))) (q (q (q (q (w 0x2412232c4c31189 0x146c4aa44d18786 0x84e10987fe8a33 0x2e402e821f0b1d) (w 0x2304519453389f2 0x291454f405d80ba 0xb5c15e4577848e 0x163621686728b0b)) (q (w 0x2cd207ac18901e9 0x9a42e6458f93f6 0x71c0e4804c8b5b 0x91c26083b88393) (w 0xe0403e83ba8983 0x25744bd84f08703 0x1306260852c8b67 0xb522e6c3791529))) (q (q (w 0xb562a882970806 0x248a1eec18907b9 0x2e447e87f50476 0x17c42aa848c8be3) (w 0x22c22f8c8c509f2 0x1fca095c12d0256 0xdbc21c412d904e 0x10e409686a48873)) (q (w 0x253c21d8833104e 0x2c0a096c4350d42 0x14644994435893e 0x1fca096c12d0d42) (w 0x4b609686a50aae 0xa142f085a50ae1 0x127e19f88648873 0xa14551822b05f9)))) (q (q (q (w 0x2e843d586928457 0x1c64352451993e6 0x99c4f345718a16 0x52402585710d26) (w 0x15c64d9869100c2 0x2de42b880eb1321 0x1a7c24f8699029e 0xc8e19783228ae3)) (q (w 0x6ce04682010365 0x80619180bf1305 0x28945bd8aa91621 0x1572305c32f011a) (w 0x67a306c08d0402 0x26243e0814d15c6 0x32439a462b8246 0x143439946518d4a))) (q (q (w 0x7bc04f80cc8cdf 0xcbc13c805f06aa 0x1a3633780a68ce7 0xf459481230ff5) (w 0x2da2348c201011a 0x25c4242873508c2 0x25dc09d85b90c3a 0x19dc0b986910da2)) (q (w 0x1a5401e8b290646 0x1c3a0b9c201011a 0xc8c0d981730ce6 0x1bbc2024173811a) (w 0xcbc0a78a0912c6 0x142c39a4405811a 0x1a46046870e8ce7 0x60c36889771129)))))) (q (q (q (q (q (w 0xc8c34886ef07a2 0x101434a803d1652 0x80404681730e5a 0x10140c58a7c880b) (w 0x5ce04681730e5a 0x5cc060862b03c9 0x2ae20b9c08d065e 0x21fa202c12316ea)) (q (w 0xa04185810d138e 0x185c2e185e10576 0x139c26583750826 0x7840f78b7b023e) (w 0xcbc13983550596 0x1eda08fc08d014e 0x26b4307868f0c3a 0x20343db42738826))) (q (q (w 0xaf441e85df0d1e 0x132c27283b28c57 0x9cc1ba862b0376 0x43449c84e708c2) (w 0x194c1538ae50962 0x3340bf814f0596 0x23c1db42738316 0x47c1398b110126)) (q (w 0x5cc0a78b2d03ca 0xf419182010c1a 0x62c0bf81b3011a 0x9e404f8354811f) (w 0x79408f80cd011e 0xf40c5817f165a 0x8040d98323065e 0x53c0b9860d011a)))) (q (q (q (w 0x157c49c408f831e 0x23a04fc53b10c2 0x1532047c32f080a 0xcbc23989750556) (w 0x142c38b411f8402 0x23e08f808e8317 0x1334242856b0efd 0x6ec26587b30c3a)) (q (w 0x20f41ba85bd0b72 0x47e3d489ad138e 0x1aac0b4809f0f7d 0x47c34786e50db6) (w 0x183401e898903ca 0x43414d82cb02e6 0x12c4572865309ce 0x2cb4153893908c2))) (q (q (w 0xd5c100808d12c6 0x25d204fc32f011e 0xd5c0468963054e 0x27c100832f011e) (w 0x2fc1bd8640811f 0x77c066827d039a 0x614588808d047a 0xcbc0d9863906ae)) (q (w 0x69a04fc08f0646 0x33613e88f5024a 0x111422b85810ae5 0x219c1b883af07e2) (w 0xd5c0c2827d03d6 0x18e45888323065e 0x24e208fc1b3011e 0xb0c4288917123e))))) (q (q (q (q (w 0xcbc433808d0aba 0x47c13e81eb000a 0x61404f80cd000a 0x18e41ab87f71622) (w 0x23c191832f0366 0x13b4554409f89d2 0x1f942c58adb080e 0xd5c0c28b1110ce)) (q (w 0xc8c19781b30c72 0x139c30540cd811e 0x231426180cd09f2 0xd5c0c2809f1226) (w 0xc8c19781b30c72 0xa3c22f409f811e 0x2aa4437808d019b 0x211c1508b1c823f))) (q (q (w 0x27c438886f023e 0x18e45888357030a 0x219c19181b3011e 0xf44109408f865e) (w 0x47e1e883b6813f 0x1e820b9c46b026d 0x1da20d9c4f10476 0xfdc0c341cd964a)) (q (w 0x7ae4cd81df8ed2 0x80656087d90349 0x1ea211ec5cb014d 0x56c33642738266) (w 0x57c347427d8ce2 0x1b120b8c27d02e2 0xb3410640a5814a 0x1b9a0ebc1d7050a)))) (q (q (q (w 0x1f5c3a2420d863e 0x52c03783fe84fb 0xb4c459428f829e 0xc0398a608537) (w 0xa9e31e82fc80e7 0x127a155c7c9090d 0x2ba453a42c382ea 0xb3636886950cee)) (q (w 0xc8e1b68477142d 0x8560c1817d0429 0x714131806d048d 0xdb61bf896884c7) (w 0x19dc1ec837f0931 0x53c1b686d102a6 0x280c53b436d8d66 0x1bc04c4371950a))) (q (q (w 0xbb4546889b00a6 0x19dc0ab86d106e2 0x1cb40b4869502da 0xf240a786b306da) (w 0xdb4396816d0cee 0x2a341b840538d66 0x142c3b9436d84da 0xdc41ea873486e3)) (q (w 0xd6c5ce8a8d0432 0x1cd21bdc14f06da 0x864113852b06e2 0x53c1ad8b9d151a) (w 0xa721b6c36d06f6 0x1a540b4872d029e 0x273a14ec6b306da 0x5b434a872d131a))))))))) (q (q (q (q (q (q (q (q (w 0x1cc414e867702ca 0x19da029c0530d66 0x54c34a872d034a 0x14c368815102ae) (w 0xb32029c6b30e62 0x1cb40b4816d02ae 0x29ec14ec6b3029e 0x208c14e42cd829e)) (q (w 0x14e3988053059a 0x19dc0b381870d29 0x1c9c0b7872d02d6 0x14e39886b300a6) (w 0x230214ec55703c9 0x6d40bb8a330cea 0xb0425c84ea836b 0x28cc10f821915ea))) (q (q (w 0x267c49e42c18a0a 0x15fa166c409020a 0x2c6415c436d89ea 0xcd44f943718576) (w 0xbb4179800c86f7 0x55c36043c989aa 0x2721fbc7790dbe 0x9e41d28373006a)) (q (w 0x154235c475013b 0xea429544998012 0x1ea21d4c2790a06 0xd341d483f70932) (w 0x126612a80bf0582 0x126436d846b16f1 0xb041fb83a900aa 0x2412a834d017e)))) (q (q (q (w 0x1c017810a88d7 0xbb4179800a8933 0x42c19a8af68963 0x126430384b106a6) (w 0x10a085c4010812 0xe941b9809d006a 0x11ac36d8b790216 0xd341d4827907ee)) (q (w 0x95405f82c1029e 0x10e258835a806b 0x42e37f81570c49 0x27449e80210759) (w 0x10c02a810b005e 0xea416080350f52 0xd341fb80bf04f2 0xd6235814f04aa))) (q (q (w 0x10e09984730f51 0x2a6a04ec4cf014d 0x5d443640eb81d6 0xb045a3874e8583) (w 0xe3c03c42c190ca 0x59433d8adf1612 0x1d4c35b8699054a 0xa9616084791336)) (q (w 0xd4e35081670d81 0x88404b80450291 0xe74584814f00de 0xb044cd83530b12) (w 0xa941a9882b1346 0x25e160847908f6 0x2f2c110c50b0b91 0x53c19a837b1742))))) (q (q (q (q (w 0x2e6c3e78036854b 0x5a4360814f054a 0x20ec5c8836906ce 0xa9604b804308e6) (w 0x25604a81ed1509 0x5a436082a510a1 0xde1e7803683db 0xdec5d082210ef9)) (q (w 0x11dc01b8b89066a 0x2e440a7847510a2 0x1de404b80431076 0x1ba20f6c47303da) (w 0xdc5cd40eb81d6 0x214423b8519066a 0x7b4350869f08ea 0x11cc41d814f1722))) (q (q (w 0x1af201bc0970086 0x2e34340869f02ca 0x2ae201bc473006e 0x1f6c46d404390d6) (w 0x10e01b814f0086 0xbdc17685011711 0x2274580409785e6 0xd6c19b83351712)) (q (w 0x38c5a7809706ae 0x10e01b814f0086 0x25e48e816d1291 0x25c171891109dd) (w 0xcdc1978587066a 0x10c01b814f06ae 0x19e20f6c3ff069a 0x25a110c6b502da)))) (q (q (q (w 0xbcc17b82ed0a02 0xffc1a6804303da 0x2aba021c473006e 0xcd45c441ed887a) (w 0x62c5d0884d05c6 0x62e0a781570efa 0x213417183351291 0x1b1428580a71742)) (q (w 0x2d2a0c5c14f0316 0xa965d0884d05c6 0x9540c586e30d5e 0xdc0a78473006a) (w 0x1e143bd418b8086 0xd4e29e865a865f 0x1cb43a080c911bd 0xe3e05d86f686f7))) (q (q (w 0xe7608e81210de1 0xe963fe89430eb5 0x6dc0d884a70439 0xb4c21484a08363) (w 0xbae0d882ea836f 0x6c43b483dd0731 0xeb628689348753 0x2e4c1eec5571571)) (q (w 0x6a40d581a7075a 0xfde057802100ea 0x1006057859d161d 0x10062008b5b0ed5) (w 0xa4235c0210775 0x2bc20080f308ef 0x13b2200c55b0ab2 0x11ac07944798362)))))) (q (q (q (q (q (w 0x272a079c41d015e 0x3ce05780f301ca 0x3cc1dd80471571 0x4ea079c0af083a) (w 0x6c406081370406 0x53c24987de8407 0x4da101c08d0406 0x80c032843303e2)) (q (w 0xff420a86170b86 0x23a409a83f107f6 0xdd420083e70182 0x6c4079841b015e) (w 0x7c649d834680cb 0x3cc01480651395 0x11dc07b4065815e 0x1e72032c065015e))) (q (q (w 0x1ff439d40f39146 0x107403240f7874a 0x80e0d8838c80cb 0x80a1c6c637014d) (w 0xeea1d2c06507ee 0x50e1d280650286 0xa447181a109a1 0xe9409181210286)) (q (w 0x1960d88065015e 0x3ca0a1c2f31025 0xe962b3856b0a7a 0x20aa1b9c1b106e5) (w 0x6c447543f18362 0xfee0d8885087ef 0x372200c1b10841 0x6c441940dd8362)))) (q (q (q (w 0x106e0d8894e882b 0x263220ec1b1088d 0x6c400644218362 0x2e0d8800a801b) (w 0x1112201c1b10805 0x6c422044338362 0x11160d88a2e8883 0x20ba223c1b1122d)) (q (w 0x6c4411446b8362 0x120e0d8848288ef 0x2b52183c1b1060d 0x6c45b344998362) (w 0x12e60d88930894f 0x105a0d2c1b10349 0x6c407044178362 0x133e0d8895481c3))) (q (q (w 0x2d5226ac1b10f3d 0x6c417744e58362 0x139e0d88b3885df 0x6620c3c1b1030d) (w 0x6c425e41998362 0x13ae0d887ce897b 0xf0a276c1b10ce9 0x6c422143c38362)) (q (w 0x13d60d887a48887 0xa4a003c1b1000d 0x6c419642938362 0x140e0d887ba865b) (w 0x11a20f4c1b103d1 0x6c45e144698362 0x3d60d880f48a0b 0x13421fac1b107e9))))) (q (q (q (q (w 0x6c41ca44d18362 0x8060d88200872b 0x45216ac1b105a9 0x6c42c741158362) (w 0xf260d883c88a33 0x16120d8c1b10961 0x1e8c4cb44b18192 0xefe0aa80d5077e)) (q (w 0xeea1c7c0ad071d 0x1674303854d94ca 0x13bc2c085488abf 0x15b4156823b080e) (w 0x2c41c78189069e 0x2cfc2af89410176 0x96c1308ad904ce 0x1b6c1a684868163))) (q (q (w 0x20341d98b21077a 0x14e41b9864906f2 0x1c423083e707fa 0xd4405840bb80fe) (w 0x27f426283c90482 0xc4c29d88c7163a 0x169433588830a6a 0x15444a086270c3a)) (q (w 0x13bc1d784f10936 0x1b4c14280ad0aae 0x2a4086808d0da2 0x2c41a686608163) (w 0x250423080bb08be 0x1c4278849b007a 0x1b4c14285510dca 0x12e436d808d0da2)))) (q (q (q (w 0x1fc2ab84ef075e 0x1b6c50085a28163 0xecc59085df077a 0xfe416b83750576) (w 0xa14058868f053a 0xf44a084610da6 0x23436880710aae 0x2c62a8807f0dca)) (q (w 0x4945ba8307094d 0xeea058c0b1161a 0x4fa058c0b114c6 0x28a205dc75d01aa) (w 0x23a130c35f06c2 0x155c3ae42ad8aae 0x220c18a86b8860f 0x35436b8879021a))) (q (q (w 0x169430a85b50182 0xa1429c864b0c92 0x1ae21a7c35f06c2 0x84a1a8c74b077e) (w 0xc4c28c438f84d6 0xb4c1a4853f0496 0xd7c1b0890e877f 0x101e2a8876487f3)) (q (w 0x155c3ae835105a6 0x112418343518e96 0xd7c1ae890300ae 0xd461a8873c8973) (w 0x1d2c35c81550972 0x18542ab80ba8973 0xd8414285390c92 0x129c5b0454986be))))))) (q (q (q (q (q (q (w 0x12e42a4873d161a 0x4fc1218616894f 0x1d743b280d505a6 0x57c10285570aa2) (w 0x9a43a5826b0cfa 0x129c1348351094e 0x4f406a830682bf 0x170c1428303046a)) (q (w 0x57c389864b0b4a 0x43c35c413d87f2 0x55c3af413d827a 0x1d7426784490d72) (w 0x120c23c882706f2 0x117c22e805707fa 0x57e1af835d0406 0x3541c1851f1709))) (q (q (w 0x155c092875d0be6 0xd740af810d024e 0x4f609e873d06be 0x101a0afc17d07e9) (w 0x1a6c0af875f0852 0xd7420785b50192 0x185409e86d706be 0x32618383f90c92)) (q (w 0xefc35c816f0ebd 0x103c30b85ff08e6 0x15443b2835f06ba 0x155c047874b0eba) (w 0xb5211ac0c90e7a 0x10a434d875f02fa 0x193c496417d885a 0x103c11a860f120e)))) (q (q (q (w 0x23c3a582d302fa 0x15443b2835f06ba 0x4f436b85570eba 0x1d7a064c0c90e7a) (w 0x1854207842902be 0x9841a986490d36 0x1d943ae80c90ece 0xd7c1ae85510aae)) (q (w 0x1d2a064c13d0dae 0x14b412582690692 0x12242b583bd099a 0x183c2ff861d0c9e) (w 0xd74214840f0c2e 0x43445c413d86be 0x7d406a83030eba 0x17cc4a384f10dae))) (q (q (w 0x169446f8091004a 0xa141fc864b0bc2 0x1cf20afc0c9118a 0x324462815f1606) (w 0x5f657984f082bf 0x16941e68235888a 0x1cf414283f90c96 0x324462815f14ae)) (q (w 0x90e286871282bf 0x57e064876102be 0x32416ac50d0ec1 0x1c4c0648a56860f) (w 0xd3c3ae4307860e 0xc1c39e834f8aa6 0x136c2a989c286a3 0x1d2a1a9c2690a5a))))) (q (q (q (q (w 0xd46064835306a2 0x2e429688e509c5 0x1d94169874b04d2 0x57c16580c906a2) (w 0x287c3b340b9860e 0x126444f833509e6 0x13b4472433584d2 0xd6c0a786b9066a)) (q (w 0xb4c3a5826910f6 0xb2c06487650cae 0xef4183873d02be 0x8a19ac3d10ebe) (w 0x239408784670f96 0x53c18986d70d72 0x9a4226887b0b5a 0x1d2a1a8c7670e7a))) (q (q (w 0xcd40bb8351069e 0x2e41de83d10ebe 0x57c16580c9055e 0x91a05cc3070e7a) (w 0x23940c7807f0992 0x9a41ad83d507a2 0x1d943a5817706a6 0x2e434d82d705a2)) (q (w 0x57c16580c9055e 0x3243b08243060e 0x1d8c28587128173 0xd741cf40c98172) (w 0x1e84223415f86be 0x1d8c28487608487 0x2ec36b43078172 0xd3e32483f8866b)))) (q (q (q (w 0x14e414081251399 0x1cf41af83610c92 0xed21a8c0c9069e 0x24430287d10666) (w 0x17cc03b8b7f135e 0x14e4140830906a2 0xd3c39e82050a2e 0x2e41af83610c92)) (q (w 0xcd2048c0c9060e 0x1dc124893f0b66 0x18540648307040e 0x32438585f30122) (w 0x47443c40b9860e 0x2ec09f86d70182 0x155c04886150192 0x1a6a048c0b9060e))) (q (q (w 0x156c39440b985ba 0xb942bb40bb8122 0x15543b240c98592 0x1d8c3af80c90392) (w 0x18dc03f814b0a12 0x244394850d0e26 0x135413287ee8193 0x1d8c389807f0192)) (q (w 0x24439485090a1a 0x3242ac87608193 0x101a064c0910e52 0x4fe2ab875d02be) (w 0x1e841db82350e79 0x18dc03f88790246 0x1d84462850d0e26 0x19242d28615027e)))))) (q (q (q (q (q (w 0x32414085390c96 0x244394835f06c2 0xc5450e40c98ebe 0x1d740af8764827f) (w 0x244394855b0aaa 0x202409e415f8ebe 0x15543ae87650392 0x191429c82810ab6)) (q (w 0xd7c1b0815f0c22 0x1d2c06486d702c6 0x14243b1875f011a 0x1ca43b0850d0e26) (w 0x39405c415f8122 0x1d743b2804d027a 0x1b5c0b1855b0aaa 0x1ca4046874b0192))) (q (q (w 0x14243b1875f0122 0x57c3b0850d0e26 0x2442ac87288173 0x24ca05cc0b90193) (w 0x32416a40e5899e 0x17c439440c98e26 0x1d8c1e880c90122 0x32605c87610a12)) (q (w 0x11842be83250d71 0x197c20784231266 0x984324866b0c2a 0x1d7406487670a7a) (w 0xd7428487630176 0x1ca4046874b06be 0x1d843b280b90122 0x155404887290ab2)))) (q (q (q (w 0x1132048c0910e52 0x18c3a240b9830a 0x27844f480248177 0xeec20c84008193) (w 0x11744a08128827b 0xdcc1f5844682bf 0x6b60d681fe840b 0x1b520ffc981026d)) (q (w 0x5c434c867b02b2 0x9864bf841a8493 0x1cd43cc87cd0e89 0xf216ac79b0eae) (w 0x20d45cc82e58aae 0x8dc11883490bea 0x1cd406a82e4860f 0x1ef439a8307102e))) (q (q (w 0x1b0a183cb87067e 0x1e0c38086e10026 0xc26048877b0f2e 0x1fea199c467119d) (w 0x1df420586510a8e 0x1df41758686866b 0x1b8c1eb815702a6 0x15443cc434f8d8a)) (q (w 0xa1436286e30862 0x26dc4c943518e8a 0x1dc417480d51086 0x1544149877d0aae) (w 0xd4435286e3069e 0x155c3b84293821a 0x61c3438153138e 0x2a0c3be85ef0b82))))) (q (q (q (q (w 0x1c14149879b0026 0xa1436286e30f0e 0x4941a886a50e8a 0x4e048810d023a) (w 0x17d44e3853f11a1 0x4fc2f785e70b82 0x4c3ab827d1036 0x1b1408e86e3021a)) (q (w 0x4943a28285095e 0x84409c40138e6a 0x13d43be80570423 0x11d4274846108e6) (w 0x206c46288d908ae 0x1e1c382808d0eae 0x47437180b3021a 0x24436281250e8a))) (q (q (w 0xc0c02b897c84fb 0x13c427481f509ea 0x236422b834f08ea 0x47437180b3021a) (w 0x1cd40928745050a 0x1a1a13ec8c504fa 0x4a149c77d030e 0xa4a009c27d0ab2)) (q (w 0x1b8c1eb815702a6 0x18c426941538d8a 0x3761bb80dc84fb 0x80c02b815313c5) (w 0x1dc42e080130dc6 0x121c3be42938e6a 0xba21a7c3bd082a 0x103c26785071226)))) (q (q (q (w 0xecc1ba837908d6 0x11840a3814f069e 0x11741f380af07da 0x18543b8801308be) (w 0x202149c293101a 0xecc1e7834f136a 0x4c004800506f2 0xc7c2d2842e86a3)) (q (w 0xebc3cd864b09de 0xdcc1fd85390d8a 0x2448283510936 0x2bc1f384610e8a) (w 0xd46009820307da 0xf9c1a8849b151d 0x250422f89050aae 0x1d1414280130012))) (q (q (w 0x6ec265879286a3 0xafc07e849b096a 0x19142ee81070a72 0x16ec2de83750846) (w 0x3544f184491356 0x58407a877c86a7 0x141a980f581fe 0xfbc3b880ab07ce)) (q (w 0x2bc00988790dc6 0x14142a341618d0e 0x1a940ac89ab0846 0x3d456641598ee2) (w 0x1a1c0ac81610596 0x1b8c06a83ed07ce 0x1dc4057801310f2 0x1c410140f587de)))))))) (q (q (q (q (q (q (q (w 0x18741a783b282b3 0x278c22485b906ea 0xf9c07a846102a6 0x21e437183ef0ee2) (w 0x4c1f68159015e 0x56602b820281eb 0x56207ac01301ea 0x4c10141618026)) (q (w 0x2b1c108877c869f 0x141c23084730d8a 0x1d5c07f88c51282 0x2342ac80630176) (w 0x21e437187870e0a 0x1c40b080af0026 0x3d2031c091069e 0x18c39a8745050a))) (q (q (w 0x18e05a8013139a 0x2400280810405 0xa4a05dc0630026 0x7c42fe871d0ab2) (w 0x2624189806307de 0xcd207ac0b50176 0x1d5c0468b4f125e 0x2bc00980bb01ea)) (q (w 0xeca07ac3ef0ee2 0xf9c07fc2030956 0x846037887282c3 0x250448a890d0a0d) (w 0x4c004800513d6 0x1b8c0a981608527 0x2bc00984eb0422 0x1cd41f7877107da)))) (q (q (q (w 0x26d407a41618526 0x2bc00981610176 0xd442868792815f 0x2ee0578063014e) (w 0x2ec46285590e69 0x2bc0318009120a 0x3140ad85d880c7 0x18c22f40af85a2)) (q (w 0x207409f40138026 0x169c32640639526 0x21604281308177 0x3d6273847b0929) (w 0x180209fc0910b2d 0x2441b241618122 0xa4e04888c28423 0x46219ac0910c69))) (q (q (w 0x2441a141198122 0xd0e03b861a8123 0xb0a1a7c2731075 0x23445742c388fe) (w 0x242ad8ab886a3 0x156c2ac881e86a7 0x73412a435386a6 0xd4c0258a5e839b)) (q (w 0x80c03b8003127e 0x15342c9435d80ee 0x1de001807706ba 0xd7606a8841138d) (w 0xea21afc467116d 0xf0a1b0c47708e2 0xdde2ab8365918a 0x3fc4f183bd1031))))) (q (q (q (q (w 0x241bb8ab881ff 0xe7e14382be86ef 0x11c38c811f0699 0x54a1d7c3770242) (w 0x29c1d781538a16 0xebe1bb812100ee 0x1694441887f0419 0x287c36d420d8c96)) (q (w 0xf9c22389d70dce 0x13cc27a820d0a72 0xa141e184ef0936 0x12c0868077014e) (w 0xebc1db83bd0f42 0x1aac02383530da2 0xddc09381210da6 0x1e04142830c841b))) (q (q (w 0x118450986bd0e82 0xf9c223845713ae 0x49c08680d506ba 0xef41dd83750f42) (w 0xf410683af076e 0x13bc27a8353127e 0xd941bb80470096 0x29c08f8672841b)) (q (w 0x1ce42768672861b 0x1c94186872d143e 0x13bc279820d0d66 0x49c1db83bd075e) (w 0x29c1bb804b008e 0x2c5a03bc35300ee 0x1dc0d080771282 0x11dc24b420d9282)))) (q (q (q (w 0xb4c129430d8926 0xa440f384e484a7 0x2c9424541e7848e 0x143e88aed03ce) (w 0x71c03e8247011a 0x1f40fc807d023e 0xbf402082fe838f 0x79e4b084988083)) (q (w 0x258429681ef05f1 0x9410641ef86b6 0x7be13481ee83f3 0x2e32148c14f12c1) (w 0x9c47142f981f2 0x1adc33f86830dd2 0xbe40ba8169029e 0x91c133827e804f))) (q (q (w 0x5d40138b8d00da 0x99c540402781f2 0x71410d81e680db 0x99c03880f90396) (w 0x258455381ee82d3 0x135c28486e307aa 0x234133806d02d2 0x53c01385231402)) (q (w 0x9e0ae80f908fe 0x9dc27e864715b1 0x1b8c26b82791352 0x142c07c85231402) (w 0x152036c0a70a1a 0x1c643d68099044a 0x1bc1ea827913e6 0x142c07c814f1796)))))) (q (q (q (q (q (w 0x574013806d014e 0x11fc07c82c108fe 0x159a013c0f9171a 0xa1457e85351192) (w 0x223c3448acb0936 0xd6410c8529099a 0x8cc053405584de 0x169421c8aa305fa)) (q (w 0x159c32c806d8bc2 0x1b1c36482850a7a 0x884189805502da 0x14a44bc8359099a) (w 0xbdc04b888f04de 0x23402982cb05da 0x1560a78b8d0286 0x1bdc06c80771715))) (q (q (w 0x2e34548814f0fb6 0xd5c13780970552 0x53c0a1805506b6 0x16cc4ad4055971a) (w 0x19fc4028b8b0096 0x142c053807f0fb6 0x2a445c6814f0d0e 0x12c531409780aa)) (q (w 0x19fc4028b8b14ba 0x29c36187db00fe 0x5b4362850b0a12 0x2a445c68055012e) (w 0x9fc053404b829e 0x25e3ab850b00ab 0x26623f804b07fd 0x6ac43482070b65)))) (q (q (q (w 0x12b41318ad309ca 0x2ccc28580a70cfe 0x9c432814f012e 0x25e04c806f08fe) (w 0x1c6447c80d90295 0x11fc0138865029e 0x25c1ea806f157a 0x58c36940978132)) (q (w 0x2dac10e40d98e76 0x1f7c019806681f3 0x9940a7856f08fe 0x11fc03887de8067) (w 0x12cc29a40338066 0x220c3f6853e80cf 0xb2c0dd82b88287 0xc4c0fa83550482))) (q (q (w 0x177c2f788830606 0x27bc369415d850a 0x5b632e80a682d3 0x9c23f85711719) (w 0x72e096869e838b 0x2c520f3c26708a5 0x25401d41ef84f2 0x1140f380a703de)) (q (w 0x1a044d980610292 0x7140e586bd02ca 0x59434080eb029e 0xee0e281cb0d7a) (w 0xf4441340458ba6 0x139a04ac6c50d86 0x1a1c3f083d1112e 0x142c286809502ca))))) (q (q (q (q (w 0x7140e5814f0816 0xc32022c0450076 0x106a04ac03b029e 0x29c01d8095111a) (w 0x10ec557403b808a 0x21d2022c26706a2 0x2c2c0a8894903c2 0x7140e5804505f6)) (q (w 0x2e8415182670076 0x124a022c667029e 0xf641ef841b07e2 0xe640a7804501ea) (w 0x11601d834f0076 0x1aba04ac2610925 0xec426f4045808a 0xf5c13c83e309ce))) (q (q (w 0x53c1a78095008a 0xee01d83990076 0x124a022c0a50d91 0x53c01d843d06c2) (w 0x2560a7803b03da 0x2960a78a730075 0x1c56c800d0215 0xd641ab826d0362)) (q (w 0x2e22003c74d029e 0x3ae4a48ad902ae 0x142c05380710959 0x254003803a81eb) (w 0x22c40368668800f 0x2a5c0b48467050a 0x3ac372839b1616 0xb2c17982f70696)))) (q (q (q (w 0xec0468053029e 0x25436d80070626 0x202c29a406d8d56 0x42e37288c71162) (w 0x2b620a8c06d0c85 0x1b40a8814f1362 0x25405280ea80db 0x89c13689a8814b)) (q (w 0x1120a8c007014a 0x1b401d81570172 0x1c052833704da 0x3d43be400782a2) (w 0x2540528151000e 0x1c1768a02800f 0x55c36240458076 0xa44003406d8dc6))) (q (q (w 0x142c036877c800f 0x99c0538095008a 0xc644fa4007800e 0x254003834c808b) (w 0x29c2ab8450800f 0x16841798b0080db 0x1b204ac0a9001a 0x96440180470fb6)) (q (w 0x20b412c80e3012a 0xec0038a790086 0x1c401807f029e 0x200c037814f0076) (w 0x1b601d8007029e 0x40421f801b0e0d 0x25841ab82a9020a 0x1c071814f1006))))))) (q (q (w 0x6e01d82ed035e 0x143405384351041 0x87c04a85570c12 0x11c071835706b6) (w 0x182204ac2591006 0x96c38e40a5875a 0x1c7205cc35904de 0x89c10c8241113e)) (q (w 0x29400680b90696 0x200c023855703a2 0x25417b82f304b2 0x234003806d0036) (w 0x6c03b029e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,74960485185573317100970048),(3,118210453291041),(5,98967590600843),(6,118210453094433),(7,657604719695413264),(9,16107331696),(10,37783211921946417352228890),(15,569517707961641409315949715604),(17,8486322025807343861928),(18,1704071),(19,6509830169),(25,72844864969728566370246689),(26,9335137991967364071457),(27,139103053217825),(28,8892123369431062618246),(29,118210453241889),(30,14362787926),(31,8892118861434395500689),(32,1414163272303001611),(33,139103053152289),(34,4126059831970073693209671825476426527486083106),(36,14362001441),(37,106112536551457),(38,1035928528602734689),(41,12214255649),(42,105563787100206),(46,76473708761167727529672848),(47,132506721984657),(49,29318849468124207614500886),(50,1728663),(51,13651113089833116254247),(52,62870636662092568835793031),(57,1035927981598695563),(59,139),(60,114362498146449),(66,5760432126539998129641394700165135),(69,65288783350142316842197135),(70,1581239),(71,139102583791803),(72,14315123814493300858897),(75,1040437077709955105),(76,9664471073),(78,1085494517279367214),(79,132506252083360),(80,9597673518),(83,1425454),(86,1237139),(87,4611978784842451247129),(88,8523265053000572493854),(93,19647221536770239666298902),(95,139104932995265),(97,623996741465752980959711903776),(100,138554573078663),(102,100067639189658),(104,1085491220019667089),(105,2398324455051618361358),(108,7084387480703087362081),(109,467997858884264306003884032134),(110,7933045819780531167379),(112,13423394970),(114,132506252411080),(117,8264952087524081385505),(118,117660295028871),(121,9298276029016866521177),(123,138551351525437),(124,12081004712),(125,15436570670),(126,128102769434758),(127,3123731267138482562991911770251278),(132,7969808679346279465096),(133,5111781286136888497650682122616862),(138,1121520016233693344),(139,14020088496554242416693),(140,34712057819312087065533747433459632737751801389090),(141,1974477),(143,16175079566),(149,14020088512495348850715),(150,123709487775768),(154,14362820694),(158,16980304014),(159,1823976541990764550),(161,36572404390320531703070746),(166,87421510402183),(169,131951998918689),(172,1261583),(174,129362183934707519224995866),(175,120958762598538),(176,1787984033285242952),(180,837756398619541537),(182,869295893890867246),(184,711652313672458273),(185,477898050077183346066248122390),(187,16980582641),(190,1414254538210631730),(195,15100747921),(197,139103053266977),(203,30225064158939170161885194),(204,139103321710745),(205,1139543212379463849),(206,94018043199622),(207,98416089710726),(208,124804368777350),(210,123709823328401),(211,92918531571846),(212,95117554827398),(213,99515601338502),(214,1035927981665935533),(217,124258304270511),(218,16980517037),(219,36574175444400187866800160),(220,23757373539),(224,10847144907794660253702),(225,9150449853955188408377),(227,123707340480647),(228,824254950284402785),(230,105564861612065),(231,100067303481398),(232,1035927981128999046),(235,6368924223201740032944703751462958),(239,1013415479879082017),(241,1035919732711039073),(242,963870386419859479),(244,14228267150),(245,123707944321057),(248,96722920790031218923503648),(251,819687571398582299),(252,1802448),(253,94911671369464737698267180),(254,2398324453952106733582),(255,18136064199188913963876374),(256,72846082387277389140992030),(257,1261710),(258,139102650990792),(261,837765199746654346),(262,1802374),(263,1414190210337841178),(264,1805998431794724936),(265,1085491219214500000),(266,9150598470542459920441),(267,1450157),(273,1085495067035623600),(277,777520038636113978410867761199),(278,123709823778905),(282,11585573206717771505714),(286,1121528812326428718),(289,16980263054),(292,864778000075456545),(294,16108011548),(295,102816485294234),(297,931024605758134528724196319254),(298,123158188507169),(302,100617126207534),(312,131956831862838),(313,123155503128607),(317,86445280044018646103883807),(318,15053047625036465766440),(324,102816283836462),(326,842273196547981451),(327,1008911880318795809),(329,2028369718219765427300904573444102),(331,1139547061341659341),(333,37783396389389902958297117),(334,1040431580085157911),(338,626455997006279913567046213662),(339,37783211994004011390222378),(341,1418687215110324256),(342,139103724642491),(345,8486511163792654278743),(346,132506722246832),(352,123158188458017),(353,83569393803297),(354,9150593984536695742522),(355,596758433233301089616807788576),(358,4482947376886669760739649415938182),(362,6490995069910590485377454237941792),(367,2028399433919380983149711151349784),(369,869290946692645017),(370,15503638614),(371,123708548259985),(372,9150666047630171045977),(373,139103321661585),(375,9187347845152077373612),(387,614090801749844775826272550943),(388,76170813146888729195405362),(390,15101264032),(400,123617277192009961460531234),(401,16980295885),(406,9187564042676491387080),(407,1035951072483262497),(409,37783396411920545747304477),(410,4132561611054912176172),(417,8855225365589321105520),(422,123155906691105),(423,123155906756641),(425,1499275),(431,309520072249075010235386822685),(433,931039717331005828323848421453),(437,1121528813467541680),(438,14020088496555383291949),(439,1117025214175879373),(440,767611684168065468537604784168),(441,14228750536),(445,767590531065842693005772259353),(446,26599578080275080573018134),(447,14564114486),(448,14429839495),(450,69521130730605173451858054),(451,8264929567876005888033),(452,100615112966208),(454,100615985487918),(455,8892344067805116891281),(457,7416487435123968778406),(458,1777868),(460,86871620321313),(462,837756952268292154),(463,1396146123604934675),(464,871584749544235018415329902624),(465,96768768655495),(466,931007081019835672894481694776),(468,8301971694052581703713),(479,96723400707105666021908512),(480,26599578080275080573018137),(482,8486322015906839584791),(484,4482917660280064795871778228568211),(493,7708187232019566117512123920121888),(494,15503409298),(498,14832738439),(500,16175087821),(507,16913195162),(509,16980353224),(511,123158188392481),(513,139104395927756),(514,117660362170527),(523,15101272279),(526,136904298930380),(527,896316391606640786),(528,123709622419609),(537,136903761952921),(540,130872714015360478022664247),(544,16711950553),(545,139103322185881),(547,16980263112),(549,13959946385),(551,1117015867454570701),(554,1085495068646187183),(556,136355549855864),(557,1414215499172503607),(561,1106001),(562,1859783),(564,136905372647629),(571,15101305041),(577,16174973137),(582,9150670557827942711496),(583,75264192573692292235722913),(588,810744701695393960),(590,136355079839911),(591,1008889883777048600),(592,36574175444400737622622240),(593,16980517094),(596,15168356557),(598,96218878451854),(600,11437526309087280939033),(606,9335174021314072215740),(607,128107064909992),(608,8892267492317867663502),(611,12987016787981905428497),(615,15101305032),(616,15168127150),(623,1085495068377850032),(624,1080992019110232245),(626,810744151738220686),(630,16980517073),(634,15906537614),(635,87421510402187),(639,8486367051903113371681),(640,139104865493165),(641,1121528812595151024),(642,123709823844564),(643,138554573078749),(647,213862528630830),(650,4612231016111217016920),(651,127005338452103),(652,139104395690160),(653,16174997705),(654,102266259488903),(657,1008911880251703329),(660,1085495066498539680),(663,8855446076609772257422),(665,76473450412175103421169808),(671,11806461178467179749408),(672,1116992767508553756),(674,623991300118657798455760773142),(675,8855446079355061403737),(677,842273747645841542),(679,10588822942266880737311),(688,4381495706021261461097490666356870),(694,1080987070703468686),(699,72846045561347634715885710),(705,837738256677969978),(710,12618117929805699014681),(712,10551929455767118389273),(713,126458199654534),(714,569510452340436130371662635030),(716,79171347292193),(717,436943330768311068062866956005191537016864),(719,9298023807094487400602),(722,3547451),(724,3481873),(725,968361341193633816),(727,19647221500728248306376718),(729,96218677305503),(731,3547421),(732,3383583),(736,3514655),(737,3547423),(738,14499591230488700059682),(739,33853944681719847509622818),(742,16175128777),(745,15100797073),(747,3481903),(748,37781330205429911982964758),(750,3449143),(752,3547447),(753,131956832206944),(755,3383611),(756,3416379),(758,12550758446),(760,9335137995265026744495),(765,896312544523829383),(767,3547457),(769,215419400557778545337688121373),(771,711649014735487006),(772,1035908187906162790),(775,3383639),(777,3449175),(781,1080944184179867760),(785,86447494099215536036773902),(786,80273610948636),(788,1116972981198831736),(791,138553901154351),(793,126038781399172847281520671),(797,761939),(799,106390084357094681826557981),(802,3416435),(806,11806208973589243494429),(808,8855256894083166822423),(809,102816753819802),(810,1121528813870096557),(816,12987052816778924843040),(817,1425511),(821,3383667),(823,126456051449903),(825,131953609588783),(831,96218006151315),(838,126456052432950),(846,131953878057007),(855,1425521),(870,131951998918686),(871,8265010643666361106462),(885,12987052816778589241376),(887,139104395993248),(890,864771402066083904),(892,136905372278929),(893,114362498277521),(895,1008886590141939808),(897,596758433233301074223644999712),(901,15503581319),(902,1008911879848984609),(906,1540347076943732806),(909,139104395993304),(910,16108011694),(911,788217356300263559),(912,1103488024195801248),(913,37783396411922746716946464),(917,132504641216647),(927,131956831944768),(948,105563720646689),(950,132506319282349),(954,36574286124867380379582496),(964,7084369466306188484638),(966,309521583406471141105561198624),(968,623979812703722124133918007328),(976,1646734),(979,9150621011629736509529),(983,13758750865),(984,19647110820264355939139598),(985,3449209),(986,3088705),(988,9150449851754554531870),(991,36574286124867380446691360),(993,36574286124865180886564896),(994,2892063),(995,3088695),(996,2892091),(998,96718677800160054364004384),(1001,11179118752074287013902),(1002,1163335),(1003,1080969471201878075),(1004,1013431425616298014),(1005,87971601784967),(1007,1008911880251637793),(1009,11437526296992653131814),(1011,11806479192865622130736),(1012,1085495067773821104),(1016,16174915754),(1018,139104396050640),(1019,16980517090),(1020,19647258394216945615552526),(1021,5682034072250747191318),(1022,138550947881021),(1023,132506252411040),(1024,968361891486449817),(1030,3514721),(1031,2892097),(1032,864778550032515136),(1034,126456319918127),(1035,160949132097927575430135726094),(1042,131951999377438),(1044,131956831666206),(1048,864795044787724460),(1050,3383607),(1051,1013428676904624273),(1052,2629943),(1055,9150296712869919252510),(1058,106114684551229),(1060,7896026205551691227270),(1061,138542827675707),(1062,1139516820342284448),(1065,1396148323769171990),(1066,9150593984536427307062),(1067,131954280759343),(1068,3416445),(1069,9150593972441799458873),(1070,2434136759790973803798492227059736),(1076,96218408804491),(1084,96217939001494),(1085,1085473625686343855),(1088,1135039055009423421),(1089,1414163272303042586),(1090,118208238706835),(1091,1135039062929170571),(1092,9150301218122102784120),(1093,596758430023418982762189094944),(1096,121508115685522),(1097,1035930175722233917),(1104,1035930179480633371),(1107,1548461),(1108,1135039063399211180),(1110,127007552839815),(1114,37783211994006760236449824),(1115,37783211921949166198521888),(1117,14429569159),(1122,1884387),(1123,1135043456143368222),(1129,16710942806),(1131,1666400589724663858),(1132,138554573078675),(1133,1008893738108371040),(1134,138553499156634),(1135,1396148323836420118),(1136,1116976274834137143),(1137,788217355763269766),(1138,9298244486775166140585),(1139,37783211944479808718872593),(1142,1878033483897847834),(1144,87971601760391),(1145,14020088509751603503133),(1146,15167873163),(1147,74961665682618988334882871),(1148,7084207325725359611937),(1149,299610809352780439751368302624),(1150,139104396001450),(1151,203426093613106),(1152,11812593799),(1154,124257297612938),(1161,2040035),(1164,14429937811),(1166,810742502202146832),(1170,8892366589100714672174),(1171,1062975969856725167),(1175,1013416029702013078),(1177,132506252443864),(1179,87971601760302),(1184,1802387),(1187,13960077471),(1193,13288857735),(1195,13872496542762007986201),(1196,13872514559909296537625),(1198,13288988831),(1199,131956831895610),(1200,106115020226720),(1206,37783396389387154447810586),(1207,118208171556999),(1212,1085473625619144864),(1218,16926990841650492131688462),(1221,1085497268139204777),(1223,132505110650929),(1225,29319698112917294823981078),(1226,29319698112917294823981070),(1227,10551803340134145040406),(1229,105563720712225),(1232,16980394189),(1233,83572547919905),(1234,138554573111420),(1237,26599578134303431016497166),(1238,26599578080272879938953242),(1243,663623),(1245,16175079559),(1246,1013416031648391321),(1249,126458200195272),(1250,8855121781696299016225),(1251,10551929453568162258970),(1252,130307229155533),(1255,1013430876934234265),(1260,126456722620463),(1263,139104395952309),(1264,138554573078732),(1265,10551929453568162258958),(1269,6936818045460759527558),(1272,1116992771535577142),(1273,1085473625686147217),(1276,132506990485703),(1279,37781330205425513064038426),(1281,1085473625417654417),(1282,12281905238),(1288,842273197286178962),(1289,29319845686869884500394006),(1293,15101247693),(1296,11806479192865622130720),(1297,11806479192865622065184),(1299,7084346957107501006992),(1301,10551803340134145040398),(1304,761883),(1306,1085473625619234989),(1307,1414215499172503594),(1311,138554573078742),(1312,87971601793169),(1314,1085463728604979342),(1318,2007253),(1321,15503851721),(1325,1414228693312036906),(1327,8486322025257252274310),(1331,1121528811319795872),(1332,37783396371375504717447200),(1333,114362498277535),(1335,123709823385745),(1336,1139535513248047272),(1340,1139516820744831129),(1343,819708464468508697),(1350,869296444452053046),(1358,788210208669253766),(1361,1396148323836420134),(1362,11806208973588706598929),(1366,87971601719435),(1368,990855693655752746),(1370,1080990364205138054),(1371,96723215973969593341706272),(1372,14362558610),(1373,8892366589101788618886),(1375,1049465171377447046),(1378,106114214731921),(1382,26296202859679909463449614),(1385,788217906391621767),(1388,810742502202261534),(1390,864790096045736000),(1396,87421443252359),(1399,139103388950701),(1409,15168135343),(1413,869297544030847121),(1418,131956428505135),(1421,1139547611096924190),(1422,139104597450940),(1423,126454440779806),(1425,13960077457),(1428,9150404799260976144438),(1429,1117015863091470423),(1435,139104395788476),(1437,74961702814824861019668632),(1438,29319845686888028321480733),(1439,102265185853575),(1441,100616052662407),(1448,6752296548333794738314),(1453,126458199654539),(1455,132506319462577),(1457,1085482419967213720),(1461,124806650757288),(1463,1135039055613829232),(1464,9150548930945954291766),(1466,12617998483),(1467,16107626543),(1470,1139543212379611305),(1472,74961887183172657987985472),(1473,1040437628540108969),(1475,16108011567),(1479,1139543207480066078),(1481,1035926881885814886),(1482,8338865175604206305441),(1483,132506721845393),(1487,4888617825280942901733359482241056),(1488,869298093920878737),(1489,128108608643280),(1490,93469629595694),(1492,1013416029702013070),(1493,123617129618052973334986786),(1496,1135043453593067613),(1502,100617126535303),(1507,1085491219751231641),(1513,136355548954671),(1517,126459005550731)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2520897 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c00680e311e1 0x23c2003c14f0076 0x1dea006c0ef029e 0x3643a0401b89fe) (w 0x3400387688077 0x11c017899a808f 0x266a017c00d000e 0x124a023c00d000e)) (q (w 0x10f408481031122 0x140a7804701ce 0x1c0068255005e 0xbe0038254801b) (w 0xbe017800703d5 0x69c0b585d31239 0x204431281ab0352 0x221400680070242))) (q (q (w 0x16ac0a34047829e 0x2214006862502ce 0x2ab44d1406d829e 0x1b60a7806d1002) (w 0x4b40b28aad0cf5 0x1b435b86f51002 0x53c442800d000e 0x23e437f4047808e)) (q (w 0xffc071814500c2 0x221400680070582 0x1860178047029e 0x18409088f911b5) (w 0x53c0178885008e 0x29a003c00d000e 0x19fc053400d84d6 0x1fc032814a805f)))) (q (q (q (w 0xc741b68210808f 0x186170885d0bca 0x109c0308295022d 0x198424281d5084a) (w 0x177430e88df057e 0x16ec2de85b910b2 0xdd41be4061850a 0x1961de84810772)) (q (w 0x1042000c0010e9d 0x1ecc2ee861304a6 0x25612f81ac80db 0x296046825b0359) (w 0x75a05ccb03014d 0x4344ca40d98682 0x3be4ef8ad881cf 0x1b8a07ac0d510a5))) (q (q (w 0x1b5437287b90942 0x25604a895e8203 0x1592081c54f13c5 0x92c2668a230f6a) (w 0x41629e852b0a4e 0x1ecc511898f0ac9 0x15ec33486650bfe 0x14f418b810509e6)) (q (w 0x4262ab82c4820b 0x45e21485570269 0x39a03ec07d0685 0x39e28e8057077a) (w 0x4d406a80630d8d 0x1cdc3bf8557050a 0x5162ac812d8e8e 0x54627683fb03f1))))) (q (q (q (q (w 0x10a439188fb0e71 0x11841fd815781ee 0x155c09a870b041a 0x39c22e41658b9a) (w 0x10a423081f9041a 0x155c0a8813502ae 0x5142e6855902ca 0x1e0406a85d881cf)) (q (w 0x216c2ab8151026a 0x173407387410e5a 0x35403640e78ab2 0xfec02b87a0828b) (w 0x145439c86b31456 0x170c0a287250e6a 0x10a433086270c42 0x55e2308557026a))) (q (q (w 0x29c0b2c50b060d 0x55e0ab820d0e16 0x155c09a86030d79 0x1d04396885b050a) (w 0x1564073812d02ae 0x264c4db89ac81cf 0x10a406a87fb021a 0x15643938557026a)) (q (w 0x39e073874f0eb2 0x57a072c5cd01c9 0x294a096c07708e6 0x5920abc4cf08ee) (w 0xf4438580a70ab2 0x39c0ab81f9041a 0x1c2c357875682cf 0x55c4a086f51376)))) (q (q (q (w 0x39e073816700ee 0x59e1bc83cf0765 0x5ae099825501cd 0x39c0b5813303d5) (w 0x198403286ea81cf 0x514566862100ae 0x29a439c828501aa 0x1c40f440658852)) (q (w 0x5ae07384a2828b 0x1c520d4c51b0409 0x111c1ba813505d2 0x186c3d083bb1176) (w 0x6ae03b801300fa 0x2ae20d6c10d0405 0x1342ad8005167e 0x185c2d282348363))) (q (q (w 0x1f40d587a1076e 0x3741fd41ab8026 0xe0455a820d07de 0x12840db87a7026a) (w 0xa1416981ab0a12 0x257c38e81b104e2 0x1dc46289a108b2 0x5ac07381330bc6)) (q (w 0x6ae4e3813481bb 0x19a416485a514b5 0x11842c9857f047e 0x67410680ad0ab6) (w 0x288c165824b177a 0x7d403b83171442 0xc04518857e8363 0x17d42fb85e710b2)))))) (q (q (q (q (q (w 0xe0408681aa838b 0x15fc230820d08ba 0x17bc2f385c10cbe 0x288c0d8873701b2) (w 0x13cc0fa81c51442 0xc5c05384e909e2 0x1e543a3879d0a1a 0x6ae07388c50f16)) (q (w 0x13401285251779 0x160c14d86b48397 0x29c27481cb0e4a 0x23143a487430a1a) (w 0x75e06e81ab01ce 0x117c07b810d0285 0x4d41c0819d07de 0x19603b82d300ca))) (q (q (w 0x1694180810d11b9 0x27c418b857b0cd2 0x72c0fa80650e72 0x134427484f109e6) (w 0x23140d581d707d2 0x216a032c0dd01ce 0x7d40e28a210362 0x29c27484f109e6)) (q (w 0x1dec3c0850d062e 0x39c46280650e82 0x1dc55a406581ba 0x39c46288d90192) (w 0x1c6a032c06501ba 0x19406ec2970806 0x39c22c879d0357 0x75e02b811e8363)))) (q (q (q (w 0x79e0c3868b0b5e 0x41c0cb80c103fd 0x4bc09880b7009e 0x1640cb404f821e) (w 0x16e42f386230602 0x24cc230804f0b62 0x14ac07e84fb0842 0x79c1258257056a)) (q (w 0xb6c35481870d16 0x4cc16582d905ba 0x1b2408783d10f1e 0x13e05381c70e92) (w 0x17d42dc81d70c45 0x50c39c804f068a 0x143407b86c9021e 0x4cc0d587490f2e))) (q (q (w 0x13e03281b101ce 0x1b0a02cc7d712bd 0x16618a80590a12 0x13c4d281330259) (w 0x2812027c06501ce 0x63205bc5b90b22 0x288c125809f1646 0x4cc36380b70bea)) (q (w 0x2bc39b86a707a2 0xeda057c0a70d4e 0x17d42dc8a2b00ae 0x1d1c057804e816f) (w 0x39c3ca850d00ca 0x16dc0428a2a815f 0x11842bf86690b86 0x13cc27d84211266))))) (q (q (q (q (w 0x2dc552824b0a56 0x61c3638689021e 0x1d1c18b83d1015e 0x12fa042c065009e) (w 0x133c3f4849d0726 0xecc278823b08de 0x2be1e883b703f2 0x2de07388c50596)) (q (w 0x2dc16384f31169 0x14341e880a701ee 0x1942ba80e70e86 0x2de02780850a7a) (w 0x41207ec0af014d 0x2bc268412f845a 0x39c03282cb118a 0x2bc5cf8a68815f))) (q (q (w 0x21429e80b7062e 0x2ad2042c04f00ca 0x9c40e3888711b2 0x11642ba88c505a6) (w 0x43c23640af8e3a 0xcd40b0820f0c32 0x1ecc2b385130716 0x17e425283a70bce)) (q (w 0x22dc45a83f30bea 0xc5c0578a691442 0x21422c853d12be 0x39c032847f009e) (w 0x13c0b5875a809f 0x196073804f0e7e 0x21639d810f0d6d 0x197c2bc40af809e)))) (q (q (q (w 0x2ac418184610bce 0x13cc0e58727050a 0x2bc27884e903ea 0x19429e873b118a) (w 0x1434053873f0eb2 0x2be073804f0eaa 0x118407b81f50029 0xf4404281f909e2)) (q (w 0x14f439f80af0e9e 0x1cec3ac80650aea 0x13e07388c5009e 0x13e43fa83910919) (w 0x11841de81f880cb 0x2be33086eb010b 0x2de09b810d0ff5 0x26c03483850df5))) (q (q (w 0x29c13583d500e2 0x148c3ef850d0bc6 0x53c07381330036 0x6e0278163000e) (w 0xe3a034c1550d85 0x53c12486a507a6 0x55609981de8263 0x142428680a70262)) (q (w 0x39c099801b00d2 0x1d3a00dc04f02b6 0x2914109809b03c6 0xf54053807104d6) (w 0x1d5439f850d0ed2 0x13c0a7801b0eb2 0x126200dc13301ce 0xb8c426826714f2))))))) (q (q (q (q (q (q (w 0x1f1405b404f830a 0x2de0c4830c8137 0x189c2e18a2b0d65 0x23439b8135015e) (w 0x111c19987388263 0x1e8409480b30d66 0x215409880570406 0x1dc099808d0e6e)) (q (w 0x18ec24240b388fe 0xf9c22f41319356 0xc0c29c810d02b7 0x29c26882330936) (w 0x131c287809082c3 0x13c3444091890e 0x1184030879d0122 0x584114870b041a))) (q (q (w 0x4c459584250856 0x3d40ca80af0f16 0x17a432285dd0c3a 0x278c2dd85bd0b72) (w 0x35423f84af067e 0x13e0598285026a 0x43410684611425 0xedc1018383077a)) (q (w 0x35402780570776 0x115a027c1350166 0x184c20883e702ae 0x2ca435989970b7a) (w 0xdfc39680b7053a 0x1712030c133011a 0x173c44186bd0636 0x6422f81c1021a)))) (q (q (q (w 0x3544d5841307ce 0x65430985bb0bd2 0x16f42ee80f503aa 0x1ddc1428acd13c6) (w 0x126c0be845e8033 0x24629b853507ce 0xa643bf85630031 0x2440ab8285159a)) (q (w 0x584114870b041a 0x17a432285dd01ea 0x12bc4f185bb0b7a 0x18cc3c04019850a) (w 0x271c0ab83fb0b76 0x1e841c1810d041a 0x6402b83bb0406 0x4d40278061050a))) (q (q (w 0x2bc214809a8033 0x1d040ab815e809f 0x35403b8133009e 0x1d1c09a808d0e4a) (w 0x255a00cc5570032 0x26142de85310f66 0xb5c06a89e31356 0x662a8801880c3)) (q (w 0x53c50d83950619 0x1ac28e409b800e 0x4c3be861b0096 0x6403b809b0a16) (w 0x99c1a640b3814e 0x83205bc14f06b6 0x1c51f870b0316 0x51420483c881eb))))) (q (q (q (q (w 0xd3403887af095a 0x8340d080ad069e 0x3d403b814f0e16 0x26c05980190266) (w 0x2e8c02f40b38032 0x4cc268834d07aa 0x1b1a02fc0b30032 0x14a432a84cd074a)) (q (w 0x7d45c18499036a 0x17a444182fd021e 0x237c21c85db0cb2 0xd644b082cb0626) (w 0xa1402f8269016e 0x14c06a814f0266 0x640038049011a 0x5a43a0405f8166))) (q (q (w 0x17e00c813300be 0x6602f809b0031 0x2daa02fc279013d 0x17ec52f40b385da) (w 0x4cc45040f58776 0x1f4101410f8032 0x43408785090026 0x22a423a820c80fb)) (q (w 0x4d41db84f50702 0x170409c89c700ae 0x13c40fa83030bde 0x294462828509d2) (w 0x1f4046801904e2 0x164a03ec0190e3a 0x12c13380711202 0x1f400c871d000e)))) (q (q (q (w 0x130203ec0190bc6 0xfda087c3d500e2 0x140a0a2c3e90352 0x117c2ae845d07fa) (w 0x9a404683e9028a 0x64462810d00fa 0x4f447281d082c3 0x91c00c808d0702)) (q (w 0x2a8c165826900ae 0x6ec18185eb0bba 0x15c122824703ea 0x3542e081350272) (w 0x9a4142817302ba 0x5120aec16100fa 0x2340fb4161821a 0xc7c00a416382ba))) (q (q (w 0x1acc39c846113e2 0x13c43fb820d03ea 0x1f42a9808d0702 0x64462816302ba) (w 0xe400e83a2802b 0x239419d82a9020e 0x2a34501887b04d2 0x23405f855c803b)) (q (w 0x30400e81e48073 0x7fa00ec133011a 0xbbc0fa887b0626 0xe400e855d09e2) (w 0x9a4462837f002a 0x640ae80a500fa 0xc2200ac163011a 0x29c14281330a1a)))))) (q (q (q (q (q (w 0x5403e88c50fee 0x118407f401d8032 0x74346403987ce 0x5600c808d002a) (w 0x234134810f0095 0x1f400c88c509a2 0x43c1c3401d802a 0x9a405289610932)) (q (w 0x198c046814f0266 0x6400a801d0ef6 0x644af801580fa 0x12e0b08138803b) (w 0x1d24279853d11e5 0x154c3fb84e90e8e 0x1d0402585bb10b2 0x1ad406a8135118a))) (q (q (w 0x6400e808d0e4a 0xbcc083404b802a 0xe0409480a903a2 0x64099808d028a) (w 0x10dc2a9874703c6 0x9141238483040e 0x1a5c02580570982 0x30406a80c5026a)) (q (w 0x9a446287410e4a 0x643a1850d014e 0x12e00a808d003a 0x14f443d82ef0e8d) (w 0x160c2bf85790626 0x13a43fb84f30e92 0x1d042dd885904d2 0x29c04a801d118a)))) (q (q (q (w 0x6400a87430a1a 0x4340ac401d811a 0x12c00e81370276 0x543a0813302d2) (w 0x4b44e489e0802b 0x105c2ae401d89d2 0x4cc046801d0882 0x6600c88c5002a)) (q (w 0x1a9425884b70b19 0x1154040401d8a12 0x133c1ca88370722 0xedc1d981f908e2) (w 0x12e1e880771376 0x5609980150032 0x5b44b081e109c9 0x1c41338247095a))) (q (q (w 0x1fc12140198452 0x37c4714047808e 0x24dc33f895d083e 0x2b40a34071814e) (w 0x107c1dd407d823a 0x6843ed88f100f6 0x1c411484d100fa 0x238a038c077011a)) (q (w 0xbf204ac67f00e6 0x7d411d85a5108a 0x2bc058856d0c4e 0x1b9409a8607041a) (w 0x15442ab80190e16 0x142428586e1014e 0x1b6c36980770dc6 0x27e41d940bf802a))))) (q (q (q (q (w 0x316276815109f2 0x1b4c0628285017d 0x145205fc071002a 0x4d4106842908c2) (w 0x15442ab870b0dca 0x142428586e1014e 0xd6207fc0150dc6 0x29413489610676)) (q (w 0x242052c8c509a2 0x189c30e85a50cd6 0x4d437288c7015e 0xa1405285570aa2) (w 0x5437380ff0da6 0x1c405f80150db6 0x5403886d08123 0x2c72048c08d0122))) (q (q (w 0x1fdc5388b6b0e42 0x2ae2052c1b516fa 0xcca004c0090242 0x2340e740bf8852) (w 0xd5417980b2820f 0x189c2d282fd0626 0x4d43728501015e 0x7d436985570aa2)) (q (w 0x1dc38586070162 0xecc1cb84cb002a 0xde411d823f031e 0x2c41fd87a102ce) (w 0x1b843858607041a 0x2442858509014e 0x5436982850db6 0x3fc37340b180ee)))) (q (q (q (w 0x5437186db0162 0x134403f813c8163 0x251a059c8c50aba 0x134407fc07f0a5e) (w 0x4862a989130646 0x251a094c07b0a39 0x134427489e10756 0x4c4a9861a825b)) (q (w 0x29c268850b0986 0x2cc2ab832301fe 0x2ce03b808d0242 0x1fc385856d0419) (w 0x4c094861a8267 0x231409980a70a16 0x5fc03b80b3025a 0x29a058c0910162))) (q (q (w 0x31405840b3928e 0x4341f488dc8253 0x1aac18f828512da 0x197c1ed412d8dce) (w 0xbf42f785e7101a 0xbdc472802303ea 0x119c18f812d0dca 0xa1446286ab031e)) (q (w 0x4a437386d30122 0x2c40538269021e 0x23400a86e10a1a 0x42c24d812c8047) (w 0x119c14280b10dca 0x1b9c36986ab063e 0x8c2a880150252 0x42e25180b08047)))))))) (q (q (q (q (q (q (q (w 0x672094c3bd0555 0x13442788381023a 0x2314096c07707ee 0x8c085808d0aba) (w 0xac03f85768217 0x4ce268895d1576 0x8c0bd80b10aa6 0x42e462810b0122)) (q (w 0xe0c2618a9d09a1 0x237408e81410776 0x42c06280770236 0x8e05880230122) (w 0x5ec462812d0265 0x42e00a86db0946 0x14f455180670acd 0x1f1c4ac4067850a))) (q (q (w 0x23dc2ab813506f6 0x3143c085510efe 0x1b6c0bd869f0216 0x23404880b10046) (w 0x544144023802a 0x42e0c180708163 0x1dc0af40b18162 0x2c605880228267)) (q (w 0x8a09bc267014d 0x8c08580b10096 0x155c50d83948163 0x55c099413d861a) (w 0x51610380a68283 0x82a040c2290101 0x1fc05341518452 0x57611d80a680ff)))) (q (q (q (w 0x24120afc869014d 0x2a7405341618452 0x59e56980a682c7 0x29a0b4c879014d) (w 0x2404053416b96a2 0x5ce53580a682db 0x13420bec927014d 0x8a428e41858452)) (q (w 0x36e11480da8317 0x289a0c6cba1014d 0x73c05341978452 0x6ae57780a68353) (w 0x29a0d8c517014d 0x8a429941c18e3e 0x176114805c8397 0x29a0e7c70b014d))) (q (q (w 0xe8c053403f807e 0x7562f880a683a3 0x29a0ebc5b3014d 0x6cc05341df8872) (w 0x7260e480a68367 0x7c20f0c2a5014d 0x1cc05341e38452 0x79647180a680e7)) (q (w 0x29a0e6c1cd014d 0xcc05341c7838e 0x11e02380a68067 0x29a083c107014d) (w 0x43c053419b8336 0x25604a80a6821f 0x29a07ac0f5014d 0x6405340b7816e))))) (q (q (q (q (w 0x29e07f80a68033 0x262024c0070091 0x1b840a7850d0032 0x6600a86db0046) (w 0xcea03ac07516b5 0x27cc4b0852b044e 0x1c207fc3d504f2 0x640f3c023029e)) (q (w 0x4ac233896c8033 0x77c35586e70cd2 0x634347831303c2 0x53c04c8027026e) (w 0xbdc1a74027850a 0x2dc16580270dca 0x8c00a86d30db6 0x77c32c8568804f))) (q (q (w 0x53c0388026816f 0x29436640278046 0x640138023029e 0x3fc04c4019802a) (w 0x53c00c850b0dc6 0x5436d80270046 0x314339401983ce 0x23400a86d1020e)) (q (w 0x244c4f840238032 0x6a453f816111ce 0x1ce418f872d00ee 0x19dc01186b30e4a) (w 0x2440bd869502fe 0x23400a86d100a6 0x1ec09940198032 0x55c10683830776)))) (q (q (q (w 0x26c05840238032 0x1b42011c0230032 0x23400a80230216 0x6c41440158032) (w 0x8e2518019802a 0x13a40fa84f3054d 0x2314463802789e2 0x1b4c3738317050a)) (q (w 0x5400d80230daa 0xae01581d08047 0xf2038c0150e7d 0x70441a860f003a) (w 0xd1408685f512de 0x7616982af0286 0x14240098ab500b2 0x50a048cb87002a))) (q (q (w 0x38c0b4810d00b2 0x6dc250803d0f4e 0x178c03980910f26 0xabc00a895f170e) (w 0xb0a02cc2d30046 0x2e1c2f180950fb6 0x8c0388059029e 0x5a202cc459055e)) (q (w 0x162048c0c1021a 0x59c04a409b8946 0xdd43078714812b 0x1e841dd861d088e) (w 0x1ec052c429015e 0x19603281728163 0x38e214888b0dd5 0x5d424f803f0b31)))))) (q (q (q (q (q (w 0x203405740ff829e 0x8c2868054820f 0x50a02ac0150eaa 0x1b2442580bb0122) (w 0x17f2048c74905a6 0xb4c364864d020e 0x15404d8090820f 0x2d7c01540918046)) (q (w 0x80c1db83bb073a 0x8c02c807f118a 0xa1429e80268057 0xac013c317118a) (w 0x2052015c0550122 0x26c015862f004e 0x7d451b402780aa 0x19a015c20301ea))) (q (q (w 0x17e441a866b0f66 0x112a02ac7cd0bea 0x164013809907aa 0xfc1ff40678046) (w 0x143401fc2c1029e 0x5401380670ef6 0xaa013c0590046 0x1fc5d883b70252)) (q (w 0x16401182af01fe 0x1e743a383170efe 0x5401387590136 0x8e01387950a1a) (w 0x9e37080dd1049 0x8c01380550dcd 0x1ee436a86e10da6 0x73415780150036)))) (q (q (q (w 0x6c370850d002a 0xf440324027802a 0x9c011895f00ab 0x2ad43eb801c80b3) (w 0xabc03985090026 0x179c015401d8e7e 0x224c015c53f0bea 0x5439f807f003a)) (q (w 0x8c02c8055055e 0xf440e5401d804e 0x742398b8701a2 0x760138023002a) (w 0x1cfc03f87fd0055 0xabc00a8b8712be 0x1561e880b28057 0x8c013801d0056))) (q (q (w 0x12541b78394803b 0x612013c3d10ffe 0x7600e802b918a 0x7400382af0ab9) (w 0x16600a89d8803b 0x8a032c01d08b1 0x5400d86e500aa 0x1e542868065003a)) (q (w 0x5413d401d803a 0x354031824c8047 0x154c01e895f050a 0x178c41482af003a) (w 0x5e4090406380e2 0x11e00e8063008e 0x19616887d50781 0x142402386a30566))))) (q (q (q (q (w 0xabc00e8553007a 0x1fc00a873f12be 0x2ba4090404780c6 0x1a942a3806480cf) (w 0x11c0098ab500ce 0x544af873f00fe 0x18c2a9803d00e6 0x1b52023c2af003a)) (q (w 0x11a011c0150046 0x13842b94047970e 0xf2c2a188310672 0x107424884bd0a0a) (w 0x7400a84731342 0x2e1c46281ab008e 0x324283820c808f 0x11e462804700c7))) (q (q (w 0x3042f3845b02d1 0xc5c51085d90bea 0x19e00a81cc80cb 0x117c22e80570071) (w 0x271c08680398406 0xf1c0be852a80e3 0x154c00e407389f6 0xef42c184868123)) (q (w 0x12fc0ae82228137 0x8f41d983b71386 0x13c42dc861d0136 0x11c0bb874900e2) (w 0x1d04157803d003a 0x2443a1850d118a 0x434476409b8da6 0x1e0403880390b76)))) (q (q (q (w 0x288401140398dce 0x15cc2e085f50596 0x8d429085ef0bce 0xf41b48a4d1386) (w 0x740398395055e 0x140a011c04709d2 0xe401183730366 0x23140bb84f103ea)) (q (w 0x74039809b050a 0x11c1578091007a 0x5b2011c8c5030a 0x249401cc4e90a4a) (w 0x1c603f812d076e 0x7402388c502ee 0x8e46281850046 0x53c3ef80950e19))) (q (q (w 0x244006810e8123 0x244286832e8123 0x8c00a82af008e 0xcb45ca836a8047) (w 0xf440398115047a 0x8c00e8015118a 0x40200ec02b008e 0x8e37286db0852)) (q (w 0x1fc0f2811d0405 0x73c2ab803d0046 0xabc00e80e700ee 0x155c00e4023802a) (w 0x73c0ab820c8057 0x792011c023003a 0x8a017c02f039e 0x75c0af404780ce))))))) (q (q (q (q (q (q (w 0x273a017c02f028a 0x10e22182eb0086 0x53c00e802f008d 0x203c07140238046) (w 0x155c1df803d005f 0x29a4373804789f2 0xabc3728789022e 0x7407386d50da6)) (q (w 0xbc1df4067802a 0x10a453486e709f2 0xabc372878905ca 0x3ba017c6db0daa) (w 0x2da01ac1b5006a 0xd437388c7062e 0x1f7c0198429001a 0x1e2436d802f0092))) (q (q (w 0x3636a82af0dca 0x17541b881a303f5 0x5c017c13f0ba2 0x44441a85e70fc6) (w 0x2ec0a185f50226 0x12bc35583150c9a 0xce14286cb0dca 0x5c41f1809d1675)) (q (w 0x1da201ac007029e 0xcc0a780350402 0x1e2436986d5001a 0x7407382af0dca) (w 0x11a006c023002a 0x2143e14033855e 0x3dc1af86b4806b 0x70c01987490a7a)))) (q (q (q (w 0xabc3a087470e76 0x11e0118015003a 0xc4c17e81f509dd 0x14d424d87f68093) (w 0x19ac0248b1d0a76 0x1214313861d0b4a 0xf44ef842908c2 0x13e40cd855715ba)) (q (w 0x741578015036a 0x2fc01e4049850a 0x1adc02485570eb6 0x7415787590e9e) (w 0x1260238023002a 0xba042c59b14d1 0x2ec02080d7019e 0x1af441a85e7062a))) (q (q (w 0xcc2fa803d0dfa 0x12bc15783bf0aae 0xba019c2d3050a 0x1040ca80170146) (w 0x20d42f38aa311be 0x3dc29f81430bea 0x7425782d30066 0x11c1428023002a)) (q (w 0x1f2406c40178092 0x2ca017cb3d090e 0x2ec4032802f077a 0x1dfc36380c50f3a) (w 0x11c02480170f16 0x1d3a00bc00d0046 0xfc00b402f812e 0x1540068023002a))))) (q (q (q (q (w 0x1a74006c023001a 0x5442b800c802f 0x24058861a8047 0xf41748a690f36) (w 0x142c009877d0056 0x3436682af05a6 0x5c00a801d01ce 0x260068bd30046)) (q (w 0x1b1405d81990ca1 0xae28582d3055e 0xac3cd808505a9 0xb4c2858557007a) (w 0x39c00686cd055e 0x5c1428015003a 0x345e980230012 0x1b3404b8b148013))) (q (q (w 0x5400e80e7001a 0xdc537402b8012 0xce0a78043138a 0x17842d2822b0fcd) (w 0x61201bc3170bfe 0xdc32585350936 0xcc3cd8b6f007f 0xac00b82850a16)) (q (w 0x39c00686cd05a6 0x8c0048015003a 0x1e42004c00d17a6 0x243a78117018a) (w 0x5400e87590e76 0x286c1ca80e4802f 0x7400b80238aae 0xd43df40178012)))) (q (q (q (w 0x42406287490a7a 0x543a381c30e82 0xce06280088057 0x7407380670db5) (w 0xf5403c4035802a 0xf408387808083 0x192c46b4043855e 0x29a42ec8037081a)) (q (w 0xb4c2ab803d0086 0x34142801d055e 0x10e03d818a806f 0x1fc426f821702a1) (w 0x222407088dd0976 0x6142e68043041a 0x464243404780ee 0xd401b80468093))) (q (q (w 0x74157802b0066 0x5e00680170012 0xf44377818100b9 0xd6011801c8057) (w 0x1d0200bc009002e 0xde00a803b012e 0xfa017c02f0da9 0x95404b87810a7a)) (q (w 0xcc017828505a6 0x39c00b800d006e 0x1dfa006c015003a 0x39c00686e5012e) (w 0xd400b8015003a 0x1241a340098012 0x362fa861d0cbe 0x2600485510039)))))) (q (q (q (q (q (w 0x231a00bc11d02d1 0x9f200ec0150036 0x24c12e402f8642 0x52c05383b70b26) (w 0x26842ad807f071a 0x6400481a9118a 0xd600482708067 0xce462803300c5)) (q (w 0xde00485590da1 0xee01980150036 0xec2ac80090351 0xd42aa80338066) (w 0x5ac00b81628077 0xea00bc07f00ee 0x52a019c0330aa2 0x155400c403b871a))) (q (q (w 0x71c00b4019806a 0x5e00c80350066 0x5a00cc07f0075 0x240d480330282) (w 0x73200bc0170ab2 0x14c0a780150032 0x1b442a9801a8033 0x164a019c009002a)) (q (w 0xcc46283b70072 0x14842b94033802e 0xda452682cb1386 0x13cc0e285031442) (w 0x13c427481f502ba 0x1ce418b80330aa6 0x1b4400d807302ee 0x543938725002e)))) (q (q (q (w 0x6a4004837f118a 0x1b42019c5510012 0x54019801b0352 0x28405240338012) (w 0x27fa01ac6e5009a 0x7d401a86e7035a 0x9740508ba50496 0x156c02681c9026a)) (q (w 0x1b4c36a86e50066 0x75201ac0150036 0xb2c07e403987a2 0xc5c0978461116e) (w 0xf4401c86e7003a 0x1b5436980350db6 0x5c00a801b0dca 0xcc2aa88c50066))) (q (q (w 0xd62518016803b 0x744628071002d 0x640198559006a 0x665c380178012) (w 0x5400d8b1f002d 0x5c004866e803b 0xd602c80168067 0x2f1c45b82dd0d45)) (q (w 0x414097842308c2 0xac3cb83170a7a 0x1e54026877b07a2 0x5c00a850d0e86) (w 0xd400e80330032 0x17fc4498346806b 0xe84342862704a2 0x156c1c483bd07aa))))) (q (q (q (q (w 0x5c28680050006 0x6401a80331376 0x1b1a001c035004a 0xce5c0804d02de) (w 0x2d0c37f80e9051d 0x2d0c0198027029e 0x6400a801d00ea 0xc0298007029e)) (q (w 0x6c01b80038012 0x15640014019802a 0x1cd428580168037 0x1e3200ec01b0012) (w 0x314106873908c2 0x5439380170086 0xc08b80190e4a 0x2439680090e6e))) (q (q (w 0x760018559003a 0x85439c8b7114d1 0x1cd43ff802b178e 0x6400b837f0a16) (w 0x155c39280150e4e 0x15640048003003a 0x6c39b40158006 0x14a00ac009002a)) (q (w 0xc00a80090ab2 0x5c2a8866e8007 0xc2aa80030012 0xb9c3ec81a48007) (w 0x5602686fe8013 0x1d643a7863f0eb5 0x6607d8002802f 0xa00dc28b0005)))) (q (q (q (w 0xcc4001401d8656 0xce1048002804f 0xa01ac5ed0005 0x4940014037824e) (w 0xee09180028073 0xa01fc30f0005 0xc4400140438616 0x1261828002808f)) (q (w 0xa029c9790005 0x2dd400140558ca6 0x196367800280b3 0xa033ca350005) (w 0x36c00140719616 0x1e64f5800280e7 0xa03fc59f0005 0xa3400140858512))) (q (q (w 0x24e50880028123 0xa04ac0b90005 0x3b400140978eda 0x23e04780028137) (w 0xa04ec24f0005 0xab400140a1880a 0x2962a580028147 0x18a2001c9190005)) (q (w 0x744de4015802a 0xe401b8608814f 0xd404e80cc8163 0xb4c0814085810a) (w 0xdc0d080948167 0x21400c81b10072 0x6600c8559006a 0xde0628035970e))))))))) (q (q (q (q (q (q (q (w 0x21606a85530079 0x2562ae803707ed 0x235a017c38b005d 0x17d415b866b02b6) (w 0xb4c11783490f62 0x159c0178568816f 0xb4c2fa864f0a7e 0x2cc1fb803c805f)) (q (w 0x642868797016e 0xa0c16782b8816f 0x2ee28680188173 0x2fe02d86f90d09) (w 0x7cc1de802d0111 0x15ca016c2750a5a 0x18b421981b911fe 0x165406983210d46))) (q (q (w 0xaec165802d0eaa 0x13740e987830e02 0x17742dd86450d0a 0x4ec2df85a90b7a) (w 0xb2060c019017e 0xac43d8875505ea 0x4ec2df85a90182 0x13740dd822f010a)) (q (w 0x6405f86f90d0a 0x1dec233857e805b 0xad427986c30626 0x30613a898b0086) (w 0xc4c11c81f5007d 0x3043aa859504a2 0x17742eb82bf0502 0x16ec2de85bf10b2)))) (q (q (q (w 0x1a1401680850276 0x2e4c26e80bf0df2 0xdc00c80bb0f2e 0xd404a83e9012e) (w 0x19bc00c8b1f118a 0x1a43aa402d8032 0xfc533855c807f 0x231404b80bb1726)) (q (w 0xb4003814f006a 0x272003c019163e 0xfdc2ae402d83ea 0x1a42a98ab880d3) (w 0x10c00d82a1163a 0x1a601a8007003a 0x2f42a9801f01c1 0x6bc0cb850306d2))) (q (q (w 0x641f4843305e2 0x7c1dc4095918a 0x67c2a9872b00d6 0xf54178801b053e) (w 0x1a8c21980950086 0x1d54370823703fa 0xcc462801907d2 0x5643e982388037)) (q (w 0x27200fc01911a6 0x3543fc401b8036 0x8dc00d831311a6 0x1b840038019003e) (w 0x6e03480350eaa 0x2e5c0d784bf0765 0x944342824b07aa 0xd4003801b0032))))) (q (q (q (q (w 0x1c01680690eaa 0x1b840ac80b68037 0x1a43aa801b0f2a 0x14ec1f082c6803f) (w 0x146458e8b37032e 0x7c01388fd09f2 0x1d5400d879505a6 0x1c0d788c50032)) (q (w 0xe7a00dc069006a 0x143400d401f8196 0x6e00c866f0032 0x9e00e805506ad) (w 0x2c7c00c850d007d 0x6c0a780270032 0x2d7c0124007800e 0xbb45b1401b8162))) (q (q (w 0x6c012896106aa 0x1c462801d0162 0x9200dc0190a1a 0xd5417980b116c6) (w 0x13c2013c27506b2 0x1c5c980270092 0x1434462801b012e 0x6e00c8b870032)) (q (w 0x9e00c80830a89 0xb440fe822f0579 0x2124054808a805b 0xbc41db806b0c12) (w 0xf5401686a30866 0xf41e280270d0a 0x23141f4875511ea 0x43409c85bd0bba)))) (q (q (q (w 0xb600d8019000e 0x14f405981bd005d 0x6401e802d0f2a 0x1e5c3c187010a22) (w 0x4e42dc801b0eaa 0xd22016c007021a 0xb4c2b3802f03b2 0xb42a987950a7a)) (q (w 0x16f42dc87b30bea 0x1e0c38085110272 0x43400d87550f2e 0xf541db402d800e) (w 0xce02b805b0d0a 0xba016c019005a 0x9c342402f8a7a 0xbc3ca80850df2))) (q (q (w 0x1c0428881390b72 0x4343aa87970f06 0xb45c9803303a6 0x6446280970036) (w 0x2c7c00c850d000e 0x2e1c00c866f0032 0x20fa003c0370032 0xf4402e8703030e)) (q (w 0x155c36c80e30db6 0x13e405186d50032 0x1ee41df85fd101a 0x28c36a8b1b171e) (w 0x6e00c86cd000e 0x1a013c551000d 0x215c00c402d8aae 0xbe00380c50146)))))) (q (q (q (q (q (w 0x6c01381650031 0x20e455b401b805e 0x238411b8231057a 0x6e062801a804f) (w 0x1cd2017c50b0031 0x6e00d802f018a 0x4f2017c42d00c1 0x1ac0f140338312)) (q (w 0x6841c188810776 0x17d403b80630026 0x155c01e89e30b72 0xd600c850b0eae) (w 0x682000c0270001 0x18c00983bb0706 0x15c00c850b00ee 0x1c00d8035004f))) (q (q (w 0x13c019877c806b 0xbc35285510f32 0x1e642ab803d01aa 0x9c00c85510a16) (w 0x9e003801b006a 0x1d6c079806d0f39 0x6441ca82cc805f 0xf1c2418849041a)) (q (w 0xedc101838307aa 0x1ada019c5cd0776 0x10940064017802e 0x4c45d88325084e) (w 0x216c2a087090f16 0xbc00b881705a6 0x16f406a80190046 0x15444f185b90c3a)))) (q (q (q (w 0x6c013802d007a 0xcc000400d800e 0x15c00380190046 0xf406a8551005a) (w 0x1c013800d005a 0x3cc09887808003 0x5e1ea88ac801b 0x1bfa016c6890c52)) (q (w 0xb40578681002e 0x13140f9401780ee 0x13c426c81a70062 0x63c00e804901f2) (w 0xb2c033835b06aa 0x64125822f0206 0xe400b808300ee 0x15444f185b90c3a))) (q (q (w 0x18a42318486803b 0xb603b804f1762 0xbe14182870525 0xbc4c282cf0089) (w 0x1440ca81bf037a 0x7c0ed8292805f 0x1bf405c80110206 0xef40448087005e)) (q (w 0x1af437f853d004a 0x74016877f0eee 0x237401c800d002e 0x1544257801900ee) (w 0x191400d80d50236 0x16a42de85dd0b76 0x278c2dc861d0b7e 0x1c0138557007a))))) (q (q (q (q (w 0x7742b2400d8002 0x9c025800c8023 0xe400740018002 0xedc101838307aa) (w 0x15c02d80770776 0x9c00380190002 0x436680188003 0x171c3188362801b)) (q (w 0xa5419481dd1756 0x1c8c3df85790aca 0x188423388590f66 0x10a405786ab0c3e) (w 0x1b6436d88c70dca 0x12bc2ab80230aa2 0x6c37386dd0d96 0x342888001000e))) (q (q (w 0x433980188003 0x1dd400882de801b 0xc9419483270f66 0x30c063862108ce) (w 0x215402780af0d66 0x1bb42a8873713e2 0x155c01e87390e5e 0x1b4400680230e5a)) (q (w 0x6003801b0002 0x155400040078ab2 0x645bb8000801b 0x462ad8000801f) (w 0x1c6c02c807300fd 0x640588395015a 0x294304877b011a 0x1e545ed83e9009a)))) (q (q (q (w 0x14340068007118a 0x4404d800f0032 0x1c407540018002 0x2b144b0814f069a) (w 0x53c1a6827304f2 0x3612a8000800f 0x3e00081530031 0x400681551335)) (q (w 0x29c00580808023 0x641d4839907ca 0x17c13a814f092a 0x1c04f83d1023e) (w 0x53c007801100a6 0x243b440078002 0x1c000800d1336 0x26403289f28013))) (q (q (w 0x53c36d850b0dc6 0x143401186e08017 0x1c004800b001e 0x24a000c0190002) (w 0x156400a4007833a 0x2e1c01d83dc8013 0x400c850b0026 0x404880068017)) (q (w 0x6bc02a8560800f 0xcf41b38469089e 0x229c0c980c508fa 0xfbc1f680ab028e) (w 0x2b44a0805900de 0x1d2006c20308be 0x3c407480090ab2 0x1a007c0010aaa))))))) (q (q (q (q (w 0x460058001001a 0x155427b800d0011 0x440058001001e 0xa402081928013) (w 0x1ec0a6814901be 0x2600580010012 0x26004803b0001 0x240468003000d)) (q (w 0x401d800112de 0x12a423280e08017 0x2c04788dd06ce 0x1455c40098012) (w 0x401d8008800b 0x2940ce80468013 0x360c08a408017 0xecc02a8abf091d))) (q (q (w 0x11dc0a3807f0aba 0x2b405a80a102ae 0x24000845f1282 0x5dc02e400f800e) (w 0x3c00483d10032 0x64001850b0026 0x1c0008009001a 0x1fc0158b768007)) (q (w 0x1e400580e900e6 0xc2aa8353014a 0xe00480010032 0x2e001896f0001) (w 0xe00580050005 0x60c046807d000d 0x44978ba90042 0x401d80030012)))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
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
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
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
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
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
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h55 h57 h59 h61 h78 h95 h97 h103 h109 h117 h128
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u101 := (R u117 (R u109 (R u103 Z1892 103) 109) 117)
  have u39 := (R u103 Z1958 103)
  have u45 := (R u109 Z2276 109)
  have u53 := (R u117 Z2700 117)
  have u119 := (R u55 Z2806 55)
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u111 := (R u127 (R u109 (R u103 Z2422 103) 109) 127)
  have u125 := (R u127 (R u117 (R u109 Z3164 109) 117) 127)
  have u123 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u119 119) u125 125) 127) u128 128)
  have good : Claims4 f s2520897 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u117 Z1058 117),(R u98 Z2154 98),Z3620⟩,⟨Z347,Z1235,Z2446,Z3909⟩,⟨Z612,(R (R Z1471 u31 31) u61 61),(R u117 Z2788 117),Z4005⟩,⟨Z812,(R u103 Z1790 103),Z3220,Z4140⟩⟩,⟨⟨(R u65 Z125 65),(R u82 Z1114 82),(R Z2218 u111 111),Z3760⟩,⟨(R u1 Z411 1),(R u82 Z1323 82),(R u34 (R u18 Z2551 18) 34),Z3933⟩,⟨(R u109 Z659 109),Z1513,Z2897,Z4032⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1916 34),Z3335,(R u82 (R u65 Z866 65) 82)⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1177 u95 95) u119 119),Z2261,Z3830⟩,⟨Z512,(R u123 Z1371 123),Z2630,(R Z3954 u78 78)⟩,⟨Z752,Z1617,(R u57 Z2972 57),Z4056⟩,⟨Z940,Z2029,Z3465,Z940⟩⟩,⟨⟨Z328,Z1213,Z2329,Z3874⟩,⟨Z544,Z1420,Z2696,Z3975⟩,⟨Z786,(R u34 (R u1 Z1669 1) 34),Z3085,Z4091⟩,⟨(R u82 Z998 82),Z2056,Z3579,(R u82 Z998 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u117 Z1069 117),(R u98 Z2161 98),Z3639⟩,⟨Z378,Z1262,(R (R Z2460 u47 47) u64 64),Z3916⟩,⟨Z616,(R (R Z1495 u95 95) u125 125),(R u63 (R u55 Z2811 55) 63),Z4013⟩,⟨Z822,(R u34 Z1812 34),(R (R Z3224 u125 125) u128 128),Z4146⟩⟩,⟨⟨(R u65 Z129 65),Z1129,Z2229,Z3765⟩,⟨(R u65 Z437 65),(R u82 Z1331 82),(R u98 (R u82 Z2583 82) 98),Z3939⟩,⟨(R Z665 u78 78),Z1520,(R (R Z2907 u119 119) u128 128),Z4036⟩,⟨(R u82 Z902 82),(R u98 Z1942 98),Z3395,(R u82 Z902 82)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1181 u95 95) u119 119),Z2267,Z3840⟩,⟨Z522,(R Z1388 u95 95),(R u123 Z2640 123),(R Z3960 u78 78)⟩,⟨(R (R Z774 u95 95) u111 111),(R (R Z1631 u31 31) u64 64),(R Z3012 u121 121),Z4064⟩,⟨Z961,(R u103 Z2041 103),Z3491,Z961⟩⟩,⟨⟨Z332,Z1217,Z2348,Z3879⟩,⟨Z550,Z1426,(R (R (R u117 (R Z2747 u101 101) 117) u119 119) u125 125),Z3981⟩,⟨Z790,(R u98 Z1736 98),(R (R Z3094 u59 59) u64 64),Z4115⟩,⟨(R u82 Z1008 82),(R Z2086 u45 45),Z3591,(R u82 Z1008 82)⟩⟩⟩,⟨⟨⟨Z88,(R u18 Z1088 18),(R (R Z2193 u47 47) u59 59),Z3718⟩,⟨Z395,(R Z1286 u121 121),(R (R Z2482 u111 111) u128 128),Z3921⟩,⟨Z624,(R (R Z1499 u95 95) u125 125),Z2859,Z4019⟩,⟨(R Z827 u78 78),(R u98 Z1828 98),Z3317,Z4152⟩⟩,⟨⟨Z175,(R u55 Z1139 55),Z2240,Z3800⟩,⟨(R u65 Z449 65),Z1343,(R u55 Z2595 55),(R Z3943 u78 78)⟩,⟨Z695,Z1533,(R u57 Z2922 57),Z4043⟩,⟨(R u82 Z909 82),(R u98 Z1949 98),Z3451,(R u82 Z909 82)⟩⟩,⟨⟨Z261,Z1190,Z2271,Z3859⟩,⟨Z529,Z1400,Z2664,Z3964⟩,⟨Z778,Z1649,(R u127 (R u123 Z3049 123) 127),Z4071⟩,⟨Z967,(R u103 Z2045 103),Z3505,Z967⟩⟩,⟨⟨(R u103 Z336 103),Z1224,(R u109 Z2357 109),Z3897⟩,⟨Z557,Z1436,(R (R (R u117 (R Z2752 u101 101) 117) u119 119) u125 125),Z3986⟩,⟨Z794,(R u98 Z1742 98),(R u123 Z3106 123),Z4120⟩,⟨(R u82 Z1012 82),(R (R Z2114 u97 97) u121 121),Z3596,(R u82 Z1012 82)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u82 Z1107 82),(R u123 Z2210 123),Z3745⟩,⟨Z403,(R u18 Z1303 18),(R Z2487 u128 128),Z3925⟩,⟨(R Z643 u45 45),Z1507,(R u55 Z2865 55),Z4026⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1838 98),Z3327,Z4163⟩⟩,⟨⟨(R Z190 u66 66),(R Z1150 u31 31),Z2254,Z3818⟩,⟨(R Z483 u2 2),(R (R Z1363 u31 31) u59 59),(R u123 Z2622 123),(R Z3947 u78 78)⟩,⟨(R (R Z748 u31 31) u47 47),(R Z1547 u78 78),(R (R (R u57 Z2938 57) u59 59) u61 61),Z4049⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R (R u103 Z2009 103) u111 111) u119 119),Z3460,(R u82 (R Z916 u66 66) 82)⟩⟩,⟨⟨Z302,Z1202,(R (R u109 (R Z2324 u101 101) 109) u111 111),Z3864⟩,⟨Z539,Z1407,Z2680,Z3970⟩,⟨Z782,(R (R Z1656 u95 95) u128 128),(R u127 (R u123 Z3062 123) 127),Z4077⟩,⟨(R u18 Z983 18),Z2052,Z3572,(R u18 Z983 18)⟩⟩,⟨⟨Z343,Z1228,Z2367,Z3902⟩,⟨Z565,Z1444,(R u117 Z2781 117),Z3995⟩,⟨Z808,(R u103 Z1778 103),(R (R Z3198 u61 61) u64 64),Z4134⟩,⟨Z1037,(R u34 Z2137 34),Z3616,Z1037⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1063,(R u98 Z2157 98),Z3632⟩,⟨Z353,(R u57 Z1239 57),(R (R Z2456 u47 47) u64 64),Z3911⟩,⟨Z613,(R (R Z1473 u31 31) u61 61),Z2793,Z4006⟩,⟨Z813,(R u103 Z1791 103),Z3221,Z4141⟩⟩,⟨⟨(R u65 Z126 65),(R u82 Z1115 82),Z2223,Z3762⟩,⟨(R u1 Z417 1),(R u82 Z1325 82),(R u34 (R u18 Z2557 18) 34),Z3934⟩,⟨(R u109 Z660 109),Z1515,Z2898,Z4033⟩,⟨(R u18 Z890 18),(R u34 Z1917 34),Z3337,(R u18 Z890 18)⟩⟩,⟨⟨(R u65 Z221 65),(R Z1178 u119 119),Z2262,Z3833⟩,⟨Z513,Z1381,(R u123 Z2634 123),(R Z3955 u78 78)⟩,⟨Z761,(R (R Z1628 u31 31) u64 64),Z3003,Z4059⟩,⟨Z948,Z2031,Z3467,Z948⟩⟩,⟨⟨Z329,Z1214,Z2341,Z3875⟩,⟨Z545,Z1421,Z2697,Z3977⟩,⟨Z787,(R u34 Z1719 34),Z3087,Z4095⟩,⟨(R u82 Z999 82),Z2057,Z3582,(R u82 Z999 82)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1070,Z2170,Z3641⟩,⟨Z384,Z1267,(R Z2461 u64 64),Z3917⟩,⟨Z617,(R (R Z1496 u95 95) u125 125),(R u63 (R u55 Z2815 55) 63),Z4014⟩,⟨Z823,(R u34 Z1813 34),(R (R Z3225 u125 125) u128 128),Z4149⟩⟩,⟨⟨(R u65 Z130 65),Z1130,Z2230,Z3773⟩,⟨(R u65 Z441 65),(R u82 Z1332 82),(R u98 (R u82 Z2586 82) 98),(R Z3940 u78 78)⟩,⟨Z674,Z1527,(R (R Z2909 u119 119) u128 128),Z4039⟩,⟨(R u82 Z903 82),(R u98 Z1943 98),Z3417,(R u82 Z903 82)⟩⟩,⟨⟨(R u65 Z237 65),Z1182,Z2268,Z3841⟩,⟨Z524,Z1394,(R Z2643 u119 119),Z3961⟩,⟨(R (R Z775 u95 95) u111 111),Z1643,(R Z3013 u121 121),Z4065⟩,⟨Z962,(R u103 Z2042 103),Z3495,Z962⟩⟩,⟨⟨(R u103 Z333 103),Z1218,Z2349,Z3881⟩,⟨Z551,Z1427,(R (R (R u117 Z2748 117) u119 119) u125 125),Z3982⟩,⟨Z791,(R u98 Z1737 98),(R (R Z3096 u59 59) u64 64),Z4116⟩,⟨(R u82 Z1009 82),(R u109 Z2091 109),Z3593,(R u82 Z1009 82)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u18 Z1089 18),(R (R Z2195 u47 47) u59 59),Z3719⟩,⟨Z399,Z1288,(R (R Z2484 u111 111) u128 128),Z3922⟩,⟨Z626,Z1500,(R u55 Z2860 55),Z4020⟩,⟨(R Z829 u78 78),(R u98 Z1829 98),Z3318,Z4154⟩⟩,⟨⟨Z184,(R u55 Z1142 55),Z2242,Z3813⟩,⟨(R u65 Z450 65),Z1344,Z2598,(R Z3944 u78 78)⟩,⟨Z724,Z1535,(R (R (R u57 Z2933 57) u59 59) u61 61),Z4044⟩,⟨(R u82 Z910 82),(R (R (R u103 (R Z2005 u101 101) 103) u111 111) u119 119),Z3452,(R u82 Z910 82)⟩⟩,⟨⟨Z289,Z1191,Z2273,Z3860⟩,⟨Z530,Z1401,Z2670,Z3965⟩,⟨Z779,(R Z1653 u95 95),(R u127 (R u123 Z3050 123) 127),Z4072⟩,⟨Z970,(R u103 Z2046 103),Z3521,Z970⟩⟩,⟨⟨Z340,Z1225,(R u109 Z2358 109),Z3899⟩,⟨Z560,Z1437,Z2753,Z3987⟩,⟨Z795,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R Z3123 u128 128),Z4122⟩,⟨Z1021,(R u34 Z2128 34),Z3613,Z1021⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u82 Z1108 82),Z2211,Z3756⟩,⟨Z404,(R u82 Z1316 82),Z2488,Z3926⟩,⟨Z656,Z1508,(R u55 Z2866 55),Z4027⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1839 98),Z3328,Z4164⟩⟩,⟨⟨(R Z191 u66 66),Z1158,Z2255,Z3823⟩,⟨Z488,(R (R Z1364 u31 31) u59 59),Z2623,(R Z3950 u78 78)⟩,⟨(R (R Z749 u31 31) u47 47),(R Z1551 u78 78),Z2965,Z4050⟩,⟨Z917,(R (R (R u103 (R Z2010 u101 101) 103) u111 111) u119 119),Z3462,Z917⟩⟩,⟨⟨Z308,Z1210,(R (R (R u109 Z2325 109) u111 111) u125 125),Z3866⟩,⟨Z541,Z1412,Z2690,Z3972⟩,⟨Z783,(R (R Z1657 u95 95) u128 128),(R u127 (R u123 Z3063 123) 127),Z4078⟩,⟨(R u18 Z984 18),Z2053,Z3574,(R u18 Z984 18)⟩⟩,⟨⟨(R u103 Z344 103),Z1229,Z2369,Z3903⟩,⟨Z575,Z1447,(R u117 Z2782 117),Z3996⟩,⟨Z809,(R u103 Z1779 103),(R (R Z3199 u61 61) u64 64),Z4135⟩,⟨(R Z1046 u53 53),(R u98 Z2145 98),Z3617,(R Z1046 u53 53)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u117 Z1064 117),(R u98 Z2158 98),Z3635⟩,⟨Z356,(R u57 Z1248 57),(R (R Z2458 u47 47) u64 64),Z3912⟩,⟨Z614,Z1481,Z2794,Z4009⟩,⟨Z820,(R Z1796 u97 97),Z3222,Z4142⟩⟩,⟨⟨(R u65 Z127 65),(R u82 Z1119 82),Z2224,Z3763⟩,⟨(R u1 Z426 1),(R u82 Z1328 82),(R u34 (R u18 Z2560 18) 34),Z3936⟩,⟨(R u109 Z663 109),Z1516,Z2901,Z4034⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1918 34),Z3339,(R u18 (R Z900 u2 2) 18)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z1179 u95 95) u119 119),Z2265,Z3835⟩,⟨Z518,(R u123 Z1383 123),(R u123 Z2635 123),(R Z3957 u78 78)⟩,⟨(R Z772 u111 111),(R (R Z1629 u31 31) u64 64),Z3004,Z4061⟩,⟨Z950,(R u103 Z2039 103),Z3488,Z950⟩⟩,⟨⟨(R u103 Z330 103),Z1215,Z2343,Z3876⟩,⟨Z546,Z1423,Z2699,Z3979⟩,⟨Z788,(R u34 (R Z1729 u2 2) 34),(R (R Z3092 u59 59) u64 64),Z4099⟩,⟨(R u82 Z1000 82),Z2063,Z3585,(R u82 Z1000 82)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u18 Z1077 18),Z2174,Z3697⟩,⟨Z385,Z1273,Z2472,(R Z3918 u78 78)⟩,⟨Z618,(R (R Z1497 u95 95) u125 125),(R u63 (R u55 Z2824 55) 63),Z4016⟩,⟨(R Z824 u78 78),(R u98 Z1826 98),(R (R Z3226 u125 125) u128 128),Z4150⟩⟩,⟨⟨Z141,(R u55 Z1133 55),Z2233,Z3774⟩,⟨(R u65 Z443 65),Z1337,(R u98 (R u82 Z2587 82) 98),(R Z3941 u78 78)⟩,⟨Z675,Z1528,(R (R Z2910 u119 119) u128 128),Z4041⟩,⟨(R u82 Z906 82),(R u98 Z1944 98),Z3439,(R u82 Z906 82)⟩⟩,⟨⟨(R Z244 u101 101),Z1184,Z2269,Z3854⟩,⟨Z525,Z1395,Z2647,Z3962⟩,⟨(R (R Z776 u95 95) u111 111),Z1644,(R Z3015 u121 121),Z4068⟩,⟨Z964,(R u103 Z2043 103),Z3496,Z964⟩⟩,⟨⟨Z334,Z1222,(R Z2351 u45 45),Z3895⟩,⟨Z555,Z1432,(R (R u117 (R Z2749 u101 101) 117) u119 119),Z3983⟩,⟨Z792,(R u98 Z1739 98),(R u123 Z3099 123),Z4117⟩,⟨(R u82 Z1010 82),(R u109 Z2097 109),Z3594,(R u82 Z1010 82)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u18 Z1094 18),(R (R Z2196 u47 47) u59 59),Z3722⟩,⟨Z400,(R u18 Z1299 18),(R (R Z2485 u111 111) u128 128),Z3923⟩,⟨Z630,Z1503,(R u55 Z2862 55),Z4023⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1836 98),Z3321,Z4156⟩⟩,⟨⟨Z185,(R u55 Z1145 55),Z2250,Z3816⟩,⟨(R u65 Z452 65),Z1349,(R u55 Z2606 55),(R Z3945 u78 78)⟩,⟨(R Z745 u31 31),Z1539,(R (R (R u57 Z2934 57) u59 59) u61 61),Z4046⟩,⟨(R u82 Z912 82),(R (R u103 (R Z2007 u101 101) 103) u119 119),Z3456,(R u82 Z912 82)⟩⟩,⟨⟨(R (R Z298 u66 66) u78 78),Z1192,(R u109 Z2309 109),Z3861⟩,⟨Z531,Z1403,Z2678,Z3966⟩,⟨Z780,(R (R Z1654 u95 95) u128 128),(R u127 (R u123 Z3051 123) 127),Z4073⟩,⟨(R u18 Z972 18),(R u103 Z2047 103),Z3524,(R u18 Z972 18)⟩⟩,⟨⟨(R u103 Z341 103),Z1226,(R u109 Z2361 109),Z3900⟩,⟨Z562,Z1438,Z2773,Z3988⟩,⟨Z796,Z1746,Z3177,Z4123⟩,⟨Z1023,(R u34 Z2132 34),Z3614,Z1023⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u82 Z1109 82),(R u123 Z2212 123),Z3758⟩,⟨Z405,(R u82 Z1319 82),(R Z2511 u53 53),Z3929⟩,⟨(R u109 Z657 109),Z1509,(R u55 Z2869 55),Z4028⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1840 98),Z3331,Z4167⟩⟩,⟨⟨(R u1 Z195 1),Z1161,Z2256,Z3825⟩,⟨Z501,(R (R Z1366 u31 31) u59 59),Z2624,(R Z3952 u78 78)⟩,⟨(R (R Z750 u31 31) u47 47),(R Z1552 u78 78),(R u57 Z2966 57),Z4051⟩,⟨Z922,Z2011,Z3463,Z922⟩⟩,⟨⟨Z314,Z1211,(R (R (R u109 (R Z2326 u101 101) 109) u111 111) u125 125),Z3868⟩,⟨Z542,Z1413,Z2691,Z3973⟩,⟨Z784,(R u34 (R u1 Z1663 1) 34),(R u123 (R Z3068 u121 121) 123),Z4081⟩,⟨(R u18 Z985 18),Z2054,Z3575,(R u18 Z985 18)⟩⟩,⟨⟨(R u103 Z345 103),Z1231,(R Z2381 u78 78),Z3904⟩,⟨Z588,(R (R Z1469 u31 31) u61 61),(R u117 Z2783 117),Z3999⟩,⟨Z810,Z1782,(R (R Z3200 u61 61) u64 64),Z4137⟩,⟨Z1051,(R u98 Z2148 98),Z3618,Z1051⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u117 Z1065 117),(R u98 Z2160 98),Z3637⟩,⟨Z377,(R u57 Z1251 57),(R (R Z2459 u47 47) u64 64),Z3914⟩,⟨Z615,(R Z1494 u95 95),Z2805,Z4010⟩,⟨Z821,(R u34 Z1810 34),Z3223,Z4145⟩⟩,⟨⟨(R u65 Z128 65),(R u82 Z1120 82),Z2228,Z3764⟩,⟨(R u65 Z434 65),(R u82 Z1329 82),(R u98 (R u82 Z2577 82) 98),Z3938⟩,⟨(R u109 Z664 109),Z1519,(R (R Z2906 u119 119) u128 128),Z4035⟩,⟨(R u82 Z901 82),(R u34 Z1922 34),Z3341,(R u82 Z901 82)⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1180 u95 95) u119 119),Z2266,Z3837⟩,⟨Z519,(R u123 Z1387 123),Z2636,(R Z3959 u78 78)⟩,⟨(R (R Z773 u95 95) u111 111),(R (R Z1630 u31 31) u64 64),Z3010,Z4063⟩,⟨Z960,(R u103 Z2040 103),Z3489,Z960⟩⟩,⟨⟨Z331,Z1216,Z2345,Z3878⟩,⟨Z547,Z1425,(R u117 Z2733 117),Z3980⟩,⟨Z789,(R u98 Z1735 98),(R (R Z3093 u59 59) u64 64),Z4101⟩,⟨(R u82 Z1007 82),Z2064,Z3589,(R u82 Z1007 82)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u18 Z1083 18),(R (R Z2191 u47 47) u59 59),Z3716⟩,⟨Z387,(R Z1285 u121 121),Z2474,Z3919⟩,⟨Z621,(R Z1498 u125 125),(R u55 (R (R Z2829 u39 39) u53 53) 55),Z4017⟩,⟨(R Z825 u78 78),(R u98 Z1827 98),(R (R Z3227 u125 125) u128 128),Z4151⟩⟩,⟨⟨Z172,(R u55 Z1136 55),Z2235,Z3793⟩,⟨(R u65 Z447 65),Z1341,Z2594,(R Z3942 u78 78)⟩,⟨Z694,Z1530,(R Z2911 u128 128),Z4042⟩,⟨(R u82 Z907 82),(R u98 Z1948 98),Z3445,(R u82 Z907 82)⟩⟩,⟨⟨Z249,Z1187,Z2270,Z3858⟩,⟨Z528,Z1398,Z2652,Z3963⟩,⟨Z777,Z1646,(R Z3016 u121 121),Z4070⟩,⟨Z966,(R u103 Z2044 103),Z3500,Z966⟩⟩,⟨⟨(R u103 Z335 103),Z1223,(R u109 Z2356 109),(R Z3896 u78 78)⟩,⟨Z556,Z1433,(R (R (R u117 (R Z2750 u101 101) 117) u119 119) u125 125),Z3984⟩,⟨Z793,(R u98 Z1740 98),(R u123 Z3101 123),Z4118⟩,⟨(R u82 Z1011 82),(R u109 Z2103 109),Z3595,(R u82 Z1011 82)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u82 Z1103 82),(R u123 Z2199 123),Z3724⟩,⟨Z401,(R u18 Z1302 18),(R (R Z2486 u111 111) u128 128),Z3924⟩,⟨Z632,Z1504,(R u55 Z2863 55),Z4025⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1837 98),Z3325,Z4157⟩⟩,⟨⟨Z186,(R u55 Z1148 55),Z2253,Z3817⟩,⟨Z459,Z1355,(R u55 Z2613 55),(R Z3946 u78 78)⟩,⟨(R (R Z747 u31 31) u47 47),Z1541,(R (R (R u57 Z2935 57) u59 59) u61 61),Z4048⟩,⟨(R u82 Z914 82),(R (R (R u103 (R Z2008 u101 101) 103) u111 111) u119 119),Z3458,(R u82 Z914 82)⟩⟩,⟨⟨Z300,Z1196,(R (R (R u109 (R Z2323 u101 101) 109) u111 111) u125 125),Z3863⟩,⟨Z532,Z1404,Z2679,Z3967⟩,⟨Z781,(R (R Z1655 u95 95) u128 128),(R u127 (R u123 Z3061 123) 127),Z4075⟩,⟨(R u18 Z981 18),Z2051,Z3540,(R u18 Z981 18)⟩⟩,⟨⟨(R u103 Z342 103),Z1227,(R u109 Z2363 109),Z3901⟩,⟨Z564,Z1439,(R Z2776 u53 53),Z3991⟩,⟨Z797,(R u103 Z1777 103),Z3197,Z4133⟩,⟨Z1025,(R u34 Z2135 34),Z3615,Z1025⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u82 Z1113 82),(R u123 Z2216 123),Z3759⟩,⟨(R u1 Z408 1),(R u82 Z1322 82),(R (R Z2538 u97 97) u121 121),Z3931⟩,⟨Z658,Z1510,(R Z2885 u64 64),Z4030⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1841 98),Z3333,(R u82 (R u65 Z864 65) 82)⟩⟩,⟨⟨(R u1 Z205 1),Z1167,Z2258,Z3829⟩,⟨(R (R Z510 u66 66) u78 78),(R (R Z1367 u31 31) u59 59),(R u123 Z2628 123),(R Z3953 u78 78)⟩,⟨Z751,Z1606,(R u57 Z2971 57),Z4054⟩,⟨Z934,Z2026,Z3464,Z934⟩⟩,⟨⟨Z317,Z1212,(R (R (R u109 (R Z2328 u101 101) 109) u111 111) u125 125),Z3873⟩,⟨Z543,Z1415,Z2692,Z3974⟩,⟨Z785,(R u34 (R u1 Z1668 1) 34),Z3071,Z4085⟩,⟨(R u82 Z997 82),Z2055,Z3578,(R u82 Z997 82)⟩⟩,⟨⟨(R u103 Z346 103),Z1234,Z2435,Z3907⟩,⟨Z590,(R (R Z1470 u31 31) u61 61),(R u117 Z2787 117),Z4000⟩,⟨Z811,(R u103 Z1789 103),(R (R Z3201 u61 61) u64 64),Z4139⟩,⟨(R u117 Z1053 117),(R u98 Z2151 98),Z3619,(R u117 Z1053 117)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
