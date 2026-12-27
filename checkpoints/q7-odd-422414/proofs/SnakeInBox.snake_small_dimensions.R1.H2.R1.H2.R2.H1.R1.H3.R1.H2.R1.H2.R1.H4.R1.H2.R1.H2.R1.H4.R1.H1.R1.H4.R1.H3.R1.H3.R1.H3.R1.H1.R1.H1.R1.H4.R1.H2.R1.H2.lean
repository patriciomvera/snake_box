import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s2520818 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 12886237248) (lf 90119) (lf 90119)) (lf 56628540203047) (lf 13758980235) (lf 16040714415)) (node (node (lf 1171471) (lf 16913006656) (lf 1171471) (lf 1171471)) (lf 26941189316623) (lf 8855446076609906966672) (lf 2023663)) (node (lf 954862087250813074) (lf 12416622771) (lf 136903762026649) (lf 3227973)) (node (lf 51131384569869) (lf 1423171020843745308) (lf 135805190037703) (lf 123154966773776))) (node (node (node (lf 2617434119) (lf 16644333688) (lf 2617434119) (lf 2617434119)) (lf 8486285992611741450374) (lf 15906513101) (lf 958547)) (node (node (lf 113809185431691) (lf 16913121358) (lf 113809185431691) (lf 113809185431691)) (lf 26941189365777) (lf 14832804051) (lf 3326217)) (node (lf 100615985504407) (lf 135801968418967) (lf 14765605018) (lf 3473751)) (node (lf 12953313437) (lf 1745101) (lf 108807751456828358694338600) (lf 113259898847256))) (node (node (node (lf 40133852274697) (lf 12483739702) (lf 40133852274697) (lf 40133852274697)) (lf 11879653513) (lf 1071971074416623758) (lf 16712130791)) (node (node (lf 7600842263877932630150) (lf 16107044965) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 97318524493969) (lf 119311441649815) (lf 3522847)) (node (lf 7896026205551422750854) (lf 66524816023593) (lf 123709890928797) (lf 3211625)) (node (lf 15101075609) (lf 127007083520135) (lf 15906660523) (lf 10469531676))) (node (node (node (lf 5033385995) (lf 15033909344) (lf 5033385995) (lf 5033385995)) (lf 11745452171) (lf 114912858316945) (lf 136905775554745)) (node (lf 1812111379) (lf 8855301943827497287824) (lf 66526963769429) (lf 3522863)) (node (lf 10537361555) (lf 136902151184553) (lf 860261) (lf 3539321)) (node (lf 368681) (lf 14564270279) (lf 16980484269) (lf 113260301500446)))) (node (node (node (node (lf 1335431) (lf 13825761358) (lf 1335431) (lf 1335431)) (lf 100617059377319) (lf 1663115) (lf 1657386792527921200)) (node (node (lf 25840603766799) (lf 827459) (lf 25840603766799) (lf 25840603766799)) (lf 1360112928808026126) (lf 5839167571) (lf 3227907)) (node (lf 30238650343447) (lf 16443154581) (lf 136903761928345) (lf 3211591)) (node (lf 17044242358287) (lf 175926223011888) (lf 9076870068535266394278) (lf 131951059927056))) (node (node (node (lf 10134560903) (lf 12483674158) (lf 10134560903) (lf 10134560903)) (lf 3825541159) (lf 1695823) (lf 811059)) (node (node (lf 96217938927759) (lf 126458199326806) (lf 96217938927759) (lf 96217938927759)) (lf 35737416622097) (lf 16443449557) (lf 3522833)) (node (lf 118209782161559) (lf 9076626847213796245654) (lf 53332555767837) (lf 3318163)) (node (lf 15100797081) (lf 47834058006599) (lf 136904835915977) (lf 15369175064))) (node (node (node (lf 92919001325703) (lf 117659958689846) (lf 92919001325703) (lf 92919001325703)) (lf 15637749897) (lf 62127843434573) (lf 16577781943)) (node (node (lf 1187857) (lf 2064485) (lf 1187857) (lf 1187857)) (lf 132503030849681) (lf 1108004270019068102) (lf 3260709)) (node (lf 48932092846089) (lf 101717107974297) (lf 1843297) (lf 3342701)) (node (lf 1008911880251736216) (lf 127008023044231) (lf 15235375275) (lf 10469810204))) (node (node (node (lf 11476770955) (lf 16107651184) (lf 11476770955) (lf 11476770955)) (lf 3020251149) (lf 132506252353743) (lf 1121531563521933528)) (node (lf 10403094675) (lf 3691405331) (lf 103972048106303450790821912) (lf 3506487)) (node (lf 102815008776339) (lf 9150449853405433594008) (lf 1941733) (lf 3383707)) (node (lf 1482915) (lf 15638077641) (lf 132507057627309) (lf 15369224222)))) (node (node (node (node (lf 89070240874630) (lf 15033720928) (lf 89070240874630) (lf 89070240874630)) (lf 127005875314855) (lf 6241787981) (lf 132507057660081)) (node (node (lf 43432789794827) (lf 2064451) (lf 43432789794827) (lf 43432789794827)) (lf 131403519221927) (lf 14430134419) (lf 3350935)) (node (lf 47830836371475) (lf 1396146674501828630) (lf 9150593986187843141784) (lf 3342667)) (node (lf 157232243326990) (lf 581699) (lf 1908841) (lf 86871619387416))) (node (node (node (lf 11208351879) (lf 117659421818926) (lf 11208351879) (lf 11208351879)) (lf 3825541129) (lf 1504246261309030414) (lf 8121131061)) (node (node (lf 113810124955787) (lf 15033213024) (lf 113810124955787) (lf 113810124955787)) (lf 62125695672337) (lf 1761367) (lf 3490073)) (node (lf 100615985488007) (lf 35737953558581) (lf 16980386013) (lf 3490145)) (node (lf 10537345169) (lf 56630687883271) (lf 136904835670185) (lf 16912678936))) (node (node (node (lf 110512261243017) (lf 126456051843126) (lf 110512261243017) (lf 110512261243017)) (lf 1342096881098178570) (lf 62128917192783) (lf 66527500640313)) (node (node (lf 10035389090457605750792) (lf 16913317990) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 106114751733905) (lf 1108003719927611542) (lf 3309863)) (node (lf 14564139161) (lf 136902151184567) (lf 193520556802136) (lf 3457393)) (node (lf 1335331) (lf 1646665) (lf 129757540335786) (lf 16912711708))) (node (node (node (lf 11476885643) (lf 113262583201856) (lf 11476885643) (lf 11476885643)) (lf 7315365933) (lf 123709085556881) (lf 1121530463204868280)) (node (lf 12013723795) (lf 819754100241744018) (lf 123709622509769) (lf 3375425)) (node (lf 12550660251) (lf 102816283967642) (lf 1612345848116297798) (lf 10939924496)) (node (lf 1482925) (lf 15638012041) (lf 16175194343) (lf 16912728094)))) (node (node (node (node (lf 4764803079) (lf 15436374118) (lf 4764803079) (lf 4764803079)) (lf 127005338427527) (lf 14027432139) (lf 1085498367919390896)) (node (node (lf 43433863536647) (lf 15369617486) (lf 43433863536647) (lf 43433863536647)) (lf 1071953480082833550) (lf 7852499029) (lf 3547567)) (node (lf 87421443301523) (lf 101717107957911) (lf 14832722075) (lf 3490127)) (node (lf 87421577519247) (lf 11953940565911115726914) (lf 66527500754985) (lf 100065759117336))) (node (node (node (lf 13356032135) (lf 126455514972206) (lf 13356032135) (lf 13356032135)) (lf 12416524455) (lf 131405532684431) (lf 139104664330421)) (node (node (lf 113811198697607) (lf 136354475212896) (lf 113811198697607) (lf 113811198697607)) (lf 106114751783085) (lf 1540278906820018198) (lf 3408159)) (node (lf 6715326495144419672198) (lf 66524816023607) (lf 16980353229) (lf 3424615)) (node (lf 15100780689) (lf 127007486189767) (lf 9150666052578913616040) (lf 95667980976156))) (node (node (node (lf 1812062219) (lf 12886425664) (lf 1812062219) (lf 1812062219)) (lf 12550774955) (lf 62128917192777) (lf 13872496542763149099064)) (node (lf 11879456909) (lf 7084346957107568115856) (lf 66526963769431) (lf 3359023)) (node (lf 17044376608779) (lf 106115288703129) (lf 15101305049) (lf 3252619)) (node (lf 1368227) (lf 7047159881) (lf 16980517101) (lf 100066161770526))) (node (node (node (lf 15944059559947) (lf 15369502784) (lf 15944059559947) (lf 15944059559947)) (lf 15906218155) (lf 132505178546321) (lf 16980541660)) (node (lf 14161436819) (lf 3557187605) (lf 119311441666201) (lf 3522881)) (node (lf 1286173) (lf 102816283967642) (lf 135805324288227) (lf 105562780467216)) (node (lf 1368103) (lf 1486229663507824650) (lf 1958095) (lf 12215148598))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 548899) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 56628003266567) (lf 1695947) (lf 1974385)) (node (node (lf 17043571204107) (lf 13825065027) (lf 17043571204107) (lf 17043571204107)) (lf 1360113478899417126) (lf 8855446076609906933904) (lf 2015470)) (node (lf 954862087519248530) (lf 12148170901) (lf 136904298930377) (lf 3293509)) (node (lf 14832345243) (lf 1581121) (lf 135805190037671) (lf 9664503824))) (node (node (node (lf 4764917767) (lf 2064419) (lf 4764917767) (lf 4764917767)) (lf 8486322021408760414342) (lf 15906611405) (lf 958515)) (node (node (lf 87420906365063) (lf 123159664394326) (lf 87420906365063) (lf 87420906365063)) (lf 62125695688749) (lf 16443416787) (lf 3391755)) (node (lf 118208171548823) (lf 828762948696850582) (lf 120960373571738) (lf 3490135)) (node (lf 15100797085) (lf 1876181) (lf 136905372803303) (lf 117657945423896))) (node (node (node (lf 9740205152083657170950) (lf 105565330604086) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 15637815465) (lf 1071970524325265550) (lf 16712130775)) (node (node (lf 7600842271574581174410) (lf 16108003440) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 132503030849705) (lf 135804116164807) (lf 3178789)) (node (lf 1253401) (lf 66524816023577) (lf 139103322218701) (lf 3309929)) (node (lf 15101075601) (lf 127008023109831) (lf 15906463915) (lf 113260167282716))) (node (node (node (lf 5033517067) (lf 1523813) (lf 5033517067) (lf 5033517067)) (lf 12550758539) (lf 123709085573321) (lf 136905641238745)) (node (lf 1812127763) (lf 8855301943827363070096) (lf 66526963769417) (lf 3359031)) (node (lf 102814874558603) (lf 136902151184537) (lf 893029) (lf 3187075)) (node (lf 10773348927599370633250) (lf 15638012103) (lf 15906480301) (lf 117658348077086)))) (node (node (node (node (lf 1204363) (lf 14362001443) (lf 1204363) (lf 1204363)) (lf 96218610196615) (lf 5436448843) (lf 1657386792527724592)) (node (node (lf 43432789811215) (lf 15435874371) (lf 43432789811215) (lf 43432789811215)) (lf 97318524510375) (lf 5839151123) (lf 3260675)) (node (lf 47830836387863) (lf 1098979476296319124) (lf 9150593986187843240136) (lf 3342663)) (node (lf 1288046537603203086) (lf 175926222979120) (lf 8781695141208057757862) (lf 136349106503696))) (node (node (node (lf 11208302727) (lf 105564793733166) (lf 11208302727) (lf 11208302727)) (lf 2751782921) (lf 44535523139655) (lf 679987)) (node (node (lf 113810124972175) (lf 131955757547606) (lf 113810124972175) (lf 113810124972175)) (lf 62126769446959) (lf 16443482325) (lf 3178773)) (node (lf 100615985488019) (lf 1107986675685179542) (lf 53332555702301) (lf 3375457)) (node (lf 12953313425) (lf 56630151028807) (lf 136904835915945) (lf 126454038577176))) (node (node (node (lf 110511187370119) (lf 123157516910646) (lf 110511187370119) (lf 110511187370119)) (lf 8560118009301034123400) (lf 44535523155985) (lf 16577650871)) (node (node (lf 44531361898505) (lf 2064613) (lf 44531361898505) (lf 44531361898505)) (lf 106114751766673) (lf 972895731106496662) (lf 3309861)) (node (lf 10330573028832560988180) (lf 136901614297269) (lf 53332555800657) (lf 3285391)) (node (lf 1008911880251736208) (lf 963883583378350214) (lf 130857723248842) (lf 126454307012636))) (node (node (node (lf 10403045515) (lf 16644522104) (lf 10403045515) (lf 10403045515)) (lf 7315234859) (lf 123709085573265) (lf 1121531563521933496)) (node (lf 12013707411) (lf 102816619602099) (lf 123709622509781) (lf 3522871)) (node (lf 10671579283) (lf 9150449853405433495704) (lf 2007269) (lf 83572547584016)) (node (lf 1417385) (lf 14027399305) (lf 139104127393965) (lf 126454441230366)))) (node (node (node (node (lf 1105927) (lf 1335397) (lf 1105927) (lf 1105927)) (lf 127004935774343) (lf 7315529805) (lf 132506789224625)) (node (node (lf 43433863536651) (lf 117661569302606) (lf 43433863536651) (lf 43433863536651)) (lf 1071953480082866342) (lf 117661972979858) (lf 3449251)) (node (lf 30238650327047) (lf 1396146674501730326) (lf 9150593986187708924056) (lf 3359055)) (node (lf 1288046537603203086) (lf 614467) (lf 66528037642343) (lf 10200834072))) (node (node (node (lf 13355835527) (lf 123156980039726) (lf 13355835527) (lf 13355835527)) (lf 7046897705) (lf 1504245711217672206) (lf 139104933028053)) (node (node (lf 113811198697611) (lf 15369764960) (lf 113811198697611) (lf 113811198697611)) (lf 35737416572945) (lf 1540279456911474758) (lf 3522841)) (node (lf 118208171532423) (lf 66524279136309) (lf 15101304989) (lf 3514795)) (node (lf 12953297049) (lf 98531217785703672605851654) (lf 9150666052579048063144) (lf 86871887822876))) (node (node (node (lf 900812294652502150) (lf 131953610063926) (lf 900812294652502150) (lf 900812294652502150)) (lf 102816082665643) (lf 53331750412305) (lf 1693419988130267224)) (node (node (lf 9731956873) (lf 136355548954736) (lf 9731956873) (lf 9731956873)) (lf 132504104607913) (lf 1777753) (lf 3162411)) (node (lf 7969822186296669536392) (lf 101717107875993) (lf 193520556802128) (lf 3482023)) (node (lf 319523) (lf 4899528713) (lf 130857051963562) (lf 10603487262))) (node (node (node (lf 13624369291) (lf 117660629778496) (lf 13624369291) (lf 13624369291)) (lf 7315234829) (lf 132505178579089) (lf 139104664527069)) (node (lf 14161207443) (lf 837768498751226002) (lf 136904298930391) (lf 3440961)) (node (lf 12550627475) (lf 12550815914) (lf 1612345848116297766) (lf 95667175669776)) (node (lf 1876141) (lf 8560262142083443769480) (lf 16175194319) (lf 11677319203)))) (node (node (node (node (lf 1543626759) (lf 16107044899) (lf 1543626759) (lf 1543626759)) (lf 127005875298439) (lf 14832738507) (lf 1085498367650955440)) (node (node (lf 43433863667727) (lf 126457662455886) (lf 43433863667727) (lf 43433863667727)) (lf 1071952929991475342) (lf 6241820693) (lf 3383707)) (node (lf 100615582834835) (lf 135802102669491) (lf 14161633435) (lf 3539279)) (node (lf 87421510402190) (lf 1679561) (lf 66528037642313) (lf 12483493912))) (node (node (node (lf 7305658333200028598407) (lf 131953073193006) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11342766217) (lf 1071971074416656582) (lf 1135043461982748852)) (node (node (lf 113811198828687) (lf 16913268832) (lf 113811198828687) (lf 113811198828687)) (lf 97318524526737) (lf 135804250415315) (lf 3440927)) (node (lf 7895918115861830975622) (lf 66524279136297) (lf 14832738461) (lf 3457383)) (node (lf 15101075613) (lf 113812943986823) (lf 16040960203) (lf 100066027552796))) (node (node (node (lf 2885804043) (lf 1523779) (lf 2885804043) (lf 2885804043)) (lf 11611234443) (lf 62128917192721) (lf 1693419987324829752)) (node (lf 11879456905) (lf 8855301943827497320616) (lf 53332287348761) (lf 3440943)) (node (lf 1270030489893355530) (lf 136902151184565) (lf 15101305041) (lf 3375481)) (node (lf 1400995) (lf 5973286921) (lf 16175177933) (lf 12483543070))) (node (node (node (lf 42333143965709) (lf 126456722931776) (lf 42333143965709) (lf 42333143965709)) (lf 15906250925) (lf 8855446076609906966728) (lf 16980476124)) (node (lf 7748434236364146507923) (lf 4094107701) (lf 136903762043033) (lf 3547567)) (node (lf 33537051025421) (lf 102816283967642) (lf 128108608643239) (lf 9664225296)) (node (lf 30239724216359) (lf 13893214411) (lf 1958063) (lf 1523747))))) (node (node (node (node (node (lf 1138823) (lf 1335363) (lf 1138823) (lf 1138823)) (lf 88859811084653856798556166) (lf 13893197963) (lf 62129454063665)) (node (node (lf 43431850270731) (lf 14362001475) (lf 43431850270731) (lf 43431850270731)) (lf 1360113478899417102) (lf 8855446076609772716176) (lf 3162371)) (node (lf 1237015) (lf 16443154611) (lf 123709622395033) (lf 3342661)) (node (lf 990878240020267148) (lf 35738222010417) (lf 135805189808295) (lf 15369109520))) (node (node (node (lf 4765048839) (lf 2064547) (lf 4765048839) (lf 4765048839)) (lf 8486322024707295297670) (lf 14832738445) (lf 7852417075)) (node (node (lf 96216999387271) (lf 14362124374) (lf 96216999387271) (lf 96216999387271)) (lf 35737416622121) (lf 14295916693) (lf 3457297)) (node (lf 100615582834823) (lf 1107986675685277862) (lf 14094516378) (lf 3539287)) (node (lf 10671562897) (lf 125358554317000) (lf 132506789404873) (lf 123155503644696))) (node (node (node (lf 84122371432583) (lf 12214362166) (lf 84122371432583) (lf 84122371432583)) (lf 12416524425) (lf 1712209) (lf 16712130743)) (node (node (lf 7600842271574581174406) (lf 16643981413) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 106114751783057) (lf 118211661586583) (lf 3195173)) (node (lf 31337759301641) (lf 66524279021593) (lf 139103322218653) (lf 3342697)) (node (lf 864778000343957648) (lf 118211393151111) (lf 16040878251) (lf 117658213859356))) (node (node (node (lf 80396297311661228071944203) (lf 1876154) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 6862972516324592599178) (lf 132505178595529) (lf 136905641238713)) (node (lf 3422773267) (lf 1466419) (lf 53332287234073) (lf 3424567)) (node (lf 10537361547) (lf 136901614182553) (lf 1876195) (lf 3219847)) (node (lf 1384611) (lf 13490512009) (lf 139104396091597) (lf 123155906297886)))) (node (node (node (node (lf 1335435) (lf 14362632278) (lf 1335435) (lf 1335435)) (lf 127005338443943) (lf 6241755211) (lf 1657386792259289136)) (node (node (lf 43433863553039) (lf 16107044931) (lf 43433863553039) (lf 43433863553039)) (lf 97318524510351) (lf 14430150867) (lf 3293443)) (node (lf 47832447000599) (lf 1499191) (lf 8265118743802991411352) (lf 3162443)) (node (lf 157232243359766) (lf 12953526449) (lf 9076870068535266164902) (lf 16912613392))) (node (node (node (lf 13355786375) (lf 11677491246) (lf 13355786375) (lf 13355786375)) (lf 3825606697) (lf 1504246261309063238) (lf 2007157)) (node (node (lf 113811198713999) (lf 136353804124246) (lf 113811198713999) (lf 113811198713999)) (lf 62125695688721) (lf 14832803989) (lf 3277077)) (node (lf 118208171532435) (lf 1107986125593821334) (lf 15101305045) (lf 3440993)) (node (lf 15100797073) (lf 56630687948871) (lf 136905372803273) (lf 131951596797976))) (node (node (node (lf 92919001391241) (lf 12214640694) (lf 92919001391241) (lf 92919001391241)) (lf 1400875) (lf 53331750412361) (lf 1117028512710705334)) (node (node (lf 44533509398537) (lf 131956831289446) (lf 44533509398537) (lf 44533509398537)) (lf 132504104607917) (lf 1108004270019068054) (lf 3326245)) (node (lf 10330573028832560988168) (lf 106115288719529) (lf 1585320401323098192) (lf 3375473)) (node (lf 1008911880251703440) (lf 1035941177416278150) (lf 130857723248810) (lf 131951865233436))) (node (node (node (lf 11476787339) (lf 2064570) (lf 11476787339) (lf 11476787339)) (lf 7315267629) (lf 132505178595473) (lf 1121531563521802424)) (node (lf 14161191059) (lf 102816485367955) (lf 136903762043093) (lf 3277117)) (node (lf 102815008776331) (lf 9150449853405299277976) (lf 1892455) (lf 85771570872336)) (node (lf 1482921) (lf 15638143177) (lf 9298240007367613317292) (lf 131951999451166)))) (node (node (node (node (lf 1543577607) (lf 1876131) (lf 1543577607) (lf 1543577607)) (lf 100617059360903) (lf 7315628109) (lf 1085498367919587536)) (node (node (lf 25840603750407) (lf 123159127523406) (lf 25840603750407) (lf 25840603750407)) (lf 8781442908838841073806) (lf 5704933397) (lf 3482023)) (node (lf 47830836371463) (lf 1396146124410372118) (lf 14832787659) (lf 3440975)) (node (lf 10671579287) (lf 680003) (lf 62129454243913) (lf 10939990040))) (node (node (node (lf 11208417415) (lf 11677769774) (lf 11208417415) (lf 11208417415)) (lf 7046766601) (lf 114912858300615) (lf 139104933028021)) (node (node (lf 96217938911367) (lf 126458870415456) (lf 96217938911367) (lf 96217938911367)) (lf 62126769446953) (lf 1540279456911474710) (lf 3244315)) (node (lf 118209782210711) (lf 35737953558569) (lf 16980353237) (lf 3539297)) (node (lf 15100780697) (lf 98531217821732469624815622) (lf 8855486620552901755048) (lf 10469269532))) (node (node (node (lf 1138699) (lf 136351656640566) (lf 1138699) (lf 1138699)) (lf 11745468587) (lf 62127843434513) (lf 1693419988130267192)) (node (node (lf 11879456911) (lf 16913399920) (lf 11879456911) (lf 11879456911)) (lf 132503030800529) (lf 53332287348821) (lf 3244331)) (node (lf 1269787) (lf 136901614297257) (lf 193520556769360) (lf 3506545)) (node (lf 352291) (lf 7047094345) (lf 1941613) (lf 10940039198))) (node (node (node (lf 13624500363) (lf 123158187999296) (lf 13624500363) (lf 13624500363)) (lf 11879686315) (lf 132506252353737) (lf 139104597410012)) (node (lf 12013756563) (lf 1482805) (lf 123709622509721) (lf 3473729)) (node (lf 12550627467) (lf 12550815898) (lf 1612345848116068390) (lf 100065222246416)) (node (lf 1876149) (lf 1663051) (lf 16175194287) (lf 11678277678)))) (node (node (node (node (lf 2617368583) (lf 16107462768) (lf 2617368583) (lf 2617368583)) (lf 6715398561535624495238) (lf 15906480331) (lf 1085497268139327664)) (node (node (lf 87420906365067) (lf 131955220676686) (lf 87420906365067) (lf 87420906365067)) (lf 1450033) (lf 7852433429) (lf 3178761)) (node (lf 118207768879251) (lf 100617327796375) (lf 14765670602) (lf 3359063)) (node (lf 10671595673) (lf 1745097) (lf 66528037642281) (lf 105563317338136))) (node (node (node (lf 13745036271623) (lf 136351119769646) (lf 13745036271623) (lf 13745036271623)) (lf 15637749927) (lf 936862535504150670) (lf 1117027413064843444)) (node (node (lf 6420178585566483398790) (lf 15435874405) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 132503030849709) (lf 119311441748119) (lf 3473695)) (node (lf 7896026205551489900690) (lf 66524279136281) (lf 16980353181) (lf 3506535)) (node (lf 12953264273) (lf 127008023060679) (lf 16040960171) (lf 12483526684))) (node (node (node (lf 5033287691) (lf 13825949774) (lf 5033287691) (lf 5033287691)) (lf 102816082649227) (lf 123709085573325) (lf 136905775554793)) (node (lf 14027202705) (lf 8855234388183685070992) (lf 66526426882121) (lf 3457327)) (node (lf 102815008792731) (lf 136901614280857) (lf 123709823844560) (lf 3424633)) (node (lf 1466531) (lf 7047028745) (lf 16175177901) (lf 105563719991326))) (node (node (node (lf 918828891648401546) (lf 131954281152576) (lf 918828891648401546) (lf 918828891648401546)) (lf 15906218125) (lf 8265082710607389065360) (lf 139104597410012)) (node (lf 10182981059645553156114) (lf 7852236853) (lf 136904298930389) (lf 3178821)) (node (lf 51129237069837) (lf 35738221977629) (lf 131407277777063) (lf 113259361976336)) (node (lf 56628003282983) (lf 13893214411) (lf 16040911055) (lf 1523875))))) (node (node (node (node (node (lf 1204359) (lf 13825064995) (lf 1204359) (lf 1204359)) (lf 88859811120682653817520134) (lf 13893197963) (lf 1657386792527921232)) (node (node (lf 17043571204103) (lf 15033172035) (lf 17043571204103) (lf 17043571204103)) (lf 1360113478899384334) (lf 1728595) (lf 3187075)) (node (lf 17044108140563) (lf 16443187381) (lf 136904298930329) (lf 3162439)) (node (lf 1302559) (lf 175926223011896) (lf 9076870068535266394310) (lf 126453501706256))) (node (node (node (lf 9597689991) (lf 100067235512366) (lf 9597689991) (lf 9597689991)) (lf 1384489) (lf 15906480269) (lf 811091)) (node (node (lf 113809185431687) (lf 15369683030) (lf 113809185431687) (lf 113809185431687)) (lf 62125695688745) (lf 14832836821) (lf 3490065)) (node (lf 118207768879239) (lf 1107986675685277846) (lf 1810525) (lf 3211609)) (node (lf 12953313433) (lf 1630279) (lf 132506789404841) (lf 10201374744))) (node (node (node (lf 110510650499207) (lf 113261912113206) (lf 110510650499207) (lf 110510650499207)) (lf 15637881001) (lf 53331750412365) (lf 16577781975)) (node (node (lf 7600842271574514024582) (lf 16644874360) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 132504104607919) (lf 135804116164759) (lf 3227941)) (node (lf 48929945346057) (lf 106115288719541) (lf 9298167940976408625308) (lf 3244397)) (node (lf 1008893188419813520) (lf 127007486173319) (lf 16040681643) (lf 123155772080156))) (node (node (node (lf 10403029131) (lf 15436562534) (lf 10403029131) (lf 10403029131)) (lf 4094009387) (lf 114912858284177) (lf 136904835801273)) (node (lf 5570453523) (lf 3691421747) (lf 66526963769369) (lf 3473719)) (node (lf 12550643867) (lf 7084382990303170461848) (lf 1908965) (lf 3416479)) (node (lf 1417379) (lf 14564335817) (lf 139104396091565) (lf 10604027934)))) (node (node (node (node (lf 1335443) (lf 15033172003) (lf 1335443) (lf 1335443)) (lf 100616656707719) (lf 7315497035) (lf 132507192074417)) (node (node (lf 25840603750411) (lf 16643981379) (lf 25840603750411) (lf 25840603750411)) (lf 97318524477583) (lf 14295916691) (lf 3326211)) (node (lf 30238650327059) (lf 1396146674501828646) (lf 9150593986187843240088) (lf 3244363)) (node (lf 157232243359758) (lf 12953518256) (lf 9076870067985174806694) (lf 85772107743256))) (node (node (node (lf 10134610055) (lf 113261375242286) (lf 10134610055) (lf 10134610055)) (lf 7046832169) (lf 1504246261309063182) (lf 8121131093)) (node (node (lf 96217938911371) (lf 16913186902) (lf 96217938911371) (lf 96217938911371)) (lf 62126769446957) (lf 16443416725) (lf 3424537)) (node (lf 118209782145171) (lf 1515577) (lf 15101305037) (lf 3473761)) (node (lf 15101075615) (lf 47834057990151) (lf 136905372803241) (lf 136349643374616))) (node (node (node (lf 110511187435657) (lf 15369420854) (lf 110511187435657) (lf 110511187435657)) (lf 25841543503883) (lf 62127843434569) (lf 2039929)) (node (node (lf 10035389090457605750796) (lf 136354877866086) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 132503030833297) (lf 1108004270018969750) (lf 3162407)) (node (lf 14563877015) (lf 106115288719513) (lf 1585320401323098192) (lf 3441009)) (node (lf 1008911880117485712) (lf 1035945575462789254) (lf 130857723052202) (lf 136349911810076))) (node (node (node (lf 13624270987) (lf 12885450816) (lf 13624270987) (lf 13624270987)) (lf 4094009357) (lf 132506252353741) (lf 1121531562716496056)) (node (lf 10403111059) (lf 102816619585683) (lf 119311441764505) (lf 3350935)) (node (lf 10671579275) (lf 102816351084699) (lf 57731273252903) (lf 86871082516496)) (node (lf 1876137) (lf 14564270217) (lf 1974511) (lf 136350046027806)))) (node (node (node (node (lf 2617319431) (lf 15435874339) (lf 2617319431) (lf 2617319431)) (lf 127005875364007) (lf 7315496973) (lf 1085498367919587504)) (node (node (lf 43432789794823) (lf 13825253454) (lf 43432789794823) (lf 43432789794823)) (lf 1071953480082866318) (lf 6241853525) (lf 3514795)) (node (lf 47832447049751) (lf 101717107957927) (lf 14832787611) (lf 3457359)) (node (lf 10671579279) (lf 811075) (lf 66527500755017) (lf 95667712540696))) (node (node (node (lf 13355901063) (lf 15369355310) (lf 13355901063) (lf 13355901063)) (lf 11879653543) (lf 114912858300559) (lf 136905641074869)) (node (node (lf 113810124955783) (lf 131956428636256) (lf 113810124955783) (lf 113810124955783)) (lf 62126769446929) (lf 1540279456911376406) (lf 3359007)) (node (lf 118209782145159) (lf 35737953558553) (lf 14832803997) (lf 3359079)) (node (lf 12953297041) (lf 118211393167559) (lf 9150634525732254580904) (lf 10940022812))) (node (node (node (lf 1812045835) (lf 16912924726) (lf 1812045835) (lf 1812045835)) (lf 102815948431499) (lf 62128917192781) (lf 1693419988130136120)) (node (node (lf 14026940559) (lf 16913465464) (lf 14026940559) (lf 14026940559)) (lf 132504104607889) (lf 53332287348809) (lf 3309867)) (node (lf 17044376608787) (lf 136901614297241) (lf 1585320401323098192) (lf 3539313)) (node (lf 417827) (lf 5436416009) (lf 1639370194458083372) (lf 95668115193886))) (node (node (node (lf 7453250302387237781643) (lf 12885729344) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 11611234445) (lf 123709085524113) (lf 16980541676)) (node (lf 14161240211) (lf 3825639475) (lf 136903762043081) (lf 3506497)) (node (lf 6862900449933387776138) (lf 12550750362) (lf 1612345298024710182) (lf 12483428368)) (node (lf 1026919682631073954) (lf 43435877294091) (lf 1958119) (lf 12214255651)))) (node (node (node (node (lf 4764852231) (lf 16643981347) (lf 4764852231) (lf 4764852231)) (lf 8486322024707362447522) (lf 14832771277) (lf 958563)) (node (node (lf 96216999387275) (lf 136353267253326) (lf 96216999387275) (lf 96216999387275)) (lf 35737416622125) (lf 14564368595) (lf 3293449)) (node (lf 87421443301511) (lf 135801968418983) (lf 14765670554) (lf 3424599)) (node (lf 10671595665) (lf 1876169) (lf 108807456308923179341512744) (lf 10201096216))) (node (node (node (lf 22541666230281) (lf 16912859182) (lf 22541666230281) (lf 22541666230281)) (lf 12416589993) (lf 1071971074416656526) (lf 1135041811574325428)) (node (node (lf 7600770206283894702214) (lf 15436914790) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 106114751783081) (lf 135804250415303) (lf 3490079)) (node (lf 7896026205551489900678) (lf 66524816023605) (lf 139103322218709) (lf 3539303)) (node (lf 15100747921) (lf 118210990497927) (lf 15906660555) (lf 105563585773596))) (node (node (node (lf 2885902347) (lf 14362820694) (lf 2885902347) (lf 2885902347)) (lf 12550791339) (lf 132505178595533) (lf 136905775554777)) (node (lf 7674638247921714299016) (lf 8855301943827497320592) (lf 66526426882073) (lf 3506479)) (node (lf 10671595675) (lf 106115288604825) (lf 126459139874978) (lf 3449251)) (node (lf 1859747) (lf 14027399367) (lf 16980484301) (lf 10603749406))) (node (node (node (lf 918828892453707914) (lf 136352327729216) (lf 918828892453707914) (lf 918828892453707914)) (lf 1433647) (lf 8855378520966094717072) (lf 139104597410012)) (node (lf 954848893111279762) (lf 7852171285) (lf 123709622493337) (lf 3195205)) (node (lf 51131384569883) (lf 35738221912093) (lf 135805324288167) (lf 117657408552976)) (node (lf 30239724199943) (lf 1679563) (lf 16040911023) (lf 12885426211))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x23663c082ad1065 0x20aa46dc5630bad 0x1de246ec2ad056e 0x237646e87730556) (w 0xe9246fc4510859 0xf7c21f48e187ce 0x237430648e38886 0x239e044828491cb)) (q (w 0x1ada474c7690e6d 0x23b637888eb8ed2 0x1d7c36d48ef831a 0x22d42c988b891e3) (w 0x23d627387aa91e7 0x1eb247bc7690de1 0x23e646988b709ce 0x1be247dc461087d))) (q (q (w 0x23d445a46f98d32 0x1a5c37b48f5919e 0xdd247ec6bf0716 0x1d7c3ae48ff82aa) (w 0x1954481c6f31203 0x1d3a483c38b120b 0x1834484c75d0ebe 0x243627c83a49217)) (q (w 0x1cb2487c7690db1 0x244e3ae89118ebe 0x245e32b89158aaa 0x1caa48cc5930ca5) (w 0x24760c8891b91d6 0x195a48fc7690eb5 0x1caa3aec6930eba 0x116c3c349218ed2)))) (q (q (q (w 0x116c3b74923919a 0x1a5439d49258fda 0x23de47b86d8924f 0x147248fc91f0dc5) (w 0x106447049298806 0x1d32496c4411257 0x119c1d2492f8ed2 0x1a64360446188c2)) (q (w 0x24c63ac87468d83 0x1c02499c5d70d8e 0x175e1cc85d71262 0xa6a353c7330d4d) (w 0x804141493184be 0x5541268376926b 0x24e60c78937850a 0x1b6634d86b70db2))) (q (q (w 0xdda49dc90f0e99 0xaac1c5493d82aa 0x1b743a986bc927f 0x250e1d384429283) (w 0x133a4a2c45b0aa9 0x24b42214947824e 0x23962c988e4925b 0x1554328c6510c19)) (q (w 0x1bc4395874d0716 0x252e09a819a9293 0x133a4a6c339061d 0x1cda4a7c3df07ce) (w 0x24243044737925e 0x25040c749518cb6 0x1af447f818e92a7 0x64247fc6dd0d2a))))) (q (q (q (q (w 0x9e433b49558212 0x21d4298888092af 0x256e2ec861492b3 0x19ba495c49f1255) (w 0x17642e5495d89f6 0xe24476819092bf 0x258e1ac81f692c3 0x424b2c6470d05)) (q (w 0x1ccc3984967901a 0x1c5a4b5c6f712d3 0x1ccc38c47178ea6 0x1b924b6c6df0e33) (w 0x246c2a9496f8d26 0x5840b2801092e3 0x25d60b387fd12e7 0x424bbc8250021))) (q (q (w 0x204400848019002 0x1ff63fe80109023 0x1b341cc86910e09 0x25ee23183a492f3) (w 0x25ea4bec3c30875 0x14fc1d2497b8a5e 0xd7c4b1497f8a86 0x14e41fd852092c7)) (q (w 0x2436277890c9303 0xa1c36ec6950db9 0x11741d249838dea 0x261e43c8871130b) (w 0x20561d288150021 0x195a4c4c7690dc5 0x2624378498b9206 0xc9a4c7c313131b)))) (q (q (q (w 0x1a5c37449918c96 0x265635f83131327 0x265e2b4856b0ce9 0x1aec4ccc75f0e3d) (w 0x1c724cec4b71337 0x267e3ad871d8ed2 0x1aea35bc92f0d6d 0x1a643ab49a192de)) (q (w 0x264c18a49a38c1a 0x1fe400849a58d7e 0x1a6634c86e08ff3 0x266438a49a7850e) (w 0x212419c88ac9353 0x85c19649ab90e6 0x26be29c83a4935b 0x1afa4d8c71d0e55))) (q (q (w 0x13ec33646978d2e 0x21d419c88b88d7f 0xae40fb49b39096 0x26d64658825107e) (w 0x26d64da82bf107d 0x2036453880d03ed 0xdca4dbc6fd0731 0x19da4dcc1db03ba)) (q (w 0x26f62b489bb8ad6 0x7da4b1c9b912c6 0x258c412c8cb104a 0x1b324dcc35906be) (w 0xa6a348c1e30d22 0x3d418b801100d6 0x1b36129837706e6 0xdca4dfc17506ed)))))) (q (q (q (q (q (w 0x1caa4e0c38f04ea 0x25ac1c449c3921e 0x271e0b8819a938b 0x20024e4c4910999) (w 0x77419649cb8162 0x97c14949cd83b2 0x272e4e58870939f 0x78a4e8c25f0b9d)) (q (w 0x260c1c449339266 0x1da63b4871293a7 0x275e21889d58e56 0x62a4ecc47512fd) (w 0x27643f6418b9342 0x15d24ecc7e90fe2 0x1c5c35e49db8e72 0x276a4efc43113bb))) (q (q (w 0x23c437246938d26 0x23c6321866e8dcb 0x1f5c41789df0321 0x10ec03780bc93b7) (w 0x26740c849e18882 0x27963af871493c7 0x279e10b85ff0b19 0x15d24f4c2170535)) (q (w 0x23f40c849eb8b26 0x1fd63fa801093db 0x273632589cd0021 0x40a404c8090021) (w 0x25040c849ef8606 0x76411049f1850e 0x185c1f485b693e7 0xbac1b949f58c32)))) (q (q (q (w 0x159c2b5866a93ef 0x46c177832693f3 0x27f634a875093f7 0x20f24ffc0730b9d) (w 0x1212500c83109b2 0x1102501c39d0742 0x7b41b44a05878e 0xaa41c5436986d6)) (q (w 0x281e49d860886d7 0x87a504c23f05b1 0x12341d24a0b8472 0x283e1728372941b) (w 0xf142214a11849a 0x155e48985569427 0xdd250ac4450881 0x1b941444a178602))) (q (q (w 0x286e3b186849433 0x28760f180030d86 0x22b250fc4e70cad 0x22a2510c8cf0c8e) (w 0x288651086410c86 0x288e14288f70711 0x1a1634386850005 0xc42343c3df079d)) (q (w 0x196a34dc69b0dc6 0x10fa48fc313123e 0x151a343c4430d0e 0xce43d74a258942) (w 0x76410f4a27866e 0x209c19c882a843f 0x28ae0b8851e9453 0x59c4b980b904c9))))) (q (q (q (q (w 0x11941d2497380da 0x108c21d85ed145b 0x149429084c3091a 0xcf432b4a2f8d02) (w 0x224c321889e9463 0x28d620185ca9467 0x155c50fc33d143d 0x4140cd455789ce)) (q (w 0x28e61008576946f 0x28ee0ef85650abd 0x174a51ec6950dcd 0x1a0451fc07100e6) (w 0x9342ea85cc9483 0x291620184429487 0x174c2e58279145d 0x191c51d86810806))) (q (q (w 0x18641f4847c945f 0x29263408a478c2e 0x292e036806f0ba5 0x196a526c3390715) (w 0x17642e64a4f8b26 0x1c4e497871294a3 0x1a5437a492f8c1a 0x294e31686748d2b)) (q (w 0xe2c34ac6950ea1 0x19e252ac60b0ea3 0x176433a4a578c5a 0x296e19c87dc94b3) (w 0x157a52ec6410abd 0xedc2424a5f8c92 0x29863408443087e 0x14744d7c535135d)))) (q (q (q (w 0x281e503828494c7 0x5cc532c4910a49 0x29c132801114cf 0x18f2534c06d015a) (w 0x26341884a6b8952 0x4240c5831094db 0x474265418b867a 0xc1433c4a6f921a)) (q (w 0x294e2ea8a5294e3 0x147a539c52714ad 0xedc4d74a7582e6 0x29de34084430a3a) (w 0x29da53cc3050c79 0x28f439d4a7b8986 0x28f62ea86748e77 0x1492529c52714a5))) (q (q (w 0x29fe0cd8a7d898e 0x26ac19e81a70f45 0x128c2494a81861a 0x2a161a6838e9507) (w 0x1852543c5d50cf5 0x24ec1424a898b4a 0x2a360b8837a9517 0x1c32547c4ab0cf5)) (q (w 0x4343d2470d8ec6 0x25ee296897a9523 0x1fd2549c4690ab9 0x19e254ac0b70176) (w 0xaa43c44a978c66 0x9fc1558a999076 0x2a6646e8a989537 0xf3254ec33d10fd))))))) (q (q (q (q (q (q (w 0x13442668a9f87c2 0x2a8e3af87389543 0x2a962fe83c30885 0x261a4bec5fd12f9) (w 0xe924c3c87108c6 0xe42684aa78a5e 0x129c1d24aa9806a 0x21c405b89ca9557)) (q (w 0x2ab607784cc9397 0xb8a557c16b0335 0x24ac2674ab183e2 0x186412185b69257) (w 0xfbc1d245b78c2a 0x13c41d24ab38952 0xcac4214ab589d6 0x1a0a55bc32f067a))) (q (q (w 0xf142684ab98be6 0x10641ef83a49577 0xe9255ec55d099e 0x17dc51d4abf8a06) (w 0xc1c31f4ac18ba2 0x2a9a561c6690cde 0x137c32b4ac58a5a 0xb840f582de958f)) (q (w 0xb862c8824a85bf 0xc4a564c2e506f5 0x16d239dc5750e76 0x2b2e334866d048e) (w 0x2612566c4090a49 0x2a2c305446388c6 0x1b864d186e0930b 0xc9c4d1c23913e5)))) (q (q (q (w 0x42567c32d1517 0x286c37e47958f2a 0x4237ec3990006 0x11d41d241e583ca) (w 0x19a42b58ac29437 0xd1c110832495a3 0x78a110c68103da 0x12a433a497992f2)) (q (w 0x1a042d8866895a7 0x27164e2855095ab 0x148256bc7330ea9 0x251a56cc53907fe) (w 0x100c21d4947921a 0x136c2a84adb8bf2 0x2b7e298867895bb 0x2b8633482470cd9))) (q (q (w 0x2b8e26883e10999 0x209c572c0890ee9 0x6344cd84b495cf 0x2bae139897895d3) (w 0x2bb6292841b0a3d 0x532577c10b0319 0x157a01fc03f068a 0xf7c2c643458c8e)) (q (w 0x26840c8455f87d2 0x6e423f4af18622 0x2bce1d0839d0aba 0xdea57ac17106e9) (w 0x2bde0b885250b92 0x153257cc2d30c2d 0x11442178afb93aa 0x2bfe2d1861a95fb))))) (q (q (q (q (w 0x2c0625b89b10aa9 0xe92581c6410cd5 0x2afa582c50509fe 0x11bc50d4abf89fa) (w 0x2c1e18283729437 0x63c584c91b0aa9 0x2c3604584531617 0x164c27389150cb5)) (q (w 0x2c3e1e184d0922b 0x2c46039806b087d 0xff4589c5df0b95 0x1cc656b8730962b) (w 0x2b5e2aa89d50859 0xc424c9c9930e45 0x24442a849a19342 0x266c0c8471f8e3e))) (q (q (w 0x2c240c64911896a 0x2c662288606962f 0x45c4cec99d0319 0x2c7622685549637) (w 0x27ca58fc4e70aa1 0xd4c1954b21846e 0x37c3b94b23841e 0x1c163828398964b)) (q (w 0x1e5a593c1550319 0x24843714b298252 0x24860868b008dc7 0x114430387370ae1) (w 0x1ccc3914b2b8b26 0x22c08b89da8e47 0x6a422287730fae 0x276e417855d037e)))) (q (q (q (w 0x181a596c91b0319 0x20ec2c989191212 0x1bec3754b2f9072 0x132401b84cc8dd7) (w 0x10fc019843a9663 0x20ec2288b2e9667 0x181c398854c965f 0x237c3898606966b)) (q (w 0xb4c1c74b3788a2 0x2cc41e684c89673 0x10ec59983ce9677 0x2cfe48d818e967b) (w 0x15725a0c4510c15 0xd44f94b4389e6 0x6325a2c325064e 0x17e459e4b47822e))) (q (q (w 0x2d2e2c985709693 0x12d25a6c23f0655 0x19ba5a7c72d1332 0x2d462d585890472) (w 0xe625a9c2110b11 0xe41e547018e02 0x19a21e5c5870b12 0x7043cb4b558b46)) (q (w 0x2d5e4138a29067a 0x14725acc3510655 0x16d25adc3ff0a5e 0x26c42a64b5d847a) (w 0x1c0c1cc4b5f896e 0x2d8613685d68e07 0x15345b1c9130ca5 0x19ec33b85270c5a)))))) (q (q (q (q (q (w 0x275e4eb855496cb 0x237a5b3c1750a49 0x45c1884afb95f6 0x20e45a5883a96d3) (w 0x28a41a18b2896d7 0x279439c4b299056 0x27961fa85ca8e73 0x185a5b6c52d1251)) (q (w 0xe2c32d829d0b22 0x2bea5b7c82b1452 0x149c41783ad08a2 0x149428f83f50806) (w 0x2dc61d688de95f7 0x18525b9c3c30991 0x267c2594b758b46 0x2de6045818e96ef))) (q (q (w 0xe2a5bdc3a70861 0x277c0c74b7d866e 0xd4433649df8116 0x27be07589ee96ff) (w 0x872179c1dd05e5 0x764112421d83b2 0x18f62b5863c844b 0xbc231fc56b0c7d)) (q (w 0x76c13242f183ba 0x88e0ec822284cb 0x16ca31dc56b0c75 0x159c2da45b38ace) (w 0x16e62b385b88b6b 0x279a2f6c5690bd9 0xe0c54c49e78c92 0x2a560588a949533)))) (q (q (q (w 0x2aca505c1d91415 0x15ac5354ab38ad6 0x29760ef8a5c94d7 0x29e252fc1df14bd) (w 0x77c1a24a798ad6 0x2d563208b54868b 0x167a587c647161d 0xe441da459f8ac2)) (q (w 0xfe61c983f8876b 0x1682128c1d504a1 0x74c10345a18ac2 0x8160e98204840f) (w 0x2c8a1d9c3910765 0x2a044564b23824a 0x2d463208b509503 0x2ada4b9c1db12e5))) (q (q (w 0x7a41104ab78686 0x15062a08af28443 0x29a2366c1e70d99 0x136c4904a6983b6) (w 0x1a36346800295e7 0xa347c68f0005 0x1a2c00146898d12 0x19635180648007)) (q (w 0x78a345c6c303c5 0x1b1c0f146a38d8a 0x1b1636481e28d87 0xe620f1c6cb03c5) (w 0x1d9c03243998dfe 0x1abe3af86ae80cb 0x1ac2352c7530d49 0x1bec35446b18e66))))) (q (q (q (q (w 0x1ace37d86b28d53 0x1b3a363c7630e0d 0x1d8c36946c98ec6 0x1a8e3b286a28d97) (w 0x1a221ccc7650731 0x1d6436146898eb2 0x1b3e3ac87008d87 0x1b12001c74b0005)) (q (w 0x1ca434f46c58e96 0x1a36394868c8d3f 0x1a82369c7290e05 0x1bbc34746a18dde) (w 0x7660ec80108d1f 0x420f4c1e90021 0x74400841df83be 0x76e0ed801083a3))) (q (q (w 0x420eec1dd0021 0x201400841e783ce 0x1bee40980108ddf 0x4237fc7d50021) (w 0x207400847019032 0x1c1e3db80108e07 0x42394c8210021 0x240fb40118ee2)) (q (w 0x3600681f68013 0x29e2007c00f03ed 0x1c44ff41f78946 0x1d2e5bb89188e67) (w 0x1d4e006800903b9 0x16662cb859912f1 0x2b3a3acc9a30659 0x182a3afc00701e6)))) (q (q (q (w 0x267c25a47638d2a 0xfec59e47658cae 0x1dc64ee818e8ecf 0x17f434147b78866) (w 0x20160c787d68fab 0x77a0aec15d06e9 0x182a409c1310256 0x1d8c1c4481993fa)) (q (w 0x2086481865a903b 0xa742c889038716 0x1fd24bcc6190c2a 0x267e006800f0012) (w 0x11543b8c771085d 0x8dc19249ff8116 0x2e06243851e96ef 0x2e1625a8b8382aa))) (q (q (w 0x42c5744b8795de 0x2e2e1e484d09713 0x1a0a5c6c3a70859 0x41425c4b8f8bee) (w 0x1d9608687649723 0x20dc1ad8361133d 0x181c389842c9727 0x20dc29683a4972b)) (q (w 0x2e5e2fc86828a5b 0x19e25ccc5d50b95 0x2e342644b9b8946 0x2e7613c85ec971b) (w 0x133a5cfc5cb0ba6 0x43425a4ba1820a 0x2e962ea86069747 0x1c8441f89fd0cea)))))))) (q (q (q (q (q (q (q (w 0x2e9e2c983ad0966 0x1d925d4c03103b1 0x42c4884765867a 0x192441c4bab89be) (w 0x295c32b4bad904e 0x2ec638e8baf8eb6 0x17c45d9c6490d05 0x1a8c3a0859e976b)) (q (w 0x2ede26f875c8e83 0x2cea5dcc4030a41 0x20fa5ddc48d0c96 0x24a42518bbd95be) (w 0x1e5c0df847f177f 0x14b441b83a509be 0xc4431186549783 0x1aec5e1c96f1202))) (q (q (w 0x164c4138109031a 0x1fd25ddc8391776 0x2f162668b3101de 0x6fc3eb8bbb0f2d) (w 0x20dc1d2847f035a 0x24a4296855d1076 0x2f14323864b16ae 0x147428f815500e6)) (q (w 0x14b441b83a5091a 0x1aec310875c96af 0x20fa5ddcaef1712 0x147c24384b51762) (w 0x42c1a18bbb02aa 0x6fc3eb882b0f2e 0x2f0423f81ad0386 0x14b42ae8b571062)))) (q (q (q (w 0x14b441b83a5177e 0x3bc03987f496af 0x1334598851d0a3e 0x2ccc3fa4bbf891a) (w 0x20f25e0c51b1622 0x189432b4b5796ae 0x176433d4bc78622 0x2f2e296883f1793)) (q (w 0x1e5c3eb808b1755 0x2d5a5e6c1c1035e 0x12a45de4b579796 0x2d5e41b83a516ae) (w 0x1fd25dec2dd071d 0x1fd25e5ca6f024e 0xeca5e7c16f02d6 0x147a385c68f0e16))) (q (q (w 0x20fa5e8caef02aa 0xe942968b57152e 0x18cc33a452d906e 0x2e7e2018b9e96af) (w 0x18325e9c5dd0c2d 0x1d7a34ac38b0d2a 0xb941ba475f81f2 0x2f5e01984d097ab)) (q (w 0xed24cfc837133d 0x25c37e401f803e 0x167e119859e97b3 0x1952569c4a715a5) (w 0x2f6e2ce860d045a 0x16de34086470b6d 0x2f7631e830506e9 0x185210ec1290439))))) (q (q (q (q (w 0x185a5efc3e307be 0x133a5f0c61907d2 0x7c2164be38246 0x6c219401f885e) (w 0x195a00dc3af096e 0x2f122cfc6530b3e 0x147c20483ff121a 0x172a5e2c8370a3a)) (q (w 0xfe25f2c5db07fe 0x176218842d00ba 0x2e2a4adc5ef12b5 0x10545b04b8b826e) (w 0x164c5b0c6070c1a 0x2f9c5e4883a97cf 0x149c41e882d106a 0x1a443a24be9907e))) (q (q (w 0x2fae4b585508e8b 0x133c2c682370439 0xef42d28be1128e 0x191c5e489af0a72) (w 0x8762ec85ef106e 0x2f7c5e5cbcb0995 0x2fb641b867b135e 0x2fb45f7c5150cf5)) (q (w 0x28ec2e583ff0812 0x8762f785d9043a 0x13245e283bd135d 0x1a3a5e2c647106e) (w 0x1b04382818f0122 0x2b5c39a81110752 0x14ac0098555162e 0x1ee43eb87f50a52)))) (q (q (q (w 0x5540b3817102e6 0x147428f83f50812 0x1fcc41688350a4e 0x2b360ba8acc97db) (w 0x10242904bf19052 0x1a0a5fac17517e7 0x188448c4bf78bde 0x1c7448084b317f3)) (q (w 0x2daa5fdc72b0e5a 0x1d2c390861f124e 0x15345f684870966 0x2fdc41d845117f6) (w 0x20f45c78839075a 0x2dae4148a011062 0x16945fec9af0cf5 0x10242914bff92b6))) (q (q (w 0x170c1bb4c0182ea 0x301631686769807 0x2ffa5eecbdd0ced 0x1114228883b0bb2) (w 0x2d1c3eb4bff906e 0xc141ba815502e2 0x2be41668677133e 0x1be4360890116de)) (q (w 0x16945f087350e5a 0x19ec29389af0a9a 0x2dbe41388370bb2 0x204603c3f5085d) (w 0x30260b8819b0a42 0x302e08281170fae 0x147c0b88b270fad 0x1c7460584b5090e)))))) (q (q (q (q (q (w 0x1cd439586c10ed2 0x4643fa4c0b8aaa 0x2bf4040819b023e 0x2bf60b8852507ea) (w 0x2f6c18a86d10409 0x188431583af0d1a 0x12d425b815902ae 0x1fcc4168117168e)) (q (w 0x20a45f88afc97b7 0x66c0d280c095fb 0x124c003800b01e6 0x20a40b8842915fa) (w 0x303631084b495fb 0x2bf43cb810d143e 0x27f44808bdb0fae 0x1cb436086eb0e3a))) (q (q (w 0x1ee439a872b0e5e 0x149c29a853d0a9a 0x2ffc5b7883b1816 0x20f42b68649104e) (w 0x20a441f8a011062 0xdd257ecb6b0d02 0x19ec1758bdb8a32 0xb5416785cb133e)) (q (w 0x20ec3b985d90c32 0x28ec222845108a6 0x2e9c316874a97ff 0x2fec2a68bed090e) (w 0x280441e8bc91076 0x2ffc4188839075a 0x2dac3408afd0c9a 0x27925d3c83f1052)))) (q (q (q (w 0x279641d842d0bb2 0x15343958bfb0ed2 0xeb45ff8ba70a4e 0x2bf441c8a3b0c9a) (w 0x20fc4148b6b0d02 0x2bf65008831107a 0x2dae2c783e30b11 0xdd25a7cb4f0aa1)) (q (w 0x24437e4ba782ce 0x2fee3238b8e97db 0x19ec2ea8a57165d 0x20fc5e48bfb107a) (w 0x2fa42a94b2f95fa 0x1c5c3b4872f0e9a 0x49c26583a7085a 0x5cc1fa88390fea))) (q (q (w 0x114428f851d178a 0x20fc5fa8bc91076 0x191c1e484ce978b 0x302e601852097ff) (w 0x63c048852b0df9 0x2c9c3dc810f0aa6 0x1f5c605815502ce 0x133c32588271812)) (q (w 0xefc360876912d2 0xe943ab874d0eaa 0x20dc2ea85df0c0e 0x20fc3f9882d106a) (w 0x1fd400984d308a2 0x164c33d882917ea 0x1fd40938bff1072 0x1e5c5e28491091a))))) (q (q (q (q (w 0x134c27184e109ce 0x2fd45e4883b165e 0x2bf441e883f1052 0x2f164b8818c965f) (w 0x132c4158b2912f1 0x256c3b983ed05ae 0x2f7c5f0844508a6 0x256a594c5ef0bb2)) (q (w 0xc42604c3e707da 0x4142ab833d0c46 0x1a0c32588270996 0x2ca42a687350dd6) (w 0x30242ec85ef17be 0x259451d4557907e 0x149c2ab85150b96 0x1e5c2f785d9107a))) (q (q (w 0x2cbc4d78c09043a 0x139c57e883f106e 0x20f4604821d0f2e 0x2cbc41f89af15fa) (w 0x17545b24557906e 0x2fec41c85930c0e 0x27f441d8451107e 0x1144594c54d0e5e)) (q (w 0x20dc5e54b659076 0x1c5c39785529797 0x14941fa88df1817 0xe9c1df87f502e6) (w 0x134c27387971796 0x20ec2288bf116ca 0x11442938b2896cb 0x251c3fa4b299076)))) (q (q (q (w 0x17442e582630d02 0x28ec2c986070baa 0x27f441b8bfb1072 0x2f2e29385530e5e) (w 0x98c2c98ba50ba1 0xef43fa88391476 0x1cbc4fe8bcb077e 0x2ca427387970aa6)) (q (w 0x11445b284910a2a 0x26bc29c85571076 0x20a42938837107e 0x155e41e8afd165e) (w 0x58e131816306ed 0x2bf629080f70925 0xe8429783ff16b6 0x2cbe24384b29653))) (q (q (w 0x174c2e582590bd9 0x2f2e12c837696cb 0x157423a846f0a59 0x11d61fa852088df) (w 0x20fc607c5df0cf5 0x30462ab88330a5a 0xdd43eb815516f1 0x1e5c31e83050352)) (q (w 0x1b041c5834315be 0x237430587570df2 0x155c419883d1056 0x2c1a609c773107e) (w 0x2b7c28e863d0b86 0x304c5e6cbcd090e 0x111423b87731052 0x20f4237855d1076))))))) (q (q (q (q (q (q (w 0x20cc41f867b0baa 0x3056608839d0aae 0x2e160858b851775 0x6b43b984551825) (w 0xd0c5d88b850fae 0x20fc33d85d51056 0x14143cb8829073a 0x134c2ab88331822)) (q (w 0x14725c2c83d182a 0x2f343b94bbb8b86 0x20ec4148b850386 0x20cc41f867b0bb2) (w 0x30441ce883d0aae 0x304c4144b859062 0x7b41838bbc979b 0x2f342f08adf0c7a))) (q (q (w 0x11141ce867b0baa 0x157423b846f1076 0x304441f8b8509e2 0x20fc29885571066) (w 0x1a0a2abc5571066 0x121c5c84b858c82 0x2f363208b8e9723 0xe92608c5ef1709)) (q (w 0x2e7229bc53b0a6e 0x2e762e585d30846 0x133a609c13317fd 0x28343fa83bf0266) (w 0x1c344db4c158812 0xefc2674c1780ba 0x2b642488c149833 0x305641b851f0a42)))) (q (q (q (w 0x256a60dcbcd0aad 0x1114228883b0b5a 0x307e1a8838e983b 0xcb4195830105e5) (w 0x4c4611c21b1843 0x309e2698554984b 0x20ec1d284a314b1 0x30a641b8451183a)) (q (w 0x30ae34185c706ed 0xe240408181019d 0x1ee43b988dd0336 0x6740d281051056) (w 0x1e5c25c8553034e 0x1be435489990e5e 0x1c6c38a871709b6 0x2f2441d8b7115ae))) (q (q (w 0x30a429083f5090e 0x20e41d68ad90a3e 0x190c4188557179a 0x155c0b885211856) (w 0xeb45978afa8303 0x133409687f48f73 0x2dea5f8cbf11662 0x30a60cd84cf0102)) (q (w 0x1fd4615c26306ed 0x2fc42488c290266 0x124a5f8c82902e2 0x14943cb819b0232) (w 0x10c41fa84db0102 0x20c41d68b710f72 0x2fc23dcc71d0ed2 0x17bc41d87b909ee))))) (q (q (q (q (w 0x2f3441c81710d06 0x26bc60e85351052 0x2fc63b4883f106e 0x20c43dc83ad13c9) (w 0x1da45f886810c86 0x2f3451d883902e2 0x26bc60e85351052 0x154a3dcc83f106e)) (q (w 0x26bc60e87b90e56 0x20fc41481810a4e 0x20cc2ab88370fae 0x122c08884b88303) (w 0x27962d683a48f73 0x1224226844717d9 0x1ee4259842d0866 0xe9200dc3ad0036))) (q (q (w 0x161a5f6c4f709da 0x4dc5ff4bf18b52 0x161c1f083ca985b 0x30be28083a48797) (w 0x42c58b4c318a12 0x1404291879702aa 0x2f62280c4d3093e 0x6c21984d50122)) (q (w 0x111c22683ad0f72 0x2d542558ac28037 0x23825ecc5a30c82 0x2b0a470c4a7083e) (w 0x2e32619c39d0b5a 0x19b25c6c3f50a2a 0x2bf428e4c358c7e 0x30de2f0867a95fb)))) (q (q (q (w 0x19bc31a8365133d 0x1e5c5b085910cd2 0x155424b84db09ae 0x2d8641688350aa6) (w 0x19ec61cc5df0749 0x30f61b1866e9877 0x30fe06881470321 0x1c8c38c801b0859)) (q (w 0xd2c335401b875a 0x1a343684c418c6a 0x2c4e1ff8b129887 0x2d82622c6350cf1) (w 0x6c38b87550e5e 0x1fcc416883516e2 0x2bcc413401b88a2 0x2bce1b283550f2e))) (q (q (w 0x6c5b0c3f515f9 0x19e200dc831152e 0x2e0425c4c478cba 0x1c543608999164e) (w 0x2bf41fa8b710e36 0x45c62386710c66 0x2bcc00d8645104e 0xeb45e4883b08a2)) (q (w 0x267c4188c1b1072 0x155c4198c37188a 0x1244178401b907e 0xddc07a82f09703) (w 0x31262de8c4786e6 0x19bc1aa86830cf6 0x2efc60783a50b62 0x31144cf801b0c86)))))) (q (q (q (q (q (w 0x20a42ab8837186e 0x181c41d401b907e 0x267a5dfc5910b5a 0x19cc2e8825915e6) (w 0x312e334866f0c6a 0x2bcc5938a17133d 0x19cc2f081170ce2 0x1a0432285cb104e)) (q (w 0x1742078bbf1896 0x24404b868f0e22 0x10b421887b907ea 0x20e43f9882d075a) (w 0x1da439a86c11836 0x1cbc4fe872b0e3a 0x20dc4d78c1d0aa6 0x2c92579c5270aae))) (q (q (w 0x98c040808b00fe 0x174414e819104b2 0x133c2ea860d020a 0xfc41f48bbf1076) (w 0x190c2c885ad07c6 0xd940e44b258aae 0x174412c899f1726 0x19a433786350ce6)) (q (w 0x20c43218b8d164a 0x1b043b489fd15e6 0x154c39a872b0e5e 0x26bc29c853d183a) (w 0x306c51d801b0a4e 0x6040c38833106e 0x6e2ab883f1052 0x1e5c085893d162d)))) (q (q (q (w 0x170428083a50a12 0x134c41b85df0b7e 0x20ec1e584510cf6 0x19042fb8bc90b56) (w 0x311461b899f0852 0x2c021e5c8310aae 0x303c61745018216 0x114428087970a12)) (q (w 0x20e41d68bc91076 0x155c41b88310796 0x303c5f643cb89a6 0xf2e2ab88370796) (w 0x14041d68bcd1071 0x142427b87971062 0x134c1e589af183a 0x60441f88290036))) (q (q (w 0x6e2ab88371066 0x14b4216839d16c1 0x6064188b29075a 0x24404b868f0e21) (w 0xeb43dc843100ba 0xf2e0ca8c1480bb 0x81417480851885 0x604216842f004a)) (q (w 0x26243b483130622 0x1e5c1c5810d0de2 0xd9441588dd104e 0x20b41978b9306aa) (w 0x1114237883b0fe6 0x311461b899f044e 0x157423b87731062 0xe7457e83f50aae))))) (q (q (q (q (w 0x20fc2988b290a5a 0x2bbc3eb40858036 0x121c28f815502e2 0x1b044cc810d0972) (w 0x276c38d87150f2e 0x20e44138181075a 0x21433786410c8a 0x20c4594852d07d2)) (q (w 0x157422288290852 0x6c2ab883f0a62 0x60604589ec810b 0x2e4c3eb882b11ba) (w 0x1dcc08283cb065e 0xfa423b894f0cde 0x2143218c0f0a5a 0x30dc237855d1076))) (q (q (w 0x6c2ab883f0a62 0x2afc2798b28810b 0x155c41b801b010a 0x2161fa8b988037) (w 0xbbc19643cb8c0e 0x16ac1aa866e88df 0x8fc33745578c82 0x17642f785af0c2e)) (q (w 0xe741d0852c933f 0x16d40f6863e8a5b 0x2bce50d895a93b7 0x1552592c4450c35) (w 0x4240c64b2792d6 0x2e362ea8b3496c3 0xe925ccc9690aa9 0xd5c336441f883e)))) (q (q (q (w 0x30562f38676977f 0x2e7c5ce83a115f9 0x307624f8afc9837 0x2cf621d83e11679) (w 0x2012617c49f1251 0x20ba621c081152a 0x2bf2625c01b172e 0xff41d243fb87f6)) (q (w 0x5545e78804989b 0x20425984870a4a 0x10ec21f8b33074e 0x2f3e13c8264900b) (w 0x313e1ce86331595 0x314605380a10fe9 0x314e25584a31251 0xfea5d1c4db1745))) (q (q (w 0x2d5c1d24c558742 0x100c60d4b57935e 0xdc01681529837 0x55462143cf879e) (w 0x316607c837498af 0x99462dc1730a4a 0x10fc599806d0fea 0x100c2e985cb04f2)) (q (w 0x317e398860a98bb 0xe3c14e8c618aa6 0x2a5c1d24b939726 0x23746304c63935e) (w 0x306c5c98c6308ce 0x9e42ea86431076 0x172c21084450ba6 0x297400d882f0806))))))))) (q (q (q (q (q (q (q (q (w 0x14825c9c681106e 0x176441f4c618a6e 0x100c2e58c5d1726 0x2974340801b105e) (w 0x2e4e4198c4b106e 0x101c2e9806d087d 0x2b4c2854c5d8bf2 0x30ba632c5d91812)) (q (w 0xee421d4c2f894e 0x12cc628894298cf 0x30ec24380f71406 0x20dc4d789290a42) (w 0x315a501c4030bf2 0x100c49485210922 0x99453387f498af 0x174c13c8c5d1666))) (q (q (w 0x31762fc84030b96 0x24a429080f71781 0x250a5e0c4030bf2 0x55407b84b31886) (w 0x17e44948521090e 0x244c2a849438806 0x172c2228b8c9227 0x20ec2c9840318ba)) (q (w 0x31a641c801b105e 0x20fc51ac5d91469 0x20cc00d882f18d2 0xd143408b93107a) (w 0x31a66258647106e 0x31ae15782b50d21 0x181c3aa89690aa5 0x31742e584450baa)))) (q (q (q (w 0x20bc41d85930806 0x20dc1a286810036 0x20fa62ec6471072 0x139c3cb8c5d043a) (w 0x20f44198c6909a6 0xc4210ecc4b1726 0xcf45d18c5d8c4a 0x1c7439a86eb021a)) (q (w 0x45c0c84c698e56 0x2040d387d718db 0x201450183b90886 0x28a65148c6f8806) (w 0x19244138681107a 0xe2c637882a98e3 0x19e2637c01b105e 0x24645d64c738a7a))) (q (q (w 0x316457d4bad943e 0x19240b88a951072 0x31a45d588270fae 0x20bc4148bad0c42) (w 0x20439689010036 0x19245148826952b 0x20ec32b89191072 0x1a0441e872d1202)) (q (w 0x1cd4360872b0e3a 0x1a8a514c01b105e 0x31bc384859d0562 0x31c41d988270cb6) (w 0x1fcc41a856d0c92 0x1cb448086f91076 0x280c233877307a2 0x1c743408403100a))))) (q (q (q (q (w 0x20bc39a86c10e56 0x20f451486310036 0x164c5c685ca8563 0x8c15888391476) (w 0x28a431084b3096a 0xf7c2218a950f2e 0x20f440284451406 0x28044188c4b0d02)) (q (w 0x20fc4198b93043a 0x20ec00d882f0806 0x1cac38e87350d82 0x2e4c10e8a010aa2) (w 0x11144ad40239066 0x28ec52f857916de 0x100c01185d90b96 0x20c4500883f1052))) (q (q (w 0x20f46258681043a 0x6c41788371726 0x106c55540239066 0x5540b98c42843b) (w 0x1fd4203843e8563 0x11041dd85f918a2 0x106e2fc8c5108ce 0xe942cec3fd11f5)) (q (w 0x17e441b841b18a2 0x1a8e1fe843a8837 0x2d2222fc45f1459 0xe92384c39b07fa) (w 0x1dce2ec8c0915a6 0x142e1cd83a10a15 0x15523f9c5a715f1 0x20a630388058e62)))) (q (q (q (w 0x285241ac4d90aa9 0x1c744a1483b874e 0x155439a872b0d82 0x149c5e084451066) (w 0x20f600d882f0046 0x163247dc48f0a3d 0x2dca4a1c21b078e 0xf0c32384cf01e6)) (q (w 0x28565b185549407 0x19ba514c5e50cf5 0x28b632085ab06ca 0xbc3958c2717fd) (w 0x1ac62b87f511d6 0x111424885210886 0x20cc5e089290806 0xf0c2fe80230a4e))) (q (q (w 0x28023fac01b105e 0x100c41e8afd152e 0x20bc01185271066 0x1fd4418883f0036) (w 0x17f41dc8bf08feb 0x8c29389289403 0x20ba54ac01b105e 0xac2569c01b0bf2)) (q (w 0x1cd413284430d82 0x20c42aa8a410986 0x30dc22285210ba6 0x20cc5e08403107a) (w 0x6c41780230a4e 0x2a543fa8a3b107e 0x315a158cad30d06 0xf445308be90d6e)))))) (q (q (q (q (q (w 0x2a0c1d2841b0c86 0x3dc2ec867918a6 0x2c4c34185210b96 0x149c41b89290806) (w 0x20e441f801b105e 0x20cc2a587f51476 0x8e01182b1092e 0x8a158c4210749)) (q (w 0x8e00d882f0bf2 0x251420dc7310c19 0x24345f1454b88b6 0x13cc2978afc8d6f) (w 0x25fc61d47f5957e 0x20fc2988bc09073 0x8c41b852d08c6 0x19b200dc01b105e))) (q (q (w 0x42457840238c6a 0xe9421186148a5b 0x20f63218682906f 0x19ba530c0f90925) (w 0x198c30a4a9586c2 0xe3a331c5e50cea 0x12a431f4ad3853a 0x19143414af98cd6)) (q (w 0x116c62f894495f7 0x2d8e322866e9693 0x2dbe01a80f303b1 0x133a5c6c1330335) (w 0x9741bb4b93878a 0x2f0627a84ce975b 0xdea5f1c34310a9 0x127c4964be984be)))) (q (q (q (w 0x2fc655d83c5099e 0xa12613c26306f5 0xa940f14c4391ee 0x5c42924c4b853e) (w 0x3c00687f898af 0x14fc33d4c59909e 0x31a60b3837698bf 0xa6262cc00918b1)) (q (w 0xb2414b4c6f814a 0x31d612f837698e3 0x66a63bca3b0ba5 0x110a63cc16b0232) (w 0x129c5534c7b8166 0x148407b851c954f 0x278e08589e298fb 0x154263fc2c90531))) (q (q (w 0x27542174c818a4e 0x143c1ce85109907 0x14464278c588a1f 0x240e15585931205) (w 0x24622c2c5850445 0x2843fc4c599202 0x8341494c85814e 0xddc07a8372990f)) (q (w 0x322e34089ce9913 0x181a646c4a30c79 0x1c64224842d081e 0x323e474874d0e7a) (w 0x1102648c0bd087d 0x147a649c3c5014e 0x7e41434c95935e 0x2b0c4ed8aca992f))))) (q (q (q (q (w 0x2b0e232843a93b7 0x133a64cc30505e1 0x27d264dc4c916de 0xa1264ec1eb057a) (w 0x1b841434c9f8d32 0xe94253851e8dc3 0x328e0968aae9943 0x7724c7c98f0715)) (q (w 0x128420f4ca581e2 0x110220fc5250a42 0x1244550492b9256 0x32a61338a1c994f) (w 0xcaa650caed1941 0x76414d4cab842e 0x5440e74cad83b6 0x263e19b898e995f))) (q (q (w 0x133a3acc7591321 0x2aee1e28abb093e 0xaa445b846d0f01 0x17f45024cb18556) (w 0x174c5e785ca940b 0x32ce1f6858c979f 0x32d63d1812d0f29 0x107a65bc3c30b1d)) (q (w 0x32e6221843f07be 0xc9a65dc4030ba5 0x27cc0f6823905e6 0x7f450e4cbd9842) (w 0xab43bb41fd8406 0x32fe2ea85ce943b 0xa0c18a824d1591 0x33064fc88c69593)))) (q (q (q (w 0x2df2661c6cb0d15 0x24ac5874b7d8556 0xe3a495c3c3154a 0xf8c2674cc5859a) (w 0x26241874cc787da 0x146c2684cc98de2 0x13340198a9e9997 0x108c2e84a9f89a2)) (q (w 0x3282666c3ff0a42 0x328626884cd077a 0x333e0b580f30335 0x33460af853d0a41) (w 0x334e098812b12cd 0x148466ac4a10925 0x32fa5b3cb6719af 0x334c0cd4cbf849a))) (q (q (w 0x335e66b852499b3 0xcac19281311949 0x337610088b499b7 0xe7429a8b9b1929) (w 0x3386040819a99bf 0x338e2fe83b91965 0x18522f5c5eb0cf5 0x339e2f98ce58b5a)) (q (w 0x33a62e6841d0ba5 0x1ddc3ed845513bd 0xaac50349df90ba 0x23404d876e940f) (w 0x1f84044877c99d7 0x11543064ced99d6 0x20a6228882899df 0x155266eccdd1095))))))) (q (q (q (q (q (q (w 0x33c62288c839906 0x33ce1ff852f0a41 0x33d62f785dd0b99 0x10ba67bc11715e1) (w 0xaac4384cf988a2 0x2dc4349871499f7 0x26c3ee4693875a 0x189c2b84cfd90e2)) (q (w 0xeb438e88e90966 0x1754293867a8ae3 0x3400487fc8c4f 0x7641494cff90ca) (w 0x3406006800903b6 0xa5c149806b1751 0x33fe0078cfe9753 0xdc2681c2f106e9))) (q (q (w 0x9740ed437185e2 0x341e0b683769a0b 0x3402684cc891751 0x34241bb4d01801e) (w 0x2400686fe9a17 0x34363f4800f0fd2 0x343e33b84ab0c79 0x3c4004d118cf6)) (q (w 0x344e43c8009001a 0x200264ec5f51939 0x17d41494d15816a 0x346624884ca9a2f) (w 0x346e08c81690335 0x347605780b503d1 0x195a68ac0af1a29 0x136443949139226)))) (q (q (q (w 0x5a40b688009a3f 0x348e18d83729a43 0xeb44394d2584b2 0x8e41494d2790f6) (w 0x343c61b4d29847e 0x27542aa4d0f8bc2 0x2a3e547863c93ab 0x173264ec5e71939)) (q (w 0x17ec12a8d2b8bc2 0x34be2fb858c9a5b 0x18ea698c30106e5 0x116c44e463b951e) (w 0x3e41794a8f88a6 0x34d622d89149a67 0x10ba69bc2151841 0x176430b4d398ed2))) (q (q (w 0x34f605a819a9a77 0xd840044d3f8266 0x28c4e64d4186b6 0xdda04ec135013a) (w 0xcc0cd4d4382e2 0x3294060819a9a8b 0x35160998d449a8f 0xdda681ca171a05)) (q (w 0xeb44284d4980da 0x24c62fd89309a97 0x2d7a6a6c25f0ba5 0x139c5a44b5f89b6) (w 0x133459881389a9f 0x354e10c82989aa3 0xe926aac20b18dd 0xa62238c47108ee))))) (q (q (q (q (w 0x34326abc02f006a 0x2d726acc2c3057a 0x356e335866d07da 0x12a41ce8b5d0cdd) (w 0x14826aecd5b0c7e 0x10a6afc40902ca 0x78a00bc3db002e 0x34413480170d3e)) (q (w 0xe6c2414269819e 0xe8423e43db8902 0x28405386fe8903 0x1a7e22885528907) (w 0xaac6b0c5930c11 0xb3c16a8d0c9ac7 0x12cc4d4842c9acb 0x359e543860a9353))) (q (q (w 0x185a544c5f11511 0x2f826b4c5a30be2 0x1cc0bb4d6b8bde 0x35be31a86769adb) (w 0x8fc3384d718bb2 0x16bc30a861b0ce6 0x19cc11f861c9ae7 0x35cc3408ad50cde)) (q (w 0x1fa44bf89d90a06 0x256a281c5af0c06 0x1fa44cf89d991c2 0x1fa44ec4d758b5e) (w 0x33b44d349d98b5e 0x18cc2a9845f0e6a 0x8fc3eb86710402 0x1fa414e8d651ab2)))) (q (q (q (w 0x34ec22287d90b5e 0x19043f589d91ae6 0x1f946ba86810c8a 0x140e2d785270a06) (w 0x15723ebc361071d 0x140c5e449d99436 0x2d8a281cd711a1a 0x176433b4d5986aa)) (q (w 0x35c623c83a49acb 0x16e26b9c1670a3d 0x199c1238d7587da 0x35de4b682868ccf) (w 0x10fa3b2c4df0ec9 0x19bc3f74d798806 0x186a6bdc4d309b2 0xd441924d7d8be6))) (q (q (w 0x21ac26f879a9aff 0x1e6432587a29b03 0x215426f87989b07 0x361e1f485b89b0b) (w 0x1e926c4c35116c5 0x22e26c5c4d909be 0x36366c587af09b6 0x363e45184e70f45)) (q (w 0x11fa699c3051a65 0x7626c8c39d0742 0x22b26c9c16b02de 0x259a6cacd8d1b1e) (w 0x17fc4f44d97939a 0x13241f18b3a93d3 0x366e00681d89b33 0xa4a6cec2b9071d)))))) (q (q (q (q (q (w 0x3c41794d9f80da 0x15726d0c32b064a 0x17ec3414da3888a 0x192c68f887e9b4b) (w 0x13643f14d1f8c8a 0x369e322864b0fde 0xa626cfcd9f0531 0x19ba6d4c243047a)) (q (w 0x36ae32184c907c6 0x211a6d6c5270a3d 0x211a6d7c85308a2 0x2ccc6484db18136) (w 0x36ce22885549923 0x1fe2553c4f1154d 0x297208cc119023e 0x159452f4a5d8aca))) (q (q (w 0xd162b2834494bf 0x31425aec56716b9 0x17bc5f24c51815a 0x31063228c4097cb) (w 0x28024e8c5fb13a1 0x17c45ba4a018c82 0x334e09a8cd296eb 0x363a2c2c0390b09)) (q (w 0x8ac00b4d8b9b16 0x8ae2f887f2802f 0x462241c0ab0905 0x19245c541198242) (w 0x1a8e2fc86a28fe7 0x339a3a9c00f0ea5 0x17fc6434b8b88ca 0x2dfe3228b7e990f)))) (q (q (q (w 0x34ea64ec1f31939 0x17f465b4ce78bde 0x30ce1cf8c32996f 0x343a66cc94b19b1) (w 0x13dc6d54d3b83e2 0x16de32185b69b1f 0x3092627c3a3189d 0x136c2804c25800e)) (q (w 0x1d6632587588a03 0x356a66fc3a319bd 0xe6c3b34d5b93f2 0x306e2fc8c1a8ecf) (w 0x16620fec1d303f9 0x13f43fa45998ac2 0x30c00280c489fb 0x4f4003813e8187))) (q (q (w 0x4f63238b72818b 0x2e7a09fc647196d 0x192461247f58bf2 0x2e7e29c8c0e96e7) (w 0x312495c5fd1255 0x10c2062c1ab037a 0x303e1d68453011a 0x2f5a612c86519fd)) (q (w 0x1c0bb4bd7805e 0x14c463e4cb7800a 0x28de0408a3699ff 0xe3a6d5c4031971) (w 0x114c3c64db5868e 0x36d46804db79142 0x36ee55f8b7e9b73 0x36f6179800713e5))))) (q (q (q (q (w 0x185e2b385690c2d 0x36fe45083ad11a1 0x17d410b820913e9 0x16245b585b89b83) (w 0x1f940e1876e8b13 0x235a5b5c45108aa 0x15726e1c8d10b26 0xe741d084a108fe)) (q (w 0x371e1088da09b8b 0x17342e5807504c9 0x16863a285a084cb 0x22523a2c2371b41) (w 0xc9a6e4c78108aa 0x372e322866b060a 0x17b2655c6491955 0x1ca26e6c5cd19d2))) (q (q (w 0x231c004800d001e 0x1420386869b9f 0x374e25184cc9ba3 0x14a09cc0ef0271) (w 0x109c03f405387e2 0x2d663228b589bab 0x36226ebc2cd183d 0x3bc1ba4dd995f2)) (q (w 0x3776298867a9bb7 0x2642542c2d31509 0x192c3414ddf8252 0x179c31d8c149bc3) (w 0x3400781de982b 0x1d4a6f1c5650012 0x3c0ec4de585d6 0x18fa6f4c00d1bcf)))) (q (q (q (w 0xa2c1c74deb8946 0x1b14376428b93ee 0x37b62c886708ddb 0x19526f7c4ab13b5) (w 0x17ec6854df18b26 0x86451d4df384be 0x37de2ff89649beb 0x37e60ac81570d1d)) (q (w 0xa6a6fdc1670a41 0x2b042e74dfd814a 0xb2c1688de49583 0x380601b832a9bff) (w 0xd41078de5064d 0x381663587049c07 0x381e0fb85170cf1 0x133426883e11555))) (q (q (w 0x38266988c469557 0x382e31984a70cd9 0x3836018802f0655 0x383e1f483e70cdd) (w 0x174a708c2eb0c7d 0x17ec5254e138bf6 0x9ec2e64e159262 0xab43b74dcd9b9a)) (q (w 0x386607786fe9c2f 0xc9270dc12f1321 0x36b270ec649042e 0x8446f24e1f890e) (w 0x388632483270656 0xcaa711c5af1bb1 0xeb43f04e25826e 0x137c086891e9c4f)))))))) (q (q (q (q (q (q (q (w 0x4cc65a491f867a 0x3c3ca4cb58962 0x1ea400487a9001a 0x3c00481da9c53) (w 0x3400488089c57 0x211a716c899001e 0x71a717c89b0402 0x38c666d832b024a)) (q (w 0x3400481db14a1 0x15ac31a8de3001e 0xe3c1668b391aca 0x30c43384e338bde) (w 0x29462f78a509c6b 0x7740ed83731849 0x38de719835b06c2 0xd6c71b89bb0011))) (q (q (w 0x38de2ec8e3306c2 0x176471b89bb0019 0x38de719835b06c2 0x176471b89bb001d) (w 0x26ee719836106b6 0x339a71bc5f50035 0xb3471986770cca 0x1e8a4ddc5d91376)) (q (w 0x1cea71cc1170212 0x24408473b8402 0x217a71dc00d001e 0x38f63cd87db0216) (w 0x38e43cc810b1091 0x38ee4598e3a9c7f 0x1c02720c9c30509 0x22fc006800f0012)))) (q (q (q (w 0xa144b6842e9c87 0x215410088ce9c8b 0x35f62368d7c9c8f 0x392634f809b1239) (w 0xeb4725c09b0865 0x393e08b83129c9b 0xa1c141805b1951 0x394e30f85729ca3)) (q (w 0x9646954e558caa 0x395e1d687b69a57 0xe2272cc24d0505 0xcdc1c34e5b8556) (w 0x47409381da9cbb 0x2a562d58a949cbf 0x27c2730c09b1129 0x2244f64e638136))) (q (q (w 0x159c3344e658552 0x237443e4e678ad6 0x8fc16d4e699536 0xcdc5368b7c85b7) (w 0x31c60548c7094db 0x35e2735c3ad0861 0x2243f14d798bf2 0x39be12f8c689cdb)) (q (w 0x203202dc05b04a1 0x174a738c2bb0582 0x16c1434e738812 0x138c58e405b8506) (w 0x86c092832a963b 0xcec19986909ceb 0xcee0b38bb88667 0x26fa5dccc7d12cd))))) (q (q (q (q (w 0x412849bf84c6 0x10542eb4e77840e 0x39e613082968baf 0x2cfe2a98155167d) (w 0x31f273dc21912cd 0x85414c4e7d8806 0x55465c4e7f8172 0xb0c15e880c9d03)) (q (w 0x176c1fe85ce9d07 0x176c1ff85ce9d0b 0x3a2615b8cee9d0f 0xfea745c5f50d05) (w 0x1a121fdc3a10a5e 0x189c2a9452f8226 0x1bdc4fe89690c16 0x115c7024e8d8dea))) (q (q (w 0x3a3e231855c9c0b 0x2452748c45b0c15 0x16a43374e9388a2 0x35f616b8d7c9d2b) (w 0x3a5e14481890629 0x14ba74cc5ed1581 0x1b74144452f821e 0x3a76319845e9d37)) (q (w 0x3a7e2f8855f1511 0xa1a750c1ab0efd 0x17bc30c4ea3853a 0x1f8a753c5d91d4b) (w 0x25041424ea99c7e 0x292c0388cb89d57 0x1c9c2744cb98ba6 0x9ec2e743998732)))) (q (q (q (w 0x17a44f244e984ea 0x35c22f4c6190c36 0x17a62f4872788e6 0xc946cf8d571949) (w 0x35724f2c2171956 0x19da6abcd5b060a 0xa745924d5d860e 0x35c65f28b56964b)) (q (w 0x19b26cfc11b12cd 0x310431a85b507da 0x91c5a94c418c8a 0x11e45444b538c92) (w 0x18cc2dd8afc9513 0xaa404682849d5b 0x3ac619c83869d5f 0x2932759c3390f75))) (q (q (w 0x24742aa4a4d8552 0x3ad613a8376923b 0x56e34486b502b5 0x1ad60c889410511) (w 0x250614e844501bd 0x12e275bc0030d59 0x6a75cc391072a 0x7e41408ebb8532)) (q (w 0x6a140c29d0102 0x2e46a94ebd84be 0xcd4159838a9aa7 0x45c4d08b468567) (w 0x3b0608b869a9d7f 0x54a1c0c6ed0701 0xeb451c46ed89a6 0x3b1602681529d87)))))) (q (q (q (q (q (w 0x19ba763c25f1bf9 0x24c2764c3a50b62 0x11345804ecb83f2 0xa6a226c3a909ae) (w 0x36dc41a4ecd8172 0x11443c44ecf91ae 0xe3a547ca8f0efa 0x5545964eb59d6a)) (q (w 0x1b8e3718310965b 0x1432768c4ab1c21 0x19b433584a707da 0x16bc16a861a9da7) (w 0xaec14b4ed588da 0x36c43ec4ed784a6 0x289c5f187989b63 0x289c54e879c97c7))) (q (q (w 0x38fc0868790953b 0x96467a4ed98962 0x3b6e04d819099eb 0x347154edd8216) (w 0x3b7e7558c6c9c57 0x3b8631a835d0cd9 0x136026836502a5 0x30e661c8c4d0b95)) (q (w 0x29ce32b8a730aa1 0xd0419f837f03c5 0x3136155893f0712 0x244a771c5d90f11) (w 0x19dc33d862d0a4e 0x1e2c19c87749dcb 0x7dc2e185229dcf 0x59c33c83750cf6)))) (q (q (q (w 0x3ba663485238a7a 0x24fa40cc8190d79 0x3bae15584511d1a 0x173a5a0c2ab1681) (w 0x7641924eed8812 0x3bc64df88009ddf 0x1a7a779c1df0ba5 0x2c6277acb410e62)) (q (w 0x33f277bc69f0e62 0x12bc0814ef98556 0x106c34f44af81d2 0x25ac49f441b88a2) (w 0x1b643784efb8d3e 0x1a7c20a83f88db3 0x1c1277ecb4119f2 0xe1a77fc52b0a52))) (q (q (w 0x1b944a64f0186fa 0x149c2a946e58512 0x3c0e5e488aa929b 0x35de1008d771cd5) (w 0x2404782c6230cad 0x3c263b48c0e9e0f 0x3c2e0fc832f0655 0x19ba786c2870716)) (q (w 0x8c43454f0f8b46 0x263472742318d0a 0x3c4602a8250931b 0x2d124c6c98d0715) (w 0x24fc46a4f139bca 0x3c5e6f283749e2b 0x3c660ba81731011 0x2f2278dc3050ea5))))) (q (q (q (q (w 0x7747774f1d935e 0x3c7e29c8a289ddf 0x114433d85d910d1 0x286650c83149e43) (w 0x2ff2708ce110cd9 0x339c75385d907d2 0x1f3e75987ce9e47 0x3ace4238339113d)) (q (w 0x1c0a792c53d0cf5 0x3c9e0068009001e 0xc52764cc4f1d91 0x1bf2794c37305ca) (w 0x3a9c43e4f2b8912 0x3cbe13a8e2a9e5b 0x3cc63f08e6b0fd5 0x3cce4338c0f0eed))) (q (q (w 0x219c4348df110d5 0x63c79887e29e6b 0x1cd439586c10ed2 0x385e70b87ec9e63) (w 0x3cde0f681f105b9 0x1f6a79cc94d0cf5 0x21a279dc85d0136 0x4a44574a1d943a)) (q (w 0x2274156877c9e7b 0x1af41008e9a9e7f 0x3d061fa89fe9d37 0x2612687cd0f1849) (w 0x15524c2c24d0baa 0x10240f24f439c82 0x1fbc26c854a9e8b 0x385c3f6876f0fc6)))) (q (q (q (w 0xcac11b838e9e8f 0x3d2e1218dd89e93 0x71a115c5d90455 0x32027a6c38f05ae) (w 0x230c7934c818e56 0x3b962ec8ee49e4f 0x3d3e76e84511611 0x1e6c7a8c86910ba)) (q (w 0x3d561d688cc9ea7 0x3d5e04d8f4f13c6 0x3d663d084e7113d 0xd1c68683511a75) (w 0x38ac1b94f5b869a 0x3d7e273886a9ebb 0x152a7b0c5271791 0x1aa461f4f638b26))) (q (q (w 0xd2c0114c3f8d82 0x3d9e6f28f5c9ecb 0x164c43d4f69937a 0x1ec427388d69ed7) (w 0x3d7e7af879a9edb 0x3dbe3d88edd0fe1 0x21727b8c4db0f35 0x136c4574f738136)) (q (w 0x7b47a54f758f62 0x3dbc4504f4b869a 0x3dbe39a86c1115e 0x154c7ac845111f1) (w 0x30927bbc5490aa2 0x33043a94f79868e 0x23545da8dbe9ef7 0x228404d8f4f13c6))))))) (q (q (q (q (q (q (w 0x33b4547891c9e9f 0x3d3e26d8f4e9efb 0x136c7a78e331ea1 0x38ce3228b9706a2) (w 0x3d5a7bfc3ad13c5 0x3c940e34f5789b6 0x3e061c782cb04f6 0x1d6c360871d170d)) (q (w 0x19e43168ac70ec2 0x7c460a4b878216 0x17bc2ec8264982b 0x2ed460a8a3b04cb) (w 0x50c13f8f531f07 0x38ce4368e3309b6 0x100c5e78a4b1ba1 0x2e5c340864914be))) (q (q (w 0x38cc7a9c4b104fe 0x3e1604d8f7e9c67 0x38ac1a38ba71e99 0x15a42ee8de51e9b) (w 0x17cc20185cb0ba6 0x50c2a48ab914be 0x2e5a2eece331e9e 0x177460d8ab994be)) (q (w 0xdca2eec4b11e9e 0x26ec60a8de51e9a 0x19245c74f4d937a 0x1aec3108c589f0f) (w 0xdd40aa8aef1712 0x26f469d889f1bca 0x31666ff8b449713 0x2e243228351183e)))) (q (q (q (w 0x3e1c7ab889b113a 0x3df44de84db04fe 0x17747a6810b09b6 0x2e262a481431c66) (w 0x3547abc0dd1af1 0x174c7158db505ba 0x2e5c3228a5f1a76 0x3e264de84030bf2)) (q (w 0xb727c5c6490fa9 0x307c7c08b451bfe 0x3c4a7c6c9bd06a2 0x2e227c0c9bd1f02) (w 0x152413f8f4d1f12 0x177671985dd0286 0x297c6e34b89950a 0x306a719c1ed1476))) (q (q (w 0x38cc2588f4f1712 0x3d425c4c5dd069a 0x3d4c26d827f04ca 0xd340f58b891c66) (w 0x38345224b898bba 0xc94078813b078e 0x28ec52f82111c42 0x7bc0f585f91836)) (q (w 0xd342588143150a 0x8465c485dd1e9e 0x35cc1ba8cdf14c1 0x29860e381670a7a) (w 0x2e24108838f05a2 0x152425885dd069a 0xe455042118286 0x6422eec32b09a2))))) (q (q (q (q (w 0x3cc42a94b899ee6 0x149428e81550a4e 0x144e1d085129c67 0x2352798c44512f9) (w 0x22842aa8f4f88a2 0xd446e58dd89ea3 0x155422888a09b97 0x3dce79d82869ea7)) (q (w 0x33c27c7ca1d050d 0x192c4574f918136 0x308401c8cbc9f27 0x3e5626684cf0ebe) (w 0x19246e34f9789a6 0x19144564dc783da 0x375c7894f998c96 0x2472789c35113f2))) (q (q (w 0x224c48ec09b08a2 0x37fc1c74f9b9156 0xc944e08d9a9f3b 0x2cb47a849c19f3a) (w 0xe3a596c31906ea 0x155439a86991d46 0x3e726cdcced151e 0x7e46cd8ea39196)) (q (w 0x3a8c5a24f518656 0x3df40828b2d04fe 0x2fdc7c3886d020a 0x9fc7a88b44965b) (w 0x63c0aa8bca9d47 0x11442aa87350d82 0x228441288d50136 0x3e1c4368ea3068e)))) (q (q (q (w 0x30d2596cb2d17ee 0x37642da839d07da 0x30d61a88b4505d6 0x388a596cb971659) (w 0x2282711c34d03da 0x3d1474c4ea39e9e 0x7ac7cd8137199a 0x98c0ba81051476)) (q (w 0x3e6c09b812f03ca 0x3d245fb8f87020a 0x8444368b2d069a 0x26c4504b2d972e) (w 0x3d4c39a86c10322 0x3e4c5964e9991aa 0x114c69c4b2d8422 0x3e645fb4d398e56))) (q (q (w 0x3d3e1088b2d09ce 0x3db27a8c3c3099d 0x9fc7a78f87186a 0x139c7cc886d0286) (w 0xe3a7a7c211165a 0x3e7e1a68f939e96 0x3db27d0c2630ba5 0x139c7cc8f4f1f3e)) (q (w 0x2cb61088143165a 0x3d3e3a980090eb1 0x379e00680091bcd 0x9947a6ca851e99) (w 0x9fc5fb8a5f182a 0x2cb44dd81430a92 0x3e8e53882f29f3f 0x1484035806701bd)))))) (q (q (q (q (q (w 0x8ec11b81d91e8a 0x11147d18325168a 0x1cac2a885550a4e 0x4bc7be8b8911d6) (w 0x192c13f8105026e 0x1cd434c8f729f4b 0x36d4293829d0aa2 0x7e43af82f31f46)) (q (w 0x3e94193832b0bba 0x343a2eec64b04fe 0x17741a38351069a 0x1c1794d0f90be) (w 0x368411e89f3168a 0x3dce6c4866d0c6a 0x139c7cc8f5f06a2 0x50c13f8d0f09a6))) (q (q (w 0x3e1c7cf8b2d0422 0x2e5c325885e9a1f 0x29ac6e9863c9f47 0x8447d18d0e9ba7) (w 0x37fc0fc8d9a9a1f 0x27026cdc3270656 0x4bc1688dff0442 0x4147cd8f7d026e)) (q (w 0xd4460f86831b36 0x8864de827f0c8a 0x3df44e0c2d118b1 0x9fc1c78d9b020a) (w 0xd347b34c59937a 0x26f469d8c59068e 0x3e4404288289b37 0x22a445588930b26)))) (q (q (q (w 0x366c340864b1f32 0x8867c38a3b0442 0x71c61b81831795 0x90c5a28dff1bca) (w 0x26f41a88c1f1b12 0x1ca42938bf49b37 0x41409b812f1c92 0x37927b3c5491b2a)) (q (w 0xe3c193832b046e 0xd347a74f7d937a 0x3d9c7be83471e9f 0x3d6447c8d951a76) (w 0x134c2738f991b36 0x152413f8f870442 0x26f47cf82110286 0x3e22110cb2d1a1e))) (q (q (w 0xa742a5877f05a2 0x23e6455827f071e 0x23e41a3834d1019 0x22a445585931a76) (w 0x2e5c32586451f32 0x3e645cb48f99f16 0x3e7c11088f909ce 0x1f6c108c211165a)) (q (w 0x23e67118f128443 0x2982596c2110fe1 0x2e7c6cd82d117da 0xe3c3f486451f02) (w 0x15c43954d0f8a92 0x1f84789c4510aaa 0x2d1432587e31f12 0x152c3b782d11f3a))))) (q (q (q (q (w 0x1fa468787ef0b26 0x3d343f6838f053a 0x15240a18221165a 0x8447c387eb04fe) (w 0x369c6cd87ee8fd3 0x3e1c3f484d309ce 0x8440a1854904fe 0x2cb47ad8b2d0442)) (q (w 0x9ec16e42118422 0x1fa6108879a8443 0x1832596cf37183d 0x343e2c9845b055a) (w 0xcac01c80f91979 0x4a46ef84cf099a 0x366e01c89f2997b 0x36826d3c74d0c19))) (q (q (w 0x1daa6decb451b7a 0xe3c0db829d11ce 0x192c6e88bce9bbf 0x3e2c5cb85f90806) (w 0x3d9e156854a9eb7 0x3e0613f89bb1f05 0x3cec7cdc4511cd5 0x3e7e434886710ba)) (q (w 0x7e40de8ced1f1d 0x1b045c481050656 0x217a5c4c34f0d32 0x3e1c5c4871b1f3e) (w 0x2e2643687e91f02 0x2e2465e84d30bb9 0x3e041a7827f172e 0x17764368f870fd2)))) (q (q (q (w 0x1fa62ee864510d5 0x114426c89d51f3d 0x2e26434885d10be 0x3d6c2018a4b179d) (w 0x1774340864b1712 0x193c436827f1f06 0x1f6c7c38a3b0fd2 0x1fa610887b08bbb)) (q (w 0x23e4525cf931869 0x17741a7827f0c8a 0x2e267c387e911ae 0x32f65fa8cd51599) (w 0x1af471886dd192d 0x33b4039818f1dde 0xa7413d8ac102aa 0xe3c12c8bcb1f3a))) (q (q (w 0x15245cb882503e6 0x2d1417589fb0366 0x1fa41a78f8704fe 0x136474c4c978bba) (w 0x2e5c7a481051e7a 0x1fa464b834f1712 0x76c2e94c9797ee 0x254e4a9828499ab)) (q (w 0x5544a980890f19 0x36d41ba824d053a 0x331441282eb13ee 0x1fa41a781bd0bba) (w 0xe3c12c8dcc9c63 0x3a640de8bbc9d33 0xd3c2ee827f1c62 0x1a047c38a3b0fd2)))))))))) (q (q (q (q (q (w 0x3c243954bbd992e 0x23443c68ecf1142 0x2ce2718c8af0c9e 0x2ce63f48bbd069e) (w 0xe841ff8b9d15f9 0x2ce460d8e30977b 0x28ec64b864b037a 0x1fa67c387e91712)) (q (w 0x9d433d818306ed 0xe3c7a682dd0442 0x2e5c62c4b39838e 0x1fa43228d8909a6) (w 0x38c0ad4b898bba 0x63c0c8820300be 0x1a6436082871bbe 0x2e243d78d0f0eae))) (q (q (w 0xb4c3d68f870f56 0x5e40448b390486 0x1e4c3cf81c70ed6 0xa74108854904fe) (w 0x80e2ee87e9071e 0x19ec1bb8527167d 0x8845478ced04ea 0x9fc5da8f8b05ba)) (q (w 0x2ce62ee87e9071e 0x2f242ec85190b95 0xdd45a28681167f 0x2e264de8cc51bca) (w 0xddc62cc5191581 0x325e11082750cf6 0x2ce451d8b8905ba 0x17743f4838f04fe)))) (q (q (q (w 0x33b47038e329673 0x16ec5cb8377151e 0x53c6c48d110b7a 0x1a0c7be83250252) (w 0x8dc12181eb03da 0x2ce416982031f0e 0x80e3f485dd071e 0x377e3c58e9111a5)) (q (w 0x5542018ced031d 0x934718c3770ba6 0x1d5c34c86c1050a 0xa743c58ddf0112) (w 0x13644554ddf871e 0x1cac719c5550c16 0x1af44758a8f13fa 0xa742e98e310806))) (q (q (w 0x1d347194e31871e 0xa1436f890f12d2 0x2e62719ca8f19da 0xa1459986df088a) (w 0x316c04484d90e06 0x1dfa5ccc7891156 0xa142aa808909b2 0x1d5c3aa869912d2)) (q (w 0x11146484e998c16 0x98c7198b991d32 0x377c718824d0b86 0x192c3228d110baa) (w 0x3e1c51d82030d02 0x9fc59c81ed05a6 0x17743f4838f053a 0x26c7c487a08407))))) (q (q (q (q (w 0xdd4126815512a6 0xb5c1688dff06e6 0xe3c14e8203037a 0x17744de821104fe) (w 0x34ec71442038fd2 0xd1c1a78351069a 0x80e10887e90406 0x28ec5c447e98fe2)) (q (w 0x2ce61c78bb505a6 0x2e6679b8c971a19 0x19146c4814f1ef9 0x4a47be4c91869e) (w 0x1fbc2c98f470c96 0x2e640f582431922 0x2ce43f68f870fd6 0xd3c0de87e9071e))) (q (q (w 0x8442ee82030f22 0x3ccc42e420384fe 0x136c42f421190be 0x2cb46ec45dd8f36) (w 0x2352596c6450fd3 0x23546e1878d1ece 0x3bbc10d8cda9733 0x1e2c046889e9923)) (q (w 0x3766058819a992f 0x3752029c24900a5 0xc24257427d84fa 0x35fe3228d7e895f) (w 0x2a526eac27f1cd1 0x48c65a4a958c82 0x377e1868ed8996b 0x31c2495c6471255)))) (q (q (q (w 0x190c4ae4c718bea 0x16762fc859c92bb 0x3b326ffc5f91d09 0x17cc76a4e318c02) (w 0x376e0788dda9c67 0x27926e8c5f91ba1 0x26ec71149e58bfe 0x32f60058cbc9c47)) (q (w 0x16824fac61713e9 0x127c6e245a18ac2 0x175e2b185d69b8b 0x17a2650c6471941) (w 0x14641bb45e983e6 0x355e4fc8d569cd3 0x2912134c1d504d1 0x19244f24e858bf2))) (q (w 0x3a662fd8ec693cb 0x21b2711c6451c45 0xd1c1454cbd997a 0xb3e16785e88517) (w 0x2ef22f4c6451e95 0x32f44bb4bbd97ca 0x1d8f 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(11,1188999232510689289),(13,1425454),(15,827042477460455760500823244872),(17,9335174032858675609781),(31,84629271881429188815798289),(38,75263602025642968384438417),(41,128103306305670),(45,11143175519600959127590),(46,56831271399654718405759182972645556255),(50,126033247002113479417102347),(66,130857051201611),(78,7932924197847889485967),(97,927837191354318991),(98,963876435344416913),(140,716156463526002742),(156,6715326496793754263686),(158,1040450275608510671),(159,1040455773166624934),(173,19948530528354027813552134),(174,102816283877533),(177,12550643851),(192,23878683266346477934526481),(197,36572035410387666129330190),(232,80273610948643),(236,91819019944070),(237,94018043199622),(238,98416089710726),(239,124804368777350),(241,14905419600110310195234),(242,92918531571846),(243,95117554827398),(244,99515601338502),(251,136355885244595),(254,2089335797133173826439968242941962),(257,869295344000442415),(258,10847144907794660253702),(259,10847144912192706764806),(264,827013467373396172145332854831),(270,1026942225639629000),(271,1035927981531660455),(272,8855504605810728960144),(273,1035927981128999046),(274,1035927981531652230),(277,1139543212379611305),(280,16616688727486171559200521059907477510),(296,163830185680906),(306,9335137993064527020204),(308,3033037474736217297269997036726999103628779534),(318,130302598029450),(320,130845172359183),(325,7121285486199667286183),(344,1067478470241165512),(345,1441187618577784849),(359,9187564047073665196177),(365,8855301948225745174700),(367,1080969475564880016),(368,6789194545579405934697),(376,100067639189650),(377,102266662445202),(409,123617129618052973334986786),(413,120960172122269),(418,16577749207),(436,1116998273120780440),(437,1441187618644942865),(440,6899902037667010003090),(448,30225396227354094496661532),(460,2434136767347830231678982132613144),(473,12027736546106405347334),(474,12027736550504451858438),(485,111229957072600614992216139),(487,569517707961641409315949715604),(493,1080987069898670224),(508,181424519471114),(509,123709421117645),(525,4169432588352093806640),(527,1026935627563204762),(550,436896997912944662),(559,1085492868750647503),(560,1026937277300465809),(561,1026944424327389391),(567,9076640358011872919699),(568,1026944424327389329),(570,14765211723),(576,8265100726655300206736),(577,932325396946477086),(599,134700644655253),(628,130855441146029),(638,1121521666642092234),(640,3579060207452397232153),(641,9335174030106943537182),(645,1117015867454570701),(647,1117015867454570648),(648,819754099772031030),(649,9150593986187239162008),(657,1139547057717338269),(662,2066283061724846432270),(663,117570471175457090184601610),(667,125359158263965),(672,8855450584058294812829),(677,4169432588351825117201),(683,1121523315305275561),(687,9076870067984033980582),(696,15237479035876091289679),(706,1112498521582665895),(708,614092617278964055144869986470),(716,2454431560583041301546289728946210),(718,113813211979918),(719,931039717331005828323848421448),(720,297137347494716228791800496162),(729,1117024664621465768),(730,1080992019110232232),(731,74660061754821750357098696),(732,1117024664621220008),(747,4021809089018348453932),(750,963872585040011353),(756,9298280515571983720617),(757,139102986543277),(758,1135039063399170220),(779,132507124932784),(787,16979435613),(797,136355885449396),(798,136355885252788),(799,138554908508340),(808,111225640025567413313937456),(817,626472924403076050965243756749),(819,131957033476281),(834,14351864145614343323654),(835,71939572733228475556675718),(836,14647012050793696149510),(837,14315123789751604543522),(838,14942159955973048975366),(839,15089733908562725388294),(840,15089887040847405711394),(841,279805884750272098667825020966),(842,4169432579004432842800),(843,3514655),(844,3547439),(845,1860017436120989718),(847,1585329197751697487),(848,3350793),(849,114363102503110),(850,3481873),(851,3514641),(852,3547409),(855,3449113),(856,3514649),(857,3547417),(858,1734183115005848895502),(859,74357350589983389159514265),(863,9187586568370538348697),(864,3547423),(865,14647165183078376472610),(866,14794739135668052885538),(867,3187015),(868,3186983),(869,3186987),(870,71937986182620551390273670),(871,14647165200672710262850),(873,14942313105852063088706),(876,11843651894843283857422),(878,3481903),(880,34155991687194967395319822),(881,1589801458478759958),(882,299601136580997818180438376462),(885,3547447),(886,6789090952341407989849),(887,80273610948675),(892,3547457),(893,80273610948709),(894,2028448957264014187361744988487686),(895,711649014735487006),(896,1035908187906162790),(897,1080944184179867760),(898,15052993570294320398402),(899,702641815480746012),(900,1035945575999725773),(901,2068998919981883390543564107759622),(902,3187019),(905,3023183),(907,3481935),(908,3514703),(910,3383639),(911,188572754477144),(913,3514711),(915,1085492868750647441),(916,1116972981198831736),(920,3023201),(921,130857722667147),(923,3023207),(924,2941263),(925,31435871654542306642878486),(928,2271889873848535090615370251567138),(930,74355800923858063028789417),(933,299616552525258930575983132742),(936,202864257859632),(937,1026919683100868776),(940,69521167552049472674644102),(942,1896081971361808440),(943,9076834028190153687187),(945,1445717610041311280),(946,4464634531228745654297),(947,8781686124661746294989),(948,3383631),(952,2951834876848101343246),(953,1139543212178481356),(970,684627416971264024),(987,2914918868503522131982),(988,1540278906014392339),(999,9150404801458388541468),(1002,16510673103),(1003,136902151110825),(1012,41875732796355202700148004361919119504),(1017,1040449725516931207),(1018,1135039062660997324),(1020,819735405792378934),(1022,102264380407942),(1024,864771402066083904),(1026,202866405605456),(1028,927821796849270862),(1030,963869287847886934),(1032,1008886590141939808),(1033,1022417731398590602),(1034,7822338331537795268742),(1036,1292595222710714416),(1038,4169450593402942357552),(1040,1445722007819452472),(1042,138550546104488),(1044,4169450606599229603919),(1050,1585333595798167632),(1051,596759038582136555363808968904),(1052,1139536065151533256),(1053,1071970520297775175),(1054,16712057047),(1132,8264925050529462878257),(1133,200118431744044),(1134,864786795631353905),(1135,12322934001327489499206),(1136,125359158403281),(1137,1071970524325290126),(1138,911181903773496907051444265040),(1139,11142049619144025038865),(1140,3383655),(1141,3383583),(1142,2629919),(1143,176473696845846),(1144,1121523865061351608),(1145,9150621011627119288416),(1146,9150621011629736509529),(1147,2629935),(1148,5111783788617615339088859054399662),(1149,120960574505107),(1150,157784281120816),(1151,1364693503376089102),(1152,3449209),(1153,36574175471422335386845231),(1154,1445722008624889912),(1155,4464634540573453647920),(1156,3088753),(1157,1697919188905623600),(1158,1026940026482163865),(1159,3383599),(1160,3247018815222519611406),(1161,4464634536726975152184),(1162,36574175471427284195803161),(1163,4464634536726706651192),(1164,13872496542763753201752),(1165,2892063),(1166,34155733468823774910734358),(1167,4464580488031405129753),(1168,29319698144468883112124441),(1169,8855473062466563088465),(1170,8855148803293056737310),(1171,3481959),(1172,14765670607),(1173,8523422700980246069390),(1174,71939498959765728715653262),(1175,1508768004556062768),(1176,102816082608270),(1177,32946918275615548856664098),(1178,11142297321521979711530),(1179,11142675620042320863246),(1180,91284451760714186305560590),(1181,3023151),(1182,12550750235),(1183,1441214007528063023),(1184,5350195369497797992497),(1185,74357719601440901026996359),(1186,1585329197751664657),(1187,74357350589983389159465095),(1188,124523824041332732282282032),(1189,968374535870169230),(1190,193528878342224),(1191,1108003719860527254),(1192,36574175493949131160223792),(1193,1771099123350428139534),(1194,1288059732078305294),(1195,139104596893867),(1196,121508920557632),(1197,139104396050640),(1198,1121523864993988761),(1199,1139543212849643722),(1200,2398346971950243561486),(1201,9334921798841869369497),(1202,15973802199),(1203,963850593868234838),(1204,3514721),(1205,2892097),(1206,2744623),(1207,3449143),(1208,157786428899408),(1209,7637726759670443630735),(1210,10537361542),(1211,138548264124550),(1212,596759038729620380977033912376),(1213,1026944424931369167),(1214,1040449725382910154),(1215,1139536065151606984),(1216,139102114128026),(1217,1445681871819423758),(1218,71635164107590728847581198),(1219,8301989711202151415872),(1220,3383607),(1221,1445722008624758840),(1222,26296534905579585715617823),(1223,2398324453952576495638),(1224,968375087236792470),(1225,2810167),(1226,1292563883072208918),(1227,16980418780),(1228,3449175),(1229,2810143),(1230,3247018808625449877526),(1231,9335174032860353593513),(1232,1292563883072307222),(1233,1035929630799093894),(1234,1292563332980850710),(1235,1950085030084919310),(1236,26599578134329822517215302),(1237,9150548936445525671993),(1238,9076838516396282732694),(1239,139103523545288),(1240,2892119),(1241,9150593972441799458873),(1242,1135013221050490926),(1243,14315123807345938333762),(1244,869297544836251801),(1245,139104932995265),(1246,2072805),(1247,1532043),(1248,40878426389153998460830432699098710161),(1249,2892079),(1250,3579082729848245289008),(1251,102815008735374),(1252,1108004270018576531),(1253,7084265876919165763648),(1254,7932924192900087103622),(1255,1071959527463968934),(1256,129755929600175),(1257,2398346971951317434382),(1258,184174707933264),(1259,3579064711052628901902),(1260,8892357587952868196564),(1261,5111783788617578445619955035177160),(1262,2744607),(1263,62266542610596735996182554),(1264,589322330480304826479157575814),(1265,3247018808625449869326),(1266,1040432681274704047),(1267,1044962120432017583),(1268,1040432130981970062),(1269,13208413754460270542886),(1270,2398328957551734079502),(1271,116560246309013),(1272,1771099121151404851214),(1273,1035923583082487942),(1274,74962293218737005958398120),(1275,102816619602090),(1276,136905708314808),(1277,9076640358562769608851),(1278,3481969),(1279,4169319985712931749905),(1280,1121523315976560841),(1281,1040450275608486035),(1282,1040445877024571527),(1283,34156139369243293977493518),(1284,7084382987553988771984),(1285,1035929631336022183),(1286,1026938926702100680),(1287,12550750259),(1288,12549775403),(1289,8781618566818641854599),(1290,4464634540575601393744),(1291,102816753819802),(1292,16624574905800796888285198),(1293,1085492869623087313),(1294,1080966174814380079),(1295,13872496542762679066649),(1296,135797739929686),(1297,2398346971951317467150),(1298,9298167940976341516444),(1299,1116976274834137143),(1300,139104395952333),(1301,120960373448863),(1302,1121523315305160857),(1303,9298271527616330195098),(1304,13872496542762075086873),(1305,1112502365711941710),(1306,1139543212849643727),(1307,87421509361679),(1308,13208332681418425950255),(1309,1884387),(1310,139104597278829),(1311,130857051578507),(1312,135804853903499),(1313,130857051201579),(1314,130855776862350),(1315,596759038729692485308101558416),(1316,611615225895481759578772078736),(1317,41875732796355202626361029716415537326),(1318,11806461178466844139537),(1319,13872496541113814548536),(1320,139104396001450),(1321,139096073543773),(1322,4169450593402942324784),(1323,16980344949),(1324,139104597450972),(1325,7084261359569871495198),(1326,16712130787),(1327,16577749175),(1328,76472823195843452378218640),(1329,1139536064144818376),(1330,118211057238163),(1331,118211057508499),(1332,64987400666154528100458639),(1333,136355885293748),(1334,34154552728568326877552662),(1335,68916704763853643288092819),(1336,139102986346675),(1337,113652014691080266635214904),(1338,120960373448851),(1339,626472319460447309444549263502),(1340,136355885252787),(1341,626472319460447307794946252942),(1342,1112507319017750679),(1343,9113659957393749131406),(1344,9150548918297141125175),(1345,134704537428114),(1346,132504104657065),(1347,16980344941),(1348,1085497268072161425),(1349,609136019315345003808002588806),(1350,102816283967647),(1351,1080977169931051089),(1352,8264825944947636494359),(1353,1085491220020134095),(1354,1121523315305357481),(1355,139104932823253),(1356,1080959577744744497),(1357,1080943079768596527),(1358,1116998270905163831),(1359,74357424376962983069401231),(1360,74357424376962983069401222),(1361,3449191),(1362,1040449725315760270),(1363,1026944424931434711),(1364,1108003719927357575),(1365,74357350617011035043365014),(1366,9076770979996205539475),(1367,87421241942158),(1368,8855301946026721869968),(1369,134704738697353),(1370,1026944424662982860),(1371,74356022203704008348475417),(1372,15235408055),(1373,9076766475296865173639),(1374,4990037331166419951307432337694870),(1375,1121521666642092236),(1376,15839346858),(1377,8892402614052329169094),(1378,125359426871496),(1379,13872496542762007986201),(1380,6288294749438710112992674367979542),(1381,616568497505117774933978185928),(1382,14094393483),(1383,74357424232830200660017286),(1384,9298280544712330510548),(1385,12953518129),(1386,9187577558422571786409),(1387,3579064711052628934726),(1388,16980222106),(1389,13960339654),(1390,1585320401323089945),(1391,16980541665),(1392,1121531563521802409),(1393,1108003719927636118),(1394,6715263390866586460175),(1395,6715398548333900587023),(1396,3247018815222519644182),(1397,18112759891526742782501742838389424141),(1398,14094540954),(1399,1288077324264357913),(1400,2066283061724846407694),(1401,9335137996365880893652),(1402,12550815903),(1403,1022432576684834975),(1404,76171514222283411609288884),(1405,16712057015),(1406,120960642089162),(1407,9187564047074940551344),(1408,3579064714900986707990),(1409,1121530463204991160),(1410,1026944424662892697),(1411,134702725243050),(1412,157786428866640),(1413,3579064711049407315982),(1414,3579064710499651502097),(1415,1040449725517127830),(1416,1071971074416271499),(1417,139104194674893),(1418,1139541562776740045),(1419,3579064711049407315990),(1420,13577312604388730871887),(1421,3247018808627060531226),(1422,1585333595798102089),(1423,1585333595798208537),(1424,1035925232752582790),(1425,1107986124989735047),(1426,1085498367649914929),(1427,176478126538832),(1428,15101247693),(1429,299615645646426784365235789894),(1430,5111783786803894401635454236868752),(1431,1540347076943732806),(1432,1108004270019068039),(1433,1071971074416656519),(1434,34156139369260889183813712),(1435,34156139369260888311283782),(1436,76473450290566368073277614),(1437,74357424381469331744735432),(1438,71939572746743123132670154),(1439,1139543212849643675),(1440,111225344855148633803726895),(1441,1121520017039089872),(1442,74357424237336549335089320),(1443,1288077325875011610),(1444,4169450602750334599185),(1445,13208413754460270772294),(1446,9076622340315030012054),(1447,3579082729849721864214),(1448,9187550532427432263849),(1449,8781690634856899731625),(1450,1121530463808970968),(1451,9335174027361922941128),(1452,1121502422369616022),(1453,15101214925),(1454,1080992019110232231),(1455,29319845718421472788291606),(1456,1288059732078313497),(1457,1121523865061097655),(1458,76171182144857988411244731),(1459,7896116293487090090123),(1460,11437373169657520209951),(1461,7121154843320854896670),(1462,123709354033359),(1463,116009685147786),(1464,100949475365906288218857546),(1465,1040433780786192519),(1466,1121528814205984976),(1467,9076626847213796335785),(1468,1288072926217846801),(1469,1504311682318065678),(1470,11806425149669825175577),(1471,1121530462130938039),(1472,968389930576674995),(1473,14764630043),(1474,16712057063),(1475,626464155262989654140999950361),(1476,42041723996933174034523709320451178664),(1477,1121528814205788361),(1478,968361341394993287),(1479,2015463),(1480,1540347081171591238),(1481,9076770979996004171911),(1482,34156139369251542462447686),(1483,2015439),(1484,623996742056120828024217862191),(1485,139102986608851),(1486,9298240007917235052746),(1487,2072781),(1488,1108004270018969623),(1489,12618009843415447429145),(1490,1657454962584387664),(1491,12550815901),(1492,8781442908838840983698),(1493,4464503924087350042638),(1494,102816082509963),(1495,15201256648396795215928),(1496,12655605966224877092920),(1497,15973802167),(1498,16175128759),(1499,15532703509395867631641),(1500,8117531273812396523606),(1501,130306893562027),(1502,1135037963149426893),(1503,9187586568370605449369),(1504,9076811512392046551190),(1505,15532703502796717482006),(1506,3579082725447916797974),(1507,931024605758134528723592339478),(1508,16980517084),(1509,12550774938),(1510,2040039),(1511,8781668103664690380938),(1512,10552528517534444675097),(1513,1085498367650693293),(1514,12550619187),(1515,1108003719927160967),(1516,76171514199764864455123160),(1517,121509659500722),(1518,9335169523761221689498),(1519,1085498367919333575),(1520,1085498367919333552),(1521,1116992773347090489),(1522,16175087821),(1523,61146942257473754413815136910865662018),(1524,102816284008602),(1525,176478126571608),(1526,1121521666105204940),(1527,139104060334283),(1528,609138438827357851027225297031),(1529,14765211787),(1530,14765482123),(1531,2015473),(1532,13872496541113814548563),(1533,1892567),(1534,139104060473544),(1535,1040450275608019079),(1536,120960373448843),(1537,130305752522906),(1538,16980476021),(1539,1504313881341321230),(1540,139104395927753),(1541,184174707966032),(1542,1540295399897227286),(1543,100949106403997718168330257),(1544,16712081639),(1545,1040450275608092807),(1546,139104865886381),(1547,6774572421017909044438524787998786),(1548,9076770979995601518727),(1549,1135039062661054671),(1550,990911229396148426),(1551,136902151168176),(1552,9076635854412245549202),(1553,74357461139831894129655943),(1554,102266662387880),(1555,102816283836555),(1556,6774933939408913403992316054208591),(1557,12550619275),(1558,1040450275608289415),(1559,14564368591),(1560,1121521666105114777),(1561,9298280544712934490313),(1562,41875732796355202626361029716348354728),(1563,16980345005),(1564,76473339767749355129921736),(1565,1139536064815988936),(1566,9187586561773535764633),(1567,1072082975572320985181528924174),(1568,626472924366146514227314466984),(1569,1445681871819456526),(1570,139104932823221),(1571,102816552485034),(1572,1076490615620288692),(1573,122105197422654854925770786),(1574,8194885798074592952549515871928349),(1575,76473745677191467822153941),(1576,932325396946477102),(1577,16443416783),(1578,120960642048205),(1579,115462278439071),(1580,129757204529307),(1581,13557522579),(1582,11437508292489815449622),(1583,139104060448981),(1584,1026931779137937562),(1585,1139547610224885960),(1586,9335169526510806311126),(1587,8781690624962771632329),(1588,12550750365),(1589,123616834470152191827386402),(1590,1288077325875011598),(1591,8781442908838572466311),(1592,1085463728873529489),(1593,16980541597),(1594,12550791322),(1595,130857320399018),(1596,87421443268750),(1597,8781582535272575656075),(1598,14765605011),(1599,8892402596457726746766),(1600,226514227175512),(1601,3579064711052628934670),(1602,7637771781922016583734),(1603,1040428282691272873),(1604,12550750355),(1605,1112491924110303398),(1606,136355885244596),(1607,13245271208861257801798),(1608,74357461130824695478894730),(1609,8781618567368733237383),(1610,1139536064144801946),(1611,9150512881256066572303),(1612,134702389682322),(1613,9076770979995400331402),(1614,9335169526511208620205),(1615,1950085030084952078),(1616,8523422700980447428758),(1617,118208171499662),(1618,98416425255046),(1619,74357424376960780288024710),(1620,16616688737389691836617105506075492358),(1621,1040432681274695830),(1622,8781438389294415822982),(1623,8265118731706551206032),(1624,67707557569739948162424879),(1625,74357719596929604415701158),(1626,968361341193633816),(1627,837756402579759239),(1628,8781677124059494170763),(1629,130857052004522),(1630,16913186955),(1631,130855440588843),(1632,135255299653752),(1633,11031603344631304355874),(1634,132504104665261),(1635,1108013615867830422),(1636,1445686270402904102),(1637,9076766469798703095958),(1638,124258572648602),(1639,116009148244110),(1640,139101778206877),(1641,824246153117778006),(1642,8781668103662005731462),(1643,117661301424274),(1644,6752224487990373728342),(1645,9076626847212990881930),(1646,8486511180284925698087),(1647,16980287642),(1648,87421510402063),(1649,9076838535089926774950),(1650,9187564047075276095689),(1651,139104396050608),(1652,130857051988138),(1653,711647911263723535),(1654,927828394320977935),(1655,13577312602188029493265),(1656,4169401058206027431950),(1657,15101173914),(1658,132506319282349),(1659,3209985700644520189966),(1660,12322934001327489499150),(1661,7600923311624432263215),(1662,7600923336362504347663),(1663,139103322062995),(1664,71939498793112749145948328),(1665,842274847358926994),(1666,842269349062525062),(1667,102815747006603),(1668,8781492448984833540251),(1669,1071959527463968938),(1670,810742502202261534),(1671,111225640025575111036100625),(1672,139104865845428),(1673,864790096045736000),(1674,7084337941660231131200),(1675,1085464278964977830),(1676,972895730300797075),(1677,842260551761551502),(1678,815247750492995727),(1679,9113556364152797864000),(1680,7084391984856363483200),(1681,1112491924714348714),(1682,1112491924714348717),(1683,8486466149785069477952),(1684,1071958427885191337),(1685,1139541562776576173),(1686,139103388950701),(1687,1108013067185733798),(1688,102816753819818),(1689,134704335896755),(1690,36574175471427282584936465),(1691,74355800919350063341387911),(1692,13023838208638473871374),(1693,16980574381),(1694,788217356300238983),(1695,968370137823658119),(1696,9187505475537685807239),(1697,12550750367),(1698,968383331963191431),(1699,510085402036187522577743298694),(1700,102814673133707),(1701,8486321976872633163830),(1702,1071980969685639343),(1703,36574175493945280184918033),(1704,609131789255712092908820824210),(1705,8781690624410935222407),(1706,8781442908838773792903),(1707,623997044508981743847139074215),(1708,1121523865061089449),(1709,75264709168105197135134887),(1710,139104060121269),(1711,14765236363),(1712,13577348635934797389872),(1713,111225640025577860217970735),(1714,16980541681),(1715,13577943169909817737264),(1716,1121528814205984944),(1717,132506990485680),(1718,7490215850328657715346),(1719,139104932954293),(1720,76473745654671270527910088),(1721,120960373448861),(1722,1117024664621359272),(1723,255041945181199821217651351566),(1724,13960339598),(1725,609136623815058184941028958238),(1726,1085495067438227601),(1727,1121502422369714342),(1728,1116994972370542679),(1729,1112472676616028184),(1730,9150404799260976144438),(1731,1117024664621293736),(1732,1121523865061171383),(1733,1008923974476701785),(1734,1117015863091470423),(1735,1121514518809747640),(1736,1080981022584717456),(1737,91819892498566),(1738,1117015867252736089),(1739,6752183951195412414550),(1740,74357535124984718876623054),(1741,1035937327380496551),(1742,106115221545133),(1743,64684283546847403920375894),(1744,9076635854963142459558),(1745,123709823844433),(1746,2015407),(1747,1855545175863590960),(1748,1071984816164249742),(1749,1071982069532541070),(1750,14094123101),(1751,8855364996965891448886),(1752,7600878300365559554063),(1753,1585329197751664719),(1754,106115154485424),(1755,1135020365459497041),(1756,589328374592826512667405811880),(1757,75264635309063060177035447),(1758,609136019426052494796699058344),(1759,1135033563759697991),(1760,614091105974070521880817033383),(1761,1135043460975173737),(1762,8855450582408893153424),(1763,1040433780853498025),(1764,8265069165717538734161),(1765,76171514222283409998667926),(1766,9298240007917234692266),(1767,1116991675178483832),(1768,1035945575932084363),(1769,9150693080772875026582),(1770,1080969473349263407),(1771,1121528811319910573),(1772,932332544376094859),(1773,12550594707),(1774,16980476129),(1775,711652309847171095),(1776,15973671095),(1777,124806650757288),(1778,8412557571359201657000),(1779,1026919682631073959),(1780,8412526040113757872262),(1781,138554908500148),(1782,1121530462130864233),(1783,41875732796356714152737085205759328456),(1784,13872496542763753201720),(1785,12550799535),(1786,124806315171975),(1787,15503909039),(1788,123615100178952994481725446),(1789,120959836577949),(1790,8781438402490166026375),(1791,132505044361386),(1792,9076694401758298161287),(1793,609135415000036175628993880199),(1794,153824247165813226898073070772647151149090),(1795,1139547059328016539),(1796,102816753828010),(1797,9335174032859011391672),(1798,1107986675684991111),(1799,1121531561172869304),(1800,5111783788616692920817081547940019),(1801,124258371362986),(1802,1017916331868340363),(1803,8855148803289835233310),(1804,5829869268256850755614),(1805,968375087236792467),(1806,1040432681274720431),(1807,10335526995),(1808,69823878640316744065187990),(1809,1121528811319910569),(1810,9076766459352336089223),(1811,7600770183740147687454),(1812,810742502202212376),(1813,1026919682631098536),(1814,927840490828922958),(1815,8486430115490425069607),(1816,932341341542989959),(1817,1121528812259319953),(1818,75264635327079107953885337),(1819,16175194158),(1820,963853886832238615),(1821,1008905284121591904),(1822,963872585443115031),(1823,963870386016215063),(1824,1589797059895312398),(1825,1035926881885814886),(1826,24181431311148993462222862),(1827,9150620988537844391975),(1828,34155733486838173420216342),(1829,12322780866295170981919),(1830,100949106358957323512569887),(1831,11437373169657520111647),(1832,3367548648892260790728930442054176270729756678),(1833,1612352995009028134),(1834,113652235457524654890483750),(1835,31133049944370581283749902),(1836,1360181098931675174),(1837,1441214007528095791),(1838,1441187618913443865),(1839,968367938397724810),(1840,8265069139324829949967),(1841,2914801762269296582678),(1842,2398328957001978265617),(1843,136905708314840),(1844,121509659500714),(1845,12322888959833724805134),(1846,7895918079570966880271),(1847,12550791325),(1848,7896017208799139078230),(1849,130857051701387),(1850,9076838516946373910663),(1851,737901123225207328692987297831),(1852,1071953480082636939),(1853,69823362077430136337154134),(1854,14765645971),(1855,8781582524825738797191),(1856,8781677113613797670939),(1857,8892294512816187367510),(1858,13893157006),(1859,132507124736170),(1860,13577312602188029632529),(1861,16510754991),(1862,11843949168156174057520),(1863,8412728728488490205391),(1864,13577312604388260708369),(1865,36574175471427284128694297),(1866,9187586561223780016312),(1867,6288294709540321106910483858055195),(1868,842269348726972551),(1869,10588894999310626013198),(1870,76473745672688417816322255),(1871,9076883581533171556518),(1872,963876433800380432),(1873,1135039061317918801),(1874,132506990543024),(1875,139104395854000),(1876,7896026205551489368087),(1877,1292559484488859662),(1878,76473745672687318908764374),(1879,11142189240628413808657),(1880,1441218405574606903),(1881,9150512902143969075257),(1882,869297544769151130),(1883,10219793473103403761670),(1884,188022327369750),(1885,1071953479478657070),(1886,12550758446),(1887,3209985700644520189978),(1888,15237402448841687842847),(1889,108202661326189092844003375),(1890,65288783422201560281809041),(1891,138552827592838),(1892,42041886295828317110631647530169335977),(1893,102816082411559),(1895,106394770402106483938173015),(1896,9298262516566905512115),(1897,616568497505045712391198146712),(1899,8781492448434943303822),(1901,1288072927291629590),(1902,10551929466763308425241),(1903,26296165934664916056399886),(1904,9335174032858675585177),(1905,1139541007517220880),(1906,9335137935334193168440),(1907,9150404794861318774800),(1908,139104865443997),(1909,76468727491678552585601071),(1910,130857722790027),(1911,9076626847211648532614),(1912,864793942591324224),(1913,8781559999678762795142),(1914,34156139337732942140547119),(1915,4169450606599229636687),(1916,62266763971508573785415695),(1917,34155733486838174628380719),(1918,500954136914577836717814890513712176807946),(1919,123314123386407213708361757),(1920,1441187618644992029),(1921,1139531666366005334),(1922,1693419986250825779),(1923,1896081969482498099),(1925,1107986123713880103),(1926,6491118863307952995555512877965326),(1927,9187586566722344911032),(1928,163836561031211),(1929,34155991790804699611586639),(1930,11807051246225968267311),(1931,8412557571358731862170),(1932,927844337978490958),(1933,1103507265045233832),(1934,139104396017864),(1935,16980517069),(1936,9335043395476146233423),(1937,139104396017840),(1938,16980476061),(1939,1080962878159519856),(1940,11437823592292419944470),(1941,16617114722467984875198678134427828230),(1942,9334989355584454524992),(1943,1026919682966642856),(1944,1040449725315760209),(1946,113648177709826069249294392),(1947,1080963428250927248),(1948,1585406172893814864),(1949,927843788423290895),(1951,8855364976073895190575),(1952,7489887044116760707089),(1953,29319698112926091990876174),(1954,111611772813446),(1959,38219929800578518316470601992723857558),(1960,9076838534540707881110),(1961,12987642848254903459928),(1962,8855473044873370263623),(1963,113811332931726),(1964,9150512885652569923662),(1966,8412557569709867106472),(1967,1116994972370608217),(1968,16980516957),(1969,36574175471427284732608529),(1970,9335174032858675601589),(1971,4169432588351825109009),(1972,9334894775044746346664),(1973,8486367031562886520896),(1974,1135043455740551257),(1975,106697001703887754841227311),(1976,837753100084912215),(1977,42041886295825294279416134412390555822),(1978,1135024764042879065),(1979,106394622792125097779667036),(1980,7121280983699685736616),(1981,74355727118865170120900728),(1982,626472015937594205542758580374),(1983,31133086873890274500878350),(1985,9335169526508255895726),(1986,31133086873890275574669337),(1987,1892535),(1989,15503843511),(1990,23112771417949850012262747453453648708833509621912),(1992,34155733468823776722804767),(1994,609136020532996752457189408918),(1995,609136020495972658270704943193),(1996,135801967935574),(1997,100949475365906288218857486),(2000,1071980969685639307)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2520818,get4 s2520818 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2520818 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdd416982eb1049 0x10ba662ccc5071e 0x5c46624ecd88a6 0x1d4a662c20310da) (w 0x27dc2e683730ad2 0x12061ce848093ef 0x21b41ba831b17ed 0x34947ae4cc5998a)) (q (w 0x17bc5fb86170636 0x21b40b88cc48637 0x192c5fb4cc58406 0x3d145b38eee9a4b) (w 0xcac098812b0c8a 0x1fa47c38c35047a 0x21b466281ab0c8a 0x76a76ac27f0406))) (q (q (w 0x2e6276cc1310256 0x36546628f099f0e 0x6ac76a8549034e 0x36545cc4ed58406) (w 0xc9c1958d571733 0x80c0ca81a70356 0x2e62799ccc50a92 0x69c0d58f330c8a)) (q (w 0x33142a482031daa 0x32463248c909733 0x3b540b4816d1732 0x3c225ccc20310da) (w 0xd440d38d950356 0x15241018cc51732 0x3b560ee837a9733 0x2b042f684230a41)))) (q (q (q (w 0x764036806f1796 0xbbc0b8894b1c1a 0x4d4325832b1322 0x20940b88bca9e13) (w 0x80c784834d068e 0x2e665cc8cc510da 0x443948d4f0e05 0x2a3c7a140118f2a)) (q (w 0x66c0408011016e 0x17542de86830642 0x3794688826305a6 0x93413a82eb05de) (w 0x2e644de837706ea 0x69c6ca829d0356 0x80c0b885490406 0x1d42924cc5871e))) (q (q (w 0x90c3358a8319b6 0x3ad471582ef046e 0xe3c4de837706ea 0x26ec79b81710c8a) (w 0x2e6413f838f198a 0x38aa335c2030356 0x336e6a18cc584f2 0xd341a383511a22)) (q (w 0x2e644de82030cd6 0x3c263a98f5c8cd7 0x21ac3bb82ad1ec5 0x3e1c799c86910ce) (w 0x3cf65cc827f1f06 0x69c6ca81ab0cd6 0x3de27a1c5490406 0x3cdc6da4f47869a))))) (q (q (q (q (w 0x1cac3b482109e93 0x3dcc54784d30aaa 0x9fc0d58bcd172e 0xd44322866b0406) (w 0x8465cc8f431376 0x26f469d8f4f1ef9 0x3d2479e866b8c96 0x9fc10181350356)) (q (w 0x2e64108864b171e 0x192c5c7866b1f2e 0x80c09a81ab1e92 0x349413f8b990422) (w 0x5c475a466b8422 0x3cf609a864b1efa 0x351c268843915f5 0x2c07a80f91296))) (q (q (w 0x264479e82f3000e 0x3d2409a864b06a2 0x9fc33581ab1376 0x80e10182111732) (w 0x10e60d782119176 0x4ac1908c271021 0x22ea095c1950262 0x6541bb4321835e)) (q (w 0xe3c13d85bd1efa 0x19ae0d58f491a22 0x3444335834d19b5 0x6ac7a488b30d06) (w 0x6bc13f8861035e 0x19ae21c8bf70406 0x350c24985c30a49 0xc8c177817119be)))) (q (q (q (w 0xe3c11082370256 0x34442ea8951065e 0x228c0d38d8d1172 0x23cc0d588d91e92) (w 0x218432481af116e 0xbac57a412b835e 0x4ac43085d91a22 0x80c0d7827f0cd6)) (q (w 0x33b44f1412b8872 0x10e63f887b11b7e 0x19ae4578b971f0e 0x297c4578c1b0871) (w 0x1ec221cc66b0c92 0x10e4457866b89be 0x11a456d443991ae 0x2244f183a71b7e))) (q (q (w 0x2ed43f8878d0f62 0x235c457866b0872 0x4ac10881c30382 0x19ae71387ea8873) (w 0x35824a8c62d15bd 0x385c3f68d110baa 0x26463f7827f1e92 0xd341a3838d0635)) (q (w 0x254448c431b9672 0x1fb44c8874f1202 0x9fc7c387eb0636 0x80c3f281c30fde) (w 0x1e4426f84390fb6 0x1fbc10187e50382 0x24e24a8c12b0fc6 0x18243ab86990d82)))))) (q (q (q (q (q (w 0x22dc68888f30baa 0xe3c59c829d1e6e 0x1e040448a61069e 0x10e4095820304fe) (w 0x2b6c06b8e848257 0x24e61d383ad112a 0x17e42018e8115dd 0x26c39288950d82)) (q (w 0x24e44f184b70102 0x6f46ca87a50216 0x25447c388b50256 0x218410188a31166) (w 0x14c42ae412b8406 0x15746298d909167 0x14c456f8a6b0c7a 0x9fc18d8f491273))) (q (q (w 0xc6e09581c30872 0x21a44338bf90969 0x24044cc8d8110d6 0x22408581910d76) (w 0x3e1c42f87770f36 0x70c0e0831b1f06 0x254421c827f0256 0xc6e7c388b48257)) (q (w 0x134c36784890965 0x164446d8b630e8e 0x182c1ee8273082e 0x1d3406880cf19de) (w 0x1c543b486a91332 0x2341d68e6b0e36 0x2e5c18d88951b92 0x191413f878111b2)))) (q (q (q (w 0x228c458888706a2 0x4ac10889bb116e 0xb447c642738406 0x1a0c43085f7071e) (w 0x26ec13981ab037a 0xd44322827f0422 0x1572139c2030256 0x2afc6dd847f1da2)) (q (w 0x16c46bf8b29172e 0x23e43f48c35047a 0xd4432289f904fe 0x21b4139812b0386) (w 0x3ab433d423d9f0e 0x8f4341853115be 0x4ae095864504e6 0x217a11ec7171cd5))) (q (q (w 0x5bc3fe42739b02 0x105e10188608637 0x39aa21cc58710cd 0x3ae4442447f88aa) (w 0x358448489188b0f 0x7b409589b48e8f 0xa4c12f886c8fd3 0x23e641f82090bf6)) (q (w 0x242610485fb139d 0x1fa63f4812b11f1 0x162247cc2ef03b9 0x254632482170bfe) (w 0x26462fd825f13ed 0x26d642f84d910c1 0xe3c15c899110d9 0x37cc43649cf9476))))) (q (q (q (q (w 0x20fc3f489cf071a 0x20fc2fd8bb30256 0x279400d47e98256 0x2796095801a939f) (w 0x22ba4fbc5fb0b99 0x196a59cc8bb09b2 0x24040c880d1028a 0x1d3c36086a9187e)) (q (w 0x228422a8cef0eae 0x1ec46e187f10f1a 0x70c67688d511ae 0xab43c641458422) (w 0x51445d81c311aa 0x1fa43258b970642 0x1e1a0a2c01b0406 0x1e1a190c8cd055a))) (q (q (w 0x2e825ccc89b08aa 0x36940a24ba1874e 0x20fa0a2c7e90c96 0xe45e082118422) (w 0x4a4195823713e6 0x36941c7864b069e 0x1fa43258145069e 0x368411b8dbc828b)) (q (w 0x139c22d876a907f 0x20fe79b883e9783 0x1fa20a2cf870289 0x20420a2c1451a4a) (w 0x24e40e381630022 0x27047a48d110baa 0x3df40948137025e 0x26f414e838d1e7a)))) (q (q (q (w 0x5144f2864b1a76 0x36d41a68f688023 0x51469d8011071e 0x3da41a38b888023) (w 0x445428a3b182a 0xafc4844011828a 0x4451d8d3b1322 0x32746dc4011828a)) (q (w 0x1fa654282c70bea 0xe3441f81c310c1 0x20fe325801b0406 0xe3c6da834d1849) (w 0x6c0958d3b107e 0x2d1241fc1450022 0x3d8c433490996ee 0x2b4c4c8c86b10d2))) (q (q (w 0x6ac0d38d950eee 0x6bc4308011035e 0x34d43c249c18022 0x373c6808e431c76) (w 0x34ec2fd8e291e4e 0xd1c197883f028a 0x6ac0d7834d069e 0xe3a1a6c9c1071a)) (q (w 0x20fc1a681c7058a 0x1ddc4c888608f0b 0x6dc4c8c38f053a 0x3d1c0088d950f0a) (w 0x1e160a28d3b0022 0x1e140de834f1321 0x136445b434f8022 0x21aa3c2c8d31156))))))) (q (q (q (q (q (q (w 0x441a78991936a 0x19ec2ea8746869f 0xa7456f85310c5a 0x27061978b86936b) (w 0x270443389b5071d 0x14c43ed81c10f36 0x44435885f10d2 0x9cc1a78145069a)) (q (w 0x46008834f0382 0x21741d684511601 0xd3e3258da4869b 0x4aa008c83f0022) (w 0x4ae008801b1a4a 0xb1c2fa86170fd1 0x460a280110256 0x42095c5310a39))) (q (q (w 0xbbc70d40119f0e 0x185e1298e2a828b 0x272204fc09f1cf1 0xd0c48147e9825e) (w 0x20043818795107f 0x270665e89b58e02 0x279640083430f29 0x6a542c23b13e5)) (q (w 0x442a48d951382 0xbbc0b483749383 0x149c7b7855082d3 0x28ec60d80f314ea) (w 0xa0c77c828896ef 0x1b7c4b48f52970f 0x2ddc19181f9170e 0x5cc60d837b049a)))) (q (q (q (w 0x28ec008816911aa 0x36544e0801b05de 0x3dac32d41698a92 0x1cb437c8901127e) (w 0x3a8c4e0c5550e6a 0xcbc00d88d51836 0x3654008886d02d2 0x2fa20b4ca3b0a92)) (q (w 0x3b1c5bbc2ef02e6 0x1d620b4c86d02d2 0x26d23acc2ef025e 0x1d647b6801b137e) (w 0x192c6d281690022 0x11ba0b4c86d02d2 0x25da4d1c9fb1346 0x46c4d14b89937e))) (q (q (w 0xdd20b4c1691712 0x25dc4d1c2ef02e6 0x5a60b4864b197a 0x9746d28a4106ed) (w 0x5cc63a4b899476 0x5a45c4897717f3 0x2e260948d9682d3 0x309e19680f91841)) (q (w 0x11ba0b4c16910d9 0x73a237c2ef1516 0x10245b34a8b8152 0x26bc233843c987f) (w 0x10142928521098a 0x268c7784c9d8142 0xfd42ea8ac09347 0x3406177837499b7))))) (q (q (q (q (w 0x3c5a6d0c3531d89 0x268a12bc37704ae 0xd0c3b549a38022 0x36e62c989031ece) (w 0x1eac49183431381 0xd0c73249239b72 0x36e43d587870fd6 0x36e647581909383)) (q (w 0xaac228809b1292 0x1e840508dd09b77 0xd0c2c987a31e26 0x34044da4dd19206) (w 0x386e00d80111856 0x386c0ba81731369 0x36e24dac01b0022 0x2f043b589490112))) (q (q (w 0x32725e0c4e70556 0x2f046dd8f590f52 0x365409a8bc18f22 0x5d408284e70a92) (w 0x386e6a4819a9b73 0x26061db89810749 0x26c21887691291 0x12344c08f5908a2)) (q (w 0x1ea41558e1b0f22 0x133c1d384cd09ce 0x5d426985491b2a 0x360c3ac87951b72) (w 0x26d426c84e71b2a 0x6c0b48549061a 0x2c61f49b59346 0xdd417781da9b73)))) (q (q (q (w 0x38a66158e2786ee 0x12643694e3b82ea 0x1cac48c8c4d0aa2 0x115c22c89010de2) (w 0x63458b86bb11d6 0x2041268a068933 0x172c34385d30baa 0x3c4c40484030bf2)) (q (w 0x12640828d97139a 0x1bbc37f87070b26 0x77c38086fb03a2 0x38ec0b9817102ce) (w 0x6c4d18e2902aa 0x36ec202889283a3 0x4a409087e316ce 0x72a37dc00b020a))) (q (q (w 0x102456047079b42 0x27bc38382570ad2 0x36e432584cd091a 0x386c131837b18d2) (w 0x6c2a480110df6 0x136426989b51346 0x4a46cf46fb83a2 0x1bee37d8e268e0f)) (q (w 0x5d438381731b2d 0x26d40e884d90df6 0x5d40b9870283a3 0x7460e88e290df7) (w 0x21644918dd110cd 0x152400881351b2a 0x1e82491c1d10036 0x1ea43c88c9d1b76)))))) (q (q (q (q (q (w 0x4144e089030686 0x4142738bc09347 0x32746dd889a936b 0x27044d188bf0fd6) (w 0x248c09d8859136a 0x74400d81690022 0x2d3a0b4c1050016 0x149429084870a4e)) (q (w 0x219c26c834c917f 0x217c26c88bf080a 0x74408281690252 0xd36402860c82d3) (w 0x28420385f9087d 0xd34222845110ba 0x164c1558f670eee 0x217c3258f94900b))) (q (q (w 0x6c40284d309b2 0x440b4885910ce 0x4442c416983a2 0x17e45e7480583a2) (w 0x217451d89238806 0x164c155834d08a2 0x1ff24dac01b1347 0x136442f864b0fd2)) (q (w 0x74443389b509a6 0x1e3a0b4c80502d2 0x1e4c3cf87910932 0x126648183430f4e) (w 0x121c4758c810a39 0x217c3ed8ae9031a 0x126608284990252 0x20165908a8501bd)))) (q (q (q (w 0x21724dac6810655 0x3ccc40289b5087e 0xcbc22284510932 0x5542c98903069a) (w 0x5bc03380730556 0x74442c806b02ca 0x219c0b480110036 0x4a43cd406783a2)) (q (w 0x139c42f864b1f2a 0x74403384d309b2 0x217c32584cc80cf 0x219a0b2c4d309b2) (w 0x1e5224cc01b1346 0x1ff2383c0ef0e0e 0x139c383816501ee 0x2164033849909b2))) (q (q (w 0x19e00881d102d2 0x19e03381d110d1 0x1734104856904ad 0x28ec12e85fb1c2a) (w 0x7461308e7282d3 0x19c51d84998bf6 0x201630084428e0f 0xdea4d1cb890f29)) (q (w 0x281e12f89c185de 0x2a160ee81db06f5 0x7940f4814306d9 0x12c432589a31dde) (w 0x2d3e54287fc9347 0x17543bb845b1669 0x1a1c2e58527015a 0x28ec2fd840318fa))))) (q (q (q (q (w 0x20a40428ad68d0f 0x217459ac451075a 0x1a1e2fd8a3b0d0e 0x164c503885f09b2) (w 0x14942018aa09713 0x2f06325812f0922 0x2f045c48a0710cd 0x2e263838067169e)) (q (w 0x2cd470984031e31 0x259c26c85fb04be 0x268c3fe859303be 0x1a1c42f4b358e02) (w 0x192c5cb8aa08d0f 0x219c0b285930d0e 0x2cd407780f702e6 0x19c00887071712))) (q (q (w 0x59629e851e81ef 0x1c0a0b4c16910d1 0x19c0b48869140e 0x1bec434406781ee) (w 0x27a033c0f700ce 0x36e4435409f8bf6 0x19c43580671c4e 0x5a6615886a81ef)) (q (w 0x1ca44358a070eb1 0x3de03380f702d2 0x5cc0b4c1750e51 0x19c43580f700ce) (w 0x3de3ac89a280cf 0x1a1e503825f1da9 0xa4a37dcc1504c9 0x1c1e2fa82c30412)))) (q (q (q (w 0x1a1a4d1cbad1c4d 0x389a503ca07187e 0x192c3f44b359b72 0x2e2669388708fd3) (w 0x2f064368bf51c4d 0x2b364368acd1c4d 0x12cc1d38ac31b7d 0x22bc26c871f0bde)) (q (w 0x15a41318c6101ee 0x12842e585d30a8e 0x149c56684870a2a 0x21b42a480111782) (w 0x28ec0338be50bde 0x3dc0e8868681ef 0x28ec033886d0bde 0x17bc6f08b3481ef))) (q (q (w 0x28ec03386fb00ce 0x46c3cd471f81ee 0x195c184834301f6 0x18b453c863b1202) (w 0x14542a886770e5a 0x21645e485270a6a 0x7442e5899103b6 0x192c2ec8a51140e)) (q (w 0x3dc38f85f50d06 0x19c2a480111476 0x3ee22f843a81ef 0x3dc51f817312ed) (w 0x21b403385ef1476 0x74628c867a8237 0x17bc59f463b8b96 0x19c51d811b0e3f)))))))) (q (q (q (q (q (q (q (w 0x122c79540f781ee 0x100c20f8ada8237 0x281e6e284928917 0x3a145e783c71475) (w 0x2b3600284030bf2 0x185a59acadf0fe9 0x185e14c829b047e 0x2d461081711295)) (q (w 0x4dc3258007042a 0x9642f18ac0967f 0xca471082f28bc7 0x16e433381ed03d6) (w 0x5bc6ec42f38ace 0x199e2d88d588653 0x2d9e005817516cd 0x2bf247dc16b11f5))) (q (q (w 0xb6220ec3a1083a 0x15a430a4bc184be 0x4bc65345678ace 0x5d42904bcf8c96) (w 0xf8c1e644018802 0x10145888520987f 0x24fc15589829623 0x326c0ef813e9307)) (q (w 0x29d2626c3c31406 0xaac3044c818922 0x2d4e5a98dc69937 0x2d6e55a84bb16b5) (w 0x37b264ec40516cd 0x377c7544ca7865e 0x367e2d983f29a4f 0x10f2166c2cd1c55)))) (q (q (q (w 0x37bc5654dbb8a2a 0x13ac4cb88389597 0x374626f87a09b8f 0x16260ec81e50b11) (w 0x2fca6ecc3750df5 0x27f47444bf382de 0x90c13a8bc09bbf 0x2f0630c85cd0c2a)) (q (w 0x4026f6c3df0991 0x2dc0cd410181da 0x3a1270ac1331bdf 0x15a42e54e1b878e) (w 0x10842e545658aca 0x38a607c837a9c43 0x133a71dca9d1085 0x712721c033005e))) (q (q (w 0x22c3c64e738252 0x42419b81809cf3 0x21643cd8777056e 0x6060dd81b50372) (w 0x23be72e810911dd 0x23469ccd390aa5 0x25c45bc4e5d88a6 0x16bc6ac4e8188a6)) (q (w 0x3aa60848e489d47 0x63275cc3bf128d 0x17646b54ec5932a 0x1f8422887ec9ad7) (w 0x306609b8c189d8f 0xe2a4bfc4f112fd 0xab46d34ed597c6 0x1dd26d3c90f08aa))))) (q (q (q (q (w 0x2ffa777c7870402 0x8646374ef1824e 0x1e845f58b7c98df 0x2254438889d108e) (w 0x3be614e8d0a97d7 0x3c4e25084a71675 0x214a72cc29d1cb1 0x1a7a78bc8cd0402)) (q (w 0x3cec14249c39386 0x265476d4f2b8556 0x22c15b89ec932b 0x115404686e09e67) (w 0x3cf643e87791baa 0xe2a7a1c1091329 0xb4c1664ef99df2 0x3d1e4de8f1c859b))) (q (q (w 0x66a7a4c47b01bd 0x16bc30a4a8b9516 0x27b43f04f4b8bde 0x7e414a4f4d90e2) (w 0x644189829d0102 0x1be436086eb0716 0x774017829a9e9f 0x27c27a9c2ef063a)) (q (w 0x349c3ec4f5b8402 0xe47004d279c7e 0x3d764cd84b89c03 0x3d8e019802707e5) (w 0x398a7b3c0310445 0x376c09d4f698402 0x37941938d7f1c06 0xd446eb8e2313f2)))) (q (q (q (w 0x3d6c454413b8c8a 0x1dfa6ebc7e31092 0x22c0c84e239cda 0x2e865d084309cdb) (w 0x2d5478783071bd5 0xd9e18383669eb7 0xe1c197829d139d 0x11024e7c3891cb6)) (q (w 0x105430540a18142 0x115c395874d0aa6 0x115e09b8b92882b 0x3425c9c09b0861) (w 0x277467c4f6b88b6 0x3dce66385b49edf 0x642746ce8d0715 0x3de60448eab9d56))) (q (q (w 0x126e24d80e10df9 0x15c13780150461 0x33c068818f01c6 0x15e17d80890322) (w 0x17c01082291951 0x63c143828501c6 0xbec36086990322 0x8c62488b0e8043)) (q (w 0x2d52137c5f115fd 0x9ec13746fd8c66 0x1d7c5504aff96ea 0x8cc2d04b0f800e) (w 0xe2c01083889953 0x3840c640218df2 0xa1a070c1070296 0x1a6478641079e16)))))) (q (q (q (q (q (w 0x36240084f0b8df2 0x10862108ac09b13 0x3c360c2819f00f9 0x642593c451164d) (w 0x295c5634f818d82 0x295e1a186bb1202 0x2b02563c45b122d 0x11444eb4f838bbe)) (q (w 0x27f451e8b4093af 0x3e2622885550e5e 0x393a1fec3fd1f05 0x2b6a7c1c6bb12de) (w 0x239a7c6c3e707c2 0x5c429048e7855a 0x3e4e10a89309f1f 0x77223fc9dd08fd))) (q (q (w 0x21fa7cace310166 0xbbc0ec4f9781ee 0x3e761958327042a 0x10ba5c2c5ff1709) (w 0x114c69c4f9f8e26 0x156c28c843c9a73 0x4cc0968800887b 0x11e42398b569f47)) (q (w 0x2e4e1d38b9288e7 0x1fba7d2c4450859 0x31144064fa78a06 0x3eae01680de9f53) (w 0x2d1a5dfc645177d 0xfd40aa842d13ba 0x38aa7d6c51d0a3e 0x1c227d7c36506ba)))) (q (q (q (w 0x2e2c22f83a516ea 0x297474a8a3a8e13 0x3a5614d801a9717 0x3ec63ce810d1085) (w 0x6a71dcbe31c75 0x3ed604d8fb39b4a 0x286a7dbc63515bd 0x10ba50dcb750ad6)) (q (w 0x5543b84fb9811a 0x3eee28e8c9507ea 0x35c27dec1550f6d 0x19044cf4d718bb2) (w 0x2d5437e8a1a933f 0x3efe4b48f389437 0xaf4417836b0dee 0x35a4222877d112a))) (q (q (w 0x179c57f82cf1436 0x17c437e88711c5a 0xcbc5aa8635133e 0x2052167c6411e1e) (w 0x3400485e51402 0x2bfc5ba8de3001e 0x15ac31a82cf08be 0x365aa86fd133e)) (q (w 0x159c6f18e2b14a1 0xb3e2f9895b0b5e 0x29422f2c089031d 0x186416782751476) (w 0x19e2167c5f30bb2 0xb3c31a85e7935e 0x17cc2b3895b0b5a 0xe944d788fa859f))))) (q (q (q (q (w 0xb3e00682ce8acf 0x1bf652c856b1d39 0x1bf44de8465135d 0x19147b242cf859e) (w 0x20563328b448dfb 0x28ec42e825914a1 0x23ee75186fd1c5a 0x23ea500c8991ae1)) (q (w 0x1b7a47dc00d059e 0x20bc71782831f7e 0x111442e889504be 0x35ac6728af3053a) (w 0x2804126839d0b5a 0x17bc2ec889914a2 0x3416788fb1476 0x243c378838a801b))) (q (q (w 0x20bc71782ab0506 0x311c42e824d04be 0xb3e42e8d6f065e 0x3c4547804d0f41) (w 0x154c56e8c9901d6 0x14c428c889506ea 0x1b7c4b4867b0a4e 0x20bc71782ab0506)) (q (w 0x17342e5824d04be 0xb3c33786811466 0x193c71685b11ab2 0x35bc006889d10e2) (w 0x19dc5cf889916ae 0x39a42e842cf90ba 0x21741678259186e 0x19b46988e2c859f)))) (q (q (q (w 0x14642e9868115aa 0x178444c8673135e 0x38b433383a491f7 0x19e462286331932) (w 0xddc1b98c8911f6 0x199e2f08b9f1132 0x217247dc109131d 0x2bf2333c2cf0cce)) (q (w 0x280633c8633107a 0x1d341c58ca70c11 0x2b846624a1b8de2 0xa0c71786450dfa) (w 0x28043398a1b121e 0x16f412f882f0556 0x1754333824d0b86 0x2264438885d059e))) (q (q (w 0xb3e51d800d113a 0x199e31a8d310cd9 0x18d433485a90bcd 0x3b044494a018c82) (w 0x3c449f8ca10de2 0x211c1728c99065e 0x16a47c383790cde 0x26bc28c85150fc2)) (q (w 0x30dc56086771a86 0x226443885e104b2 0x20bc320800d113a 0x286e167885d170a) (w 0x14c45f584db1129 0x311a56ac7a10a4e 0x224c56a867b0b82 0x2e7c1d24ad590ba))))))) (q (q (q (q (q (q (w 0x163456a83bd15ff 0x2b8433786330472 0x16ac2ab8b51145a 0x17dc5008a1b1c5a) (w 0xb3c3208b85105e 0x1a52167c899001a 0xcc49845578556 0x20be75988708b57)) (q (w 0x226626f810b0969 0x39b2500c2b70c15 0x7043b6878f0216 0x100c292478f8386) (w 0x8a403d89329437 0x33c30582fb06fe 0x1d3449f8389050e 0x1da437c86990d52))) (q (q (w 0x17cc30c407b8e36 0x19044d54ad588da 0x388c0c74ae18c92 0x2f4c4064b458fc6) (w 0x3a0c1498c870af6 0x23f40c7457b84be 0x169c2f8861a91fb 0xe2c302855496ab)) (q (w 0x2404378872b0cb6 0x342a5bac6bb11d6 0x19ba129c2530572 0x310a1b3c66906ce) (w 0x2f4e155893f0136 0x2fae14b8f670525 0x271a47dc2ab11f5 0x2043d1898f020a)))) (q (q (q (w 0x32744b34c438556 0x224c0b8819b023e 0x346c0d2877f011a 0x20c442482011886) (w 0x2b22621c85f0102 0x22ba564c6990dd6 0x149c653c5d50cf6 0x1cd43ab85530c16)) (q (w 0x1dfc156845b1592 0x5c40cd81050356 0x80442f8c4310e6 0x310e04088311092) (w 0x17e463bc40318ed 0x1bc44878283049a 0x224c100856d127e 0xf3a68dc2ab0136))) (q (q (w 0x238c2308a63094a 0x100c6bc8e851862 0x22bc453859d0bf2 0x80447d87a30ada) (w 0x21244398d1b1356 0x26c4498e230102 0xf3e4188c430fc6 0xe3a6b4c2e90629)) (q (w 0x26c44980811eae 0x310c3f18e23079e 0x6bc71143cf9062 0x1e8a621c8310386) (w 0x66c08281a9131e 0xaac0408e2302e2 0x6fc3d1498f90e6 0x263c0d687e311f6))))) (q (q (q (q (w 0xf3c4518c4310e6 0x20c4424820110be 0x63c0ac852e879f 0x221440587e31bae) (w 0x1a2c0d2898f9092 0x1a5c0d887c506fe 0xcd419886df0f46 0x260c14389d3066e)) (q (w 0x202c45288730556 0x20c442482010ada 0x349c5698dd69887 0x15b462181ab037a) (w 0x10a6b8c3cf1062 0x1b8411a804387ba 0x1b7c353845b1ed6 0x228a716c2ad050e))) (q (q (w 0xcc44c14e838382 0x274c159837f03c6 0x1bc440588a510e6 0x3a0c1568287121e) (w 0x56434e868d1c5a 0x38c442880b131e 0xa1c36f8697168a 0x4240898d270402)) (q (w 0x1dfc15683cf1bae 0x21242b688311ae2 0x6d445142b38fc6 0x260c4e9805708b6) (w 0xacc3e281b310e6 0x22943f18dd71a4e 0x1a9c2b688851016 0xab414386df0d2e)))) (q (q (q (w 0x21241008d710efe 0x21ca02bc3cf1062 0x6a43d18b7d035e 0x1c124c7c8310567) (w 0x51c24b8e2d0d42 0x1b842a9801507ba 0x116c20a8f6b128a 0x2214452898f1146)) (q (w 0x1bc436f89690d4e 0x1dfc1568287121e 0x2baa00ac8310402 0x33c11a83dd092e) (w 0x2514370860b0aa6 0x1a9c22d84151ed6 0x243c3a686df12d2 0x228a0a3c2ad050e))) (q (q (w 0xc5417b81470566 0x1bc402b80150626 0xa1c36d890f12de 0xf3c6b8877f055a) (w 0x221440588a50402 0x3ee200ac8311092 0xfd4201889308aa 0x1da40b885310a42)) (q (w 0x1dfc4398b7d0de2 0x6a40d681af0f46 0x20c442488af00af 0x17546a7414790be) (w 0x143211ac8ad1a22 0x2c0c69784a907c2 0x90c11a8641152a 0x3cdc6238f2f046e)))))) (q (q (q (q (q (w 0xe3c3bf87a3053a 0x180c45381ab034e 0x51c45180151152 0x2ac6bc42b390be) (w 0x114422d88930efe 0x2f345408e8d088a 0xacc43988310556 0x228c00a88a91092)) (q (w 0x25120a3c8af028e 0xbc445180eb0dda 0x1b7c1ba81c112d2 0x9040aa81051a4e) (w 0x3cbc4a98eab11ce 0xe3c79b8c47049a 0x229c3bf8e23055a 0x51c3f188310c06))) (q (q (w 0x35e4449424190be 0xddc1268eab0136 0x139413585a08567 0x182c30681fb1b16) (w 0x1144731891d1d56 0x35e44fe88930136 0xacc0aa818d0d7a 0x37406a880d05ea)) (q (w 0xe3c14e82d10596 0x228c0de87a31016 0x9040de8d270386 0x54418884910be) (w 0x228a120c1470fc6 0xace29385310d3e 0x1e8c693833713d9 0xbc2165c7e31092)))) (q (q (q (w 0x1b6449f42f781f2 0x51c3f18bcd1356 0x20c412088730556 0xf3e00a88a910be) (w 0x3a1420183c71771 0x26c4498c9d07bb 0x1f8c41883cf0102 0x54454885f028e)) (q (w 0x100c2308c66879f 0x14d44d782b31126 0x105645387350bee 0x26c57087d51125) (w 0x105437c8021127e 0x202c45288af079e 0x1f8c00a88a9110a 0x90443982ab028e))) (q (q (w 0x116c2a940159062 0x139629888ae879f 0x1dfc29383cf1146 0x5471180210e6a) (w 0x22140a387e3114a 0x20c443982ab1016 0x11146b3450d8482 0x22bc5948b050aba)) (q (w 0x843ab82cb114e 0x1f8c45280151c46 0xaac4058885028e 0x1434120883110e6) (w 0x116c653860a8b43 0x1d5c28685a11146 0x543bf8e230042 0x1f8c12088730556))))) (q (q (q (q (w 0x221440588a5028e 0x5c7b540159062 0x5442ae4147928a 0x10c0684151888a) (w 0x14c40a840438c1a 0x1a740a388a30086 0x44c08481fb0a5e 0x239c165898300be)) (q (w 0x1f8c7118b451cca 0xaac42488851016 0x27f4378890f11d6 0x1bdc4b486f50d4a) (w 0x20c400a832f127e 0x15c42440438efe 0x10e42f80431062 0x10c451845b1d19))) (q (q (w 0x5419782ab0efe 0x2f341b440439062 0x541c188a9034a 0xb9454640578086) (w 0x804141830f049a 0x243c155884900ae 0xcbc49f86f11312 0x15e42f8831002a)) (q (w 0x80418981bf1a4d 0x24fc37889891092 0x10c4188015065e 0x6fc1b4414780ae) (w 0x22a400a8383179a 0x224a0a3c043028e 0x2bf42ea84031682 0x27f437c84150cf6)))) (q (q (q (w 0x54197893f0dea 0xe740a388a31062 0x346c62141518086 0x5419783831092) (w 0x3bf444942419062 0x37e429087110806 0xa14089815500be 0x221440589ed031e)) (q (w 0x1da448788eb0556 0x25a437a89fd0de2 0x259a1b4c93f0dee 0xf744494415878e) (w 0x2fd41b480810136 0x6c43e28151135e 0xcbc41888a71092 0x228c12088a9002a))) (q (q (w 0x10c02b87e3028e 0x229c6d5414790be 0x224c0aa85fd0102 0x349c1658edb031a) (w 0x1f8c12088a9028e 0x1bc4475804300ae 0xcbc41882ab127e 0x9347044043802a)) (q (w 0x388c42f80151d56 0x20c43bf82ad030e 0x382413c8d1080af 0x51e1b183591372) (w 0x3a143268c5b0829 0x224c64e8b970806 0x20c442f80810136 0x287c0e188a282a3))))))))) (q (q (q (q (q (q (q (q (w 0x64431186bb1202 0x212445681510a5a 0x10c4398015065e 0x61c69380570f46) (w 0xd6c12c8e2a80af 0x3824453805706c2 0x217c0218873002a 0x10c4398015028e)) (q (w 0x51c00a405790be 0x51e42f804310e6 0x35720a8c2ad1d41 0x228c11a8d4f0baa) (w 0x22b40d5877f035e 0x5440a387a3002a 0x10c43980570fc6 0x96470440579062))) (q (q (w 0xd841ad880d10be 0x54021887300ae 0x17ec77c4015915e 0x36cc451404384be) (w 0x274202bc4d30a0e 0x2d5a0a3c5df07fe 0x311a0a8c9f71716 0x39a47d442358cce)) (q (w 0x17ec4988297046e 0x217c12f8a5d1c26 0x1114272855c8483 0x20467c842f1146) (w 0x297470983f50482 0x30c40a885e1046a 0x54453825f028e 0xcdc3d189ab065e)))) (q (q (q (w 0x217c3b488731092 0x29742018e1282a3 0x217c00a825f046a 0x54444983fd1862) (w 0xcdc3d189ab114e 0x217c12f88731092 0x311a0a8c8af002a 0x90612f823583e2)) (q (w 0x3b5c715820d0ecd 0x39c40568299052e 0x149c3bf8445188a 0x15444a285550c02) (w 0x30c402b88a31126 0x5445384d30a0e 0x2a5c57e405790be 0x1d2446d420d8806))) (q (q (w 0x2c64306826d18d6 0x11442aa839907b2 0x14a4295820d1126 0x221440588a50a4e) (w 0x22bc3a683310672 0x212419b81510e56 0x35e2106c9ab10e6 0x224c222877f015a)) (q (w 0x83434f8553079e 0x54439580151146 0xacc543420d8f8a 0x9b615b84550c16) (w 0x157433c863308c5 0x9b444984e504f3 0x229c10681bf0efe 0x1cac45780570e9a))))) (q (q (q (q (w 0x212419b87a302a2 0x228a02bc9ab10e6 0xe0413881b51d22 0x6c43bf82b70712) (w 0x1bc43a6805702f2 0xcd419887a302a2 0x212440588a5066e 0x97c507405790e6)) (q (w 0x10a0a8c989061e 0x5443980570de2 0x54424815110be 0x38c202bc05710be) (w 0x189c30541518432 0xa6a106c45b079e 0x9b60b681971cf6 0x24c410c817512cd))) (q (q (w 0xace12f8c751912 0x14c439583cf1145 0x554040818f11d6 0x9b415987e30a4e) (w 0x342c162877f1912 0x9b612f8c750bf6 0x9b451d85190ba5 0xdcc62388af14e2)) (q (w 0x15c12f85fb18ea 0x19da02bc85f002a 0x182c457826d8baa 0x1af444989fd08aa) (w 0x1f8c4b3818f1c62 0x2c1c68e815500d6 0x203463a8c890efe 0x20414e82bf058a)))) (q (q (q (w 0x17ec49882530526 0x7e442f801504be 0x3a64171425380ae 0x1ac4b381ed03e2) (w 0x180c63a8c89188e 0x97c149893104a6 0x17ec02b81f910be 0x2c1c33b4015802a)) (q (w 0x94e12f8a5080af 0x3232159cd5d1a21 0x8bc3a042cb860e 0x22ac129885e845f) (w 0x15a1b1c8af002a 0x15ec12f88af0bb2 0x217c2fa83631476 0x311a1b1c0151156))) (q (q (w 0x22ac2ec885f00ae 0xb646b54369802a 0x241a1cccbfd0e4e 0x186430a829d0b22) (w 0x18d445689ab0732 0x18b443988a7101a 0x176433b867b0956 0x267a1ccc0151156)) (q (w 0x176433d8d1111c2 0x28ec2d3895b03da 0xff66298a5887bb 0xd8c1cc88a707b9) (w 0x96400a88ab0bde 0x1f8a1b4c85f06d2 0x228c4498af71d02 0x149c453855b08be)))))) (q (q (q (q (q (w 0x18542bc8b8e8733 0x1dfc0aa85170732 0xe3c18282d706ea 0x19dc1598d110956) (w 0x17641b489bb0cf6 0x5445585ef10be 0xcea1b4c8af1476 0x54781433b8a6e)) (q (w 0x228c72e877e8733 0x149c29a85310e4e 0xfd420188930732 0x229c45785d90b96) (w 0xd8c41880151156 0xc146ec439986d2 0x19ec6b786770a32 0x9642e58243101a))) (q (q (w 0x29442ec8ea712b6 0xd8c00a88ab115e 0xd8e1cc885f06d2 0xda67538e5914a1) (w 0x5445585ef06c5 0xd8e2ec8d5c802b 0x63c0c881131bf1 0xf763508efe8733)) (q (w 0x105642a8a4f10a1 0x1c12272c6210965 0x1552224c44f0892 0x36a46c3444f89b6) (w 0x1a045e6858b0c26 0x143629888568a0f 0x1cba29bc0f917d1 0x156e06785550d4a)))) (q (q (q (w 0xdd22bdc4f11b8d 0x14c433c851f03ee 0x14746b6851e8b43 0x189e5628b428b4f) (w 0x1c0a333c6491359 0x8544d18c8902ea 0xc7c1bd469d84be 0xa6c03589a2863f)) (q (w 0x1a7412e80050bf6 0xc8c691832c84bb 0x1a745ac80108d43 0x1fb472b889c8db3) (w 0x2d405c815507ea 0x97c63a8e130102 0x22ac51d88cd1262 0x1a746558f9d0c96))) (q (q (w 0x1bb612e82ef0e06 0x1bc4475893d16f1 0xcbc149829d0716 0x2d43f680b9113a) (w 0x1a7430b80a50f12 0x1c0c46186ed05d6 0x1b6443e825d05de 0x1a7435085fb04be)) (q (w 0x1ac7a9425d84be 0x17ec30bc31d0536 0x97c12e837306ee 0x1a7657c8b6284bb) (w 0x1a8609781370e05 0x1b66435833910b1 0x42376c6411e1d 0xaac14147118c8a))))) (q (q (q (q (w 0xf061e0858a8507 0x1d063b5833d0f15 0x323a4c2c3190d 0x176c384400d8ee6) (w 0x1c26298886c8bb7 0x1d9e20382611c25 0x119422f89af07f9 0xcc63e81e487fb)) (q (w 0x2b6c6bc84031622 0x1c3402a83f88f47 0x1f562018cb88f8b 0x3aa2405cf9f0c15) (w 0x12c0a9480d8a4e 0x6e479088609063 0x1dcc2ae48498a7a 0x114c22a886110d2))) (q (q (w 0x219429e88490eee 0xd1457e4849888a 0x1a041d083ff1626 0x230e6298678914f) (w 0x229c1d2884910ba 0xe92424c53d10ca 0x14f443288a71186 0x241e52b8aee91b7)) (q (w 0x256a23dc54108f5 0x245a4b3cea70486 0x263e3cd8f5f0686 0x2ea400d8f3b1f75) (w 0x3a524cfc85d10ca 0x8dc40580810136 0xfd42e1899f053a 0x298c61288690fb6)))) (q (q (q (w 0x17542ec815f02c2 0x19ec66f84a30c72 0x212446d885d0cf2 0x1a0461b88a7074a) (w 0x202a0b0c8650a7a 0xfd442e84511f6a 0x219429e8a631252 0x176443485d5053a)) (q (w 0x14f40af87db1736 0x61406c807c9093 0x17844248165094a 0x19ec1d081610a7a) (w 0x11ec2ae40d98a7a 0x317c62984a90bb2 0xe8406c886115be 0x14f461d40d98a7a))) (q (q (w 0x82c14a447b90ca 0x3e4400d4295814a 0x26445868777052a 0x16ec4308b310fb6) (w 0x25d40af83f50b86 0x2174612854102aa 0x18e4254851f14c6 0x14f42518c530c66)) (q (w 0x176443485e110ca 0x11ec06c8f250cf2 0x54a06cc1610a7a 0x257424980f301da) (w 0xe6c0288c3106ca 0x3c32076c5b1073a 0x11444c7416182be 0x100c03e885d0362))))))) (q (q (q (q (q (q (w 0x11ee4358521030a 0x1dda254c98f10d5 0x54a0d8cb0d0362 0x15062698991024e) (w 0x100c2fc83e71665 0x6c4082885d1062 0x17e459941b1962e 0x114442e83e78806)) (q (w 0x12c2a081b1088a 0x152423d815512ea 0x6c61cd81610fb6 0x21840d881b310b1) (w 0x21a429e8c37036a 0xc1c792862d0bb2 0x3641ce863d0612 0x100c2fc88e28363))) (q (q (w 0x63c42e8081036b 0x12a40aa8b7508a2 0x3d7c435847b0686 0xe6c0b087db0f36) (w 0x1ddc19e8ac688f7 0x216400881b71082 0x17644348f5f08f6 0x18f4184886b0c5a)) (q (w 0x3641ce8c371e4a 0x11ee0d8879b0a7a 0x134c254c6471ea1 0x3cd442e885f020a) (w 0x2de4577818d0cae 0x1bc437988eb1202 0x6141a1838b02aa 0x1ddc03e8859056e)))) (q (q (q (w 0x11ec43081b90376 0x5843ed81b10f36 0xe6c435863d0612 0x14f406c839d186e) (w 0x3c9431685d910d2 0x1f6c0c0884080fb 0x9e40d18d5910ba 0xe6c432853d157e)) (q (w 0xb9c18841858b62 0x23bc35d838112de 0x1ff20d1c109031a 0x148424885c3052a) (w 0x17ec0d1815502ca 0x3a3415582af0036 0xd8411f8859039a 0x5e4321866f065e))) (q (q (w 0x21a43fd88630a7a 0x21040c382270bb2 0x2d4443341a39ab2 0x14042df85bb075a) (w 0x16c40d1885f15fa 0x61443084510f36 0xe7461b8635184a 0x21a406c807d0a7a)) (q (w 0x10e20d1cf250bb2 0x14042df85bb075a 0xf8432f885f15fa 0x16c422881a309ee) (w 0x18d4612818510c2 0x1f429e839d186e 0x36479285d910d2 0x2fb472141a38f36))))) (q (q (q (q (w 0x2bf447189750c86 0xe6c20185f90a42 0x68c42e41b1873a 0x1f429e88650362) (w 0x4040b241a381b2 0x68c3ed815f02c2 0x3641ce8c370736 0x40603e86350a7a)) (q (w 0x217c3ed83ad1f59 0x363c0af88671082 0xd9428f8a2d1ab2 0x114408080ed1862) (w 0x61443081b110ba 0x1f431a8c250b62 0x36461b839b10ca 0x3c942ec88690a7a))) (q (q (w 0x934722407d98e6 0x1a7c010873481b3 0x27b2080c09b0556 0x24c20b0c3370212) (w 0x97c2fd8297046e 0x1a0452e85cc82cb 0x5541268952830b 0x68e155837506e6)) (q (w 0x15541e983dd002d 0xa1c21880d10aa6 0x243c3b486a512d2 0x114c37886f50dee) (w 0x13fc2828838802f 0x6e61318d068363 0x736311862b0ec9 0x9e65be88f70505)))) (q (q (q (w 0x1bc4315871d1745 0x38d214acb7d14da 0xd746b786350bbe 0xf762fc8c3887a7) (w 0x395221cc7570c19 0x31b223dc73f0ec2 0x2b0227fc1171eba 0x2894292454187fe)) (q (w 0x39ac45045bf8a42 0x1a76322869c8ecb 0x3842414c8290fc9 0x1a742da839d07da) (w 0x1d4a2dac2eb0c8a 0x1c1c68b8849857a 0x17ec6a6486585d6 0x228c7bf87a4914f))) (q (q (w 0x179a46dc8b50fca 0x3b4476948ef8c66 0x127c33649758c8a 0x7224c7cdeb0926) (w 0x263c6b981310406 0x25d432282ef05d6 0xc6447c8125026e 0x2a0c2dd867492eb)) (q (w 0x14924cfc51f0a42 0x382c24983770b8e 0x19cc62c499f933e 0x3ab433c49a39da6) (w 0x267c1b789a30cf6 0xbbc3418975133f 0x4dc09286450632 0x1a0a4bac8bb11f2)))))) (q (q (q (q (q (w 0xbbc3228975133e 0x23e409b81250632 0x267e498801a92eb 0x23e4706831d12ea) (w 0x14724bac6450632 0x26ae33d89a38b76 0x16d24d6c319071d 0x4c409d85e9179a)) (q (w 0xc6447c8125026e 0x2a0c4d5413b935a 0x1a0c09d8adf0a62 0x4dc4ba82ef0c8a) (w 0x150c2f5413b91f2 0xe9470788b28a87 0x2ca44fc8abf189e 0x106620c84208bd3))) (q (q (w 0x25d447c81371651 0x21c467e87708843 0x1474155815507ea 0x263c00d88d50a3e) (w 0x2b2c2ae844505de 0x17a434e85b50b62 0xc744988f87172e 0x4c470681370276)) (q (w 0x27e42108abf05d6 0x23e418c864512ea 0x1fb415587dc8bd7 0x24c400d85eb1357) (w 0x191418c8e0d063a 0x4ee47c81310276 0x23e409b85e911a9 0xc644ba8f870c8a)))) (q (q (q (w 0x22bc5e887b0863b 0x18343ab86c10fe2 0x1574222813b063a 0x16c42108abf1596) (w 0x1a744c785b50b22 0xbac1778f870bd2 0x25d44fc8137024a 0x23e409883190c8a)) (q (w 0x183209dc64517ee 0x5b46dc43199baa 0x108641487ec863b 0x220209dc9bf0275) (w 0x22722dac8d50556 0x277472545e999f6 0x26c3f545eb9db6 0x2a3c6e488b68d3b))) (q (q (w 0x25d677481c69053 0x232a4c7c25f13ed 0x232e2b585690cee 0x27c220bc4170035) (w 0x115421849ad99da 0xf561ea8ca89373 0x274626d810d096d 0x27761b98e6914e1)) (q (w 0xc9c6ce82091bc9 0x383421e49f78656 0x30d45908d9b0cf6 0xe3c0f58f8b06ee) (w 0x27c43f2443d86a2 0x2e5a46cc8b711b2 0x26b43f04a0f8e22 0x283c42e49ad835e))))) (q (q (q (q (w 0x225479f89ac941f 0x3e1c3888908935b 0xd1e6da82eb068e 0x2252484c7111b49) (w 0x1c4434182030bf2 0x292a101c9090036 0xa2c6f4471186a2 0x4ec1928209042a)) (q (w 0xd444fc8d9d13ee 0x283c00882098c8a 0x27de57d80108517 0x35fc512c13b0655) (w 0x372a516c3510c8a 0xd443228d570afa 0x145c55588928afb 0x26b43f087a10216))) (q (q (w 0x9d475a867b087a 0x3df41c7854304f6 0x6c2a4813b0afa 0xd4432289f90516) (w 0x80c0d781c30382 0x4451689f703f2 0x2e5c4d6443d941e 0x152421e8327020a)) (q (w 0xd44322828b0036 0x28b40fc82030386 0x2fda101ca0f0022 0x44101828b8c8a) (w 0x19142d888148407 0x150e482893e887b 0x246240aca7105e1 0x4dc55d490589b2)))) (q (q (q (w 0x26c0d149ad8c96 0x283e664893e93ef 0x1542477c39d11dd 0x26c0104a2d89b2) (w 0x191451283249497 0x293e38e8c0c944b 0x2a061ce848d1929 0x132a35fc6430d7d)) (q (w 0x2f9c34f4a958a2a 0xd4c1914a9788a2 0x3062563c125041e 0x2b8632283a517da) (w 0x2bae10783551449 0x246648c85931ca5 0x2de257bc2150035 0x3ea57cc2b71032))) (q (q (w 0x15a466240fb8be6 0x28605089e09607 0x14161f485050ab9 0x15724f0c93f0035) (w 0x115a0a7c531029e 0x1c3ac44578c96 0x2b0e2f98ac28eb3 0x2f3a586c60118f5)) (q (w 0x17fc6374b11800e 0x2d163258c189643 0x354a5a8c5ef1d0d 0xe8c4774b598bfa) (w 0x1076211841c91df 0x3ae2237c00708dd 0x19047ad4b758736 0x2e6e3228c469717)))))))) (q (q (q (q (q (q (w 0x2ff21d1c3a31501 0x2c4c5de4a81937a 0x2ef61ce8f129773 0x185a117c561045d) (w 0x17e43ea461786de 0x364dd800c8fab 0xf4a076c1ef01d9 0x16a421e43d383ea)) (q (w 0x28600280a0887b 0x46a587c64b161d 0x115457c411b872a 0x276e73389da95f3) (w 0xbca565ce671595 0x23400b42f38c92 0x2f3e4d78fba802f 0x2dd207bc64f01ed))) (q (q (w 0x191c626439f873e 0x2f461a58c4096eb 0x2f02587c12f161d 0xfb41794bc18bde) (w 0xfb62698db285e7 0xd661af83590011 0x1660ad805918d9 0x34f21afc09b0035)) (q (w 0x2ec425a4bfd823e 0x30362c9891e9763 0x13644894c198402 0x30e67b78190986b) (w 0x8ba52dca5b0fb1 0x36cc3f24c3b853e 0xaa404489529883 0x31362308c929887)))) (q (q (q (w 0x10fa62fc33d1225 0x3c22158c8e30562 0x19143a248e3937a 0x1d160f6801106a2) (w 0x33047bd8de70649 0x4432283510c9e 0x31ce73c87f098df 0x1a0a63dc08d0f11)) (q (w 0x289408283270afa 0xd4432288690322 0x70c3c4808b0022 0x15f60d787ed0406) (w 0x10a46c883e913b5 0xd445b186450406 0x369421e49db8022 0x2dfc4ed8d330c4e))) (q (q (w 0x33042798d891b32 0x4432283510c9e 0x10f610184290386 0x38f442f847f1cd9) (w 0x219c3ed808b087a 0x6bc0e082030eee 0x445e688690386 0x11fe0e1878c887b)) (q (w 0xd4451282171659 0x33bc2be46278022 0x1b7c48786970e9a 0x164423f81f9050e) (w 0x85c00d8ced0c4e 0x441a8843d144a 0x80c21481af0386 0x15f660f80108407))))) (q (q (q (q (w 0x80e2be829d0405 0x4432282090e21 0x36f2101c203087a 0x1d145e88c6f1b3a) (w 0x82600883510c8a 0x18d4637827b1bb9 0x8245128d5b046e 0x80c32283510afa)) (q (w 0x2f3400842038022 0x19146d242038406 0x80c48484168413 0x9ec62c867a882f) (w 0xd1c7978c6f06ee 0x289411b86830522 0x193c660857d082e 0x9ee008864506a2))) (q (q (w 0x369413d82030421 0x19145fb80110c8a 0x6ac3c640118022 0x80e04d808d0fe2) (w 0x107a108c3ad0bd5 0x79a037c06b00de 0x1fba13dc137025e 0x1d4a148c7e5163e)) (q (w 0xd0c435434794e2 0x9545f543518f36 0x10f611b8b4c882f 0x21022beca5b0fdd) (w 0xce446946278db2 0x2452327c85310fa 0x3a4c43e46d98686 0x21c443d887f0f3a)))) (q (q (q (w 0x37544a9471190ea 0x242673087e48e8b 0x24563f6809b1139 0x21224edc33d1d25) (w 0xeb425948498586 0x2c7e7ca829a94b7 0x2c0e2e58b030ba5 0x1ce6218873913d5)) (q (w 0x2162596c1ad10e9 0x3d5444e4b4d82e2 0x12dc086879a96c7 0x21a25bfc4d31862) (w 0x1c84430871711be 0x21b45bf8773157e 0x210452e86811772 0x100c42e83ad07ea))) (q (q (w 0x219c3228643002a 0x7cc6124b7f8c82 0x2bf20f7c1f503de 0x1a046178b3d11c2) (w 0x7bc5bf86430c82 0x2486228892083e7 0x2afc61888610f36 0x21045dc84d310d2)) (q (w 0xeb443685cb0bb2 0x219c3228643002a 0x29740f9885d0c82 0x7ce34081ef16fe) (w 0x46a59ecb9f10d9 0x264049840f0b2a 0x2dc452d85711682 0x3694433801b1cd6)))))) (q (q (q (q (q (w 0x1fec0f984d3179a 0x1c743b4845110c6 0x216439789fd0e56 0x217c2698db30022) (w 0x21a40f78b3d17da 0x2cf455f88610ee6 0x3eca04cc1ef10da 0x21a43cd810d052a)) (q (w 0x1dcc618885f10c2 0x216459e8bed157e 0x21040f981ef10da 0x2f3443341f38132) (w 0x21a42288b01075a 0x1f214ac86d1376 0x1f6436853d1abe 0x217c3cd810d0529))) (q (q (w 0x134c0f78bed1862 0x21840f980991082 0x7bc4368b9f157e 0x30bc7c68afe8133) (w 0x7bc436809910ba 0x217477b88688133 0x149c1f483e315b6 0x179c6b285d510c2)) (q (w 0x35747db85910cf2 0x2640f780230cd2 0x21720f9c86d0c6a 0xfa41f18ef715b6) (w 0x18ac25a42958b22 0xc4442f85dd081f 0x1cd439586eb0e3a 0xd743cd810d15ba)))) (q (q (q (w 0x21a414a8671065e 0x19dc6b285270baa 0x18d40f786790bce 0x217c04c86fd1082) (w 0x7ce43681f30c86 0x7cc43087091889 0xfa463141f390da 0x7bc43687090aba)) (q (w 0x21b214acb3d0132 0x15c659e81ef18c6 0x1a0432e89570b99 0xd5c7b845958bc2) (w 0x80439588410a9a 0x217c5b886930ed2 0x149c1fa85150992 0x255c33c866d1582))) (q (q (w 0x114443685e10132 0x545f78d988bcf 0x36f442082010d26 0x16444348ac107ea) (w 0x178442e886710c2 0x21b46128d2d0036 0x4cc3ed465d9476 0x1e6c0f388411d52)) (q (w 0x3dcc72f849104f6 0x6c42e88691b32 0x96c51d886d1a5a 0x23406f87768d27) (w 0x302c73546fd8102 0x149c349885f0dfa 0x197479782770cf6 0x6c2ca85e70cca))))) (q (q (q (w 0x217469685e108a2 0x28ec4338adb184a 0xfa41f183f10b62 0xa5443085710b52) (w 0x2640f7886d0b22 0x2d7a13bc86903e6 0x302c5b84295821a 0x149c3408b0307ea)) (q (w 0x3bec42c457188a2 0x21b429888610a4e 0x2341568e408b2b 0x1f6c0d58777079e) (w 0x30f4420879b1d52 0x19bc19785950022 0x149c13b88690132 0x179e436853110c2))) (q (w 0x190c433857110bd 0x21742f3864114ba 0x95400d824d10d2 0x178433d853110c2) (w 0x15c643681f3184a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,9335174030110702010446),(7,1026919682631073939),(8,1581239),(10,14362787926),(11,53337301812014360908795231627752177681),(13,1425454),(15,827042477460455760500823244872),(16,8782530966338704686193726175043598),(17,9335174032858675609781),(31,84629271881429188815798289),(33,1441254696840339512),(38,75263602025642968384438417),(41,128103306305670),(43,1139540460647653546),(44,47521665582370969321846107249393680390),(45,11143175519600959127590),(46,56831271399654718405759182972645556255),(50,126033247002113479417102347),(51,9150666050926625734753),(55,1026935627428520075),(61,455997149047937053395895111328681188007950),(62,1523869),(66,130857051201611),(76,16711884986),(78,7932924197847889485967),(79,96768768483467),(80,71938761044959085263569035),(97,927837191354318991),(98,963876435344416913),(108,51684530623402246461054990),(112,86448526675474818955157523),(118,1121512319182250137),(123,1035928528602734689),(125,8892357580805170086086),(128,18777373921610477701906416211834716191),(131,747790139418459887994419929102),(140,716156463526002742),(141,247614305056154502556540813318),(149,139103322128586),(156,6715326496793754263686),(157,1121499123834839191),(158,1040450275608510671),(159,1040455773166624934),(162,968376736571383955),(163,139101979762863),(167,1139534414742757527),(168,1040445325121503367),(173,19948530528354027813552134),(174,102816283877533),(176,2398324453952106733582),(177,12550643851),(178,102816082632846),(180,9150427318912206028920),(192,68008940249245580236611615),(194,136905775481002),(197,36572035410387666129330190),(209,56523849616816649693028366),(216,1139536065151574169),(218,13893181582),(220,12550660235),(230,544983387359043609),(232,139104060268699),(236,91819019944070),(237,94018043199622),(238,98416089710726),(239,124804368777350),(241,14905419600110310195234),(242,92918531571846),(243,95117554827398),(244,99515601338502),(247,1876154),(249,16711631029),(251,136355885244595),(254,2089335797133173826439968242941962),(257,1135013214271430671),(258,10847144907794660253702),(259,10847144912192706764806),(260,16711606447),(262,111234163051846610238963729),(264,31133049944370582357532694),(270,1026942225639629000),(271,1035927981531660455),(272,8855504605810728960144),(273,1035927981128999046),(274,1035927981531652230),(277,1139543212379611305),(279,277330306866150144393750085666),(280,1040449725315334291),(282,102816552427690),(286,15680196381248863199246),(288,102816552444077),(296,163830185680906),(297,1139543212044017839),(299,8412557571358463312011),(302,1080966727188471920),(306,9335137993064527020204),(308,3033037474736217297269997036726999103628779534),(310,16980541549),(311,1121528813870252208),(313,1117010367815549017),(315,136905305694394),(316,34154552728566677274673177),(317,968374536809668746),(318,130302598029450),(320,130845172359183),(321,11142342363015744405542),(325,16712081591),(328,106394622720041111435591705),(330,29319845718421472788537369),(344,71939831050698651388690574),(345,139104865845433),(357,136355885244601),(358,8892357570357997478059),(359,9335174016365330169934),(365,8855301948225745174700),(367,1080969475564880016),(368,6789194545579405934697),(376,100067639189650),(377,5030631863352923613366808732680338),(379,116010692018355),(396,911196411547415064856433917999),(397,837756952268390534),(398,117660294832267),(399,9113533846159560597658),(400,8855473062466562695215),(404,113810125013131),(409,123617129618052973334986786),(413,1026934527917252765),(418,16577749207),(419,9335079442970366541992),(422,4169432588351825379376),(423,14429905071),(424,1116994972370346041),(428,8412584594056007590023),(431,95662813470735),(433,139104395665589),(435,616568497062287809880083726488),(436,91283234518897568692690982),(437,1441187618644942865),(440,6899902037667010003090),(448,30225396227354094496661532),(460,1012721392766761445256419581966),(463,1108003719323263111),(465,139102651064474),(473,12027736546106405347334),(474,12027736550504451858438),(480,71939646596776409353732231),(485,111229957072600614992216139),(487,1585329197751697425),(489,1139547610493132953),(490,297137347494756763937762803746),(493,1080987069898670224),(494,9335079446271116304584),(499,13960339591),(502,1585386373430124623),(508,181424519471114),(509,123709421117645),(510,1139543212178415823),(512,120960037904523),(519,1540279456911220758),(522,931005871429744064899861381174),(523,71939572589096243238903976),(524,14027432106),(525,4169432588352093806640),(526,15906554061),(527,1026935627563204762),(528,594278924532538524417848369182),(540,1945617168411000880),(542,1107986125526737046),(548,123314603015258981840576578),(550,436896997912944662),(551,1585320400987488281),(555,972895730905047175),(559,1085492868750647503),(560,1026937277300465809),(561,1026944424327389391),(567,74357424250847347948568723),(568,1026944424327389329),(569,76473745654671270527770769),(570,14765211723),(573,15938531872421481742374),(575,138553566175248),(576,1008923428546789520),(577,932325396946477086),(581,1026934527917342874),(588,15168037003),(589,16617236399593237087901235419493253126),(596,1040450275608486038),(599,134700644655253),(626,1540295399897227334),(628,130855441146029),(638,1121521666642092234),(639,3210102802481504575502),(640,3579060207452397232153),(641,9335174030106943537182),(642,1049462423001047193),(643,5010327168712132879461378170339470),(645,1117015867454570701),(646,123709890674742),(647,1117015867454570648),(648,819754099772031030),(649,9150593986187239162008),(657,1139547057717338269),(662,2066283061724846432270),(663,117570471175457090184601610),(667,950362337457684627),(672,15839371434),(673,36574286196931570010882095),(677,4169432588351825117201),(683,4169432579004432842799),(685,29319698112926089977380876),(687,9076870067984033980582),(690,15973785802),(691,9335079434175682699411),(696,9187559525880106934440),(701,1139534415548588247),(702,9150449851754554531870),(706,1112498521582665895),(707,188030850195478),(708,5030646720749273539746773452537990),(714,66800235921164224770277423),(716,2454431560583041301546289728946210),(718,113813211979918),(719,931039717331005828323848421448),(720,1139547060267606170),(723,8117513250619136376978),(725,896319141929336967),(729,1117024664621465768),(730,1135039060378001455),(731,74660061754821750357098696),(732,1117024664621220008),(735,9298167931629888307354),(747,4021809089018348453932),(749,75264524628592571142758605),(750,963872585040011353),(753,112713499369645),(754,1288055334031802385),(756,8855365002462174257199),(757,2914918868504595914774),(758,1135039063399170220),(779,71937986173611153112129687),(787,1116998273187889209),(797,1139541563447984283),(798,136355885252788),(799,138554908508340),(807,9150666030035837517881),(808,111225640025567413313937456),(817,626472924403076050965243756749),(819,1040432131183337622),(821,8486430102296889712670),(834,14351864145614343323654),(835,6899906538516784431238),(836,14647012050793696149510),(837,14315123789751604543522),(838,14942159955973048975366),(839,15089733908562725388294),(840,15089887040847405711394),(842,4169432579004432842800),(843,3514655),(844,3547439),(845,1860017436120989718),(846,8486213898727913283599),(847,1585329197751697487),(848,8855405529915917942896),(849,114363102503110),(850,3481873),(851,3514641),(852,3547409),(855,3449113),(856,3514649),(857,3547417),(858,1734183115005848895502),(859,74357350589983389159514265),(863,1121530462063755417),(864,3547423),(865,14647165183078376472610),(866,14794739135668052885538),(867,3187015),(868,3186983),(869,3186987),(870,71937986182620551390273670),(871,14647165200672710262850),(873,14942313105852063088706),(876,36574175471427284195876889),(878,3481903),(880,34155991687194967395319822),(881,1589801458478759958),(882,299601136580997818180438376462),(885,3547447),(886,1121528813870317752),(887,80273610948675),(892,3547457),(893,9335169526510940274862),(895,711649014735487006),(896,1035908187906162790),(897,1080944184179867760),(898,15052993570294320398402),(899,1085468127255675049),(900,15101305018),(901,2068998919981883390543564107759622),(902,3187019),(904,5030631862445970944704155878948920),(905,3023183),(907,3481935),(908,3514703),(910,3383639),(911,139104396001435),(913,3514711),(915,1085492868750647441),(916,1116972981198831736),(920,3023201),(921,130857722667147),(923,3023207),(924,299615645461855750389538013198),(925,31435871654542306642878486),(928,9150269686871960772624),(930,594269252609198019654627573774),(931,36574286196933771584536624),(932,1085494515534741673),(933,299616552525258930575983132742),(936,202864257859632),(937,1026919683100868776),(940,8486470650642897944723),(942,1896081971361808440),(943,9076834028190153687187),(945,1445717610041311280),(946,100954604024632839628259342),(947,124258706907275),(948,3383631),(952,2951834876848101343246),(953,1139543212178481356),(962,9150666047630171045977),(967,708169711669736661961190662172),(970,684627416971264024),(977,1071977671553573033),(987,2914918868503522131982),(988,1540278906014392339),(994,213864340357195),(999,9150404801458388541468),(1002,125359493865611),(1003,136902151110825),(1012,118761685704851),(1017,1040449725516931207),(1018,1135039062660997324),(1020,819735405792378934),(1022,102264380407942),(1024,864771402066083904),(1026,932356186829086862),(1028,927821796849270862),(1029,34156139261164601313984526),(1030,547203653097566359689537773593),(1032,1008886590141939808),(1033,1022417731398590602),(1034,1139531664219070610),(1036,1292595222710714416),(1038,4169450593402942357552),(1040,1445722007819452472),(1042,138550546104488),(1044,1080987069696835665),(1047,9150512907648506642489),(1048,65289410679054060817121415),(1050,1585333595798167632),(1051,596759038582136555363808968904),(1052,1139536065151533256),(1053,1071970520297775175),(1054,16712057047),(1055,36574175471422335386771481),(1060,8892357563211104788655),(1074,596756014607177867081553363110),(1100,12618117929806504124441),(1107,124258371461295),(1113,139103322177744),(1119,7453178213453494149142),(1121,139102986608847),(1125,229),(1132,39881383564149585715570954143646531598),(1133,4665508870660845252980901493202958),(1134,864786795631353905),(1135,12322934001327489499206),(1136,125359158403281),(1137,1139513522142937256),(1138,911181903773496907051444265040),(1139,11142342353119804121105),(1140,3383655),(1141,3383583),(1142,2629919),(1143,16980582613),(1144,1121523865061351608),(1145,9150621011627119288416),(1146,9150621011629736509529),(1147,2629935),(1148,842273747645841542),(1149,34154552728566677006180377),(1150,2398328957551734112270),(1151,1364693503376089102),(1152,3449209),(1153,36574175471422335386845231),(1154,113643491678320666228826199),(1155,626464155262985138445066911769),(1156,8265069173412978876431),(1157,1697919188905623600),(1158,1026940026482163865),(1159,3383599),(1160,3247018815222519611406),(1161,4464634536726975152184),(1162,8855364983772758269967),(1163,4464634536726706651192),(1164,113652235457529602693070886),(1165,2892063),(1166,34155733468823774910734358),(1167,4464580488031405129753),(1168,279803768576640410460558385177),(1169,1017927327722881162),(1170,8855148803293056737310),(1171,3481959),(1172,14765670607),(1173,8523422700980246069390),(1174,71939498959765728715653262),(1175,1508768004556062768),(1176,102816082608270),(1177,32946918275615548856664098),(1178,11142297321521979711530),(1179,11142675620042320863246),(1180,9335169525961117302928),(1181,3023151),(1182,12550750235),(1183,1441214007528063023),(1184,5350195369497797992497),(1185,74357719601440901026996359),(1186,1585329197751664657),(1187,74357350589983389159465095),(1188,124523824041332732282282032),(1189,968374535870169230),(1190,193528878342224),(1191,1108003719860527254),(1192,74962256293718160435437736),(1193,1771099123350428139534),(1194,1288059732078305294),(1196,121508920557632),(1197,139104396050640),(1198,1121523864993988761),(1199,1139543212849643722),(1200,2398346971950243561486),(1201,9334921798841869369497),(1202,15973802199),(1203,139104395853993),(1204,3514721),(1205,2892097),(1206,2744623),(1207,3449143),(1208,157786428899408),(1209,7637726759670443630735),(1210,76473708684594986710401168),(1211,138548264124550),(1212,596759038729620380977033912376),(1213,1026944424931369167),(1214,1040449725382910154),(1215,9335079445721964552407),(1216,76472970774313388866068634),(1217,4169256925423617753102),(1218,71635164107590728847581198),(1219,8301989711202151415872),(1220,3383607),(1221,1445722008624758840),(1222,26296534905579585715617823),(1223,129757540212911),(1224,1117015867253014617),(1225,2810167),(1226,23878351220449002249248790),(1227,16980418780),(1228,3449175),(1229,2810143),(1230,3247018808625449877526),(1231,102815478431790),(1232,1292563883072307222),(1233,131407546122450),(1234,1292563332980850710),(1235,1950085030084919310),(1236,26599578134329822517215302),(1237,8855301933373747224606),(1238,968391031766048903),(1239,139103523545288),(1240,2892119),(1241,9150593972441799458873),(1242,1076461478293586070),(1243,14315123807345938333762),(1244,12322933991431280402446),(1245,139104932995265),(1246,2072805),(1247,1532043),(1248,842273747041992851),(1249,1364652816010543183),(1250,3579082729848245289008),(1251,102815008735374),(1252,1108004270018576531),(1253,7084265876919165763648),(1254,7932924192900087103622),(1255,11806956639300933394492),(1256,12618009843414642122777),(1257,2398346971951317434382),(1258,184174707933264),(1259,4169401058206027399182),(1260,8892357587952868196564),(1261,36574175471427284128686105),(1262,1139522318705795242),(1263,62266542610596735996182554),(1264,1441247545854009400),(1265,3247018808625449869326),(1266,58034047809302028981575737),(1267,1044962120432017583),(1268,1040432130981970062),(1269,13208413754460270542886),(1270,2398328957551734079502),(1271,116560246309013),(1272,1771099121151404851214),(1273,1035923583082487942),(1274,74962293218737005958398120),(1275,56523849616824347482513439),(1276,136905708314808),(1277,9076640358562769608851),(1278,3481969),(1279,4169319985712931749905),(1280,13577312604387119996945),(1281,1040450275608486035),(1282,1040445877024571527),(1283,72543851175597252340236432),(1284,7084382987553988771984),(1285,1035929631336022183),(1286,1026938926702100680),(1287,34154552733074675485499430),(1288,12549775403),(1289,8781618566818641854599),(1290,4464634540575601393744),(1291,102816753819802),(1292,16624574905800796888285198),(1293,14094557338),(1294,1080966174814380079),(1295,13872496542762679066649),(1296,135797739929686),(1297,2398346971951317467150),(1298,1121499123901980838),(1299,1116976274834137143),(1300,139104395952333),(1301,120960373448863),(1302,1585333595798208599),(1303,9298271527616330195098),(1304,13872496542762075086873),(1305,1112502365711941710),(1306,1139543212849643727),(1307,87421509361679),(1308,13208332681418425950255),(1309,1884387),(1310,139104597278829),(1311,130857051578507),(1312,135804853903499),(1313,130857051201579),(1314,130855776862350),(1315,596759038729692485308101558416),(1316,611615225895481759578772078736),(1317,8782530970267750569991162705494047),(1318,11806461178466844139537),(1319,1860050973440532502),(1320,139104396001450),(1321,139096073543773),(1322,4169450593402942324784),(1323,86749762600709384632279065),(1324,139104597450972),(1325,12618036865563303231567),(1326,16712130787),(1327,16577749175),(1328,76472823195843452378218640),(1329,1139536064144818376),(1330,118211057238163),(1331,118211057508499),(1332,64987400666154528100458639),(1333,136355885293748),(1334,34154552728568326877552662),(1335,68916704763853643288092819),(1336,139102986346675),(1337,113652014691080266635214904),(1338,120960373448851),(1339,626472319460447309444549263502),(1340,136355885252787),(1341,626472319460447307794946252942),(1342,1112507319017750679),(1343,9113659957393749131406),(1344,16980476104),(1345,134704537428114),(1346,842257802512646278),(1347,16980344941),(1348,1085497268072161425),(1349,554655172496268449266531500182),(1350,102816283967647),(1351,1080977169931051089),(1352,8264825944947636494359),(1353,1085491220020134095),(1354,8154433776310258548886),(1355,500954132593887322140755447676751554609218),(1356,1080959577744744497),(1357,1080943079768596527),(1358,1116998270905163831),(1359,74357424376962983069401231),(1360,74357424376962983069401222),(1361,3449191),(1362,1040449725315760270),(1363,1026944424931434711),(1364,1108003719927357575),(1365,74357350617011035043365014),(1366,9076770979996205539475),(1367,87421241942158),(1368,8855301946026721869968),(1369,134704738697353),(1370,1026944424662982860),(1371,74356022203704008348475417),(1372,15235408055),(1373,9076766475296865173639),(1374,4990037331166419951307432337694870),(1375,1121521666642092236),(1376,15839346858),(1377,1085481323207401670),(1378,125359426871496),(1379,824256599686324359),(1380,1072112596985051201050039861270),(1381,623997044508981743849622405320),(1382,932347389125181575),(1383,74357424232830200660017286),(1384,9298280544712330510548),(1385,12953518129),(1386,1085497266461343889),(1387,3579064711052628934726),(1388,16980222106),(1389,13960339654),(1390,1585320401323089945),(1391,16980541665),(1392,75264044954698759489904775),(1393,1108003719927636118),(1394,6715263390866586460175),(1395,6715398548333900587023),(1396,3247018815222519644182),(1397,1121499123834757255),(1398,14094540954),(1399,1288077324264357913),(1400,2066283061724846407694),(1401,9335137996365880893652),(1402,12550815903),(1403,100616522227758),(1404,34156139256653302219358225),(1405,16712057015),(1406,120960642089162),(1408,3579064714900986707990),(1410,1026944424662892697),(1411,134702725243050),(1412,157786428866640),(1413,3579064711049407315982),(1414,932356186829086859),(1415,8486470661088258408595),(1416,1035946125621125267),(1417,139104194674893),(1418,1139541562776740045),(1419,3579064711049407315990),(1420,13577312604388730871887),(1421,3247018808627060531226),(1422,1585333595798102089),(1423,71938724025357503626002578),(1424,1040428282691068039),(1425,1107986124989735047),(1426,1085498367649914929),(1427,1445717609303179343),(1428,15101247693),(1429,299615645646426784365235789894),(1430,864778549361115200),(1431,1540347076943732806),(1432,1108004270019068039),(1433,1071971074416656519),(1434,9003092096140745236684),(1435,34156139369260888311283782),(1436,1135030265761964121),(1437,74357424381469331744735432),(1438,1679546),(1439,968374536943952007),(1440,111225344855148633803726895),(1441,1121520017039089872),(1442,972895730502393991),(1443,1288077325875011610),(1444,4169450602750334599185),(1445,13208413754460270772294),(1446,105563787845696),(1447,84672194363526),(1448,16174915754),(1449,8781690634856966840489),(1450,1085494517749383337),(1451,9335174027361922941128),(1452,1040445325188653191),(1453,1112514467387351255),(1454,1080992019110232231),(1456,1288059732078313497),(1457,8855473096552094556231),(1458,76171182144857988411244731),(1459,117661301694603),(1460,11437373169657520209951),(1461,7121154843320854896670),(1462,123709354033359),(1463,116009685147786),(1464,100949475365906288218857546),(1465,1040433780786192519),(1466,8523368657784717525126),(1467,102816619552915),(1468,1288072926217846801),(1469,1504311682318065678),(1470,11806425149669825175577),(1472,968389930576674995),(1473,14764630043),(1474,16711999663),(1475,747778050492341194612722188326),(1476,8486466157489234174016),(1477,9298280541963484332243),(1478,968361341394993287),(1479,2015463),(1480,1540347081171591238),(1481,12323321301549594304543),(1482,34156139369251542462447686),(1483,2015439),(1484,8486430094602053402705),(1485,1121532109452116138),(1486,9298240007917235052746),(1487,2072781),(1488,827018303150502081075037265934),(1489,12618009843415447429145),(1490,1657454962584387664),(1491,12550815901),(1492,8781442908838840983698),(1493,4464503924087350042638),(1494,102816082509963),(1495,15201256648396795215928),(1496,626464155262989654142744985622),(1497,15973802167),(1498,16175128759),(1499,15532703509395867631641),(1500,130857052061901),(1501,130306893562027),(1502,9076834033689859629262),(1503,1121530462130856089),(1504,72846488512912076565864592),(1505,15532703502796717482006),(1506,3579082725447916797974),(1507,931024605758134528723592339478),(1508,16980517084),(1509,12550774938),(1510,2040039),(1511,626466576398653727831167852558),(1512,76473745650164369345388712),(1513,34155069282441685553725471),(1514,12550619187),(1515,1108003719927160967),(1516,76171514199764864455123160),(1517,121509659500722),(1518,9335169523761221689498),(1519,1085498367919333575),(1520,1085498367919333552),(1521,1116992773347090489),(1522,16175087821),(1523,61146942257473754413815136910865662018),(1524,102816284008602),(1526,1121521666105204940),(1527,139104060334283),(1528,609138438827357851027225297031),(1529,14765252747),(1530,14765482123),(1531,2015473),(1532,12550791315),(1533,1892567),(1534,788217356300263559),(1535,1040450275608019079),(1536,120960373448843),(1537,130305752522906),(1538,16980476021),(1539,1504313881341321230),(1540,139104395927753),(1541,184174707966032),(1542,36574175471421784959795225),(1543,100949106403997718168330257),(1544,16712081639),(1545,1040450275608092807),(1546,139104865886381),(1547,6774572421017909044438524787998786),(1548,36574175471421784959868953),(1549,1135039062661054671),(1550,990911229396148426),(1552,9076635854412245549202),(1553,74357461139831894129655943),(1554,102266662387880),(1555,9076748446053338235030),(1556,6774933939408913403992316054208591),(1557,12550619275),(1558,1040450275608289415),(1559,14564368591),(1560,1121521666105114777),(1561,9298280544712934490313),(1562,4464634536726975143992),(1563,16980345005),(1564,34155733428288628411514894),(1565,2271889873847502041422045460684834),(1566,9187586561773535764633),(1567,1049465170840576134),(1568,106393736979063258691002398),(1569,2398288421856552894481),(1570,139104932823221),(1571,102816552485034),(1572,1076490615620288692),(1573,122105197422654854925770786),(1574,71939498950758529460478087),(1575,76473745677191467822153941),(1576,932325396946477102),(1577,16443416783),(1578,120960642048205),(1579,115462278439071),(1580,129757204529307),(1581,13557522579),(1582,11437508292489815449622),(1583,36574286124867380446683161),(1584,1026931779137937562),(1586,9335169526510806311126),(1587,8781690624962771632329),(1588,12550750365),(1589,123616834470152191827386402),(1590,1288077325875011598),(1592,1085463728873529489),(1593,1134993977180282895),(1594,12550791322),(1595,130857320439978),(1596,87421443268750),(1597,8855085735304879267855),(1598,14765605011),(1599,8892402596457726746766),(1600,120960708993171),(1601,3579064711052628934670),(1602,7637771781922016583734),(1603,1040428282691272873),(1604,12550750355),(1605,1112491924110303398),(1606,136355885244596),(1607,13245271208861257801798),(1608,8523224525001234464906),(1610,1139536064144801946),(1611,9150512881256066572303),(1612,134702389682322),(1613,13577312604388730609711),(1614,117661637238923),(1615,1950085030084952078),(1616,8523422700980447428758),(1617,118208171499662),(1618,98416425255046),(1620,297137347494716231541116469282),(1621,1040432681274695830),(1622,8781438389294415822982),(1623,8265118731706551206032),(1624,67707557569739948162424879),(1625,74357719596929604415701158),(1626,968361341193633816),(1627,837756402579759239),(1629,130857052004522),(1630,16913186955),(1631,130855440588843),(1633,11031603344631304355874),(1635,1108013615867830422),(1637,9076766469798703095958),(1638,124258572648602),(1639,116009148244110),(1640,139101778206877),(1641,824246153117778006),(1642,8781668103662005731462),(1643,117661301424274),(1644,6752224487990373728342),(1645,11409399883),(1646,8486511180284925698087),(1647,16980287642),(1648,87421510402063),(1649,9076838535089926774950),(1650,9187564047075276095689),(1651,139104396050608),(1652,130857051988138),(1653,711647911263723535),(1654,927828394320977935),(1655,13577312602188029493265),(1656,4169401058206027431950),(1657,15101173914),(1658,132506319282349),(1659,3209985700644520189966),(1660,12322934001327489499150),(1662,7600923336362504347663),(1663,139103322062995),(1664,102816619380883),(1665,842274847358926994),(1666,842269349062525062),(1668,8781492448984833540251),(1670,810742502202261534),(1671,111225640025575111036100625),(1672,139104865845428),(1673,864790096045736000),(1674,7084337941660231131200),(1676,972895730300797075),(1679,9113556364152797864000),(1680,7084391984856363483200),(1682,16174997687),(1683,963870386419859479),(1684,1071958427885191337),(1685,1139541562776576173),(1686,139103388950701),(1687,1108013067185733798),(1688,102816753819818),(1690,36574175471427282584936465),(1691,74355800919350063341387911),(1692,3579082724901046591502),(1693,16980574381),(1695,968370137823658119),(1696,9187505475537685807239),(1697,12550750367),(1698,968383331963191431),(1699,510085402036187522577743298694),(1700,102814673133707),(1701,8486321976872633163830),(1704,609131789255712092908820824210),(1706,8781442908838773792903),(1707,623997044508981743847139074215),(1708,1121523865061089449),(1710,139104060121269),(1712,13577348635934797389872),(1713,111225640025577860217970735),(1714,16980541681),(1715,13577943169909817737264),(1716,1396146123604934675),(1717,139104395796656),(1719,139104932954293),(1721,120960373448861),(1722,1117024664621359272),(1723,255041945181199821217651351566),(1724,13960339598),(1725,609136623815058184941028958238),(1726,1085495067438227601),(1728,1116994972370542679),(1729,1112472676616028184),(1730,9150404799260976144438),(1731,1117024664621293736),(1734,1117015863091470423),(1737,91819892498566),(1738,1117015867252736089),(1739,6752183951195412414550),(1743,5030631862445675805811126671048840),(1744,65288746528713412862705809),(1745,123709823844433),(1746,2015407),(1747,11179235872605787774993),(1748,1071984816164249742),(1749,1071982069532541070),(1750,14094123101),(1751,8855364996965891448886),(1752,7600878300365559554063),(1753,1585329197751664719),(1755,1135020365459497041),(1757,8154411254464099434638),(1759,1135033563759697991),(1760,614091105974070521880817033383),(1761,1135043460975173737),(1762,8855450582408893153424),(1766,9298240007917234692266),(1767,1116991675178483832),(1768,7600743172038122463310),(1769,9150693080772875026582),(1770,1080969473349263407),(1773,12550594707),(1774,16980476129),(1775,15680241426590918516753),(1776,15973671095),(1777,124806650757288),(1778,8412557571359201657000),(1782,9076770979996205981897),(1783,932332544376094855),(1784,13872496542763753201720),(1785,12550799535),(1786,124806315171975),(1787,15503909039),(1788,123615100178952994481725446),(1789,120959836577949),(1790,8781438402490166026375),(1791,132505044361386),(1792,1107994922089635975),(1793,609135415000036175628993880199),(1794,153824247165813226898073070772647151149090),(1795,1139547059328016539),(1796,102816753828010),(1798,1107986675684991111),(1799,1121531561172869304),(1801,124258371362986),(1802,968387730009702535),(1803,8855148803289835233310),(1804,5829869268256850755614),(1805,127007485706375),(1806,1040432681274720431),(1807,10335526995),(1808,1071980970155548874),(1810,9076766459352336089223),(1811,842273745968119942),(1812,950362337122140307),(1813,1026919682631098536),(1815,8486430115490425069607),(1816,932341341542989959),(1817,1121528812259319953),(1819,16175194158),(1820,963853886832238615),(1821,1116998272919207993),(1823,963870386016215063),(1825,1108004270018519175),(1826,24181431311148993462222862),(1827,9150620988537844391975),(1828,34155733486838173420216342),(1829,12322780866295170981919),(1830,100949106358957323512569887),(1831,11437373169657520111647),(1832,3367548648892260790728930442054176270729756678),(1833,1612352995009028134),(1837,1441214007528095791),(1838,3579082724901046837265),(1839,968367938397724810),(1841,2914801762269296582678),(1844,121509659500714),(1845,12322888959833724805134),(1846,1288072926217814033),(1847,12550791325),(1849,64986847178256226305892496),(1850,9076838516946373910663),(1851,737901123225207328692987297831),(1854,14765645971),(1855,8781582524825738797191),(1856,3579082724898160984081),(1858,13893157006),(1860,13577312602188029632529),(1861,16510754991),(1862,76468727491679102341414960),(1863,8412728728488490205391),(1865,36574175471427284128694297),(1867,6288294709540321106910483858055195),(1868,842269348726972551),(1869,10588894999310626013198),(1871,9076883581533171556518),(1873,1121528812863414441),(1874,132506990543024),(1875,139104395854000),(1876,279803768724178321057532600345),(1877,1771099123350428106766),(1879,11142189240628413808657),(1880,1441218405574606903),(1881,9150512902143969075257),(1883,10219793473103403761670),(1885,1071953479478657070),(1886,12550758446),(1887,3209985700644520189978),(1889,108202661326189092844003375),(1890,2066283055127776673814),(1891,8855364983771751915550),(1892,42041886295828317110631647530169335977),(1893,102816082411559),(1894,12322861933837510909966),(1895,106394770402106483938173015),(1897,616568497505045712391198146712),(1898,11807033199947460124720),(1900,824252750724522122),(1901,1288072927291629590),(1902,10551929466763308425241),(1903,26296165934664916056399886),(1904,9335174032858675585177),(1905,1139541007517220880),(1906,9335137935334193168440),(1907,9150404794861318774800),(1908,139104865443997),(1909,76468727491678552585601071),(1910,130857722790027),(1911,8486322008206566809616),(1912,1040450275608043655),(1913,8781559999678762795142),(1914,34156139337732942140547119),(1915,4169450606599229636687),(1917,34155733486838174628380719),(1919,123314123386407213708361757),(1920,1441187618644992029),(1922,1693419986250825779),(1923,1896081969482498099),(1925,1072130429711229524416036986894),(1928,163836561031211),(1930,11807051246225968267311),(1931,8855473083357954695207),(1932,927844337978490958),(1933,1103507265045233832),(1934,139104396017864),(1935,16980517069),(1937,139104396017840),(1939,1080962878159519856),(1940,11437823592292419944470),(1941,747778050270980265729415569450),(1942,9334989355584454524992),(1943,1026919682966642856),(1944,1040449725315760209),(1945,34155069282441684479819793),(1946,113648177709826069249294392),(1947,1080963428250927248),(1948,1585406172893814864),(1949,927843788423290895),(1950,594269252609454745176567570470),(1952,7489887044116760707089),(1953,23878351220449002249248793),(1954,111611772813446),(1955,16980517064),(1956,39881383643391652943156538081409073288),(1957,1121528814205796521),(1958,510089330454440614311525269518),(1959,8782872670736649928469865226821654),(1964,9150512885652569923662),(1966,1292580927314640918),(1967,1116994972370608217),(1968,16980516957),(1969,8560262142083443318919),(1972,31132754688364718296653846),(1974,1135043455740551257),(1977,74357793392920246273507478),(1978,1135024764042879065),(1979,106394622792125097779667036),(1980,1771099123350428106769),(1984,238046347968526),(1985,10588822942266880737311),(1986,31133086873890275574669337),(1987,1892535),(1988,5132053810958133362695615984181295),(1989,15503843511),(1990,14564319433),(1991,120959836577951),(1992,34155733468823776722804767),(1993,842273747377438855),(1995,74961887183172657987985472),(1996,135801967935574),(1997,100949475365906288218857486),(2000,1071980969685639307),(2001,7932964730244871307328),(2002,1504317179809054790),(2003,9335137963375833579550),(2005,62871485216815312027091079),(2007,9187505471138766872729),(2008,7084369463005371957271),(2009,2015278),(2010,135245232070671),(2014,5718846487907151372302)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2520818 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x179e51d8a5d171d 0x96c12a85711246 0x19ea12ac1f3184a 0x2174434825b8b2a) (w 0x100c51d8d2d0036 0x17845c782551582 0x15c643681f3184a 0x14c443084510529)) (q (w 0x30f433d879b0a4e 0x21a404c885f0ae2 0x2b04201885d04ee 0x7cc61285e104aa) (w 0xa561d3884110da 0x1f6c37387171c95 0x1334082812d0626 0xa541df81e70922))) (q (q (w 0x2cf45ab8099074e 0x217420483f503de 0x178412a8ac10806 0x28ec696801b0402) (w 0x21040f98c2510da 0x132214acb8f10ce 0x1c242ae457197de 0x2dc42168861088a)) (q (w 0x100c42e83ad07ea 0x19963148ec28cbb 0x1c543758aa3061e 0x15c442f865d0e36) (w 0x34b400d8201052a 0x21045c78a3b10ce 0x100c42e88690132 0x30942f082551582)))) (q (q (q (w 0xa56197886d03e6 0x369400d825b10d9 0x217443482950022 0x178412a8ac10806) (w 0xcbc43681f3184a 0x178412a81850cde 0x7cc04c886d184a 0x165400d425584ee)) (q (w 0x19ec5cb8da510ba 0x17e43d1425b90da 0x3bac746885d088a 0x21b46d2801b0556) (w 0x1ddc15b8a54852b 0x21842ae8477088a 0x19e42ea8661052a 0xcbc04c88690cf6))) (q (q (w 0x2cf443688ef074a 0x9541b0885903de 0x19a4339825a852b 0xcbc13b88690132) (w 0xa54436825506c2 0x1c74207831084b7 0x2b7439a872b0dd6 0x190c42f810d09b6)) (q (w 0x149c298886104b6 0xcbc1b2879b052a 0x21b412a8d591082 0x1a7a12dc2770132) (w 0x217414ac7690e56 0x21842e584030cba 0x21b429385310ce6 0x54c0ca87da86cb))))) (q (q (q (q (w 0x147c0aa84af168e 0x1b0403e80ed00a2 0xd9457e865d0e36 0x29740f78b3d074a) (w 0x9546ac88410d02 0x190443386710c66 0x96c337864310be 0x21b404c886904ee)) (q (w 0x2df4105801a80a3 0x6bc7a288590076 0x1f6c0b58195032e 0xfac1ef87771cda) (w 0x121c2ae84770a3e 0x4344e884b910c2 0x1b044cc80510f36 0x1c6c38a83ad0df2))) (q (q (w 0x2bf4201865d10ba 0x219c42f83a506ca 0x190452e86430c66 0x96c33786710d02) (w 0x9dc12a8d591082 0x2640f7886d10d2 0xb0c1324051967a 0x29740c28f2f04ea)) (q (w 0x1be41c5832f0cde 0x19ec29385530e6a 0x2bcc222829d10c2 0xe742d68ce517c2) (w 0x17bc2ec885916ae 0x2cf40f980511376 0x14643681ef0132 0x26625388e1106d)))) (q (q (q (w 0x12d4428810d0f55 0x1144438418594b6 0x1144434419590fa 0x10341c98c1683e7) (w 0x358444f420b885a 0x95630584511136 0x96e6d989b114b5 0x9de6b087371695)) (q (w 0xd965988e190999 0x168c2f8809917b1 0x103e12685d28133 0x15c61d681170e75) (w 0x165604682ad1aed 0x1e743d6804313c1 0x16b61698b548b47 0x34ba32ec1f91a5d))) (q (q (w 0x115450046939726 0x1cde155860a8dfb 0x1e4239dc531186d 0xa123d1c7ef09be) (w 0x1b14102824f0542 0x1aac35686c90d0a 0xc4c24a82f901fa 0xebc073814b007e)) (q (w 0x1abc4b786dd075a 0x1af44f1852d1756 0x1f043c7808b0d76 0x70c3b687b50f92) (w 0x137c0d787b30212 0xa8600887bb067a 0x3f41d986c70d55 0x53424a82f90082)))))) (q (q (q (q (q (w 0x1aec07386af0296 0x39e26f81911756 0x39c0408089133d 0x70c3b681f9004a) (w 0xcf40d787b30212 0x9615080110f76 0xf40418eb701f9 0x31b425a849505f2)) (q (w 0x1a5c391814b029a 0x3b1437480e50d62 0x1ed43e080250626 0x1ecc08481c30eda) (w 0x1eec19e84df035e 0x10438540258022 0x1ac434b814d01c2 0x2bc437480870106))) (q (q (w 0x1ed43e080250622 0x1ecc08481c30eda 0x1eec19e84df035e 0x37c2012c2a10022) (w 0x11a407e87cd05fe 0x125400184410d5a 0x52c07084b50c02 0x1a5c391875b0036)) (q (w 0x20404480830d62 0xc4457886e91312 0x137c08487b50f82 0x242a01ec7bb067a) (w 0x164c48f865b0502 0x110422284690f9a 0x204044801b0c02 0x70c3b681af0f66)))) (q (q (q (w 0x443dd833d09be 0x1962020c2a10f86 0x25bc189856f0c4a 0x6445d586bb1202) (w 0x1db41d8803d0082 0x6bc3d981090386 0x443dd833d09be 0xf61d382a10f86)) (q (w 0x1aec00c86af0299 0x424296819101ce 0x1ef2020c33d09be 0x1f32012c03d004a) (w 0xb1c24a849d0e96 0x1ab414c820501fa 0x1a3400181f90da2 0xc44189860105f2))) (q (q (w 0x6c0a5803f01c2 0x20c36086b30dd6 0x1c9404080870112 0x1f0c01284b713c6) (w 0x1f0426f833d0542 0x4240e1876d0f6a 0x443dd81af0f66 0xd5c3248e748007)) (q (w 0x14c45ad855c804b 0x262462e84b4807b 0x17e46d540838e3a 0x3961d085da810f) (w 0x39e1e7817d019d 0x21f43df818f08b6 0x25a434b86a70fba 0x1a9c4b480e681fb))))) (q (q (q (q (w 0x8f435e40e788b6 0x5f673684530116 0x22044ac857b0ab9 0x1114228820590ea) (w 0xa867c683dc847b 0x2ada17ccf1f0ee5 0x192c7cb813703f2 0x187c71d88e90ae6)) (q (w 0x36cc50a8e930e56 0x21ec22885930f3a 0x3e341d242ff90fe 0x3b2c42c43b1985e) (w 0x256c43e43b38102 0x11144ad88808883 0xc4a24ac4e70aaa 0x1b0437589550766))) (q (q (w 0x31f462843b38212 0x25142018d790ef2 0x164424a887d032a 0x154432d84450a4e) (w 0xecc39a87610aaa 0x210c43f84e704fe 0x14b21d9c79d1c76 0x6543118d790102)) (q (w 0x196c2c8888112b6 0x11142738761143e 0x23c1eb849a892b 0x5340a58313003a) (w 0x1acc3758955031a 0x154420884950d82 0x1ffc43788770aaa 0x287a00ec10909ce)))) (q (q (q (w 0x1bac48083110c46 0x6c00e87350e5a 0x21fc3ce81090766 0x174a00ece3b1086) (w 0x49c400414b868a 0x259c16c43b3823a 0xd2468943d79d4e 0x16442c984408823)) (q (w 0x11ac2348dd48883 0x24046028652892b 0xda61b485d90db6 0x24045518e530ca5) (w 0x2e1c5218b188937 0x69424d86db0e9e 0xda443e8f3d05fe 0x1a0410288810882))) (q (q (w 0x804321887f068a 0x192c421864710f6 0x3e8c4e342ff90e2 0xa245c3808106d3) (w 0x17542e6824d04c6 0x8041a286810c0e 0x192c421864710f6 0xda467e449d90b2)) (q (w 0x98c14483698102 0x127443e8a51049a 0xd1424d86db0e9e 0x21ec100864310fe) (w 0x111432588430c8e 0x126e440885905fe 0xa741fa83691c89 0x339c12682630b96))))))) (q (q (q (q (q (q (w 0x164c43e8a510bb2 0x2164440849b0b22 0x190c43f83450d02 0x1114438864710f6) (w 0x5c404342ff85fe 0x100c532436990f2 0xda405b89cb1a42 0x3f436f43698852)) (q (w 0x29a414487791baa 0x14f412685d912b2 0x174c2e585211a76 0x1a0443c8403145e) (w 0x21ec10083450c86 0x20432588430c8e 0x138454b8f2c81fb 0x6fc43a80d701aa))) (q (q (w 0x21fc43788771c76 0x1c9c43e449b9102 0x126c23d85930882 0x243c34c89690e9a) (w 0xf4412682890dbe 0x2b641d183a506ee 0x21c406182ff1102 0x80413f887901fa)) (q (w 0x192c421808110b2 0x190c43f864710f6 0x2e1c49d86068187 0x17541268593047a) (w 0x2f2433d85d310fa 0x134c26585170a36 0xbfc019802f1102 0xd143408871018e)))) (q (q (q (w 0x80413f864310fe 0x192c421864710f6 0x1d12063c0c300d6 0x200412685d9014e) (w 0x5cc44085d30b96 0x21641a286810806 0x1ac0aa87dd0102 0x2202061c0c70186)) (q (w 0x21e42018e8514f6 0x3f63408cba818f 0x812061c0c3018d 0x181c58c80c7888a) (w 0x33e4063842e847b 0x164c11e874d0ed2 0x173452885d510fa 0x190c43f83450d02))) (q (q (w 0x31e440864710f6 0x7472f8bef0995 0x10bc1d38445040a 0xa2436f87190866) (w 0x1024063824d0b86 0x134c438820107ea 0x190c3ee888105fe 0x210c323887b19fa)) (q (w 0x8f2063c0c30c96 0x21f448785930e9a 0x9342ea85d90512 0x220406385d30b96) (w 0x1a04061887119fa 0x804321887f068a 0x192c421864710f6 0x1e742738b2c8187))))) (q (q (q (q (w 0x164c79e82ff034a 0x804321887f10fa 0x192c421864710f6 0x2a52063c8710186) (w 0x3e8c1d28bc917be 0x5c42e582630746 0x1bec3b98a510bb2 0x9fc321868110f2)) (q (w 0x31c1a28be50186 0xda442c40c79102 0x10ba061c0c3018e 0x174a063c6810796) (w 0x2c32102c5cb130a 0x2dd41e1823d880e 0x7600e87dc85ff 0x29121b4c5fd1285))) (q (q (w 0xf2e0088801014e 0x101e053846d1af1 0x1042220c0a71af1 0x12942f081531b42) (w 0x306c1d88a630b96 0x1e740088879074a 0x11ac21a88750a02 0x21cc2ce8441088a)) (q (w 0x101c00880a71476 0xf1c1dd802d006e 0x4440083cb074e 0x4c45a68dee8777) (w 0x4440083bb0fba 0x4442c43bb8bf2 0x101e0988dee8797 0x3752208c0b91f25)))) (q (q (q (w 0x93414288810bb2 0x10d651d85cb0ba6 0x2ed42c8831910f9 0x1b7421a864906d2) (w 0x2240c786bd13fa 0x11140aa81710fba 0x6c2018b3319ae 0x1de440085f90822)) (q (w 0xc6600883bb0796 0xda615480890041 0x7f21ddc171080d 0x1b04141818d0222) (w 0x23c1be837f0d32 0x182c0d1881d0eae 0x1e1c3c68ee311ba 0x1e0c3bd877f0eda))) (q (q (w 0xdbc62185d50036 0x28ec2e585d3049a 0x2ccc22281550036 0x100c66b81670bf2) (w 0x12146298b348797 0x81404081b50562 0xaa43f883fd0fda 0x172c2b483cb0ede)) (q (w 0x11147c58a3b1772 0x6c2fc84031666 0xeec18c80110822 0xac44d788c28633) (w 0x11b42e58c1b0ad2 0x3e2c6bc81b51476 0xeee05385f90806 0xc621a3c997068d)))))) (q (q (q (q (q (w 0xc6600380050776 0x1fb21ddc4d90965 0x22d21e5c7890112 0x101e45488cf106a) (w 0xc8a208c83f0f49 0x3cbc6f283498692 0x110618c886c886b 0x2e5a242c0071a6d)) (q (w 0x180473f449b8c8a 0x117c4d68440893b 0x100c599856507fa 0xaac1a644418be6) (w 0xa7424e801a894b 0x1cbc4fe860d094a 0x230c231449d8aaa 0x2dcc43345018e12))) (q (q (w 0x335c24e8cb70b26 0x110443480071322 0x4442c849b10d6 0x1106430807d0806) (w 0x253c24580b7196d 0x192c09b83c517e2 0x111403e85010882 0x208449f44418bf2)) (q (w 0x40a24dc34309be 0xf9a24ec15303da 0x28ec15044418882 0x115c09b8abb1f16) (w 0xa8622083190c96 0x21b418c864b172d 0x100c2b242a18542 0x3272150c5f90542)))) (q (q (q (w 0x270218cc5f91bc2 0x11062e981df02e6 0x115e15083191c4d 0x110422b817303b5) (w 0xa842fc84030632 0xadc4d3801a8633 0x1ddc4f381f90e6a 0x11841f4855f0a9a)) (q (w 0x3ec56d8869088a 0x2dd432483b91322 0x6d47c680f70102 0x14d438489af10c2) (w 0x100c0ed8c7d0a4e 0x7bc43588590bf2 0x144150801110da 0x17e465d41ef8632))) (q (q (w 0x100c55c85d28543 0x286a0f7c1ef0bf2 0x1f5218cc0f301de 0x100c2b281ef1572) (w 0x7b455841ef8bf2 0x115e1bb886c8883 0x14061d3808109fd 0x164c296c2b70d29)) (q (w 0xfc412485b88a9b 0xfc6593893e8493 0x2cea2b2c3c31a5d 0x1c4c67745699bda) (w 0x1e9448f88b88adf 0x2e8c42f459d9096 0x180619e8f428bb7 0x97c2fd8dcd1be5))))) (q (q (q (q (w 0x19661268f788c3f 0x239c4a980e70dbd 0x2682073c089055a 0x1a9e0848b61067a) (w 0x28ea32ec3a70cb9 0x1f5449146ab8b02 0x1ace0848eda8d5b 0x2ca2362c53d1bf5)) (q (w 0x12da385cb0509ea 0x10ba389c3ad09b2 0x147c1fa85271816 0x253428e47458a4a) (w 0x1dc447583f50e56 0x1d2e3a28155031e 0x141a1ebcc1507ad 0x281434188050b92))) (q (q (w 0x2d641e3821902a2 0x311a283c5fb0172 0x97c453874f93ba 0x104c499476d8022) (w 0x1e0e2e1867a8827 0x24c22fac5f518fd 0x2c1a01ac035005e 0x1914193478f84be)) (q (w 0xc04333432786ae 0x85410b80f68ccf 0x7c00083f88f67 0x305c363870d076a) (w 0x13842958be7136e 0x25a42aa8553163a 0x1bd437b876913fa 0x286a000c4510de2)))) (q (q (q (w 0xed60f7801f85ee 0x100c1e280b90885 0x3342aa46c78bf6 0xee456140cd829a) (w 0x12dc41d85548e1b 0x1aec47589990e56 0x1a8e22e86a28f6b 0x1a0a3dfc2191d31)) (q (w 0x34c468947c98c9a 0x21943a482bd1c3a 0x85c149801110f2 0x164449748058bfe) (w 0xcc22a8d2f085e 0xaec36683f50ef2 0x21e411f8de509d2 0xa7449880810c92))) (q (q (w 0x17fc58f88710526 0x201443e821705de 0x31d215dc01104be 0x17fc15d8cab0c2e) (w 0x20ac42c825f06e6 0x15bc4dc42bb8022 0x16602c818c89d3 0x13c43d488390f61)) (q (w 0x14c44ec456f89d6 0x1b362b787a90f62 0x2f22402c48d179d 0x14fe3d886cd0a7e) (w 0x32020b6c16d1759 0x34fc3ca87b10a62 0x1d62366c17102da 0x390c6cb80c11406)))))))) (q (q (q (q (q (q (q (w 0x3e3a40ec4b10c96 0x3043d884030a62 0x3240b8819b000e 0x260a410c6cd196a) (w 0x1eac3218201153a 0x20843ca8c131c86 0x66c040881d0f32 0x1eb42b780c902e2)) (q (w 0x1b343cb879d0a7e 0x6b43b546cd996a 0x1c6a0dcc1b90d9a 0x192c09a8c291e16) (w 0x6e60dc879a8d9b 0x1e5647586f10b45 0x1be434a828108f5 0x1ec401e85a3088a))) (q (q (w 0x5543cd8795031e 0x6e43c8879d0f52 0x12c46c18a9d0d02 0x1eac32187af0b26) (w 0xa0629f87ad0c8e 0x14c42908c030cf5 0xa063cd82810f62 0x20122d1c5310f61)) (q (w 0x11dc3d08fb50f52 0x1e443d4846b08e2 0x168c2ae84450502 0x3eca23bc1b90ade) (w 0xadc305875706d2 0x15743b58445150e 0x1e9c3cf879308ee 0x168c0dc87910f3a)))) (q (q (q (w 0x15bc29f87ad0502 0xab437041b98f62 0x8042c9808b08aa 0x36943d587a10f2e) (w 0x443cc8bfb172e 0x1ebc29f87ad0372 0x1b84222803c8503 0x1e5c04482ad0402)) (q (w 0x443cc87a90eda 0x1eac2c983450372 0x14fc3d687af0c8e 0x6e201ec7b10502) (w 0x6bc3c842818386 0x6e4140876b007a 0x19ec6228c48807b 0x6e434185310022))) (q (q (w 0xf63d8803d0c86 0x6e60458ba11cd9 0x832140c03d0f35 0x24da106c74d0e56) (w 0x211a23bc5e50112 0x77229fc7750116 0x28ec12f8151193a 0x168e0ba8c748adf)) (q (w 0x2d1a2f2c4d31615 0x179442588b71032 0x1fb45a487e48bcb 0x54c26985e50ede) (w 0x9c29881c71052 0x8644988081032e 0x15bc2d181dd006a 0x3224181876d1476))))) (q (q (q (q (w 0x97c0aa818306e6 0x19dc33c85d518ea 0xb1414e8011002a 0xb1c15f88e3071a) (w 0xafe15f88e30f1e 0xe3c008825f1c11 0x9060088241057e 0x8d215fc71b0861)) (q (w 0x71a2b7c01104b2 0x1f5c16885310a7a 0x168e31a856f11c6 0x311c17885c318b5) (w 0x17962d186770022 0x1e4e2e1836f19ad 0x1a043c989dd0ba5 0xe3c11081c31da6))) (q (q (w 0x17940f6830105da 0x168c33b82410bce 0x3a407f45e59376 0xd6c18540e9895a) (w 0x19c42ac81c681ff 0x1f5c11f824305a2 0x60c07480ff11c6 0x15bc2d185e506ea)) (q (w 0xbdc2e18c5681d3 0x3fe33b8011188e 0xc041c781ab0441 0x19dc57a80ff03da) (w 0x286c6a340ff9376 0xbdc1b780070016 0x311c0d58af51932 0x4407480ff0c6a)))) (q (q (q (w 0x3de43f240e98482 0x170c57e40ff8f02 0x19e4319867b0307 0x3a46228011188e) (w 0x22dc2ca889481d3 0x20cc45a884b0f02 0x16f458342219052 0x4433c867b1892)) (q (w 0x382479b838e8617 0x2bc2256c011188e 0x1e1a2d1ceab1422 0x1dac3c58eef181a) (w 0x1eaa2f2c3cb0112 0x168c7238201067a 0x1faa2d1c5e513e2 0x1f643f687ef1832))) (q (q (w 0xcbc72745e78f22 0x1aec1c7820112de 0x168c0c8829d0642 0x168e00885e70bca) (w 0x18242f2c62d04d9 0x1af448089fd0ca6 0x6442c982ad0d76 0x21543ba885310a2)) (q (w 0x179c2d18d8515ce 0x540d7801b1a4e 0x168e00880e90482 0x1aec126896f1e51) (w 0x1e4e10081910d6a 0x3a43cac64d17ed 0x1f222d1c0110b46 0x1e5e6ae8d310b7a)))))) (q (q (q (q (q (w 0x1e5a2d1c1c30b45 0x30323cbc0e90022 0x226c44f87a11c5e 0x26c3d3c89d108e) (w 0x5542fc824d12a6 0x1ea600d837506e6 0x398c46d8e491e2d 0x149c2fc87a70136)) (q (w 0x193434187a914e2 0x6ac693801b0bce 0x1e5c1c7829d1e6e 0x3a46ca8011002a) (w 0x311a3cbc2410b46 0x349c3cb8eab049a 0x3a4120801b0bce 0x16723cbc011002a))) (q (q (w 0x337445a88b70b26 0x19345cb459d9172 0x1e5c04d87a70f53 0x3a4120801b0bce) (w 0x1a0a3cbc011002a 0x19ec0fb864d1346 0x7de00880e90cf2 0x24045b4841510a5)) (q (w 0x154439a872d0dd6 0xe3c19781f70a4e 0x16746ca8797053a 0x90400d85e70b46) (w 0xb94008801501d2 0x1e9c48e8b6283ef 0x1cac2a885271252 0x267457488eb090e)))) (q (q (q (w 0x7dc1ba8155031a 0x16746ca8d270bce 0x3a42d182410036 0x1ea20fbc011002a) (w 0x286a2f3c0e90022 0xca46f781dd01f2 0x214a194c17115ea 0x1eaa3cbc7ad021a)) (q (w 0x1ea63d7876b1a1e 0x21544288d0f0ee9 0x1f5e3cb87a9021a 0xc8451885e504a9) (w 0xeb43d48851119e 0x24043eb8b0116c6 0x1554397872d13fa 0x6ac2f387a71052))) (q (q (w 0x5400d859d03ee 0x168c0748d950022 0xca43d041f78482 0x15543958769181e) (w 0x349c0d5876b020a 0x3a46ca801b0f56 0x90400880150b46 0x179e2f987c88bcb)) (q (w 0x1dac2f284530f42 0x349c0d580e903ee 0x179c42345e58022 0x211a3d3c01108a6) (w 0x1cac3b48c0f0652 0x21443ba87a70aaa 0x7dc00d85e5021a 0x542d180e91b2a))))) (q (q (q (q (w 0x349c0d581050482 0x2a4442545e58022 0x168c00880150bca 0x1e9e00885e68bcb) (w 0x1c8c25b83ad112a 0x1e9419e83130dd2 0x22e466e88b51096 0x3a46ca81f70036)) (q (w 0x90400880150b46 0x35f453047a98bca 0x6c100891f0b22 0x4400a85a303ee) (w 0xd8c47147d78482 0xb5c6be838f048e 0x1e2c3eb8786900b 0x7dc074856f100a))) (q (q (w 0x25a477f85508faf 0xc4c76286e91bf2 0xcf404a87c30b2e 0x225c3c981b7123e) (w 0x226c44f8883100e 0x1f5c3f08e2f0efa 0x168c0748d950036 0x17941208011002a)) (q (w 0x33414345978f52 0x1ba436e86b112d2 0x3e9c19e83130dce 0x1552066c2010f26) (w 0x1ac44b4814d0196 0x3e9c19e83130dd2 0x32e10080cd0112 0x233c044804113c5)))) (q (q (q (w 0x71c0bc80cb0fd6 0x6c2b785970192 0x168c0748d9503ee 0x17941208011002a) (w 0xcf477240418f52 0xcf47d340cb919e 0x1b0437586b30626 0x8041d684b70e4a)) (q (w 0x6c2b780410196 0x168c0748d9503ee 0x17941208011002a 0x303c3a040418f52) (w 0x1c8437587170626 0x8041d684b70e4a 0xcf42f3889e819b 0x29cc44f45978022))) (q (q (w 0x26244b4875b0f4e 0x3342cb83130dd2 0x36540fb801b0402 0x4400a85a301d2) (w 0x6ac3d485e50482 0x36540fb80cb0082 0x1063d485a301d2 0x6ac06687a70f41)) (q (w 0x1043d587a90bca 0x3a46ca81f70036 0x90400880150b46 0x1e84402876a8197) (w 0x1e443c9809b0112 0x15bc02087ab0196 0x179412081f70036 0x15bc4028a608083))))))) (q (q (q (q (q (q (w 0x211a065c5a303ee 0x6c3ec80cb1f0a 0x168c12080151b2a 0x104428879901d2) (w 0x114c58040cb8022 0x1e9c42340cd875a 0x32c0d58775019a 0x17943d4804110a2)) (q (w 0x542d18d9503ee 0x22fa020c01101d2 0x546c281710806 0x214a065c0e90022) (w 0x1cac4a285511ec2 0x1f64573819111d6 0x361412087750196 0x3a40088847002a))) (q (q (w 0x32143da818c83ef 0x100c45f8c5b02aa 0x546c280cb0fb2 0x7dc07480410bfa) (w 0x1f62065c011108e 0x6bc15684ad0cb2 0x443ba882710a6 0x278c1d38ada83ef)) (q (w 0x11a40d787d915ce 0x546c2824103ee 0x211c065884b0f32 0x212c0e180e90022) (w 0x349a065c0110196 0x211c06581050652 0x316c66b40cb8022 0x165e1fa81f782e2)))) (q (q (q (w 0x155439587691d9a 0x36140d7884b08a6 0x209c04680e9002a 0x168e06582410022) (w 0x10ac2aa812b1095 0x78a095c48707ea 0x56403c8065049e 0x122408d82f50da6)) (q (w 0xc42985ad11c6 0x111422584550376 0x4ac766842f1096 0x1abc38b872b007e) (w 0x1af447583a9075e 0x278c5d586b90d76 0x168c69387d91cda 0x21143fb80410ade))) (q (q (w 0x215400a8d85109a 0x209c046879901d2 0x1dd406582410022 0x16b447140038022) (w 0x15541c7844506c6 0x23ac429872b05ae 0x349c3ec8edb123a 0xc0e181ab1096)) (q (w 0x546c288270196 0x3a42b782410022 0x7343f740038082 0xdd40aa8b470f22) (w 0x1b04375831105ca 0x162c1d384b70e4a 0x17dc70482b30b82 0xe3c1978239048e))))) (q (q (q (q (w 0xa4201fc01105a2 0x2c6c38e87910e56 0x25a41484065896e 0xc4c76286e90f22) (w 0x32e21087e080f3 0x32c578862b15d1 0x92421d80df0102 0x7e42c585911b0e)) (q (w 0x149c03283a700f2 0x17042ea85df00fe 0x55403886790b86 0x285c1838d311aba) (w 0x6ac0db832f071a 0x1962fb81c311c6 0x174c7d08c5b03b5 0x32e2e189dc80f3))) (q (q (w 0x15fc2bc803b00f2 0x35406285f7171e 0x238c032838f01b6 0x349c01f85b907c6) (w 0xc0e181ab1b2a 0x542b780e90082 0x15e42e540798022 0xc141ba8b8f0a32)) (q (w 0x17dc03c867b0cee 0x3654693803f11c6 0x5400181c30356 0x1042b780e90022) (w 0xdd41768cd680f3 0x162a095c56f11c6 0xc540fc803b03be 0xe9c574896f0c56)))) (q (q (q (w 0x5cc0c6899d0d76 0x54095815502ea 0x17dc6ca80030022 0x2f6a095c04101d2) (w 0x32c33d8677060a 0x31403c812a8197 0x1941c780db01aa 0x349c01f88e30196)) (q (w 0x3a402080031b2a 0x6ac2b78011002a 0x20c39540798386 0x3b1c062c9170aaa) (w 0x1fbc3f2833d1af2 0x35406e80790f22 0x349c01f8065071e 0xc0e181ab1b2a))) (q (q (w 0x4400a80e90082 0xd8c1c740658ade 0xfc471806505ae 0x70c0d58d951a4e) (w 0x44074856f002a 0x25d4001c0030082 0x170c33b403f81d2 0x350c0fb830500cb)) (q (w 0x238a01fc03f15ea 0x1042b7803f0456 0x1062988bc8807f 0xdbc2d0403f807e) (w 0xfc00180e9095a 0x18e40c140798482 0x14c456f8ddd1272 0xc074807906e6)))))) (q (q (q (q (q (w 0x29e433b4079807e 0x2bd40fb8cdf0b86 0x12b477481c702e2 0xfc00180e90482) (w 0x32c2e5400380f2 0x1a0c2c1803f8bb2 0x238c10f82dd0be2 0x6f41c78011046e)) (q (w 0xc120856f12c6 0xb4c01f88e280f3 0xc2b78963071e 0x29040b981e4807f) (w 0x19c206dc2dd0d06 0x30c42e1851d0ce6 0x2e6c477841d0926 0xb741218f37137a))) (q (q (w 0x258c1c78241037a 0x19e2074c56f0006 0xf044d78a631506 0x1a0c4de80110c9a) (w 0xb7412185c3000e 0x1e406d800701d2 0x1a0c01f838f037a 0xc120856f12c6)) (q (w 0xfc79b8011188e 0x258c0de838f0482 0xfe31d80030ade 0x54c082855301fd) (w 0x327c1f584450e6a 0x319478e895b19da 0x3cdc06580fb049a 0x149c2558b070612)))) (q (q (q (w 0x26f433d86771a22 0x7041c7829d0036 0x15bc4b181a7037a 0x12b203cc0030482) (w 0x160403c85d90b82 0xfc52e8a3b0af2 0xc12081bd0d06 0x3cdc0088c46807f)) (q (w 0x258c1c78241037a 0x153a03cc56f0006 0x149c4a987351af6 0x20a46768221193e) (w 0x17dc2de85f90cf6 0xb741218079049a 0x904008801b002a 0x6f40e0838f053a))) (q (q (w 0xc2b78963034e 0x17bc01f868102aa 0x243c106403f807e 0xed4676407991ce) (w 0x1f94106890f050a 0x9341ba876f0fda 0x7c67640db86ee 0x1e43ba81171d56)) (q (w 0xddc126801b0022 0xf2c76f401f86ea 0x6c008801f10a6 0x3de200fc377049a) (w 0x7c4258781022e 0x6c0088f3701b6 0x7e1bb824d053a 0x7c16683051ac9))))) (q (q (q (q (w 0x69c01f837706ea 0x258c1c781c1037a 0x26f4120856f0006 0xa1a001c011002a) (w 0x25bc0fd8e4f045a 0x7e35e86dd0d76 0xf669381090079 0x3c6a01fca9f0335)) (q (w 0x42414040798ad6 0x3a6298851e81b7 0x3de207fcbe11501 0xfd406c412b855a) (w 0x3b2206cc5cb0b9a 0x60e32189f917da 0x8a06dc0db1c71 0x1652011c64317da))) (q (q (w 0x71e45081bb88aa 0x5a205cc0b91d09 0x28ec453416982a2 0xe405c407380e6) (w 0x5a403987291c62 0x1a52039c3771912 0x234c2c8832f08aa 0xaec43289e71956)) (q (w 0x1cc44f88c704fe 0x1b040848e6c8173 0x33bc0a987570f5e 0x5a62c888d31aea) (w 0x235a0fdcd6511ad 0x162c2c683450006 0x17ec0fd844102d2 0x37cc14e8073113e)))) (q (q (q (w 0x2154704878b006a 0x97c623830303da 0xa7412f80b91932 0x1e2c3f780351be6) (w 0x21243c781fa8173 0x187a0b4cdf3118e 0x28ec62388a70196 0x229a065c16904be)) (q (w 0x219451d88d31e82 0x1fbc3c580b90196 0x2d40528033004e 0x3d46f98729051e) (w 0x31d40358155118e 0xdcc12f8073113e 0x113477f407384be 0x2e604b81891bf2))) (q (q (w 0x7540eb81d31431 0x2340d587768197 0x227207ac85d1e76 0x177c011416998f6) (w 0xd6c0fa8d6f0006 0x75e07a87f10313 0x22840c4c18900a1 0x75e0d581d70136)) (q (w 0x26ec10189bb1141 0x75e0eb827f1e6e 0x1dac2738ee50f19 0x2343ba87810e82) (w 0x3b9445041f58022 0x22547ac87a1067a 0x69c0d781f5108e 0x9fc6768f37192e))))))))) (q (q (q (q (q (q (q (q (w 0x11ea0fac1d70022 0xc4c2c981fb8dd6 0xc5fd8e2f1136 0x42419e88a110ba) (w 0x22743f0889f0f42 0x2fec001420d8022 0x276c3f587db0fe2 0x26c3f687ef0f22)) (q (w 0x24240088db1041a 0x75c0d581c3037a 0x1de20ebc1f505ae 0x1d1c42941f59dce) (w 0x8867b688ba841b 0x3282115c17118e9 0x1572116c16b0922 0x2494305423989ea))) (q (q (w 0x64a121c7ed0fca 0x70406d4247934a 0x182c1ea8608849f 0xa460f68bd0851f) (w 0x2b5a159c4591c09 0x145c26542dd88a2 0x2fb429c88568613 0x10c00d435b909e)) (q (w 0x210c71d8efb06c7 0xcbc569841a871b 0x2fec42884150b26 0x3e344298847071a) (w 0x26bc29c877309f2 0x1cd439686f91202 0x215426985270aa2 0x215c427897f1096)))) (q (q (q (w 0x1e3c535435b86b6 0xe361ad88570cf2 0xe345f6814710ad 0x2e7c5f6438d909e) (w 0x215a1d7c857109e 0x213c27884eb1072 0xa743b9820c8797 0x175418385df071e)) (q (w 0x19e433d862d14d6 0x2154269884f10ae 0x20fc3b98852841b 0x134c427890d0f32) (w 0x211a183c84310aa 0x164c1a6845107ba 0xe8451488530556 0x210c42b83070736))) (q (q (w 0x28ec1e5884b041a 0xebc42a8bfb10a2 0x213c1ad838d0036 0xe6c289420d89a6) (w 0x8361068840860f 0xd3610680031081 0xd6e2a4820d18c9 0xd6c3b985ef0cc5)) (q (w 0x1114293884f10a6 0xec21adc4d30aaa 0x36cc423838d98aa 0x834269884f06b6) (w 0x166c2eb435b8a4e 0xe24306860b06fe 0x275c1d48efe875f 0xa5c19f80810d22))))) (q (q (q (q (w 0x6c2fd804304be 0xa7415582b5055e 0x214c4238451075e 0x21542858c650762) (w 0x213c42287f7109a 0x14a42a4801509a6 0x2142157c0031086 0xa5c64380811cd6)) (q (w 0xaac00d85fb04be 0xea62288d67053a 0x1dcc1d083ff15f9 0xe3442383a910a6) (w 0xabc6228c370a22 0x27f442080031086 0x1cac39786f90ed2 0x54427835b0e6a))) (q (q (w 0xabe3dd8527041a 0x211c3ba85971a71 0x66c1d881a50102 0xc740b8811915b2) (w 0x8341578841109e 0x27140bd855a8233 0x2a3c29f82b71d02 0x1dcc1d88853108e)) (q (w 0x1dd41b4801b028e 0x213c42287f7109a 0xd6e26985510e6a 0x21440ba87bf03b9) (w 0x164c1b98c751912 0x154439789fd0c1a 0x37ca1c6c25f09a6 0x40400d838d053a)))) (q (q (q (w 0x30c4429885508a2 0x21143fb884d0ee6 0x210c420835b109e 0xd363dd82af069a) (w 0xe841ff853915f9 0x12dc5e68d4a86b7 0x61c1a68d270a1e 0x1544395871d0a92)) (q (w 0xabc1ad83b1108e 0x213c269820d002a 0x121c1fa8c56869b 0x2f34428818516e2) (w 0xd343ec81190a1e 0x1c743b488410a92 0x1dcc42985510e56 0xabc1ad83b1108e))) (q (q (w 0x213c269820d002a 0x6160aa8c748233 0x2a32157cc1d0a39 0x127c24980f90b86) (w 0x1c2c6938a2b0cf6 0x14c4157884f1082 0xd3610681191096 0x28ac0aa818d0fb1)) (q (w 0x295c5d884870a3e 0x210400188431c76 0x1e6442a8531002a 0x213c33d841d160a) (w 0x464425853109a6 0x2afa1a6c34d041a 0x464425834d06b6 0x38ea08cc20d109e)))))) (q (q (q (q (q (w 0x215a106c1af0352 0x38a424941198232 0x15ec6b985c319be 0x1f433d81671bf6) (w 0xd3642b81190a8a 0x2e0414e8a17071d 0xc1ba84770996 0xda40aa81051086)) (q (w 0x211c3ba8b791cda 0x1fdc42684650e4e 0x1a641ef884f108a 0xab423b438d8d82) (w 0xe3a1d4c6c10d32 0x145c2488d0301ba 0x210c00184450e96 0x11844238db10202))) (q (q (w 0xe3442983a90eea 0x14d44d785530e6a 0x111442287f7109a 0x213c47085270fb2) (w 0x212a06ec8571082 0x6e206ec0dd0a1a 0x19520dcc8eb0ed2 0xaa46bb438d9202)) (q (w 0x28ec67a80508753 0x32ca1d7cc151822 0x15640e743cb87c2 0x148406184cf128e) (w 0x39141fa8cd119ae 0xddc440824d15b2 0xbc040817110f2 0x20ac3018dd50066)))) (q (q (q (w 0x28c3bc84551a2a 0x34846a443d59396 0x14121eac3d51002 0xbec1c043dd8a62) (w 0x396c25282710466 0x1be42288b41127e 0x36cc39789fd0e6a 0x19e46408c988467)) (q (w 0x8cc4218003174e 0x1dcc7378853104e 0xec442b88470a7a 0x1fdc42684d31082) (w 0x212c08c8179109e 0xffc6304233869a 0x464427884102ce 0xa6a08cc2330736))) (q (q (w 0xe2a119c0b50432 0x10bc44a434d865e 0x2fe40ee8a8c87c3 0x5b42ff825f0466) (w 0xc041c7416d8036 0xc06115801a8467 0x94218dc16b0635 0x111430343eb84d6)) (q (w 0x10764b5838a882b 0x313a210c1370909 0xdec612442b8c8a 0x76c0f381e903ca) (w 0x3cc01780b1194a 0x112e6dd855c8163 0x50401780371d09 0x235a0a0c1ef01e6))))) (q (q (q (q (w 0x4ac3c644659672 0x385c121412b91aa 0x1cbc36089fd0322 0x7e446c85530e6a) (w 0x173c2af85270baa 0x1bc51d801b0a42 0x1f5411e806b00da 0x3a1404084030bf2)) (q (w 0x1be4658adb088a 0x1bc11ec1db1de5 0x2b6c01780fb08c2 0x17e42468e850806) (w 0x131426380f3020a 0x112a037c8cb0282 0x90e465848d08c6 0x112e0a084c515b5))) (q (q (w 0x11ac21b8e130179 0xbc0ed81df0896 0x1314742806f01e6 0x123423144378282) (w 0x17e4050444b9196 0x1bc21b84c50896 0x2cc12140a18282 0x131403784370142)) (q (w 0x21a037c141097a 0x1bc05880879196 0x1bc0cc8e848143 0xdc3fe40b18142) (w 0x2840b8816f0162 0x24b2037c06f01e6 0x28646584c109de 0x232c3218bed1aa1)))) (q (q (q (w 0x1fac58b88b48163 0x232c1d240b391ea 0x666465890c8283 0x26ba121c8cb145d) (w 0x232c53b43a59196 0x112e4658a6e886f 0x251a231c8cb08c5 0x232c55a44779196)) (q (w 0x127e4658abc890b 0x2afa252c8cb1419 0x232c58244ad9196 0x3e465800e8983) (w 0x16da004c8cb0011 0x232c5ec44eb9196 0x13d64658b5689df 0x2382282c8cb17d9))) (q (q (w 0x232c41c450b9196 0x143e4658c308a1b 0x1ada27ec8cb09f9 0x232c49545139196) (w 0x107e465841e8a8b 0x298a2a7c8cb0ea5 0x232c64a45599196 0x15ae4658ca08ab7)) (q (w 0x2762238c8cb08e1 0x232c4bd456f9196 0x117e465845e8af3 0x350210ec8cb0439) (w 0x232c6f2457f9196 0x160e4658dc08b03 0x2aaa2c5c8cb1c05 0x232c71545959196))))))) (q (q (q (q (q (q (w 0x166e4658c608b2f 0x3ea2d0c8cb16b5 0x232c12b40fb9196 0x122e465848a84af) (w 0x2b122d1c8cb1301 0x232c16645ad9196 0x11ce4658472859b 0x1c9a2dbc8cb1f5d)) (q (w 0x232c5e745d79196 0x159e46585668bcb 0x3cba19dc8cb0675 0x232c23045e79196) (w 0xff646583fc88c3 0x3231cc8cb0fa9 0x232c626400d9196 0x196646588648c77))) (q (q (w 0xac20d8c8cb0361 0x232c1ac42b19196 0x198e4658ae086b3 0x262072c8cb01c9) (w 0x232c79140999196 0x1a464658e8e8ce7 0x1ab221ac8cb0869 0x232c1d846ad9196)) (q (w 0xbe646582f88763 0x8b2011c8cb0045 0x232c553422d9196 0x1ade4d98b688d5f) (w 0xc6d283450ed9 0x289235cc7db0fe2 0x7c4322834b0b16 0x221408b85868697)))) (q (q (q (w 0x1c2e4b280028dcf 0x4f609e806f0951 0x19ca254cea71121 0xce41c58727853a) (w 0x1d1e3238bf68e83 0x216a3a9cc2f01f5 0x3d3c392476b9be6 0x223c08b83390b0e)) (q (w 0x97c6fb8bcd110a 0x1dac163886f0be2 0x13fc442476b90b6 0x204250845f12fa) (w 0x100c0438a1b0a42 0x1d4a22fc3950722 0x1286201813d0786 0x5cc1fe83e70ddd))) (q (q (w 0x216c22f8c9d1122 0x1c8438b8e4b1106 0x1d1c44281170b0e 0xe4c1c8876b105a) (w 0x1c9437c874088bf 0x223c1ca83910966 0xc4378885179a 0x221a2c3c85b17f6)) (q (w 0x137c26c879f0352 0x22145e6888f0b0e 0x224422f87df17f6 0x161e129889088bf) (w 0x1d4e22f8a3b10b6 0x1f7a2c3ca3b0b0d 0x21c3bd81710112 0x1114216888308da))))) (q (q (q (q (w 0x11b604083930722 0x220c72589c70fbd 0xe44040846d1af2 0x93463b446d8726) (w 0x11b421982891106 0x1cf438c85ef0726 0x1bac42d8313020a 0xe5c2bb873f0d32)) (q (w 0x1d4c41682010722 0x1dea236c45f1116 0xe3c56a886f0552 0x22443a9c29d0bb2) (w 0x15dc39f8699126a 0x222c1cb83910402 0x1dae236832f08be 0x22422c3c45f0b0d))) (q (q (w 0x161c416476d801a 0x1114254476b8ed6 0x1c6449a842d053a 0x15dc39f873d0d32) (w 0x220c2c3882d0402 0xe5c1c983910ed6 0x1e7a254c45f1116 0xce419e886f037a)) (q (w 0xcdc0d5886e8ed7 0x1f7c3bd81a50f3e 0xe4c2198e4b011a 0x8042bb873d0e32) (w 0x222c1c88397105a 0x69c3cf477388be 0x223c19c833d10de 0x554121478b8eda)))) (q (q (q (w 0x13fc0c78753110a 0x1dac3bd8089050e 0xe54341876d111e 0x1b0434c832f0bde) (w 0x37fc3c587df0e7e 0x1dcc254824d1106 0xe441cb82010aee 0x11b422f888b105a)) (q (w 0x28e222fc85b0b0e 0x1e7a236c3970722 0x12a63bd8887037e 0x4f22c3c13d1105) (w 0x220c4458b9f0762 0x1c5c4938e4b08da 0x1b9c37a83930722 0xaac1c586f10e3a))) (q (q (w 0x7da3a9c45f111a 0x19dc44585c317f6 0x337c5078a790402 0x350c57a817105ca) (w 0x117c44687530fbe 0x1b9a0fbc88f0672 0xe4c1c88e4b0b0e 0x11b4445871d0ed2)) (q (w 0x7dc448458791d2 0x14145cf889083ef 0x161e38e85870dce 0x221c56d84511105) (w 0xf8c1ee83e90c1a 0x2e7c4ae81410b22 0x6d444143dd9122 0x13fc0a085eb0102)))))) (q (q (q (q (q (w 0xf74442835b022e 0x2df4197879f11de 0xe4c1c888910ea6 0x117c44682ab072a) (w 0x20b42c3874d0de2 0xa1a1eec86f0fbe 0x1cfc34c8ac9146e 0x2f34445820108da)) (q (w 0xaac0fb83dd02e2 0x20b422f888d10de 0x221c0d6877a83ef 0x10cc46f87df011a) (w 0xf761c983911c96 0x23444381c30ef5 0xe4c1c8843311be 0x11b42fb888a87d3))) (q (q (w 0x22341f487151546 0x17e4441458788be 0xf1474245878b0e 0x316c14486ef0102) (w 0x18e407e8403049a 0x2d2c100873f0d32 0x1a0c4478a3b1116 0xe44001883d0e16)) (q (w 0x161c22f888d072e 0x3f60fb882d1122 0x222c38a8aa308d9 0x22342c3870b07d2) (w 0x3f4441889108be 0x3f642d882d03ee 0x7de1ca83910775 0x216c07e8403114d)))) (q (q (q (w 0x6b43ef43bb9476 0x2e52236c6e707d3 0x157444784450b26 0x14c42ea8485107a) (w 0x187c4c785fb028e 0x22341c983911476 0x3f4441888b08be 0x223c2fd883c8b0f)) (q (w 0x237c38a8aa31696 0xe4c1c88587110e 0x223444580fd072e 0x216c1dd888308be) (w 0x221c14a88de8b0f 0xe4c1c885270a62 0x1154236877a852b 0x1c8c46f842d110e))) (q (q (w 0x22341c983910e32 0x161c1dd888308be 0xb0400786ee88db 0x311437e877b1d32) (w 0x34ac14a85d50526 0x263c24c85fb04be 0x2244120886f1476 0x2d2c2bb888f03f2)) (q (w 0x161c236873d0eaa 0x222c1dd888310b6 0x117c44683970722 0x237c254400f81fa) (w 0x13fc38b83370116 0x45c39287211e9e 0x5b443787df0dce 0xe4c1c888850482))))) (q (q (q (q (w 0x9fc22f888d072a 0x2fec07e800f0bfe 0x216c12f8891001e 0x3224377416d81fa) (w 0x100c1d882ff16ce 0x51c0b6888302a2 0x3f442d889104be 0x1114459400f801e)) (q (w 0xe4446f842d110e 0x1a8c24240fd8726 0x392c1f4877a828f 0x7bc306888308aa) (w 0x1cf447487190e9a 0xe4c1c88b4b0b26 0x21bc155888b072e 0x20b400788450022))) (q (q (w 0x14c4604856e82db 0x5241c54241873a 0x4443782b701a2 0x1aa437c800f108a) (w 0xe4c1c884330e36 0x5265fb888c81a3 0x3c422864b01a2 0x67c3bd845315ae)) (q (w 0x252c0ce80810f3e 0x3c42283930722 0x7bc44140d182be 0x346007884501a2) (w 0x57e00781ef1089 0x26a4229819f0ef5 0x22141ca83930722 0xbfe0af888301a2)))) (q (q (q (w 0xbfc26d819d0f3d 0x34644380d1110a 0x220c16e8bc91119 0x15440f785271122) (w 0xe44259871d0e56 0x3c42283950726 0x153c51d8cf485bb 0x21141758ea30dda)) (q (w 0x2fcc64842ff801e 0x15dc2a9888b0a4e 0x1c543b48aa30e56 0xbfc44688df08a2) (w 0x21141cb83930722 0x14444189fb001e 0xc9c19581f903de 0x1e7c322812106ae))) (q (q (w 0x134c26c84db111e 0xb76007884505ba 0x237c228807b0ef5 0x2234040809d1536) (w 0x8ac5fb894b105a 0x220c42d817105de 0x22241c9839103de 0x192c008886f1006)) (q (w 0xb74442800f108a 0x1ee44380d10f82 0x1ee03d8af510b5 0x191444281f7111d) (w 0x34600788450c96 0x126401a8b770ddd 0x220c42d85eb105a 0xe4c1c8810503de)))))))) (q (q (q (q (q (w 0x3c422807b0fbe 0x2bec44741f79476 0x94c2ea888d1656 0xe5c1c885fb131e) (w 0x3c42281ef1106 0x2232115c89110b6 0x2fdc16ecf0b0556 0x1c6c38a899901a2)) (q (w 0x8ac416809b1c96 0xe4c1c881ef1106 0x44437807b0fbe 0x28ec443800f108a) (w 0x25f2068c1f71116 0x1eda0fbc13d0a16 0x97c4988081127a 0x1f7c1c98391042e))) (q (q (w 0x3440f7888300f6 0x8ae007884510b6 0x2ed438d810505b9 0x20b472585eb0136) (w 0x19240f788830456 0xe4403d87df01a2 0x2114008886f0726 0x3e1c422407b801e)) (q (w 0x16b454940d1801e 0x313c33186ee8457 0xa544478bf50af6 0x2c44441860302da) (w 0x1ec5cf80d102be 0x3c422864b1122 0x2114325814910b6 0xd347074149801e)))) (q (q (q (w 0x313c38d81410df2 0x223c256855d07ba 0x22440b68b29052a 0x34403d81ef1106) (w 0x2fdc44682ab0292 0x3c422801110de 0x3f4441415f905a 0x1c8c25981ef09a6)) (q (w 0xe445a5873d0e32 0x5244428395072e 0x57c322888f1122 0x3c42280d11116) (w 0x2244020807a81a3 0xc7a03dc0d1111a 0x9dc14e8c8b1a12 0x263c12985d5111a))) (q (q (w 0x3e1c4478a5f1116 0x17ec12f8afb0d06 0x211403d885b1122 0x3e1c88397001e) (w 0x1264343817303b1 0x6fc430407b842a 0x17457784510f36 0x1fec0aa8d930fb6)) (q (w 0x1c6439f86c1191e 0x3a243bb873d0e46 0xeb42ba88e90e9a 0x144435859303f2) (w 0x22643ed405d801e 0x3a40d6879b090e 0x144435886d037e 0x2644272890481a3))))) (q (q (w 0x1ddc02e80d110c2 0x1c8c3a6875b1d12 0xeb42ba873d11d2 0x2c44435885f0b26) (w 0x1ff4028885d10b2 0x440fc821500f6 0x1762b68a3b0932 0x34612d86211429)) (w 0x15b4301806710c1 0xfd80a2 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,6510953098417537457938057503719453),(1,139102583791803),(4,98967590600839),(6,1139547611097301070),(7,67),(8,1581239),(10,14362787926),(11,53337301812014360908795231627752177681),(13,1425454),(14,74960485185573317100970048),(15,86743637538542289527496718),(16,8782530966338704686193726175043598),(17,9335174015815440072885),(18,1121523313090437255),(26,102816082485383),(30,557129541675814602756499693591),(31,609136020496080757305138954390),(32,16980517089),(33,1441254696840339512),(38,75263602025642968384438417),(40,2039994),(41,128103306305670),(43,1139540460647653546),(44,47521665582370969321846107249058136070),(45,11143175519600959127590),(46,7600882813318619603047),(50,139104597139627),(51,9150666050926625734753),(55,14161666199),(57,1116995523670302840),(60,134702188298408),(61,1017916332405285031),(62,1523869),(65,124825907809688310046449686),(66,130857051201611),(67,13892796558),(76,9298280541963484373192),(78,7932924197847889485967),(79,96768768483467),(80,71939093122386155447443598),(88,616559127075475008566062153874),(89,5030607101829361294215121740185622),(92,136129065544303796075469867974327569440783),(97,1112507318345924655),(98,299610809205206495407760662550),(99,7464753752749565148524827210539022),(101,247723820377620494),(102,31133418919791602167889937),(104,2454451367926602393396835523362895),(108,589330793661486926694128672782),(109,1013393482733314071),(110,8154402232967904018479),(112,86448526675474818955157523),(114,1121528812729393357),(115,34155733284155848149671953),(116,139103322128538),(118,1121512319182250137),(122,927847638593036303),(123,1035928528602734689),(125,1085484072322023622),(126,8264979115166877491303),(127,1139543212849725616),(128,18777373921610477701906416211834716191),(131,747790139418459887994419929102),(140,14564114486),(141,247614305056154502556540813318),(149,76171181721421206274695190),(156,6715326496793754263686),(157,1121499123834839191),(158,127008090284239),(159,1040455773166624934),(160,14228750536),(162,968376736571383955),(163,1013429227600076998),(165,1112519964274278570),(167,1139534414742757527),(168,1040445325121503367),(173,19948530528354027813552134),(174,102816283877533),(176,2398324453952106733582),(177,12550643851),(178,102816082632846),(180,8855364976076176875535),(190,31133418915283601272782865),(192,68008940249245580236611615),(193,626472924366146531271154008233),(194,12550791195),(196,139104932602037),(197,36572035410387666129330190),(202,8855365002463449587776),(204,119311441690777),(209,56523849616816649693028366),(216,139103322185881),(218,13893181582),(220,1022612829357592164509098958865),(221,34155954825249060334985233),(227,623984043648969891204080984081),(230,544983387359043609),(232,139104060268699),(235,7600927852614098739215),(236,91819019944070),(237,94018043199622),(238,98416089710726),(239,124804368777350),(241,14905419600110310195234),(242,92918531571846),(243,95117554827398),(244,99515601338502),(247,1695927),(249,1080966171660525647),(250,9150449851753615007760),(251,1040453024387555530),(253,11474419806583770251302),(254,2089335797133173826439968242941962),(257,1135013214271430671),(258,589327770461642793920592470030),(259,10847144912192706764806),(260,16711606447),(261,826974172819597133426425659462),(262,1117016414861123641),(264,31133049944370582357532694),(270,121510599155912),(271,1035927981531660455),(272,1135043460572840025),(273,1035927981128999046),(274,1035927981531652230),(277,1085491219751624904),(278,1040449722094108819),(279,277330306866150144393750085666),(280,1040449725315334291),(281,106115020251312),(282,102816552427690),(284,1013430876867526809),(286,1071967771787608198),(288,139104395993289),(289,1135042910213496986),(291,16624574865262352122691598),(292,136355549880457),(295,1013416022721683479),(296,163830185680906),(297,1139543212044017839),(298,911198830801286066893874798640),(299,842273746907775115),(302,1080966727188471920),(306,9335137993064527020204),(308,3033037474736217297269997036726999103628779534),(310,16980541549),(311,1121528813870252208),(313,1117010367815549017),(316,34154552728566677274673177),(317,968374536809668746),(318,130302598029450),(320,123709487775768),(321,11142342363015744405542),(325,16712081591),(327,61146921975065661993044060364001869858),(328,9335174029561080242357),(336,15168299178),(343,120960843432138),(344,8781717648759559110798),(345,18777373921608059924054163248659177506),(349,127005874454574),(351,1945599024791339022),(357,136355885244601),(358,1085473625149415595),(359,9335174016365330169934),(365,8855301948225745174700),(367,1080969475564880016),(368,6789194545579405934697),(376,100067639189650),(377,5030631863352923613366808732680338),(379,116010692018355),(380,16980517081),(384,12550660142),(387,1117015867454496920),(388,8154433776309922652310),(389,1139542112129786043),(396,13892771987),(397,102265252962438),(398,117660294832267),(400,8855473062466562695215),(403,1121496924475826326),(404,113812004135062),(409,123617129618052973334986786),(413,113812876779677),(418,16577749207),(419,1139531664017686696),(420,6752323580377926148246),(421,1121499123834855559),(423,14429905071),(424,1116994972370346041),(428,869296444452053127),(429,16980295885),(431,95662813470735),(433,1441254689458290734),(434,609131789255712079714479849502),(435,616568497062287809880083726488),(436,1072086299601892661338254336017),(437,1441187618644942865),(440,6899902037667010003090),(448,30225396227354094496661532),(454,1896081971361939512),(460,1012721392766761445256419581966),(463,1108003719323263111),(465,139102651064474),(466,16980353224),(468,2089303614924388980454844436455438),(471,16980517037),(472,14564319436),(473,7932964726946336424000),(474,113811534536858),(480,71939646596776409353732231),(485,9076870067984570851494),(487,1585329197751697425),(489,1139547610493132953),(490,58035339139938382456430656),(491,76473708761167727529672848),(493,1080987069898670224),(496,100953571006960863132860430),(499,13960339591),(501,163834547757066),(502,1585386373430124623),(504,34155733468823776118898735),(508,181424519471114),(509,123709421117645),(510,139104395862223),(512,120960037904523),(515,106394622747099001271402576),(519,130857051963435),(520,4543636121564092401994488598765615),(521,32946918298133546993516578),(522,1657439569421631592),(523,71939572589096243238903976),(524,14027432106),(525,4169432588352093806640),(526,194068164837424),(527,114912522731674),(528,9076766460451847790727),(533,76473745650164371560243383),(538,3793263735438554786575352534868118),(539,76473671750587090317426830),(540,1945617168411000880),(542,1107986125526737046),(544,1080969475833340048),(548,123314603015258981840576578),(549,7933045819780329840787),(550,436896997912944662),(551,1585320400987488281),(555,16912826522),(560,116562259992721),(561,123709286916303),(562,1135043460573347929),(567,74357424250847347948568723),(568,123709286916241),(569,9335174030111238922385),(570,14765211723),(571,9076766470348458893447),(573,15938531872421481742374),(575,138553566175248),(576,1008923428546789520),(577,932325396946477086),(578,123709622509772),(581,113812876869786),(586,8301976199303757439023),(588,15168037003),(589,36574175475925385258328089),(590,4381525416582241217224683948228744),(591,609134509523300706304889806998),(592,132506655056079),(594,118211661627592),(598,136904298930380),(599,134700644655253),(608,123709622419609),(628,34155991682703462462791694),(629,9113777069679516975304),(631,9298280541963484373208),(634,1139547610761756872),(638,136904298930378),(639,3210102802481504575502),(640,7342448203917374709791),(641,9335174030106943537182),(642,136903762043084),(643,127007485976711),(645,14832836817),(646,139103322144968),(647,136903761952921),(648,819754099772031030),(649,9076766470348458942617),(657,1139547057717338269),(662,4169432579004432842769),(663,117570471175457090184601610),(667,950362337457684627),(671,7600878292668978028559),(672,15839371434),(673,36574286196931570010882095),(674,1040449725315334286),(677,4169432588351825117201),(678,36574175471417937340334097),(679,98968060395688),(683,4169432579004432842799),(684,139102315430088),(685,139102315413658),(687,9076870067984033980582),(690,9076843046386672459942),(691,1139522869333844115),(692,74357424381469331744760014),(693,1040449725516693654),(695,1085491220020134100),(696,257522661221303457866307723295),(700,123709890896079),(701,1139534415548588247),(702,9150449851754554531870),(703,1121502422503882887),(704,842273747646120104),(705,74962293209700666021634215),(706,1112498521582665895),(708,5030646720749273539746773452537990),(709,74355837817346209910939783),(714,9076793497994342793366),(715,98967590625448),(716,2454431560583041301546289728946210),(717,111064097464474),(718,5030631862445970836595770831593519),(719,931039717331005828323848421448),(720,135804787302615),(721,9335020891779043483802),(723,8117513250619136376978),(725,896319141929336967),(726,15101305032),(729,1117024664621465768),(730,1135039060378001455),(731,1121498023584948377),(732,1117024664621220008),(735,9298167931629888307354),(747,132505379938449),(749,103371053621237204633706521),(750,963872585040011353),(753,112713499369645),(754,76472306623900164552908814),(755,98967926169768),(756,8855365002462174257199),(757,2914918868504595914774),(758,1135039063399170220),(762,1085463728604979342),(768,36572920876629999223037977),(779,71937986173611153112129687),(783,1135039062660833455),(787,1116998273187889209),(796,15168299147),(797,8781618569567756492935),(798,136355885252788),(799,138554908508340),(807,9150666030035837517881),(808,111225640025567413313937456),(812,72844680538322124993282214),(814,1108013067184693287),(817,9187446939189165613191),(818,108202661276645097285771311),(819,8523229028602338467990),(821,8486430102296889712670),(825,16980517040),(834,14351864145614343323654),(835,6899906538516784431238),(836,14647012050793696149510),(837,14315123789751604543522),(838,14942159955973048975366),(839,15089733908562725388294),(840,1013430876934668495),(841,6774933944245207009745702155051039),(842,4169432579004432842800),(843,3514655),(844,3547439),(845,1860017436120989718),(846,8486213898727913283599),(847,1585329197751697487),(848,8855405529915917942896),(850,3481873),(851,4464359791307088150553),(852,3547409),(853,16577749191),(854,124258706997422),(855,123709890961623),(856,3514649),(857,10551893424772149927961),(858,1734183115005848895502),(859,51512615428902368443526764086327394335),(860,106114617425950),(863,1121530462063755417),(864,3547423),(865,14647165183078376472610),(866,139101778436253),(867,118211392954503),(868,3186983),(869,3186987),(870,294039691734152220993784279180682342031374),(871,14647165200672710262850),(873,14942313105852063088706),(876,36574175471427284195876889),(878,3481903),(880,34155991687194967395319822),(881,1589801458478759958),(882,299601136580997818180438376462),(885,3547447),(886,1121528813870317752),(892,3547457),(893,9335169526510940274862),(894,13577312604387052888081),(895,711649014735487006),(896,1035908187906162790),(897,1080944184179867760),(898,15052993570294320398402),(899,1085468127255675049),(900,15101305018),(901,1139541563112169659),(902,1085494517682487497),(904,5030631862445970944704155878948920),(905,103367622153040725921095702),(907,3481935),(908,3514703),(910,3383639),(911,139104396001435),(913,3514711),(915,16980516913),(916,1116972981198831736),(920,3023201),(921,130857722667147),(923,13577312604387119996975),(924,299615645461855750389538013198),(925,16980385965),(928,11807055750379109621815),(930,7748326118632310038542),(931,16175128791),(932,1085494515534741673),(933,7748069404107633582094),(935,1139522318705803434),(936,202864257859632),(940,8486470650642897944723),(942,1896081971361808440),(943,9076834028190153687187),(945,1445717610041311280),(946,100954604024632839628259342),(947,124258706907275),(948,3383631),(952,2951834876848101343246),(961,139102986526891),(962,9150666047630171045977),(969,56521082343986918194331662),(970,1117025214175822006),(971,8855256894083166822423),(977,9150296712869919252510),(985,824254950284402785),(987,2914918868503522131982),(988,1540278906014392339),(991,1040434330005020807),(994,213864340357195),(996,1117023564908380342),(999,9150404801458388541468),(1012,118761685704851),(1017,1040449725516931207),(1018,1135039062660997324),(1020,819735405792378934),(1022,102264380407942),(1024,864771402066083904),(1028,927821796849270862),(1029,34156139261164601313984526),(1030,547203653097566359689537773593),(1032,1008886590141939808),(1033,1022417731398590602),(1034,1139531664219070610),(1038,4381532845129687884114512713998474),(1042,138550546104488),(1044,1080987069696835665),(1047,9150512907648506642489),(1048,65289410679054060817121415),(1050,1585333595798167632),(1054,16712057047),(1100,12618117929806504124441),(1107,124258371461295),(1119,7453178213453494149142),(1137,1139513522142937256),(1138,911181903773496907051444265040),(1139,11142342353119804121105),(1140,3383655),(1141,3383583),(1142,2629919),(1143,16980582613),(1144,1121523865061351608),(1145,9150621011627119288416),(1146,9150621011629736509529),(1147,2629935),(1148,842273747645841542),(1149,34154552728566677006180377),(1150,2398328957551734112270),(1151,1364693503376089102),(1152,3449209),(1153,36574175471422335386845231),(1154,113643491678320666228826199),(1155,626464155262985138445066911769),(1156,8265069173412978876431),(1159,3383599),(1160,3247018815222519611406),(1161,4464634536726975152184),(1162,8855364983772758269967),(1163,4464634536726706651192),(1164,113652235457529602693070886),(1165,2892063),(1166,34155733468823774910734358),(1168,279803768576640410460558385177),(1172,14765670607),(1176,102816082608270),(1178,11142297321521979711530),(1180,9335169525961117302928),(1181,3023151),(1183,1441214007528063023),(1184,5350195369497797992497),(1186,1585329197751664657),(1188,124523824041332732282282032),(1189,968374535870169230),(1191,1108003719860527254),(1192,74962256293718160435437736),(1193,1771099123350428139534),(1196,121508920557632),(1197,139104396050640),(1199,1139543212849643722),(1200,2398346971950243561486),(1203,139104395853993),(1204,3514721),(1205,2892097),(1206,2744623),(1207,3449143),(1208,157786428899408),(1209,7637726759670443630735),(1211,138548264124550),(1212,596759038729620380977033912376),(1214,1040449725382910154),(1217,4169256925423617753102),(1219,8301989711202151415872),(1220,3383607),(1221,1445722008624758840),(1222,26296534905579585715617823),(1223,129757540212911),(1224,1117015867253014617),(1225,2810167),(1226,23878351220449002249248790),(1228,3449175),(1229,2810143),(1231,102815478431790),(1237,8855301933373747224606),(1241,9150593972441799458873),(1242,1076461478293586070),(1243,14315123807345938333762),(1244,12322933991431280402446),(1245,139104932995265),(1247,1532043),(1249,1364652816010543183),(1251,102815008735374),(1252,1108004270018576531),(1254,7932924192900087103622),(1255,11806956639300933394492),(1256,12618009843414642122777),(1257,2398346971951317434382),(1258,184174707933264),(1259,4169401058206027399182),(1261,36574175471427284128686105),(1263,62266542610596735996182554),(1265,3247018808625449869326),(1266,58034047809302028981575737),(1268,1040432130981970062),(1269,13208413754460270542886),(1270,2398328957551734079502),(1271,116560246309013),(1272,1771099121151404851214),(1273,1035923583082487942),(1274,74962293218737005958398120),(1275,56523849616824347482513439),(1277,9076640358562769608851),(1278,3481969),(1279,4169319985712931749905),(1283,72543851175597252340236432),(1284,7084382987553988771984),(1285,1035929631336022183),(1287,34154552733074675485499430),(1289,8781618566818641854599),(1291,102816753819802),(1293,14094557338),(1294,1080966174814380079),(1295,13872496542762679066649),(1296,135797739929686),(1297,2398346971951317467150),(1298,1121499123901980838),(1299,1116976274834137143),(1301,120960373448863),(1302,1585333595798208599),(1304,13872496542762075086873),(1305,1112502365711941710),(1306,1139543212849643727),(1308,13208332681418425950255),(1309,1884387),(1310,139104597278829),(1311,130857051578507),(1315,596759038729692485308101558416),(1316,611615225895481759578772078736),(1317,8782530970267750569991162705494047),(1318,11806461178466844139537),(1319,1860050973440532502),(1320,139104396001450),(1321,139096073543773),(1324,139104597450972),(1325,12618036865563303231567),(1326,16712130787),(1327,16577749175),(1331,118211057508499),(1334,34154552728568326877552662),(1338,120960373448851),(1340,136355885252787),(1342,1112507319017750679),(1343,9113659957393749131406),(1344,16980476104),(1345,134704537428114),(1346,842257802512646278),(1347,16980344941),(1348,1085497268072161425),(1349,554655172496268449266531500182),(1351,1080977169931051089),(1356,1080959577744744497),(1358,1116998270905163831),(1359,74357424376962983069401231),(1360,74357424376962983069401222),(1361,3449191),(1362,1040449725315760270),(1364,1108003719927357575),(1366,9076770979996205539475),(1367,87421241942158),(1369,134704738697353),(1371,74356022203704008348475417),(1376,15839346858),(1379,824256599686324359),(1381,623997044508981743849622405320),(1382,932347389125181575),(1383,74357424232830200660017286),(1384,9298280544712330510548),(1387,3579064711052628934726),(1388,16980222106),(1389,13960339654),(1390,1585320401323089945),(1391,16980541665),(1393,1108003719927636118),(1394,6715263390866586460175),(1396,3247018815222519644182),(1397,1121499123834757255),(1398,14094540954),(1400,2066283061724846407694),(1402,12550815903),(1403,100616522227758),(1404,34156139256653302219358225),(1405,16712057015),(1412,157786428866640),(1413,3579064711049407315982),(1415,8486470661088258408595),(1417,139104194674893),(1418,1139541562776740045),(1419,3579064711049407315990),(1420,13577312604388730871887),(1422,1585333595798102089),(1424,1040428282691068039),(1425,1107986124989735047),(1426,1085498367649914929),(1428,15101247693),(1431,1540347076943732806),(1432,1108004270019068039),(1435,34156139369260888311283782),(1436,1135030265761964121),(1437,74357424381469331744735432),(1438,1679546),(1439,968374536943952007),(1440,111225344855148633803726895),(1441,1121520017039089872),(1442,972895730502393991),(1443,1288077325875011610),(1444,4169450602750334599185),(1447,84672194363526),(1448,16174915754),(1449,8781690634856966840489),(1454,1080992019110232231),(1456,1288059732078313497),(1457,8855473096552094556231),(1458,76171182144857988411244731),(1460,11437373169657520209951),(1461,7121154843320854896670),(1462,123709354033359),(1463,116009685147786),(1464,100949475365906288218857546),(1465,1040433780786192519),(1468,1288072926217846801),(1469,1504311682318065678),(1470,11806425149669825175577),(1473,14764630043),(1474,16711999663),(1475,747778050492341194612722188326),(1476,8486466157489234174016),(1477,9298280541963484332243),(1478,968361341394993287),(1480,1540347081171591238),(1482,34156139369251542462447686),(1483,2015439),(1484,8486430094602053402705),(1486,9298240007917235052746),(1487,2072781),(1488,827018303150502081075037265934),(1490,1657454962584387664),(1491,12550815901),(1492,8781442908838840983698),(1495,15201256648396795215928),(1496,626464155262989654142744985622),(1497,15973802167),(1498,16175128759),(1499,15532703509395867631641),(1500,130857052061901),(1501,130306893562027),(1502,9076834033689859629262),(1503,1121530462130856089),(1504,72846488512912076565864592),(1505,15532703502796717482006),(1506,3579082725447916797974),(1507,931024605758134528723592339478),(1508,16980517084),(1509,12550774938),(1510,2040039),(1513,34155069282441685553725471),(1514,12550619187),(1515,1108003719927160967),(1518,9335169523761221689498),(1519,1085498367919333575),(1521,1116992773347090489),(1522,16175087821),(1524,102816284008602),(1529,14765252747),(1530,14765482123),(1531,2015473),(1533,1892567),(1534,788217356300263559),(1535,1040450275608019079),(1536,120960373448843),(1537,130305752522906),(1539,1504313881341321230),(1540,139104395927753),(1544,16712081639),(1545,1040450275608092807),(1552,9076635854412245549202),(1553,74357461139831894129655943),(1555,9076748446053338235030),(1557,12550619275),(1558,1040450275608289415),(1561,9298280544712934490313),(1562,4464634536726975143992),(1563,16980345005),(1564,34155733428288628411514894),(1565,2271889873847502041422045460684834),(1567,1049465170840576134),(1568,106393736979063258691002398),(1570,139104932823221),(1571,102816552485034),(1573,122105197422654854925770786),(1577,16443416783),(1579,115462278439071),(1580,129757204529307),(1581,13557522579),(1583,36574286124867380446683161),(1587,8781690624962771632329),(1588,12550750365),(1589,123616834470152191827386402),(1590,1288077325875011598),(1592,1085463728873529489),(1593,1134993977180282895),(1594,12550791322),(1596,87421443268750),(1598,14765605011),(1600,120960708993171),(1601,3579064711052628934670),(1606,136355885244596),(1608,8523224525001234464906),(1612,134702389682322),(1613,13577312604388730609711),(1617,118208171499662),(1618,98416425255046),(1620,297137347494716231541116469282),(1621,1040432681274695830),(1622,8781438389294415822982),(1623,8265118731706551206032),(1624,67707557569739948162424879),(1626,968361341193633816),(1627,837756402579759239),(1630,16913186955),(1631,130855440588843),(1633,11031603344631304355874),(1635,1108013615867830422),(1637,9076766469798703095958),(1638,124258572648602),(1639,116009148244110),(1641,824246153117778006),(1642,8781668103662005731462),(1643,117661301424274),(1644,6752224487990373728342),(1645,11409399883),(1646,8486511180284925698087),(1647,16980287642),(1648,87421510402063),(1649,9076838535089926774950),(1650,9187564047075276095689),(1651,139104396050608),(1652,130857051988138),(1653,711647911263723535),(1654,927828394320977935),(1655,13577312602188029493265),(1656,4169401058206027431950),(1657,15101173914),(1658,132506319282349),(1659,3209985700644520189966),(1660,12322934001327489499150),(1662,7600923336362504347663),(1663,139103322062995),(1664,102816619380883),(1665,842274847358926994),(1666,842269349062525062),(1668,8781492448984833540251),(1670,810742502202261534),(1672,139104865845428),(1673,864790096045736000),(1676,972895730300797075),(1679,9113556364152797864000),(1682,16174997687),(1683,963870386419859479),(1684,1071958427885191337),(1685,1139541562776576173),(1686,139103388950701),(1687,1108013067185733798),(1688,102816753819818),(1690,36574175471427282584936465),(1693,16980574381),(1697,12550750367),(1698,968383331963191431),(1704,609131789255712092908820824210),(1706,8781442908838773792903),(1707,623997044508981743847139074215),(1708,1121523865061089449),(1712,13577348635934797389872),(1713,111225640025577860217970735),(1714,16980541681),(1715,13577943169909817737264),(1716,1396146123604934675),(1717,139104395796656),(1719,139104932954293),(1721,120960373448861),(1724,13960339598),(1728,1116994972370542679),(1734,1117015863091470423),(1738,1117015867252736089),(1739,6752183951195412414550),(1743,5030631862445675805811126671048840),(1745,123709823844433),(1746,2015407),(1747,11179235872605787774993),(1748,1071984816164249742),(1750,14094123101),(1751,8855364996965891448886),(1752,7600878300365559554063),(1753,1585329197751664719),(1755,1135020365459497041),(1759,1135033563759697991),(1761,1135043460975173737),(1762,8855450582408893153424),(1767,1116991675178483832),(1768,7600743172038122463310),(1769,9150693080772875026582),(1770,1080969473349263407),(1773,12550594707),(1774,16980476129),(1775,15680241426590918516753),(1776,15973671095),(1777,124806650757288),(1783,932332544376094855),(1784,13872496542763753201720),(1786,124806315171975),(1787,15503909039),(1788,123615100178952994481725446),(1790,8781438402490166026375),(1792,1107994922089635975),(1795,1139547059328016539),(1798,1107986675684991111),(1801,124258371362986),(1802,968387730009702535),(1803,8855148803289835233310),(1805,127007485706375),(1807,10335526995),(1808,1071980970155548874),(1810,9076766459352336089223),(1811,842273745968119942),(1815,8486430115490425069607),(1816,932341341542989959),(1817,1121528812259319953),(1819,16175194158),(1821,1116998272919207993),(1823,963870386016215063),(1825,1108004270018519175),(1826,24181431311148993462222862),(1827,9150620988537844391975),(1828,34155733486838173420216342),(1829,12322780866295170981919),(1830,100949106358957323512569887),(1832,3367548648892260790728930442054176270729756678),(1837,1441214007528095791),(1838,3579082724901046837265),(1839,968367938397724810),(1841,2914801762269296582678),(1844,121509659500714),(1845,12322888959833724805134),(1846,1288072926217814033),(1849,64986847178256226305892496),(1851,737901123225207328692987297831),(1854,14765645971),(1858,13893157006),(1860,13577312602188029632529),(1861,16510754991),(1865,36574175471427284128694297),(1867,6288294709540321106910483858055195),(1868,842269348726972551),(1869,10588894999310626013198),(1871,9076883581533171556518),(1874,132506990543024),(1875,139104395854000),(1876,279803768724178321057532600345),(1877,1771099123350428106766),(1879,11142189240628413808657),(1880,1441218405574606903),(1881,9150512902143969075257),(1885,1071953479478657070),(1886,12550758446),(1887,3209985700644520189978),(1890,2066283055127776673814),(1891,8855364983771751915550),(1894,12322861933837510909966),(1895,106394770402106483938173015),(1898,11807033199947460124720),(1900,824252750724522122),(1901,1288072927291629590),(1902,10551929466763308425241),(1904,9335174032858675585177),(1910,130857722790027),(1912,1040450275608043655),(1914,34156139337732942140547119),(1915,4169450606599229636687),(1917,34155733486838174628380719),(1919,123314123386407213708361757),(1920,1441187618644992029),(1922,1693419986250825779),(1923,1896081969482498099),(1925,1072130429711229524416036986894),(1928,163836561031211),(1930,11807051246225968267311),(1931,8855473083357954695207),(1932,927844337978490958),(1935,16980517069),(1939,1080962878159519856),(1941,747778050270980265729415569450),(1944,1040449725315760209),(1945,34155069282441684479819793),(1946,113648177709826069249294392),(1947,1080963428250927248),(1948,1585406172893814864),(1949,927843788423290895),(1953,23878351220449002249248793),(1955,16980517064),(1956,39881383643391652943156538081409073288),(1957,1121528814205796521),(1958,510089330454440614311525269518),(1959,8782872670736649928469865226821654),(1966,1292580927314640918),(1967,1116994972370608217),(1968,16980516957),(1969,8560262142083443318919),(1972,31132754688364718296653846),(1977,74357793392920246273507478),(1978,1135024764042879065),(1979,106394622792125097779667036),(1980,1771099123350428106769),(1984,238046347968526),(1985,10588822942266880737311),(1986,31133086873890275574669337),(1987,1892535),(1988,5132053810958133362695615984181295),(1989,15503843511),(1991,120959836577951),(1992,34155733468823776722804767),(1996,135801967935574),(1997,100949475365906288218857486),(2002,1504317179809054790),(2003,9335137963375833579550),(2005,62871485216815312027091079),(2008,7084369463005371957271),(2009,2015278),(2014,5718846487907151372302)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2520818 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa4c69480d505c5 0xc8c33d85c30536 0x3a463e80f301f2 0x180c3fe80fd0a62) (w 0x37f20a4c86d0022 0x124c33a8dc50b86 0x3694290864b1506 0x1c2fd853101d2)) (q (w 0x11442c980d082bf 0x21ac430899101a3 0x14b20b6c85f00a2 0x1ddc1a8825b88aa) (w 0x1f465b81ad0352 0x174301816d02be 0x164c008885910ba 0x21b41a7805110d6))) (q (q (w 0x6fc483879a82bf 0x5ac29887db13be 0x1ff40a480fd02aa 0xd3c42f83ad02be) (w 0x217442c886b1a5a 0x17ec008805110da 0x1742b68a3b0932 0x115406a877e81fb)) (q (w 0x204219880b075a 0x3c643434149853a 0x110449c415f8932 0x1da40a4815f1d32) (w 0x2bec0398d610e9a 0x3784301861f0022 0xfd44c785d51262 0xa742b68a3b114e)))) (q (q (q (w 0x17ec07e825f0526 0x1364039414980ba 0x3a643be8afb1692 0x378444a889302be) (w 0xa744c785d51262 0x1ce2fd825f0526 0xeb43438fbd0fc9 0x20a445180a50152)) (q (w 0x524039880b08a2 0x17541fa8081053a 0x229c6f089310526 0x17407e825f131e) (w 0x28ec30185fb0932 0xc43a405d8ada 0x2bac00440739176 0x1745cc860a81fb))) (q (q (w 0xa740c786bd13fa 0x24c414985d50102 0x17ec0f7825f131e 0x97443441499476) (w 0xcac30b837682bf 0xa7447e832f064a 0x97c49882930102 0x17ec10b827f0576)) (q (w 0x16446ef416b8c92 0xe9c5bc858d0d7a 0x5ac4ef885d0eee 0x61c32482bb042e) (w 0x5b62fd827f03de 0x5b40f7805d10cd 0x9dc03d814884ef 0x5260af816d1476))))) (q (q (q (q (w 0x5240b6c65906e5 0xa4c06a807b04be 0x17ec03d825f1262 0x7bc02e815e8293) (w 0x11143b8415f90ce 0x160c14c86190102 0x1ddc04587b684ef 0x9dc42f82c9075a)) (q (w 0x257c2ec83f5069e 0x2174436886702be 0x7bc51d814900a2 0x39da0a4cf870bf6) (w 0xd0434586c90d96 0xa1c13bc267067e 0xaac795893f1cb6 0xa5679d88630ff6))) (q (q (w 0xa1c0fc8e9f1501 0xaec14e80fe8577 0x1bc414a88690bb2 0x63c35e88eb0dba) (w 0x2164436886b1e76 0x44186818700a2 0x15b40a4801b03de 0x8ba07fc5f70c92)) (q (w 0x8be32d86570c62 0x2f9441286370281 0x19bc51d85af19ea 0x190c3768c330cda) (w 0x16942c6429590da 0xf245ff8b6f094a 0x88216ec6471662 0x132408e83bd0b5a)))) (q (q (q (w 0x5cc64084910ad6 0xe32171c64709a6 0x63c0c586bb0c46 0x88419e8cf302aa) (w 0x20f43d887f111ae 0x64217fc5910bee 0x235c19e8bc30d76 0x26c17f81410b52)) (q (w 0x163400d87b10b22 0x215c0828035024e 0x2ffc2468b6f0fe2 0x2cc41e48c13185a) (w 0x17dc323886d12ee 0xbfe269813d1142 0xbfe17f89bf10d9 0x16b400d8ea91175))) (q (q (w 0x23543d887f117d2 0x4740968ca5077a 0x149c264885709de 0x12443f482e30ad6) (w 0x1c00581731902 0x191c09e88a105fe 0xf32171c4d310da 0xbfe01b84c51436)) (q (w 0x22ec3f8880d0f61 0x33cc09981270a42 0x12440a0897707fe 0x397c110431f891a) (w 0x147c32185ad06ee 0x122c450831f0992 0x6c46a84d305fe 0x21b41718a3b0c3e)))))) (q (q (q (q (q (w 0xcf40fd831285ff 0x235c6e18e5f0f62 0x80446a864306ee 0x21b451d861f0036) (w 0x1ad20fdc10511a2 0xc8e04d8377049a 0x21b44bb81330fe2 0xfd42f54325820a)) (q (w 0x132429287f1074e 0x7ec1928491025a 0xbfc1cd87f51142 0x6c10084d3020a) (w 0x23444368a3b0c3e 0x1fc20fdc85705c6 0xa2472580810336 0x1cfc39e86990e32))) (q (q (w 0xfd446b824d13d6 0x22841d3864306ee 0x286c26584cd0a4a 0x6c46a88d109a6) (w 0x21b41718a3b0c3e 0x1e346e18da685ff 0x20405186430512 0xddc0cd84cf049a)) (q (w 0x80446a84d31a8a 0x21b451d861f0036 0xd3642b82e311a2 0x1ec43c681bf1175) (w 0x31c19e845508a2 0x1a6438c874d08f6 0x93414486df121e 0x190c1bb88d71b86)))) (q (q (q (w 0x187c00d820111aa 0x31e468886d1476 0x22ec29389c30511 0x33346798521049a) (w 0x133c1df814107fe 0xd343f8809b018e 0xbfc24688d509a6 0x28ec30f801b0402)) (q (w 0x215c17188d110da 0xf1412184ce869b 0x25dc1a688a1071b 0x134c0fd82ff0922) (w 0x28ec30f801b0402 0x215c17188d110da 0x100c71083e683f7 0x3eaa17fc5f90fea))) (q (q (w 0x109c34084cf1c86 0x174467484190f1a 0xa1c126829d055a 0x63c35e86dd0512) (w 0x23441008a3b09a6 0xefc0a0434d85c6 0x1a0426684cf091a 0x2354269834d16ca)) (q (w 0x6c17f88a10136 0x21b41718a3b0c3e 0x132c1d387b6869b 0xd341c8c3f50a36) (w 0x228404d815509a6 0x28ec30f801b05fe 0x21b40b887f105c6 0x370c19788f0869b))))) (q (q (q (q (w 0x2a8c2b989950b22 0x64c12386bb0c52 0x228404d834d020a 0x5c44bb87f105fe) (w 0x8040fd815502e6 0x21b446a861f0036 0xb8c4688a3b09a6 0xcbc14a419390ae)) (q (w 0x2284300899511ae 0x6c74287b10402 0xd401b802f024e 0xb8c46884d3020a) (w 0x7ee43681710fe2 0xa2412683910ba5 0x26c0c786bd0dba 0x16aa14ac1550402))) (q (q (w 0xb0c26584cd0b0a 0x97c4538ba90a36 0x123407d42c38bde 0xf14201834d8996) (w 0xb0c00d82951142 0x21b40b887f103f6 0x17bc42b88d109a6 0x1e320fdc2e31476)) (q (w 0x7040df8881149a 0x26dc22385528723 0xe4445d84e11dfe 0x1f441cc81590d0a) (w 0x3c04d88c91046 0x1b9417288fe8727 0x1ec41c981b31102 0x63c30086b501c6)))) (q (q (q (w 0x25a434b83d10026 0xa2448786f10dbe 0xddc46b824d0136 0x133c24686430282) (w 0x28ec5f2886d0996 0x134c0fd838d1142 0x215c17188d10402 0x13ac222874a8367)) (q (w 0x16b41bb85c31176 0x123428f84cd0a4a 0x26c0d983bf0282 0xb8c51d8be510da) (w 0x134c0fd838d1142 0x6bc0d382208367 0x243c3788a4d1102 0x190c144878d11ae))) (q (q (w 0x133c12680810146 0x1fc46a283770336 0x134c43682010366 0x7ec42b82e311a2) (w 0xe3619b89948367 0x21c3f883231141 0x6cc082802f0266 0x7ec63a801b0402)) (q (w 0x215c468886d12ee 0x21b20d9c2e30326 0x300c5ef41fb9bb6 0x134c0fd84cb079a) (w 0x286c00382e30bde 0x21b40b984910a4a 0xc8e63a801a83f7 0x26fc0c981fb0365))))))) (q (q (q (q (q (q (w 0xd4c110419390da 0x33cc2f1800901fa 0x38040a08a1707fe 0x2d1459884cf091a) (w 0x21b46158977026e 0x134c0c987e90c96 0x2f942da88fc8367 0x38040a0809b065e)) (q (w 0x524267848d0036 0x1fc409b8b451662 0x5540ba817112ee 0x1fa444088a10366) (w 0x64c00881ef0c96 0x21b426982e31476 0x16d40838f148327 0x1bc45fb80111102))) (q (q (w 0x63c35e88eb0dba 0x4dc0a4801b0136 0x5d40b889770fe2 0x192c436815502e6) (w 0x235a083c1ef1142 0x98c1a1837b0276 0x4dc09489770f62 0x51408380111102)) (q (w 0x76a094c86d065e 0x52613182590b16 0x514094832b08ae 0x21b4083864b065e) (w 0x1244097856a8253 0xffc0a04145961e 0x86c1e5848d0b36 0x192c2fb8c2d0fe6)))) (q (q (q (w 0x10f4601861c8367 0x331c481836d11aa 0x50446b839f129e 0x220432583ff0cc6) (w 0x6cc46881370022 0x7bc13f814512ee 0x285c0c9812902c6 0x244a0fdc10710da)) (q (w 0xa941c088d705fa 0x3c2c14f8663070e 0x22ec2a887350df2 0x208c293853b0a66) (w 0x44440864b1192 0x5144bb813702f2 0x58c0f7810704fe 0x123443681930252))) (q (q (w 0xcac0a48c6882f3 0x12345de851e8443 0x14940bc852085c7 0x6cc11082e303f6) (w 0x58c0a28977026e 0x41c325886d03de 0x2fdc46a416384fe 0x220422b824d17a6)) (q (w 0x4a40f788a10022 0x1b320bcc64b020e 0x16d4242878d08aa 0x2fdc67981ad11aa) (w 0x228400888810c96 0x1fc44a5808103de 0x5a0d9c10702f2 0x73c154836b0286))))) (q (q (q (q (w 0x4444088c90f1a 0x22ec3e881ef1142 0x51404e4017801e 0x4a40b181b3002e) (w 0x5e43f8894b0102 0xc8c08381ef04fe 0x235a00bc86d020e 0x141410087b10c02)) (q (w 0x2cc4468801b0332 0x215c34085f70bf6 0x100c45083ff002e 0x10240b989770a36) (w 0x27643681710fe2 0x1ec40cc81270529 0x22841ff82010c02 0xb0c00d41078806))) (q (q (w 0x1ec40838199024e 0x7c417285ed0d4e 0xdcc46885cd11ae 0x191c1a28643188e) (w 0x1fc41ff801710ae 0x25dc04e81551a86 0x276204886d02e6 0x1aec31189011461)) (q (w 0x26c359818b020f 0x141400d87b111ae 0x2f5c59889310332 0x146c4bb809d1552) (w 0x215c0c9815502e6 0x228420483ff002e 0x21b46a187f10806 0x17b204ec86d06ee)))) (q (q (q (w 0x2b0400b8bf7046a 0x1a9a094c86d013a 0x5c43f88b61020e 0x3422083c86d02aa) (w 0x182c00d829d0bf6 0x1cbc58589fd0136 0x55445d8db308a2 0x8e43d841638fe2)) (q (w 0x58c5a188d7020e 0x3e3c4bb83e71142 0x108c46a8bf50a42 0x215c0c98b510832) (w 0x299c56085d5002e 0x52a0b1c86d013a 0x58c09481798d02 0xf141a6409d813a))) (q (q (w 0x66409382951142 0x215c0c981070f62 0x76c12f801b002e 0x234404e826314ce) (w 0x21b41a28b650c8e 0x1ec2094c64311ae 0x58e2df86010722 0x58c29985511175)) (q (w 0x1b7c48789690de2 0x149c450809b0512 0x64c09485210486 0x80432188d7049a) (w 0x97c00d864711a2 0x5c42b886d013a 0x22ec0d788808253 0x25a43788551149a)))))) (q (q (q (q (q (w 0xa243c686df121e 0x3e3c04080a30a4e 0x4a43f8817114fe 0x190c46888d70402) (w 0x5c42b81930c8e 0x76c12f801b049a 0x274436826314ce 0x188c37141298d06)) (q (w 0x4240b1c9130aa2 0x41c192418b867a 0xefc1cf84cf0f62 0x64c598848d0282) (w 0x97c00d801710ae 0x274436826303b6 0x22ec4ed87b0820f 0x299c08384850332))) (q (q (w 0x22842f788d50d02 0x17dc46882010bf2 0x27412f801b0252 0x41e00b885710da) (w 0x4cc3f8809b0f25 0x5045688cc7020a 0x235c2828b31091a 0x17e446888a1020e)) (q (w 0x215c09486810bee 0x76c12f801b002e 0x274436826314ce 0x22040e188ba820f) (w 0x41409589f7123a 0x97c00d824d0326 0x23543f8809d10da 0x63c74d88d08253)))) (q (q (q (w 0x215c04d812917fe 0x97c00d824d002e 0x21b41318a6703b6 0x284a094c7f1013a) (w 0x2fdc094412b8bf2 0x4ac450815506de 0x299c0ed86431c86 0x3e3c04e886d04c6)) (q (w 0x2b2a094c86d0a42 0x215c46a831f17fe 0xe6c12f801b002e 0x145c721812b1142) (w 0x98c53381db1662 0x4a4321809d10da 0x2e2c51d4129820e 0x76c598812917ca))) (q (q (w 0x274436826314ce 0x20f2094c643020e 0xa220d9c09d0b8a 0x36ca0fdc2010406) (w 0x22040fd86df12d2 0x17dc468820104f2 0x6cc17f88a1107a 0x22ec3d88bf711aa)) (q (w 0x190c09484fd09f6 0x93400b88570326 0x299c0ed825f0036 0x4a604e886d04c6) (w 0x28ec5f2891911a9 0x6ce55189010ada 0x6cc0fdcbfb11a1 0x4a446b81070326))))) (q (q (q (q (w 0x8040fd41b38db6 0x5c42b81b303f7 0x21b404e825f0036 0x39e07387f08367) (w 0x6c00b81fb10ad 0x7ee436809d04be 0x20409582031141 0x9340d981fb0512)) (q (w 0x299c0ed825f0036 0x6ce04e886d04c6 0x20448986230dc9 0x33cc0cd85271176) (w 0x64c0b88f8f0266 0x76c12f801b049a 0x274436826314ce 0x6cc4408339020e))) (q (q (w 0x4a446b801710ae 0x1b9478386da83f7 0x1fc2101c3390512 0x64c101809b03f6) (w 0x6c126801710ae 0x235c436809d04be 0x7ee0d988810252 0x26c3f881711719)) (q (w 0x28c0cd42218102 0x5c411cc1330147 0x1e342eb8ea48487 0xa1414e85b50552) (w 0x196c3b086990442 0x16342c785910b82 0x234432385f70792 0x64c0fd81f90402)))) (q (q (q (w 0x76c12f801b049a 0x274436826314ce 0x220419c81070742 0x235c00b88570366) (w 0x39c45d41298252 0x2dc3c687d111aa 0x18ec19d80fb08ba 0x17e41e283e70886)) (q (w 0xe6c1d081291142 0x93453381db020e 0x27412f801b04c6 0x2f0446a40b790da) (w 0xaa406c844508aa 0x171c2e185c91102 0x27412f801b0136 0x2dc20188a110da))) (q (q (w 0x93c35a40e78f1a 0x1a0c32388d10402 0x26c126801710ae 0x100c450825f0036) (w 0x27405b85c701ce 0x36dc4ea40e790da 0x1e3407388bb1d9a 0x6c04d83f50326)) (q (w 0x2284436809d04be 0xb72073c0b70806 0x8043d888d10332 0x1a6436082890d66) (w 0x163a07dc8a10136 0x7e410088d10c8e 0xb5c1018880820f 0x11dc321861911ae)))))))) (q (q (q (q (q (q (q (w 0x41c35a81090f62 0x3ec38d8433074e 0x3e4446a8c83088a 0x93400b88570326) (w 0x17241ff83f504c6 0x6c04d85c70b86 0x2284436809d04be 0x3ee07380b70806)) (q (w 0x1ad42f583a7020d 0x22ec0df803d020f 0x5c42b80e701f6 0x171c2e483f5049a) (w 0x97c00d809b030e 0x100c450886d013a 0x26c083403d816e 0x185406340e78212))) (q (q (w 0x15ac61f83cd07be 0x1ec472f844b0b2a 0x5cc640849101ce 0x215c04d803d12ee) (w 0x6c131824d002e 0xffc1fa886d04be 0x2742e385c30b92 0xf605b84031142)) (q (w 0xaa445d8db701b1 0x1e3444081a90102 0x32d40d281a70336 0x31e0b888a10f62) (w 0x11146db80d51d49 0x64c6788c8311aa 0x228404e85c307ea 0x5c40cd80b70806)))) (q (q (q (w 0x36601e87f110da 0x190c14288f71da9 0x1e340608e430552 0x6bc0d684851102) (w 0x5c0cd80d91176 0x50c0b883ff049a 0x171c01e87f1018e 0x2dc20185c90b86)) (q (w 0x274131825f0036 0x4b44bb401790da 0x20400b40b78266 0x1fc40b880b70336) (w 0x21b404e8263007a 0xbe45ff8a3a802f 0xf602880170df6 0x21ac4308001127d))) (q (q (w 0x21643de886300a2 0x6940d68351001e 0x21a404688590eee 0x2b3401e885d01ea) (w 0x1f402884b10036 0x2044e38ce10636 0x219c4ed879a807b 0x1ddc10c81a5013b)) (q (w 0xe2c14e82b70532 0x21042fd88590c4e 0x1f43de8001167e 0x14443584b110c6) (w 0x2de00786c710ba 0x2dc6fb81a70139 0x2cfc420805110d6 0x219a04ec6c710ba))))) (q (q (q (q (w 0x1ddc42c84450a9a 0x6bc106855d17fe 0x2184298857b035a 0x1444358017013a) (w 0x257a04ecb3f138e 0x17645fb834503a2 0xf42fd809d10d2 0x5c4e38ce10636)) (q (w 0x36a44fa403d8102 0x22c3bb82c919ce 0xd144af840310ba 0x5c2ec8bf717f6) (w 0x2762fd80510102 0xe9428583df0995 0x8ec24880df0cf6 0xb046aa82990ffa))) (q (q (w 0x2cf403e8d2d00fe 0x5c6d283450bf6 0xa642c284ca816f 0x106c3cd829d0332) (w 0x1c2428a886113b6 0x1ddc05b867b0a4e 0x172c201885d0116 0x210459e85fb0102)) (q (w 0x5c6d28345069e 0x21ac5fd88670b26 0x1f6c04e886900a2 0x3bdc43040b7807a) (w 0x37c23880c78a4e 0xac42e83a30a42 0x170c111812b196e 0x1f400b82970532)))) (q (q (q (w 0x21ac43385930bf6 0x1d4206cc5d500a2 0xb146b088590c4e 0x14443580d9053a) (w 0x10da06cc5d510ce 0x39e20184430986 0x170c63e8cff018d 0xb046aa82970ffa)) (q (w 0x2174045877701b2 0x1fc05b85d501ce 0xd144338d2d0b26 0xd3c6d28bfb167a) (w 0x1444358081002e 0x27443485fb00fa 0x5da04ec03d0fb6 0x165205bc52118fa))) (q (q (w 0x2a9451d40c78a2a 0x6c79d84030d5a 0xf404e80d98102 0xefc04d86fe813b) (w 0x141427a84cf059e 0x320402b86751ba6 0x6c2e385bb0616 0x5c6d28683018e)) (q (w 0x100c1ff809d007a 0x1bfc656835e818f 0xdda07ac0811012 0x19ec26585c30a36) (w 0x181a07dc017077e 0x23a43a686091282 0x2274717859313d6 0x1f92083ca331136)))))) (q (q (q (q (q (w 0x164c59b8b951b46 0x26c3f587ed0fde 0x2042ea85d9020e 0x24c400d867b19da) (w 0x1fc1d38039005a 0x3ec2528d730996 0xffc1fa80810962 0x28ec69586430c96)) (q (w 0x320407a801717f6 0x100c0638681013a 0xe3c0e4402d807a 0xec505821f046e) (w 0x3ec559867881f7 0xd1c1b941078102 0x35cc2e1810702ca 0x66425f84bb0cf6))) (q (q (w 0x320407a802d0b42 0x100c1ff803d0102 0x31c3408d2b0c96 0x5c04e8bfb1476) (w 0x20463a80fa805b 0xb440eb88e28253 0x20467680df0392 0x594111414380fe)) (q (w 0x50c00d81659262 0x66428583ef0252 0x100c01e80810996 0xe9429885190c96) (w 0x34ac016853d0a2a 0x2fec51d80c70d02 0x4a61ff8017013a 0xdd20c9c69d1c5d)))) (q (q (q (w 0x6f416d815313de 0x6c676814301be 0xf7c1f1895b02ca 0x4a425f83bf07ca) (w 0x14f41d2853500fe 0x34ac01685190a62 0x28ec06386810c96 0xf4040801717f6)) (q (w 0xb620183ff013a 0x24c46568df5114d 0x142c08340c78bf6 0x41e32585a10332) (w 0x40c238815301f5 0x37c08384cb091a 0x8dc1788ba704fa 0x192c505821f03da))) (q (q (w 0x28ec58985cb0d06 0xf40958ced002e 0xb453380c70036 0xac01c8081013a) (w 0x41e23b81c881f7 0xea07dcbfb01f5 0x16345e68bf70492 0x1562094c6470792)) (q (w 0x15620b2c4c3077e 0x11c0d9c141091a 0x2c4c34181650076 0x5c07d81291476) (w 0x6c01e812b19da 0x2740168a67018e 0x34ec0a140fb8102 0x11c1f984850a0a))))) (q (q (q (q (w 0x253c663839f077e 0x1a045cf81b319da 0x6c01e812b01f6 0x1b140408a67018e) (w 0x3ee00b809d005a 0x26c40485f919a9 0x6c07d81df0dfe 0x2740168a67018e)) (q (w 0x8f2016c081007a 0x24c41af409d94ce 0x20437f81d91012 0x2742018ddb018f) (w 0x5c4542409d805a 0xb404e812d01f7 0x4a6273818a813b 0x1f6c3cd852710c2))) (q (q (w 0x47428f80e91082 0x1244077812f025a 0x5c028886b0ffa 0x4be2e3837a81df) (w 0x202478c8ca514ce 0x4ba0b2c5f90136 0x4be0b98a6701e2 0x59409780fb0dfd)) (q (w 0x3bc04e85fb0036 0x2f5418a409d805a 0x3a5a07dc7eb0402 0x26c5e28e2f17aa) (w 0x1cd434c86eb01f6 0x24240a184450aa6 0x1b1429085270a62 0xddc12682590b8e)))) (q (q (q (w 0x36c40938029020a 0x3a1409980350036 0x27409b8081006e 0x5c5cf85f7005a) (w 0x50c2858d5081f7 0x19ec097c5310a2e 0x4dc00382590b7a 0x3a1409380290266)) (q (w 0xd400d8081006e 0x5c5cf802d013a 0x59607d81670d02 0x11c2097c167025d) (w 0x13242ae818b891a 0x4bc18581c90af6 0x3ec0b38165046a 0x1c00b8681173e))) (q (q (w 0x33b40938029026e 0x3a1409980350036 0x204016809d006e 0x1c40a837281f7) (w 0x5c04e802d026e 0x5962ef8540825f 0x4bc28c814b0d05 0x49c0e4412f81f6)) (q (w 0x14c40b3802d0266 0x1fba0d9c017013a 0x1f843f6879113b6 0x111423c8bc50166) (w 0x2c40d9870b0286 0x14e41d285171212 0x41400b85270a62 0x36c40938029000e))))))) (q (q (q (q (q (q (w 0xd400d8ced026e 0x27401b8e850266 0x55407d8081005a 0xa6097825902ce) (w 0x19ec34184c71775 0xb400b812f0052 0x11c42ae402981f6 0x1a0c2e18a7c8163)) (q (w 0xa407d802d06ee 0x3ec41e8bdc8167 0x2cc00b80290746 0x1a3c17486a68053) (w 0x4a2059c00f1bf2 0x2c207dc00f1dfe 0x3ec43085310af6 0x5043bb83d10166))) (q (q (w 0xe8c56c808b0122 0x1f6c3cd885d0f7a 0x218c03e8cb71082 0xa4028886b0ff6) (w 0x4cc01b81271d0a 0xb404e8013026e 0x169a014c081002e 0x14c42bd855d0316)) (q (w 0x52c6d2402d8016 0x102406c85fb04c2 0x3d7c0b140378052 0x1c24420833d10c2) (w 0x252c082879b0a4e 0x5bc01e812317e6 0x204028886b006e 0xa601489bf0052)))) (q (q (q (w 0x192c7008ccb1581 0x5c11a85e104f6 0x105a01bc25902ea 0x1b8c56e403d83d6) (w 0x2c620e83ce813b 0x2102059c34b01f9 0x13ec4e440d9976a 0x6145a340fb823a)) (q (w 0x1eb43cb809c81fb 0x178462c409d90a6 0xd2c0048c3704b2 0x28b445b412795d6) (w 0x19f2097c5270a62 0xbcc69741438b86 0x365c1e4821b17fe 0x21a41d28c8117ea))) (q (q (w 0x52e32584b111aa 0x1a840b1c9bf10d1 0x5541fa87b6830b 0x156c2ac83a70fda) (w 0x2a7c57184d1138e 0x7220c5c89d0c96 0x31a454781b38486 0x134c45b81431906)) (q (w 0x2d141cf84f11ba6 0xfd41ff81410cc6 0x7bc44e80110c96 0x23e401488d5030a) (w 0x50e43482eb02c6 0x50c29081271c0d 0x62c246816311f2 0x61446a88690052))))) (q (q (q (q (w 0x6cc54c412783de 0x13dc7bb87351e16 0xe9445b8b45073e 0x192c29385310a7a) (w 0x97400d801110fa 0x52c1e58bfe8287 0x50c09385f7179a 0x23540c2864b03de)) (q (w 0x21a40b188f90052 0x52401b8376824f 0x49c10783170a9e 0x192c17788f905d6) (w 0x41a01bc86902c6 0x23fc144824d02ca 0x133c4e3857b0fda 0x7bc01c80310286))) (q (q (w 0x97400d80290022 0xcb40fc88d5174e 0x614434864b006e 0x7640b981448073) (w 0x97401b832d0072 0x192c0c2886902c6 0x4241c6403783de 0x41e0b988688073)) (q (w 0x23542928065188d 0x3e443482ef05da 0x41c5f44065820e 0x21a093c0f910d2) (w 0x41c0058007017a 0x49e07c8af5024e 0x50e043850115b5 0x2ac4e34145890e)))) (q (q (q (w 0x5260838d008157 0x118405581450fd9 0x22ac24780f3020e 0x49c0a488530922) (w 0x2ae0838a1b10d2 0x1343d683370139 0x1a0c72e865f0f12 0xc074887d116e)) (q (w 0x171c03c863f0c7a 0x149412c85270956 0x2ac44e810714ea 0x329407582e510a6) (w 0x19407c80070016 0xfd4455801b05da 0x1c0058e270a4a 0x136083837701f2))) (q (q (w 0x2a84255864314f1 0x2c6528c810ad6 0x13203cc0f9000e 0x2ac032807918ea) (w 0x21a40838375020e 0x19619b836a809b 0x1a2203cc11d0999 0x3c346409d801e)) (q (w 0x3ae007868e8157 0x1b4a079c00f0d9d 0x3c4db40f9801e 0x4760078704820f) (w 0x7f2093c00f0d09 0x3c2cc4145801e 0x52e0078df88293 0x14ba0b1c00f1ca1)))))) (q (q (q (q (q (w 0x3c77f4185801e 0x56e007815a8317 0xe62010c00f0041 0x3c08041b3801e) (w 0x75e00784488203 0xaca0fdc00f1495 0x3c1b441fd801e 0x600780008407)) (q (w 0x2e202cc00f00b1 0x4468f400f801e 0x83632385648173 0x15ea10cc64317ed) (w 0x17ec01e421b8d5e 0x88626d8f84807b 0x308a111c6811841 0x3d745a342378c92))) (q (q (w 0x28ec31c423b822e 0x101429081f7047b 0x31b422289708493 0x92466b41438286) (w 0x1f6a124c4050016 0x9e6124817502de 0x2db42938bc510c1 0x45c11d84871252)) (q (w 0x110c1d3817502aa 0x5413c843f088a 0x173c15881ef154a 0x924035840500e2) (w 0x5d4420823d0bfa 0x3352035c1ef0492 0x1ac0ef806b1cfa 0x234641407198fa)))) (q (q (q (w 0x22bc7ba80cc847b 0x22bc3d8810d0493 0x9ee04683a884f3 0x1cac2aa805108c9) (w 0x1da13ec5490ed2 0x16fc21289771a0a 0x31e40b88f8f17fa 0x152421683f510da)) (q (w 0x9ec00d819d075a 0x114c13c81a71102 0x2e445154077915e 0x1cac2a98527138e) (w 0x1c543b4827d1332 0x22bc1d6845300ee 0x154c29b8dac80ef 0x25dc3b4827d0e56))) (q (q (w 0x65c05780b51cd6 0x9ec00d80770102 0x22bc22981a71102 0x45c0be407784f2) (w 0x1de45780770fe2 0x15542fd8afb08c9 0x1da4101872b0036 0x1fc46398e6b0e36)) (q (w 0x3242a488231192 0x4444088af08a6 0x772057c07710ae 0xd5c1938e0d13f6) (w 0x11944e3831d0c8a 0x1cac22785550f62 0x3262a488af0ed2 0x3247358081138d))))) (q (q (q (q (w 0x1dc42b88af08a6 0x41443680c9815e 0x1194064805082fb 0x5f412480cd0242) (w 0x22bc03b8857015e 0x3e43a140778a92 0x32619c8bc6815f 0x57a066c0a50be9)) (q (w 0x486003802f046e 0x21b40bec7091791 0x5b2090c121032f 0x5ac3f8416d842a) (w 0x187c1bb8a3b02aa 0x2d469480090e76 0x294008816d0882 0x854090825f0526))) (q (q (w 0x24e430f40b58bf6 0x2d46558a251476 0x97c149816d0882 0x4401780a50242) (w 0x21b2052c2150bf6 0x2d610a80a51262 0x3e1c33d85d902bd 0x8540528931016a)) (q (w 0x85405289310e12 0x12d470f8550814b 0x1bc437b871d12d2 0x12dc00c8058816b) (w 0x1a5c391814d01c2 0x4245b486e90d62 0x227c19e87a08033 0x386093868a80b3)))) (q (q (q (w 0x4861f3840300e1 0x278a0a6c4510e95 0x2c220b5c3ad09b6 0x984776416d89b2) (w 0x4f418383b0833b 0x8b6096822c842b 0x32a211bc98b0715 0xe2c6d982fb07b2)) (q (w 0x926378872b0712 0x1e6a12fc6671955 0x9864358f5f18be 0x4f213cc2810f49) (w 0x502050c5450142 0x8fc2f3427b877a 0x10fa11fc2990536 0x31c400d427d88c2))) (q (q (w 0xa56164801a8503 0x14c337824506cd 0x27438783f880a7 0x124409684cc813b) (w 0xa5e15e801a848b 0x1caa12bc17504ad 0xa6656e8c35149e 0x64353800f15e1)) (q (w 0x218c0e68129067a 0x217442087db0ff6 0x7443a400f90c2 0x7622289788033) (w 0x2eba094c0fd0035 0x32425a429b8d36 0x326480896f1332 0x1ad2159c05d0035))))))))) (q (q (q (q (q (q (q (q (w 0xae401e42bd8136 0x229c00d403d8022 0x10e47680428573 0x3f2160cb5312a1) (w 0x13438140438086 0x7540e9828881fb 0x8fe11f8caa8587 0xb1634f8a2d113d)) (q (w 0x5b6229816d1cd9 0x8fa16bcf8318d9 0x47210bc21704be 0x23ac736423f89c2) (w 0x7da12fc6f10eee 0x4f45e48c09043a 0x4fe0ec813e843b 0x76615b845b1291))) (q (q (w 0xb6e269813d1321 0x2c2a16ec5c913d1 0xf0c0a342e38102 0x134c1714147827a) (w 0x2862fe813d0142 0x92622882490c19 0x182210bc5ff042d 0x3ce2171c5610ac6)) (q (w 0x2174430877708a6 0x3d1a174c86d0bb2 0xc3406c42f39512 0x1bdc4b482e881b3) (w 0x21ac420886d0e82 0x176417940d981b2 0x36606c886d05fb 0x19240bf81011f65)))) (q (q (q (w 0x21a407f807d0f7a 0x20d2185c8630ff6 0x637b800112d2 0x1f43de830b139e) (w 0x2184228886b10c6 0x2185c86910ba 0x25c7c0400188a2 0x1a7c0c281270e6a)) (q (w 0x49e0bf815902ae 0x2f1458b84e30315 0xfdc271823e8317 0x61404887711616) (w 0x31ac34581270316 0xe2c1bf837d056a 0x1ef400080919d62 0xc2c420862700fa))) (q (q (w 0x114443587fb10c6 0x364434885d10c2 0x6c16e82c081b3 0x49e2fb80810136) (w 0x33e20c5c74d0491 0x81401083f50e36 0x218c0c38f3b0556 0x36211fc4510ff6)) (q (w 0xe9409042499f16 0x45c06442dd87fa 0x28b439688410617 0x149c0fb885f09b2) (w 0x1f405b43178806 0x100c0c38317063b 0x924435886100d6 0x28206cc85901b2))))) (q (q (q (q (w 0x13e4245844502aa 0x100c09e83c312fa 0x14840aa80fe8143 0x65c06c42498e12) (w 0x92612480d8862f 0x11143cd84c10ab9 0x1c6c392842f1132 0x6c24382ab03f6)) (q (w 0x3fc0aa8da50a3e 0x217443481270e12 0x2ca432488630ff6 0x2fec42f831710d6) (w 0x3fe12483f501b2 0x21b43a082fd04bd 0x217c42e8841022e 0x49e07f8bfb10d6))) (q (q (w 0x14342048b6f0abd 0xe8c290851f093e 0x86c2ae86470bee 0x175457c87768493) (w 0x5540c38733005a 0x5dc28d8aac805b 0x604124802d016e 0x191c0c385f70436)) (q (w 0x21a4420870910da 0x3fc09380d910ba 0x7345c186a6805b 0x6fc6c0879b1762) (w 0x3ccc3bb886d022e 0x210431381170e12 0xb442f885d10d2 0x36407f812710d6)))) (q (q (q (w 0x3fe386822a805b 0x14c43488c5315bd 0x16b42bc8c66824f 0xb4201806b063a) (w 0x21640c380d90bee 0xee4233843a805b 0x28b416288d281b3 0x6062ff82c082ef)) (q (w 0x8ae2b085631631 0x642124c5ff0035 0xa0c40d41138226 0x6fc3d641d383a6) (w 0x97e00d82ab1532 0x264404584531905 0x3694066864b0eee 0x218442080f70f66))) (q (q (w 0x172c1fa885d10d6 0x28ec2ec86fb0bde 0x22c76640cd805a 0x1da433982c90eee) (w 0x21ac43087410de2 0xfd437d80cd10ba 0x28ec2f785d90b96 0x28ec51a40cd805a)) (q (w 0x33606685f3005a 0xb06033864b0841 0x1b8411f81f90445 0x1c0928f3b0556) (w 0x61c0af80f70036 0x1b643cd85931476 0x21a4433885d08a2 0x210431380908447)))))) (q (q (q (q (q (w 0x1f43de80010446 0x218c435885d08a2 0xb406688690ff6 0x1ddc15b80b08123) (w 0x149c29a82b1015a 0x1f40f780b70c4e 0x1ab403584030b96 0x28ec43480910bf2)) (q (w 0x218401680cd030e 0x1de03b878c8123 0x54a048c09110d9 0x9c420940ad8982) (w 0xd041c28d610c1a 0x1052058c593067e 0xec409340cd8baa 0x36c2e18f4e824f))) (q (q (w 0x17424c8841016e 0x150c3b0801b0bf6 0x1f451d83511e6a 0x164c0c38b3d024e) (w 0x18b433d886710d2 0x17643687090cf2 0x1d5c0bd86a9019d 0xadc6778af90116)) (q (w 0x1740df877708aa 0x1ef4384867b0baa 0x2cf4093885d00fa 0x219c434859310da) (w 0x19d4066855c80bb 0x37c432d862d09a6 0x1bcc37a890113fa 0x33ba066c593070e)))) (q (q (q (w 0x97c3bb82030eae 0xd0c0af81bf0036 0x174066862706a2 0x217402088690b26) (w 0x218c3fd8b3d024e 0x21ac433870910da 0x17642c8091005a 0x3da048c1fb0e35)) (q (w 0x36bc41a40cd826e 0x36e22d852c819f 0x22d43d581bf0f0d 0x5ee164867282bf) (w 0x20d429384450241 0x272090c5f9145a 0x39ac219840b00c2 0x276040808680c3))) (q (q (w 0x6360c68155117d 0x82111c6330281 0xe2a11fc6990586 0x7cc42e4271856a) (w 0x9c619a827083e7 0x64204bc0970225 0x1da439a86c11742 0xeac07941138e56)) (q (w 0xfe438b870f0862 0x3ce0c88c390d7a 0x19ca158c05100b9 0x996528826504ea) (w 0x9d624684ed1675 0xad62ec84731d4d 0xb162ec8b13148d 0x22c164c1c30eed))))) (q (q (q (q (w 0x1e6c0e6833d19ee 0x217c435885d0382 0x144008884117f6 0x11d218bc8610117) (w 0xe9c1de8e4b074a 0x133c246827a863b 0x2cf40cc827b899a 0x42442f86470f36)) (q (w 0x1dda18fc105022e 0x5b4007879b037a 0x446fb885f1322 0x9ea007c86b030e) (w 0xbf43bb416d8c8e 0x9ee43681f308a6 0xfd408387c5016d 0x10bc293852b0a52))) (q (q (w 0x1cac58e827b0aa6 0x3cec35e88eb0e2e 0x1ef4007801b1db6 0xc7c431886b00fa) (w 0x21740458187062e 0x3e008884100a2 0x25ca045c1df027d 0x7dc05b841903d6)) (q (w 0x2b6c1d885b90916 0x83467184a10806 0x1ac118808b0062 0x191c09e83c30a8a) (w 0x61c082811710be 0x86c430408b801e 0xc1a083c13d10da 0x41c2a483b10142)))) (q (q (q (w 0x49a083c00f027a 0x4fe436886107f6 0x4840c6c91b0319 0x7ae43589910806) (w 0x4fe083813f001d 0x217c09f854903d5 0x144007808b020e 0x632007c0111082)) (q (w 0x22e201812109b2 0x2eda083cdd1113d 0x244457886bb0c4a 0x4fe19e811718da) (w 0x24a20c6c19902d9 0x39404c83b11716 0x26620184a10e1a 0x3692072c1170115))) (q (q (w 0x7ae00889bb0c9a 0x50e24385270285 0x1ff41d883b71a31 0x2dc3638b15074a) (w 0x1f443687670806 0x217c05bc5fb1476 0x3c0c38105022e 0x3ba0fbc0111082)) (q (w 0x22c42f80b70d8e 0x21ac0c38a3b0ece 0x3c43081f700a2 0x7b41ed8d9e816f) (w 0xd644188103037a 0x130c0a087fd0096 0x369425d8491091a 0xa424c814d173e))))))) (q (q (q (q (q (q (w 0xf451d807d10da 0x2dc42e89db0f36 0x219c028886b10d2 0x217c0828861001e) (w 0xf60088841022e 0xfd44fe8ba50b95 0xa40c88c390d7a 0x4451d8da50c9a)) (q (w 0x2dc42e85fb10c2 0x21ac00788670b26 0x2dc0f9803d00a2 0x287201ec86910c2) (w 0x1ab40f986e1037a 0x164c4308a3b0052 0x804028886b10d2 0x3c433803d0036))) (q (q (w 0x4243cd811710be 0x1ab2025c0111082 0x18c07940ef9476 0x1ad461c8497081a) (w 0x7cc79d8e49123a 0x61c02580ef10ba 0x804434886110c6 0x44420803d0036)) (q (w 0x3ba01ec00f10ce 0xb12025c00f016e 0x21b437d82c7037a 0x2de2f780511476) (w 0xfd475384451905 0x257c7af82c70052 0x21b405b86fb03d6 0x17bc02888611476)))) (q (q (q (w 0xf4007804b10ba 0x44420824f007b 0x21b459e81268097 0x39b416440b7807a) (w 0x1e6c19e8bc30d76 0x44420803d0382 0x2174025805110d6 0x1444358593016e)) (q (w 0x12e007886710d2 0x111442e80290bc9 0x157409381eb094a 0x2cf437d824105f2) (w 0x3c51d886d0e12 0x1f6c028804b007a 0x17645ef8ada801f 0x82a01ec3fd05ba))) (q (q (w 0x114434f83ad0456 0x335a025c4d709aa 0x2de005816f0812 0x3d7a03cc49100f1) (w 0x176a077c5dd107a 0x195c433862117f6 0xcf438e89011a6a 0x144435872b0e5a)) (q (w 0x1e6c3bb80ef128a 0x2ec07340ef90d2 0x17e451d864d0d5a 0x69c2fc80ee81cf) (w 0x3ce430800f0356 0x3bc4ed85f710cd 0x2174434886b0f36 0x6ac0d380f300a2))))) (q (q (q (q (w 0x20c50f40ef801e 0x1663d08059021a 0x982077c0ef10c1 0x2f246b285270c5a) (w 0x3c07781a71376 0x6a077c86110da 0x77c2c440f39c26 0x49e13f821e8207)) (q (w 0x6a0b7c27f0449 0x9fc06041878bf6 0x2f613f80bc8183 0x6a0d3c2930035) (w 0x9fc16c41eb858e 0x2a6054801a83ef 0x6a05dc0bb0035 0x9fc16f420b851a))) (q (q (w 0x87e13f88e4841b 0x2822112c27f13e5 0x9fc3af422b84fe 0x93e656801a8463) (w 0x6a130cd090035 0x3a6400d427b9c62 0xa4e13f8f36851b 0x1d62163c27f159d)) (q (w 0x9fc37d42c984fe 0xb7613f86ac85b3 0x11ba16fc7070035 0x9fc132430784fe) (w 0x27e04f801a84cb 0x6a18bca8b0035 0x2c8400d431f9d16 0xc9e5f4801a864b)))) (q (q (q (w 0x6a12ec25d0035 0x94c00d432b931e 0xcb63a4801a84a7 0x6a0a8c1510035) (w 0x9fc1eb433b8cb2 0xd06283801a867b 0x6a1a2c61f0035 0x37dc00d4035806a)) (q (w 0xd2e3df801a868f 0x6a1a6c27f1039 0x1ae400d434f8f66 0x1ee03d801a86b3) (w 0x6a1afcb850035 0x29400d419d833a 0x10e021801a814b 0x6a160c2c10035))) (q (q (w 0x9fc12f417b82f6 0x85e10b801a84bf 0x6a0c0c1810035 0x88c336401b8412) (w 0x3bc42042098b52 0x3e00781af0022 0x176007805d0fb5 0x28ec07382dd1f65)) (q (w 0x3be1d389ea81cf 0x39e02e830d01cd 0x1dda111c00f10b1 0x276c06d879b034a) (w 0x219c434885d0b26 0x174111833910c2 0xf206dc86b01ce 0x3b32073c0db0bde)))))) (q (q (q (q (q (w 0x1bc43bb87690052 0x21ac42e874102f6 0x17bc4af83f510c2 0x28ec16c831f0c9a) (w 0x36c0738223061a 0xe9c38e8b2e81b7 0x6d4742872b0ab2 0x39e26c84030242)) (q (w 0x20d20bdc0810e89 0x21b200ec4d9003a 0x11146bc40db81b6 0x1ddc2c982b70d2a) (w 0x2ec0d6886710d2 0x88c19c80db00ba 0x1ddc2c9825a84ff 0x96e433886910ba))) (q (q (w 0x88c19c827f035a 0x11ea02ec0db00ba 0x21a42c9893f0df2 0x219c11183390402) (w 0x21b406d804100ba 0x1c202ec05110d6 0x36e20182ff173a 0x50a13fc4870a39)) (q (w 0x21c50d85210102 0x121c11d41438806 0x30cc13a81408477 0x339213ac6430a0a) (w 0x257c27a83f51f4a 0xb662f78be50bb2 0x2ec04383410635 0x174007802d0fb6)))) (q (q (q (w 0x41429382988177 0x36543cd80150a3e 0x6941168ccf062e 0x27c192824f0636) (w 0xa7415b87770152 0x1f43de80010716 0x189c434885d0fb6 0x218c430886b10b2)) (q (w 0x2ec007802d0bee 0x1f6a05dc30d00ba 0xade02e800f005a 0xa6a16ec34700b9) (w 0x1e6c13981cd021a 0x189c43687090352 0x5405d800f10d6 0x2ee15b830d05ba))) (q (q (w 0xa6e00a896b0039 0xc342ec874117f6 0x2164313886d0bee 0x174186886110d6) (w 0x2ea15bc0bb001e 0x2ee43682b70082 0x100c2aa8f310029 0x442e82db0242)) (q (w 0x25a4435886310c2 0x43406442b78dee 0x2fec00a827305b7 0x1ef415b81a90f36) (w 0x21a449f807d0de6 0xc3443588590c4e 0x17401680bb0fb6 0x100c66b402d801e))))) (q (q (q (q (w 0x100c1d880fe8177 0xba207fc1471652 0x87437b896905fa 0xa6c435805d0e82) (w 0x218443685d90e82 0x17dc186886b0c4e 0x88c016800f00ba 0x9cc0be802c84e7)) (q (w 0x264c189402d90da 0x143c104866e82fb 0x2f3402e42098c82 0xac43ed402d805a) (w 0x1754147400f801e 0x9ce1d384ce80bb 0x210214dc4fb0279 0xac60f7802d805a))) (q (q (w 0x104210fc445043d 0xade45b88b51b2a 0xe940da80d90179 0x17e4035840300e2) (w 0xa1c32e843080d7 0x2f61a382c080e3 0xc6c10b8c2702f5 0x19240c08b731026)) (q (w 0x7cc05b80d110ce 0x21ac4c8885d069e 0xb405e885f0562 0x21840288869001e) (w 0x24fc3288db2817b 0x3c2c00087350eae 0xa443181f30f7a 0xaac435807d10ba)))) (q (q (q (w 0x192c15880bd0446 0x144016800f026a 0x36678582be80fb 0x219a09ac2b110b9) (w 0x217c435899101a2 0x31e20bdc07d026a 0x1ff40c0c1a50182 0xfc41a882b1016e)) (q (w 0x5ec5b981351322 0x1f401680bd001e 0x218443480510446 0x96c0d4835080fb) (w 0x2f6158807d10d6 0x2f403e81ad001d 0x146028800f0446 0x1460288f870059))) (q (q (w 0x1f8467684e90edd 0x39345b887e480fb 0x4d62c88c9a817b 0x27c76c8aaf03b5) (w 0x3aec0168af70502 0x38dc14a800f0152 0x7440cd409f80a2 0x674162820b1db2)) (q (w 0xac42ec895f14a2 0x3e0288e37001e 0x21b2054c0f71021 0x27c0168a3b001e) (w 0x144132886c801f 0x312a007c00f1476 0x2ecc016409f81f2 0x3e028800f0be2)))))))) (q (q (q (q (q (w 0x3e007819700a1 0xb6292823119ad 0x3a028c07711a1 0xd1407980778e9e) (w 0x3e60078ebd1476 0x2e2426980b90371 0x1834274854b0e9a 0x6543bc8081053a)) (q (w 0xa344cf81a710e2 0x164c033834f04f6 0x1f7443f887510f6 0x61c07c801104ba) (w 0x7f205cc00f1d7a 0x95430386310c5e 0x1bd448089fd1be2 0x22541b185930de6))) (q (q (w 0x227444f8807112e 0x28ec19585d51d66 0xa467c417b801e 0x1d341d68769002a) (w 0x65e2c98b19166e 0x5414e802911f9 0xddc021815504c2 0x61c42987ed0c9e)) (q (w 0x67600783831d7a 0x10bc6f8862f03ad 0x23ac3b489010366 0x5437886f30052) (w 0x1f1c4d9804306c6 0x212c3f288b1101e 0x10e0078383032e 0x1d5c45686c10251)))) (q (q (q (w 0xa740a6860b0052 0x22e4130851b08a2 0x10c42a83770fde 0x100c0ce818702f6) (w 0xcac2ea80f307ea 0x2e475e8a3b18d2 0x41b14043801e 0x226c45a87cb0672)) (q (w 0x10c42888cf117a 0x3cc6348403033a 0x3c05c8ebd1476 0x3c159825c8087) (w 0x226c228880a8173 0x20414e80b9116a 0x267c0d383f50806 0xcac03d80f30baa))) (q (q (w 0x97475e81871476 0xae2021c00f0086 0x2e600784031476 0x10e021801b01f1) (w 0x3a094c523001d 0xbb4007417b85d6 0x67612c800e832f 0x3a0d3c263001d)) (q (w 0x5d400741b39d7a 0x5ce0b9800e82eb 0x3a0b3c167001d 0xdbc007417182e2) (w 0x7461b9800e8373 0x3a0ebc377001d 0xdd400741f386f2 0x82e177800e83fb))))) (q (q (q (q (w 0x3a10bcbf5001d 0x2f2c00742239802 0x96e53a800e84b3 0x3a12ecd43001d) (w 0x340c007426386e2 0x9ee4cf800e84cb 0x3a140cc69001d 0x34c4007428d942e)) (q (w 0xace2c0800e8563 0x3a15fc58b001d 0x316c00742c19bb6 0x986130800e858b) (w 0x3a16ece69001d 0xc1c00742c98592 0xbae200800e85d3 0x3a176ce27001d))) (q (q (w 0xc8c00742ef988e 0xbfe193800e85fb 0x3a183cf8f001d 0xcac007405780ae) (w 0x94e129800e862f 0x3a18dcc2b001d 0x315c007431f9902 0xc96512800e8647)) (q (w 0x3a09dc13b001d 0x57400743278676 0xae615c800e82bb 0x3a195ccf5001d) (w 0x27dc00741a38346 0x8d611a800e8677 0x3a1a0c435001d 0xc0074035806a)))) (w 0x7 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,97020761645101568966123549),(1,16980295873),(4,98967590600839),(6,1139547611097301070),(7,186),(8,1581239),(10,14362787926),(11,2064599),(12,74961665822243225328615488),(13,16711606318),(14,7140004939524117217784047698714680),(15,86743637538542289527496718),(16,1072086299564922611997169934350),(17,9335174015815440072885),(18,1121523313090437255),(20,1761295),(22,74357424372454983852048431),(26,10134544430),(27,131955825238128),(28,23878683261842329021177881),(30,139104396099791),(31,609136020496080757305138954390),(32,16980517089),(33,1080990369439793198),(37,7464798344880946989632405809848399),(38,16107331696),(40,9298194958721317871695),(41,616568496471883907630749524102),(43,139104060088490),(44,562208948899739891632966866540585575628855),(45,11143175519600959127590),(46,61149295034321960945753504327458455586),(48,55497358127634859519078475643517779974),(50,11806208971389616201745),(51,9150666050926625734753),(53,9335092946621013475375),(55,14161666199),(56,55501394720857166046902814037028233230),(57,1008923976825307200),(59,139101845504170),(60,1108004270018601107),(61,1017916332405219374),(62,4178567610930157226200157911375902),(65,124825907809688310046449686),(66,130857051201611),(67,13892796558),(69,7637497035402818871318),(72,829450052381573473925102583839),(75,1288072927828500487),(76,1135044011470151887),(78,13892796431),(79,2028448957264014182868043046445090),(80,8523364149783419428895),(81,716157013214765191),(82,123707340152878),(84,69521499593425204844478585),(85,1823976541990764550),(86,68009604453651418717520008),(87,1625854446699905096),(88,7464226349789276661827273373458466),(89,1121499123834781831),(90,11843503302996367433750),(91,14362599563),(92,15436734510),(93,117661636968594),(94,6774879452513997074818643173916719),(96,7600707155339020124207),(97,1112507318345924655),(98,299610809205206495407760662550),(99,62266579504085984605159439),(100,127243907022870158676254742),(101,247723820377620494),(102,8486470648441726771297),(103,871582330806962871306946273334),(104,36574175471427284732928079),(108,40877472922749824564386875861211930638),(109,1135039063466459343),(110,8154402232967904018479),(112,247603725516224686323537100806),(114,7637497035402819067935),(115,9334984824493345349719),(116,139103322128538),(117,1841990940500246534),(118,1121512319182250137),(119,13208765039629923311654),(121,124258371321902),(122,71938687037277818965770255),(123,1035928528602734689),(124,131956831862830),(125,1121531561575129235),(126,131950657454192),(127,132506655137999),(128,2292159902540341516345447108853791),(129,614092617278964055139501031558),(131,9150512885652033036366),(137,874060024643346531521204051982),(140,14564114486),(141,247614305056154502556540813318),(142,1837523629186318408),(144,1585380876408856663),(147,1035927981128998959),(148,139104865312925),(149,968387732895285383),(151,106394807259574079132139607),(154,13577853039093062574127),(156,6715326496793754263686),(157,136901480046743),(158,127008090284239),(159,36573253062142911647522830),(160,14228750536),(161,7637645654190522294303),(162,255045873156951779398740230154),(163,127008694264015),(164,299613227610234533879222730786),(165,15089589791726120427526),(166,7748141471047520346126),(167,1139534414742757527),(168,1040445324785672238),(173,1254504712646430900230),(174,11946680477),(175,1035883995830878224),(176,2398324453952106733582),(177,411077715827796721407849408258558233034758),(178,16980222122),(179,1286299),(180,8855364976076176875535),(181,31133418915283601272807438),(182,1040450275608461462),(183,1035927981061619759),(184,1302683),(185,1269907),(186,1269899),(187,106394622792125094088638551),(188,135804116091050),(189,12282405043),(190,1544765462204956694),(192,62265546463900408489230383),(193,626472924366146531271154008233),(194,14351814606019314769930),(195,1957934),(196,139104932602037),(197,68457675951880885720917222853313921058),(198,1040449725114032278),(201,569514684466311547505743290383),(202,8855365002463449587776),(203,12148170899),(204,119311441690777),(206,1417387),(209,6567549832735775514638),(211,1400971),(216,139103322185881),(217,1400878),(218,13893181582),(220,12013887643),(221,34155954825249060334985233),(227,623984043648969891204080984081),(230,544983387359043609),(232,1458346),(233,11142914320168420458531),(235,1392794),(236,15200662114420499423249),(237,94018043199622),(238,98416089710726),(239,124804368777350),(241,14905419600110310195234),(242,92918531571846),(243,95117554827398),(244,99515601338502),(245,132504104607790),(247,1695927),(249,11946770586),(250,9150449851753615007760),(251,7084346956007787855919),(253,1072086300081508007805330931743),(254,1458330),(257,130869909614858166656557073),(258,589327770461642793920592470030),(259,10847144912192706764806),(260,9335174024611533095065),(261,12282388627),(262,1080969475564634159),(264,31133049944370582357532694),(266,9150625515233592598680),(267,1802379),(268,16712081623),(269,139103322185943),(270,1139543212379791567),(271,911187042372313055878980624431),(272,31133418915283602346598425),(273,14765670539),(274,1035920284480225327),(277,7084382987553854324783),(278,127008022716563),(279,62476170250782487533876831007606669346),(280,9076834028190153465903),(281,106115020251312),(282,12215230634),(283,4464634531777360625712),(284,968361341395017863),(285,7784917850759610228762),(286,29319698112943136233086993),(287,130869909614858717284786190),(288,139104395993289),(289,968376734893351047),(290,1108004270018650259),(291,16624574865262352122691598),(292,16040910894),(295,8781307782705930354734),(296,163830185680906),(297,139104396001326),(298,911198830801286066893874798640),(299,102816619495563),(300,1417370),(301,14765670547),(302,1392799),(303,8855450501034159759384),(304,1071953479747199022),(305,819754099637698706),(306,101717040644242),(308,3033037474736217297269997036726999103628779534),(310,16980541549),(311,1121528813870252208),(312,1441214007528054825),(313,1108004270018576455),(314,76171514199764313826771148),(315,20106642489634080200457628971310571554),(316,118207701319704),(317,11141234734),(318,8781605056019759767694),(319,14765604947),(320,1392797),(321,11142342363015744405542),(325,16712081591),(326,12416622746),(327,61146921975065661993044060364001869858),(328,9335174029561080242357),(329,1080963428250681391),(330,132503030603822),(331,132503030833198),(332,299610809352784955445354897430),(333,1121523315238363289),(336,15168299178),(343,120960843432138),(344,12416622762),(345,100617327837352),(346,1139547611097071761),(347,41210936217157394273984189114324885551),(348,15168258094),(349,6125914172320513170370899967598606),(350,2914797255920890142742),(351,9076626847213393600647),(352,1237139),(353,166029410197518),(354,1654931),(355,74357424232830199049273391),(356,1035946124077326383),(357,136355885244601),(358,1085473625149415595),(359,9335174016365330169934),(363,3209985700643714883598),(364,100954641111851646654734406),(365,127243907022870158676254745),(366,14832722090),(367,1085468126920122414),(368,6789194545579405934697),(369,202317723639856),(372,9076834012794776084527),(373,14765629579),(374,100615649837190),(375,12215287978),(376,100067639189650),(377,1139543212715466897),(379,116010692018355),(380,16980517081),(382,1261614),(383,11946639406),(384,12550660142),(387,14765605023),(388,8154433776309922652310),(389,127243907022870158676254751),(395,15839543342),(396,13892771987),(397,1261707),(398,6774951275102935403015004376915999),(399,14765711507),(400,8855473062466562695215),(401,14094516383),(402,136901547188390),(403,8892154900677513232430),(404,113812004135062),(405,16175087789),(406,1085494515199189038),(409,123617129618052973334986786),(413,6567549840433564999711),(414,76473708761167727529426991),(416,453139555692417297216544383126),(419,15503908910),(420,6752323580377926148246),(421,1040434327991672878),(422,4381532845129687776024823055073327),(428,106113475657758),(429,16980295885),(431,16711999534),(434,609131789255712079714479849502),(435,616568497062287809880083726488),(437,1441187618644942865),(463,1108003719323263111),(465,139102651064474),(466,16980353224),(471,16980517037),(472,14564319436),(473,7932964726946336424000),(474,113811534536858),(480,71939646596776409353732231),(489,1139547610493132953),(490,58035339139938382456430656),(493,1080987069898670224),(496,100953571006960863132860430),(499,13960339591),(501,163834547757066),(502,1585386373430124623),(504,34155733468823776118898735),(515,106394622747099001271402576),(519,130857051963435),(527,114912522731674),(533,76473745650164371560243383),(540,1945617168411000880),(544,1080969475833340048),(550,436896997912944662),(560,116562259992721),(561,123709286916303),(562,1135043460573347929),(568,123709286916241),(569,9335174030111238922385),(571,9076766470348458893447),(573,15938531872421481742374),(575,138553566175248),(576,1008923428546789520),(577,932325396946477086),(578,123709622509772),(581,113812876869786),(586,8301976199303757439023),(589,36574175475925385258328089),(590,4381525416582241217224683948228744),(598,136904298930380),(599,134700644655253),(608,123709622419609),(628,34155991682703462462791694),(634,1139547610761756872),(639,3210102802481504575502),(641,9335174030106943537182),(642,136903762043084),(646,139103322144968),(647,136903761952921),(648,819754099772031030),(649,9076766470348458942617),(671,7600878292668978028559),(679,98968060395688),(683,4169432579004432842799),(684,139102315430088),(685,139102315413658),(691,1139522869333844115),(692,74357424381469331744760014),(695,1085491220020134100),(696,257522661221303457866307723295),(702,9150449851754554531870),(703,1121502422503882887),(715,98967590625448),(718,5030631862445970836595770831593519),(719,931039717331005828323848421448),(721,9335020891779043483802),(729,1117024664621465768),(730,1135039060378001455),(731,1121498023584948377),(735,9298167931629888307354),(747,132505379938449),(755,98967926169768),(756,8855365002462174257199),(758,1135039063399170220),(796,15168299147),(797,8781618569567756492935),(807,9150666030035837517881),(817,9187446939189165613191),(818,108202661276645097285771311),(821,8486430102296889712670),(825,16980517040),(837,14315123789751604543522),(841,6774933944245207009745702155051039),(843,3514655),(844,3547439),(847,1585329197751697487),(850,3481873),(851,4464359791307088150553),(853,16577749191),(858,1734183115005848895502),(859,51512615428902368443526764086327394335),(863,1121530462063755417),(864,3547423),(865,14647165183078376472610),(866,139101778436253),(869,3186987),(878,3481903),(892,3547457),(894,13577312604387052888081),(895,711649014735487006),(896,1035908187906162790),(897,1080944184179867760),(901,1139541563112169659),(904,5030631862445970944704155878948920),(905,103367622153040725921095702),(907,3481935),(908,3514703),(910,3383639),(911,139104396001435),(915,16980516913),(916,1116972981198831736),(920,3023201),(923,13577312604387119996975),(924,299615645461855750389538013198),(925,16980385965),(928,11807055750379109621815),(931,16175128791),(933,7748069404107633582094),(942,1896081971361808440),(945,1445717610041311280),(946,100954604024632839628259342),(948,3383631),(952,2951834876848101343246),(961,139102986526891),(962,9150666047630171045977),(969,56521082343986918194331662),(970,1117025214175822006),(971,8855256894083166822423),(977,9150296712869919252510),(988,1540278906014392339),(996,1117023564908380342),(999,9150404801458388541468),(1020,819735405792378934),(1024,864771402066083904),(1029,34156139261164601313984526),(1034,1139531664219070610),(1042,138550546104488),(1044,1080987069696835665),(1047,9150512907648506642489),(1050,1585333595798167632),(1054,16712057047),(1119,7453178213453494149142),(1139,11142342353119804121105),(1140,3383655),(1141,3383583),(1143,16980582613),(1145,9150621011627119288416),(1146,9150621011629736509529),(1147,2629935),(1148,842273747645841542),(1149,34154552728566677006180377),(1150,2398328957551734112270),(1152,3449209),(1153,36574175471422335386845231),(1154,113643491678320666228826199),(1159,3383599),(1160,3247018815222519611406),(1162,8855364983772758269967),(1163,4464634536726706651192),(1166,34155733468823774910734358),(1168,279803768576640410460558385177),(1178,11142297321521979711530),(1181,3023151),(1183,1441214007528063023),(1191,1108003719860527254),(1193,1771099123350428139534),(1196,121508920557632),(1197,139104396050640),(1199,1139543212849643722),(1200,2398346971950243561486),(1203,139104395853993),(1204,3514721),(1206,2744623),(1207,3449143),(1211,138548264124550),(1212,596759038729620380977033912376),(1217,4169256925423617753102),(1219,8301989711202151415872),(1220,3383607),(1222,26296534905579585715617823),(1226,23878351220449002249248790),(1228,3449175),(1229,2810143),(1237,8855301933373747224606),(1241,9150593972441799458873),(1242,1076461478293586070),(1244,12322933991431280402446),(1254,7932924192900087103622),(1256,12618009843414642122777),(1257,2398346971951317434382),(1259,4169401058206027399182),(1266,58034047809302028981575737),(1269,13208413754460270542886),(1270,2398328957551734079502),(1271,116560246309013),(1272,1771099121151404851214),(1278,3481969),(1279,4169319985712931749905),(1283,72543851175597252340236432),(1287,34154552733074675485499430),(1293,14094557338),(1296,135797739929686),(1297,2398346971951317467150),(1299,1116976274834137143),(1302,1585333595798208599),(1304,13872496542762075086873),(1308,13208332681418425950255),(1309,1884387),(1310,139104597278829),(1311,130857051578507),(1316,611615225895481759578772078736),(1320,139104396001450),(1321,139096073543773),(1324,139104597450972),(1325,12618036865563303231567),(1326,16712130787),(1327,16577749175),(1331,118211057508499),(1334,34154552728568326877552662),(1343,9113659957393749131406),(1345,134704537428114),(1347,16980344941),(1348,1085497268072161425),(1358,1116998270905163831),(1360,74357424376962983069401222),(1361,3449191),(1371,74356022203704008348475417),(1376,15839346858),(1379,824256599686324359),(1387,3579064711052628934726),(1388,16980222106),(1389,13960339654),(1391,16980541665),(1394,6715263390866586460175),(1396,3247018815222519644182),(1398,14094540954),(1400,2066283061724846407694),(1405,16712057015),(1413,3579064711049407315982),(1417,139104194674893),(1418,1139541562776740045),(1422,1585333595798102089),(1425,1107986124989735047),(1426,1085498367649914929),(1428,15101247693),(1432,1108004270019068039),(1436,1135030265761964121),(1440,111225344855148633803726895),(1443,1288077325875011610),(1447,84672194363526),(1448,16174915754),(1454,1080992019110232231),(1457,8855473096552094556231),(1461,7121154843320854896670),(1469,1504311682318065678),(1470,11806425149669825175577),(1475,747778050492341194612722188326),(1476,8486466157489234174016),(1483,2015439),(1487,2072781),(1497,15973802167),(1498,16175128759),(1500,130857052061901),(1503,1121530462130856089),(1505,15532703502796717482006),(1510,2040039),(1513,34155069282441685553725471),(1521,1116992773347090489),(1522,16175087821),(1531,2015473),(1533,1892567),(1539,1504313881341321230),(1544,16712081639),(1563,16980345005),(1564,34155733428288628411514894),(1565,2271889873847502041422045460684834),(1567,1049465170840576134),(1568,106393736979063258691002398),(1570,139104932823221),(1573,122105197422654854925770786),(1577,16443416783),(1590,1288077325875011598),(1596,87421443268750),(1606,136355885244596),(1608,8523224525001234464906),(1612,134702389682322),(1613,13577312604388730609711),(1617,118208171499662),(1618,98416425255046),(1623,8265118731706551206032),(1624,67707557569739948162424879),(1630,16913186955),(1631,130855440588843),(1633,11031603344631304355874),(1639,116009148244110),(1641,824246153117778006),(1643,117661301424274),(1644,6752224487990373728342),(1645,11409399883),(1646,8486511180284925698087),(1647,16980287642),(1653,711647911263723535),(1654,927828394320977935),(1657,15101173914),(1659,3209985700644520189966),(1662,7600923336362504347663),(1670,810742502202261534),(1672,139104865845428),(1673,864790096045736000),(1682,16174997687),(1683,963870386419859479),(1687,1108013067185733798),(1693,16980574381),(1698,968383331963191431),(1707,623997044508981743847139074215),(1708,1121523865061089449),(1712,13577348635934797389872),(1713,111225640025577860217970735),(1714,16980541681),(1715,13577943169909817737264),(1716,1396146123604934675),(1717,139104395796656),(1719,139104932954293),(1724,13960339598),(1734,1117015863091470423),(1738,1117015867252736089),(1739,6752183951195412414550),(1751,8855364996965891448886),(1752,7600878300365559554063),(1753,1585329197751664719),(1755,1135020365459497041),(1759,1135033563759697991),(1761,1135043460975173737),(1767,1116991675178483832),(1770,1080969473349263407),(1774,16980476129),(1776,15973671095),(1777,124806650757288),(1783,932332544376094855),(1798,1107986675684991111),(1802,968387730009702535),(1803,8855148803289835233310),(1805,127007485706375),(1810,9076766459352336089223),(1815,8486430115490425069607),(1817,1121528812259319953),(1819,16175194158),(1821,1116998272919207993),(1823,963870386016215063),(1825,1108004270018519175),(1826,24181431311148993462222862),(1827,9150620988537844391975),(1828,34155733486838173420216342),(1829,12322780866295170981919),(1830,100949106358957323512569887),(1837,1441214007528095791),(1841,2914801762269296582678),(1845,12322888959833724805134),(1849,64986847178256226305892496),(1858,13893157006),(1860,13577312602188029632529),(1865,36574175471427284128694297),(1874,132506990543024),(1875,139104395854000),(1876,279803768724178321057532600345),(1877,1771099123350428106766),(1879,11142189240628413808657),(1881,9150512902143969075257),(1887,3209985700644520189978),(1890,2066283055127776673814),(1891,8855364983771751915550),(1895,106394770402106483938173015),(1898,11807033199947460124720),(1901,1288072927291629590),(1902,10551929466763308425241),(1904,9335174032858675585177),(1912,1040450275608043655),(1914,34156139337732942140547119),(1915,4169450606599229636687),(1917,34155733486838174628380719),(1920,1441187618644992029),(1922,1693419986250825779),(1925,1072130429711229524416036986894),(1928,163836561031211),(1931,8855473083357954695207),(1935,16980517069),(1939,1080962878159519856),(1953,23878351220449002249248793),(1956,39881383643391652943156538081409073288),(1957,1121528814205796521),(1958,510089330454440614311525269518),(1968,16980516957),(1969,8560262142083443318919),(1972,31132754688364718296653846),(1977,74357793392920246273507478),(1978,1135024764042879065),(1980,1771099123350428106769),(1987,1892535),(1988,5132053810958133362695615984181295),(1996,135801967935574),(1997,100949475365906288218857486),(2003,9335137963375833579550),(2008,7084369463005371957271),(2009,2015278)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2520818 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3a1a2c34b001d 0x1e4c00743298652 0xd361a6800e8697 0x3a180c301001d) (w 0x1c2c007434f87aa 0x1ee03d800e86a3 0x3a1b1c8f9001d 0x2cc007407380e6)) (q (w 0xda6533800e8167 0x3a121c243001d 0x31c007436d8d8a 0x3e12b800e818f) (w 0x95e1b6853d0f05 0xc9213fc3f504fd 0x5c326436f9aae 0x10c51d82531f66))) (q (q (w 0x22ec02888a086e3 0xbf4130829500a3 0x20f40d980b904a6 0x10c71b868314ba) (w 0x28ec03d425386e2 0x1ee0d982ff064e 0x98414b82b303a1 0x38dc0d982df00f6)) (q (w 0x1ca2021c2530086 0x12c6d9407b8152 0x10e18080428097 0x1482054c2570501) (w 0xbc2129c5310f06 0x6fc3b742338466 0x63c5a3853e85bf 0x157426081c485ff)))) (q (q (q (w 0x3cc18b85190c22 0xa540f58b5102ce 0x3ce0c381b304c2 0xae013802b04f5) (w 0x10c17e80f301f1 0x23f2079c3011476 0x6c6e781bf13ca 0x200412780bf053a)) (q (w 0x3d40f381e903ca 0x5cc0ba82610dfe 0x10c05281870022 0x55405c81b301e6) (w 0x19141b7401b85fa 0x2963258e248087 0x2e60b981750e01 0x38200dc3010035))) (q (q (w 0x1adc4254097812e 0x3ce19c82d681c3 0x5cc0ba81df0571 0x6c0a882fd0806) (w 0x7740e840f58366 0xbf40ba81730366 0xd4422082ee81f3 0x6cc1a282fd04c2)) (q (w 0x54607c801b0492 0x23ac3958ecf1175 0x1e320c3c35905fe 0x1fc446a88a113fe) (w 0x2ca42f685cf07ea 0xbbc0f88441030e 0xd140a88347002a 0x6c124826101f2))))) (q (q (q (q (w 0x3d40d982fd02aa 0x176402b8de281f3 0x2fc127415194a2 0x3afa05fc01b0492) (w 0x38442b80ad1c76 0x3b3c0e882e50606 0x1aec475896f0e56 0x543f882b105fe)) (q (w 0xd40158009068e 0xa5414b8151017e 0x5d45a8826103d6 0xbf40aa824902e6) (w 0x6c0d980f9065a 0x9245d9400981ea 0x6c1af801b0012 0x170c16240098602))) (q (q (w 0x17e4550401b9a22 0x1c00d883d0c86 0xc17882f701e2 0x28ec06d402b83fa) (w 0x71c3c640358056 0x22bc46a885711a2 0xbc40fe40ad802e 0x3860db80ac817f)) (q (w 0x1fc446882211141 0x132c00a859d0f62 0x151c253839d079a 0x384003825b15da) (w 0xbdc16080ad037a 0xd405681c303fa 0xd605f80090056 0x365469388bf0b39)))) (q (q (q (w 0x2fc0e18369002a 0x17e42e380ad037a 0xd601a802b0012 0x28ec06dc5f901b5) (w 0xb441c740e18056 0x165c07080ad06c2 0xd40158009033a 0x6c178402b83ae)) (q (w 0x13fc421401b83fa 0x5467e8b890fba 0x21d40df879c806b 0x228419c8570815b) (w 0x1fc446888811b86 0x235c45788d510ae 0x24d40c940e1802e 0x3c61558283050a))) (q (q (w 0x2451d80db01c1 0x27aa00dc01b0056 0x2a8c061819904e6 0x45c36d879d002a) (w 0x1ad45c381050212 0x21fc4218cfd0402 0x38600487dd10f6 0x21d41d384510e71)) (q (w 0x6fc0618199099e 0x26543ce8015020a 0x210c1008f430ae2 0x1dc207ac5930012) (w 0x1bf2031c06300be 0x436b815f07d6 0x56c4fe88bd0156 0x8040ff810f00be)))))) (q (q (q (q (q (w 0x27b447e86f51c5e 0x75419c893f1306 0x600482ab02c2 0xbba07cc1bf1129) (w 0x330c02d401b8036 0x3b43ce405b84ce 0x148435a83a50212 0x286c04384030102)) (q (w 0x16dc0c141518012 0x45c3ce815b802a 0x54467e86b50212 0x6c126819d1a26) (w 0x21ec10087dd15b2 0x546004802b1086 0x5432180fb04c5 0x210c08481170f3a))) (q (q (w 0xc5417281f281f7 0x3ec76d86bb12de 0x8040a882a110e2 0x243ee887b1086) (w 0x3ee00d802b1476 0x21c16785090f41 0x5463680810136 0x24fc0a0832f0306)) (q (w 0x243c34b86f119be 0x80449a88fb0dbe 0x54600482ab15b2 0x5841d280ed0f55) (w 0x21c20180810a42 0x56404b41879436 0x254c198837f02ae 0x2f4c3e586971446)))) (q (q (q (w 0x226c12b86df0136 0x205c45e818701e2 0x6742cb822702a2 0xaac00d802b049a) (w 0x25e0eb800901f6 0xed404380810345 0x45405541518012 0xdfc0c181e3002a)) (q (w 0xcbc17d815901c6 0x288c4a98eab0f76 0x211c6d8825717a6 0x674288822702a2) (w 0xaac56c801b049a 0x21343fb800901f6 0x2f204bc1d7012e 0x3a429287e107ea))) (q (q (w 0x60c07680151436 0x2df40a0832f0f22 0x1c643788cdf127e 0x24d468686df121e) (w 0x2b6400d824d033a 0x1f643f580fb0556 0x28e204bc009012e 0x283c378862911d2)) (q (w 0xfaa05ec201127e 0x75a076c26b1986 0x190c4a74097812e 0xf9c0378cd7083e) (w 0x56a07dca1b0806 0xe435a87ad022e 0x3c9c07d889d122a 0x9340d3819d03b6))))) (q (q (q (q (w 0x3c5c42987ed0036 0x13456c802b10fa 0x6e0eb80970012 0x234445081171ed1) (w 0x36c42b85b50fe2 0x25e51d8017115e 0x3ee1738331061d 0xac004801b012d)) (q (w 0x75c16686728037 0x2284719878c8057 0xa843b24097904a 0x1ad435e824d0e2e) (w 0x54608b820118da 0x54404d8089012d 0xb4c2d7861b088a 0x5c45788250c9a))) (q (q (w 0x28ec195802b17ee 0x1764688402b8bde 0x220407988d682af 0x56e0ab8017115e) (w 0x56e0ad80290f29 0x35ac222829d1c89 0x9342cb8f4b07ea 0x1764006895f09ea)) (q (w 0x17bc195800914a2 0x16bc59289f08307 0x22bc412811702a2 0xcac5f28183002e) (w 0x61e00482010bde 0x26c044800d012d 0x804015815b030e 0x28ec1958be50012)))) (q (q (q (w 0xae0c18156801b 0x2442b803d1b62 0x6c2f78a3b17ca 0x226c04d802a8113) (w 0x2400688d1007a 0x362f78a3b17ca 0x343f8850302ad 0x28ec00d832b0112)) (q (w 0x6e12681d6801b 0x19a418981051ee5 0x7b40118505065e 0x16441e9402b8c6a) (w 0x25e64d87ab0113 0x175433885910c11 0x2c442a8d6f0c6a 0x56e197884d0fee))) (q (q (w 0x7f2087c10f1ad1 0x25a0c3cd65060a 0x175411f81610eae 0x240c48d6f10f6) (w 0xea04bc8cd117a 0xefc023810501aa 0x5040ed8eab0526 0x65c12681a7071e)) (q (w 0x7f40eb828d0746 0x11e56c80090006 0xa1412682a10001 0xce449f86f1121e) (w 0x25c467804710f6 0x233400481ed024e 0x26c043889a8327 0x64a0d3c0090102))))))) (q (q (q (q (q (q (w 0x64e3f581a7030e 0x21ec0d3c28d071d 0xa7433988cd0556 0x64e00488d10326) (w 0x398c4f8809d1141 0x2400b88af022e 0x241008187013b 0x6cc0c387f08367)) (q (w 0x133c077887e8367 0x1e7406181991dc2 0x10ea077c00910fa 0x100c1db8205088a) (w 0x5fc08041b78bf2 0x94c12b89b30f9e 0x234c0db81d71d66 0xce401188c5103e))) (q (q (w 0x3bc1c58389065e 0x540c783a30282 0x45c55186970de2 0x1b7c48781050212) (w 0xa1c4f880470db6 0x24100809d15b2 0x20bc28782ce8047 0x21c447d87a1131a)) (q (w 0x21c00a8003113a 0x8c04080290136 0x49c51d809d15b2 0x8e004820103da) (w 0x1fbc182826d1ac1 0x2763f6818903fa 0x35bc1e985d50269 0x260c5be857d0f22)))) (q (q (q (w 0x1bc43a6809d0fba 0x241008287121e 0x3bd43f2409d8fda 0x31142ea85270a62) (w 0x1f7405e857d1ade 0x5400187e10cd6 0x2740408029010e 0x6cc01187ed0fe2)) (q (w 0x28ec00681930012 0x2400d86b48047 0x6e00b88af022e 0x20404d80871141) (w 0x6e33980090036 0x45c12682bd1141 0x5c45781d701b6 0x2b6c2d18014813b))) (q (q (w 0x1e7206dc14308c2 0x21c47548ef70112 0x1754293895901b6 0x246b78c4511de) (w 0x14d406d89588113 0x21d2077c4030a42 0x2a7403181bf032a 0x21c407080f504a2)) (q (w 0x1b54044887f01de 0x21dc15382a30d86 0x2b6417a887d0ffe 0x2414e81a71baa) (w 0x5408b834a80c7 0xe43d6835d0d7e 0x14c445b80db113a 0x804622863511de))))) (q (q (q (q (w 0x18ec0ed40898012 0x36e2fc82a10c72 0xefc01d80d707e5 0x13e402780550e06) (w 0x26543d68105030a 0x50406d889d0072 0x193c07980150746 0x1a2c04485b311a6)) (q (w 0xa7c40d88c1009a 0xbd403182ab054a 0x64c10081ed024e 0xa740d38dd515b2) (w 0x21c2f4403b8012 0x69c01d80810136 0x64c100801b013a 0xa740048a3b001a))) (q (q (w 0x19cc4d5401b8046 0xa7400d87f1034e 0x6e00680090046 0x8e0018029008d) (w 0x38c0ac837f0289 0x254c5118eab0f76 0xa84201824d06da 0x2d04425403b909a)) (q (w 0x35bc62285d50a62 0x36bc6ee884a808f 0x164c6b1860d0baa 0x214c423804710aa) (w 0x274c0ad8982808f 0x8fc3ab80470076 0xee429884d05ea 0x2404080871b61)))) (q (q (q (w 0x8c01d8842808f 0x8e42b81190012 0xa7415581a71085 0x61c42980470046) (w 0x6c42887d910ae 0x340f681271476 0x2040a8400d8012 0x36fc56d8e85088a)) (q (w 0xc5431584b9074e 0x2d1c35d896f1332 0x1fc442b81170402 0x2400b88af11a2) (w 0x6e00681551476 0x100c150812b03b5 0x8e2fc8a3f02e6 0xa7433c82cb071d))) (q (q (w 0x254c01783090996 0x20f40148023078a 0x9342fc81550006 0x5d40b982a103b6) (w 0x23bc1008406808f 0x29c13e82890046 0x375424a86dd0e56 0x63c4a986bd11d6)) (q (w 0x17e4201895f02aa 0x76c1f38445049a 0x240ba81730542 0xe9c11d8558809f) (w 0xa474281b5002a 0xec4023804f0102 0x242fc8b150806 0x23d2027c1551476)))))) (q (q (q (q (q (w 0x1a9c3118a310386 0x812031c1bd0f56 0x1e1c22a89ff07ea 0x226c51080630642) (w 0x12c451d8009119a 0xa40c786bb1202 0x226001883d0d06 0xa74126823303a1)) (q (w 0x19ea04ec2870512 0xbbc59885bd0a2e 0x1a0400181890a0a 0xbbc2ea805681b7) (w 0x254c22a824d0c16 0x391c03183210f0e 0x38bc05c808901b6 0x1c7c04e8f170402))) (q (q (w 0x1af448089fd0dba 0xa45cf818f0d76 0x55451d80090006 0x1732031c04f02e6) (w 0x4198837f00ba 0x24fc72d82ab049a 0x233443d87cb01e2 0x1af436e89fd0012)) (q (w 0x2d8a044c8eb0de2 0x18ac01a84b90556 0x2241008247050e 0x13c0b380090196) (w 0x28ec00d871f00c6 0x1b7435d8999022e 0x55400a8b470d7a 0x43c0b14035801a)))) (q (q (q (w 0x396c155827101f6 0x33f47178897100e 0x25604d8095122a 0x25bc36e86f1006a) (w 0x2d1c35d86bd11d6 0x13c0aa8009002a 0x3400d871f00c6 0xe9c72540359476)) (q (w 0x190c28282cf0992 0x66426540b98012 0xe476287ad020a 0x386004887d0c9e) (w 0x3d4071c4771539 0xaac061887f1002 0x17a472583a701c2 0x174c1fa851b0172))) (q (q (w 0xa1c1448dd5049a 0x1c5c16180890402 0xa40c786bd0dba 0x5540048b13006a) (w 0x13c0ba817302ce 0x3400d871f00c6 0x25c46740359476 0x3c4155800105e2)) (q (w 0x233444d887b0676 0x18c02781730012 0x28ec006801b0e3e 0x91c33285e88003) (w 0x240008201050e 0x6c38f8063009e 0x1aec55181171476 0x5545a386bd0dba))))) (q (q (q (q (w 0x1b743788095001a 0x1aec35e88eb12de 0x13c0aa8009168e 0x3400d871f00c6) (w 0x390c7a440899476 0x97c0cc8045073e 0x21f438180390f5a 0x242f48dd5053a)) (q (w 0x1c7c01582ee8073 0xae51d8b9f0d02 0x27ac07a83a701c5 0xaac400802b10fe) (w 0x93411a807f0072 0xa1c1448dd50bd2 0x2a8c36e80010402 0x63c35d86bd12de))) (q (q (w 0x2e7c04480150052 0x18c38f80350d02 0x59c0b98175009e 0x340aa8a3b0012) (w 0x385c10240018036 0x8c1f38483088a 0x5cc37f85f90806 0x1832011c7ed02ea)) (q (w 0xcbc1c7829d16d6 0x20f2015c59308f6 0x1f8401587ef01b6 0x243c34c874d0046) (w 0x2e7c37f809d0fda 0xa40b981750e3e 0x6c0068a3b0006 0x2400087eb0402)))) (q (q (q (w 0xa0c02d8e5a8047 0x182a015c2ab04e2 0x11142ea89351276 0xa841f385cb049a) (w 0x1f9201ac5f90806 0x247cd81bb05be 0x54321839e8073 0x1e445cf81410072)) (q (w 0x15f419b871911de 0x80414389830dbe 0x1f7415580350fc2 0x3b43b140398012) (w 0xae15582830056 0x1c644b4874d0095 0x3b1c01586df121e 0xcc43c881bf0fca))) (q (q (w 0x19ac05e8335066e 0xa46768093002a 0xaac01a87e10072 0x5d438f86ff0fda) (w 0x80401187dd02e6 0x43e987e70fd6 0x6c0068a3b0012 0x8e51d871e8003)) (q (w 0x20540bc85171661 0xc0b981d100ee 0x212c74988548057 0x70c197857f0f32) (w 0xa743ba838f037a 0x9340ce828511ce 0x63c35e86dd0056 0xc0238029108e)))))))) (q (q (q (q (q (q (q (w 0x1fe4004811902aa 0x68a015c17502e6 0x46451d803b05e2 0x2442982ab10a2) (w 0x212c0738854806b 0x54230846b11de 0xa46d88ae51af2 0xac42180350102)) (q (w 0x1f64011885302e6 0x2400d800110a2 0x1ffa000c00d1476 0x2dea006c1d503a6) (w 0x7e44ad8d2f088a 0x4145e183130b22 0x156200dc64702da 0x15742518445180e))) (q (q (w 0x14c42b7824114b2 0x6c3f1801d0fca 0x17643f08f1f05f2 0x1bc43b489890de6) (w 0x3e9c3a086f712d2 0x17dc1a887dd075e 0x25e40df87a28037 0x743f28469067a)) (q (w 0x1f74004821d0fc6 0x762ec85f706a2 0x1f8400d82f319d5 0x1d0437b8969003a) (w 0x17642818fa70afa 0xd443ee8009075e 0x310200dc0010bee 0xd9200ec4d3090a)))) (q (q (q (w 0x13141d2855b0446 0x2f0c2c88d2f077a 0x191c00e816d020a 0x24fc37b89690de6) (w 0x242fb83510fba 0x8e7638834803b 0x1dbc015ca870df9 0xd63f087ed037e)) (q (w 0x1e4469381cd14d9 0x1f9429880350073 0x59400e87e30046 0x27f44b48285049a) (w 0x1bd437b81f9121e 0x1fbc49f89830de2 0x6c3f682ab0afa 0x42fb83510fba))) (q (q (w 0x1c200ec7e10012 0x1bc42c8890f0ed2 0xd6155893f0aae 0x760008bcd0039) (w 0x27f41428cbf0e6d 0xaac37886f5121e 0xa6c1ad82088077 0xdac3c8832f0afa)) (q (w 0x29c3b7803b16fa 0xf1c1f38e85088a 0x2400e840300d6 0x42fb83510fba) (w 0xe200ec01b0fda 0x25a401187e5037e 0x15f43f7893f0dee 0xa43f18ced0fba))))) (q (q (q (q (w 0x6c3f685f706a2 0x2f3400e80010012 0x386c035401b8002 0x74040801b0047) (w 0x5b200dc0010012 0xaea00ecf1f05f2 0x64435e86dd0e4e 0x24323801d020a)) (q (w 0x15c177401d8bb2 0x19cc14e8285049a 0x5463686bd0dba 0x42ec8009003a) (w 0xbcc676401d8036 0x17640008009003a 0xe656c818c803b 0x134c35d862d0eb9))) (q (q (w 0x554778818f0cfe 0x14e41758ad90e06 0x1eb4026818d0bbe 0x12e0b2818c808f) (w 0x2f4c228824d04f2 0x4140848047006a 0x30ea01ac6470012 0x24045e1865707b2)) (q (w 0x1aec155862305ce 0x64406589ed15e2 0xd6004856d006a 0x9343d781050095) (w 0xaac5e9816113da 0xd6004803511a6 0x2b640b281b90675 0x99c076828e808f)))) (q (q (q (w 0x40c755896100aa 0x6347788079020a 0x843ab80470332 0x289c155881f118a) (w 0x193c19c83350662 0x17dc1a8856d006a 0xe201ac6470012 0x3d343d08155020a)) (q (w 0x17a4417816111fa 0x17dc1a88009006a 0xd6000801b003a 0x195c32a84dd1875) (w 0x24fc31182e711a6 0x240408b8cf713da 0x31b447586f10d76 0x22e42ea8ddc8097))) (q (q (w 0x3aac133818b051e 0xce419882ab1cb6 0x1bc40258eb30c9e 0x32c35e88eb13fa) (w 0xd400a811718da 0x42fb83510ada 0xd6004801d0036 0x3bc443a872b07d9)) (q (w 0x63c081850d11d6 0x5cc0ba839b0742 0x1e7401c818d02aa 0xd4443e81050212) (w 0x1a4a01cc6470bee 0x2f0c0fc85910c0a 0x103408e404f932a 0x247461c8b1d09c2)))))) (q (q (q (q (q (w 0xccc0df88751c92 0x3754151804f153a 0x21f443b87ff0012 0x1aec2fb835110fe) (w 0x23ac39586bd0e2e 0x53c43a404f8322 0x1114228816d0272 0x1c426983c9063a)) (q (w 0x188c2c886571a5e 0x17dc1a88af11786 0x1b7435d89010c8e 0x7e40c886bd0e2e) (w 0x3aac126816513e2 0x156000801b0012 0x85c293869f12b1 0x15454e818d0766))) (q (q (w 0x13c755824d02ca 0xe40c888eb0e56 0x21c4004801b0c8e 0xd443f801d10fa) (w 0xe600085f706a2 0x3c140e684d90159 0x31b435d890119ee 0x1560ca8834809f)) (q (w 0x37540df8a9d009d 0x9a2027c87f0012 0x6fc2ae8779088a 0x73432b879d09a6) (w 0x21dc67b862305ce 0x1af435286bb1202 0x11546b3405798da 0x15c54e81bf03ea)))) (q (q (q (w 0x25640278eab13e2 0x27f4395805510ea 0x31b435e88eb003e 0x21fc01c8015022e) (w 0xd4401a887110fa 0x7400d80010bee 0x136407c401f8012 0x1bcc08b80c9020e)) (q (w 0x20bc014838b002a 0x33f467685e9113e 0x17dc1a8801f0136 0x2400e801b0002) (w 0x7e5e68000803b 0x28443a401d803a 0x6c2fb83510032 0x740008147003e))) (q (q (w 0x32c401d838a8033 0x28422288b71366 0x17dc201821515b6 0x51c00c80290786) (w 0x17dc1a88009043a 0x7c00e801b0002 0xd66298a3c8033 0x11146ea89870c16)) (q (w 0xf9c053887512b2 0x27f403580230116 0x45c2148c6d0d7a 0xe62fb835110fa) (w 0xe401dc0810045 0x17dc1a8887f0012 0x7400085f7007a 0x6c00c8015003e))))) (q (q (q (q (w 0x72c2578ade8073 0x9c1d881530176 0xdb4003802f014e 0x8c1ad832f144e) (w 0x15b4025840300d6 0x3401c801f003a 0x6c63686bd0dba 0x17dc1a88019002a)) (q (w 0x2401d80090002 0x7401e801d0002 0x3c42006c0010bee 0x1e434581030d96) (w 0x2f8c19f82671de2 0x27b44b08eab0452 0x11c0b681051cc6 0x2415585f70c8e))) (q (q (w 0x258413b8eaa8033 0x94200dce6313da 0x1b4436b820703c2 0x260c47e805f0156) (w 0x1dd200ec2ab17a6 0x212c29881bf0056 0x5400d8e3f019e 0x8439a87570032)) (q (w 0x4642b688530556 0xd44421884d0fee 0x2442388550bee 0x8e7b08a2c8033) (w 0x5401180411095 0xa74010873510aa 0x36c400c87470ce6 0x21343fb87d90012)))) (q (q (q (w 0x42fb83511086 0x1cda00cc00d003e 0x111423180dd006a 0x1ac09083e71096) (w 0xaac01087350eae 0x21343fb87d90012 0x21542fb83511086 0x6409e8015003e)) (q (w 0x7e00681190002 0x17dc00f803d10a5 0xec00680010032 0x3600080090032) (w 0x228445d84651b65 0x182c1268cda8033 0xab422a8f79085e 0x2204450801908fe))) (q (q (w 0x23544fe87170e56 0x45c63686bd11d6 0x2f340048017002a 0x12a00cc001001a) (w 0x235c41188af0672 0x245e68019002e 0x1fc400680010ada 0x137c09f4019801a)) (q (w 0x167c22380ae803f 0x113441a84890c42 0x70423280731222 0x2324450801f0f62) (w 0x23ac46b89010e56 0x5408b8c6d0d76 0x180c2b6888117f6 0x40068019179a))))))) (q (q (q (q (q (q (w 0x13741738c3a8043 0xc2c67b89ed1786 0x32c35d88d70672 0x5c00a811718da) (w 0x2f34301856d0012 0x6400680010042 0x228200cc00d0fe2 0x64004809b001a)) (q (w 0x2b0200cc00d0fe2 0xcc4126826700ba 0x396c49f82850672 0x8641188810b6a) (w 0x7c45d81c10f61 0x845e688d70116 0x23ac4fe86dd0de2 0x15b40048c6d0d7a))) (q (q (w 0x22bc08b840311aa 0xf1c4bb401f802e 0x2040438e8502e6 0x3400b8cbd003e) (w 0x235a00fc0010032 0x26400a88bb01ca 0x34000801701fe 0x343f8801f0032)) (q (w 0x85a000c00d10ae 0x4a4140400d8a4e 0x3ac0888ae88033 0x116408e811b0296) (w 0x5dc41a852b0a52 0x5d418d401f89b2 0x8e7c380008043 0x198c34f800d1001)))) (q (q (q (w 0x1d2c282848d0226 0x33f443a8195173e 0xb24008887d10e2 0x432580090046) (w 0x27346ac800e801b 0x10ac2678663187e 0x2e7c0d185050276 0x241648029006e)) (q (w 0x8c006800f8c96 0x2ada006c0170002 0x1c443ce832f057e 0x5342468141073e) (w 0x21fc43a80f7019a 0xae325801110e2 0x4403d8b230391 0x2400c864b0592))) (q (q (w 0x2e7c01581a30566 0x2401080291a76 0xdc0118001001a 0x2002006c0170002) (w 0xb24008800f0042 0x16c45ae400f8012 0xae1aa8d59064a 0x5c39d80b3001d)) (q (w 0x11c4739894e801f 0x15742b4848d0a1a 0x4400c821b0a62 0x34007802f8c96) (w 0x3600b80230002 0x2a0c3ce84d3177d 0x5340b589d70462 0x33f443a88731712))))) (q (q (q (q (w 0x4443d887d10e2 0xb74560400f8c8a 0xd60ce85e1186e 0x240d182c1018d) (w 0x3f400080b306c6 0xd40598363058e 0x340048021001e 0x3e01180010c8a)) (q (w 0x26c0fd871b1f35 0x22042da88bb115e 0x208c46488d51142 0x44004800f11a2) (w 0x3e00680230002 0x21cc01bc4d901a1 0x21f4438887f10ea 0xadc45c403990f6))) (q (q (w 0x124c29a8f888077 0x365401d814d1506 0x1754405403b8136 0x32341fa85150cea) (w 0x26c228814d040a 0x392c0428c9a807b 0x8fc1d6871b0eae 0x23cc45a88b11146)) (q (w 0xd4c09289b5007a 0xd8c2a7803b041e 0x26c19d817b0416 0xaac0108a3b1a76) (w 0x294c482403b8012 0x1d5c3b0855104aa 0x7a01ec4d90e6a 0x396c04780b10e62)))) (q (q (q (w 0x240c01e86f9047e 0x1f0c03384d90026 0x201c44a889f1126 0xaac01d889b112e) (w 0x4401c80190012 0x296c097827e803f 0x1c6c39287351c9a 0xf619f8f008077)) (q (w 0x2ac01e8c4b03f5 0x3b6c0c7811102b2 0x4c01d86f90d82 0x1e1446687cd01fa) (w 0x245444e88d31156 0xe400f88c11036 0x4400480190042 0x3c00680230002))) (q (q (w 0x119406888ba803f 0x235c45788d11142 0x34007801f11aa 0xcec689400f8046) (w 0x3f41b1802b059e 0x245948021095a 0x1cec05982910022 0x3c011800d0002)) (q (w 0x1ee403088fc803f 0x1c6c3928013065e 0xcec0fd83630086 0x22042da8dbf0136) (w 0x234441188c91142 0x4446a88af197a 0x34000801f0012 0xabc2ae401f8046)))))) (q (q (q (q (q (w 0x393473583f5088a 0x6fc10f855c8073 0x1d3476e879d0362 0xe438d87690d82) (w 0x21c467e887f10e6 0x4008800910f6 0x2a1c64d403b8a62 0x22942c9823f0eae)) (q (w 0x10615588ad1152 0x124744820d05c1 0x1eac0af832f037e 0x1d5c088810b003a) (w 0x22f4467823f0036 0x26c1558549102e 0xb8a00dc0130012 0x1c6c3b4823f0e9a))) (q (q (w 0x83c020801b0072 0xcec0bd83630a9e 0x1cec008830d0136 0x6e00482ab0a62) (w 0x33b4222823f0871 0x1e840d881bf0aba 0x227c44985930936 0xaac00d889b112e)) (q (w 0x3401180090076 0x14c40008021003e 0x3b7412f401b801e 0xe438d86c1047e) (w 0x227443e88ab119a 0x14c400d88c1122a 0x8c00480010022 0x1ec200dc00f001a)))) (q (q (q (w 0x126c00ec78d037e 0x370c6df809b09d2 0x22bc45088810b6a 0x6c00488d511ae) (w 0x44006800f003e 0x133a006c0230002 0x1cd41d38db309a6 0x1bfc09b8f0b01b2)) (q (w 0xaac164864b0052 0x7f2007c0110fba 0x2cc37f836302e6 0x1fba00dc021006a) (w 0x3c3f1801b006e 0x1fac00480010042 0x3b1c3f687e10046 0x3e00687f1001a))) (q (q (w 0x19ac3c881bf00f9 0xbc2c987e30936 0x8c3f5801b0fde 0x443ee87ed0556) (w 0x3c3f280090002 0x3600687f1001a 0x3e006828b0001 0x6e0008bb50019)) (q (w 0xa74726896d0509 0xfd4126867310e6 0x17bc4af8a511bc2 0x220400888710012) (w 0x33f4008887b1476 0x2400680010022 0xa74048401f8036 0x3e641fa86731c9a))))) (q (q (q (q (w 0x235c4678bf712be 0x17bc51d881f118a 0xacc0fe40238012 0x391422289670053) (w 0x19cc1fa824d053a 0x244af8a510e3e 0x1c4a017c32b0bde 0x52201acedb1336)) (q (w 0x194c52d833f0912 0x111c48089990cae 0xeb47268ad70e2a 0x165c0188348806f) (w 0x1fc563844501be 0x5540b381b91616 0x1c0028cd70ba6 0x296a01cc045024a))) (q (q (w 0xdc38a86211332 0xa7c01c83f51c9a 0x254a01bc09b053a 0x392c03083f5081e) (w 0xdc0fd80398e36 0x5ac3d880350222 0x22bc59c8051075a 0x234441188c9002e)) (q (w 0xcac2f78be5005e 0x4c004809b1476 0xbc45d802301ee 0x4e51d80090136) (w 0x12dc75784df0039 0x174c4cc86dd049a 0x3b6c1fa86bb0d7a 0x22bc1d680090422)))) (q (q (q (w 0x80c1548038803b 0x4443d881bf0f1a 0x26c00e81150216 0xeb441188c90012) (w 0x23440098de1115e 0x28ec04d8023005e 0x3442009c5ef0012 0x1c7c2ec802903da)) (q (w 0x419580131142 0x6c51d800f001a 0xb54014400f803e 0x1c7c017867319da) (w 0x3c3f080010fe2 0x6c51d832b0012 0x600081ef001a 0x2d3a006c3570649))) (q (q (w 0x90c3218505048a 0x3e0008171002a 0x334c05182e91b2d 0x5c4004800f0c8a) (w 0x3514060400f8002 0x190c09185130336 0x383411240138012 0x343228cd90056)) (q (w 0x143c009801506ae 0x845e6800f039e 0x240b880a915b2 0x32940cd400d8002) (w 0x38ba007c0090182 0x92a009ccdd1df6 0x1a0c33b85b10cc2 0x6742e385c30b2e))))))))) (q (q (q (q (q (q (q (w 0x7f417b832305de 0x34c06a81fd032e 0x2d3c2b382c10336 0xc6c5e6800902de) (w 0x2fa00dcad90002 0x75c66b85c31ade 0x34258801b000e 0x73a00dc00102e2)) (q (w 0x3045a7815d18f2 0x760048001001e 0x66c7b185b10b2d 0x47c2878d6f09ea) (w 0x2b6466b81cf0b86 0x1c0eb819d0152 0x12c4000831b003a 0x5c400d83db001a))) (q (q (w 0x171c0f9401b8002 0x24010802d06c6 0x7c12c80b2803f 0x6c3228afb02e2) (w 0x400684b1179a 0x2d3c096819a801b 0x418d80090182 0x215c7ba89208037)) (q (w 0x1ec445088bb1b7e 0x69400b801f802a 0x7c46a4023809a 0x2d3c0d28239003f) (w 0x34000831b0046 0x5c0284023979a 0x5c40118bcd001a 0xcbc1f840238002)))) (q (q (q (w 0x1c0128c911eea 0x228445d802105da 0x2446a80171102 0xd3c43e40258002) (w 0x8c00680248053 0x2b5c0d28f74804b 0x14422883ad07ea 0x22ec46888af005a)) (q (w 0x9446a80171142 0x191400680010012 0x3600081710046 0xca2011c31b169d) (w 0x4012c0230632 0x286a016c00d0057 0xb4017cdef00de 0x40b8800d0002))) (q (q (w 0x38ec0098982801b 0x149c0d280810186 0x1244651801b007e 0x24096822d063e) (w 0x20c48b40138002 0x740d28fb11c76 0x21fc41a84d90e56 0x443a8843032a)) (q (w 0x162016c00b001a 0x1bcc44f88471202 0x38ec76a83f10de2 0x60201ac2ab1b1a) (w 0xb6c3d240378016 0xd437988b91096 0xb41558d8d1daa 0x401b804d001a))))) (q (q (q (q (w 0x4c00a402d8012 0x34011804d005a 0x365471d80c48027 0x414099811f002a) (w 0x65443f834f0336 0x1c43e88751086 0x27bc1328152805b 0x7f401381cf0332)) (q (w 0x66c00c8ad90746 0x40998239002e 0x7643be4039800e 0xa14722890f113e) (w 0x47c414819b0102 0xb41558035034a 0x4146c680c8806b 0x2043c0819b034a))) (q (q (w 0x1bcc48782851d5e 0x26cc425893f0de2 0xfd401a88951172 0xaac01c801519ae) (w 0x934006802d0012 0x4009800703ae 0x3401c8012806b 0x3b5401e809e8073)) (q (w 0xa6405a852b0a52 0x23043cb87ad089a 0x391201dc8d31036 0x6946ea882902d2) (w 0x235400c87cd0076 0x5466b878507ea 0x227445b864f0072 0x240eb824d006a)))) (q (q (q (w 0x34009802d000e 0xbc01580138002 0x40b880010026 0x4c01082ec8027) (w 0x29400c8cae8043 0xc432580171c86 0x227c26c88928033 0x1c6c39a842f0aaa)) (q (w 0xa14126825c805b 0xb41f040358d32 0x335c1fa80350e36 0x28c6f780070032) (w 0x3754098819b0102 0x4c46f780a31052 0x3400080090042 0x3600081710026))) (q (q (w 0x37c16a860f06cd 0x2a429d82748027 0x4a00cc83d0be2 0x14c00c81cf0bae) (w 0x20f425e848d0246 0x14941838a7f0336 0x1d4034806d19ae 0x3400081d7169e)) (q (w 0x9bc248803e8027 0x66c06080d501ae 0x660058643025a 0x2204390871705b1) (w 0x21c45c4879d13a2 0x8600a88751086 0x3a942df85c303ad 0x67c06b80d5056a)))))) (q (q (q (q (q (w 0x2ee4160802d8336 0x42f78bf714ba 0xd6006800b003a 0x11cc6b789670bcd) (w 0xe615a85d914a2 0x240cd802d0181 0x6401a402d8016 0x24000800d0026)) (q (w 0x35475380168027 0x4b40cd80c101ae 0x2a242b340198016 0x400e85d915b2) (w 0x8ba005c00b001a 0x3b544c4829f0eb6 0x73422680b50622 0x215c4508823021a))) (q (q (w 0x38ec46b87b11102 0x54301800b003b 0x4c00680191b2a 0x240008023006e) (w 0x3400c87950ada 0x2400080230026 0x32437987408017 0x212c3d2810d1176)) (q (w 0x365400588b910ea 0x8c01b8019002a 0x3400080090026 0x2a401c81ce8017) (w 0x5f2009cbf714ba 0x43419b84b70402 0x215c7ba8dbf11a2 0x8400980150f62)))) (q (q (q (w 0x190c52e8c110012 0x2fa009c00d17ee 0x69452481f703da 0x335c5f285c30026) (w 0x1c0eb819d0012 0x2fdc52e86430016 0x7da009c001001a 0x24339815703da)) (q (w 0x67411c8019802e 0xf02010c00103ae 0x7dc309847d0426 0x19cc32682f3067a) (w 0x342f7800917ee 0x170c2e483ff033a 0xd600381d719ae 0x540d28d950039))) (q (q (w 0x1e346db823c802b 0x5400ec4651142 0x560038cd707ea 0xd400a856d0f91) (w 0x180c00080090042 0x4c00685ef0016 0x8e410c80188027 0x40eb819d001a)) (q (w 0x1e040468182802b 0x22ec00480391ade 0x6401a88ba8033 0x335c1ff85c90b86) (w 0x4c44a800d002a 0x2e005800703ae 0x4e0058d250019 0xd0411584810939))))) (q (q (q (q (w 0xcf40e78a5f0b9a 0x176417c8d3b0ce6 0x2bec00480a90d06 0x7400ac00d0bde) (w 0x66c1fa80270062 0x1c09880a319ae 0x2400980b705da 0x3400085ef15f6)) (q (w 0x378405b40138016 0x3400085ef05da 0xc400a88ba801b 0x4c4051819b004e) (w 0x4009800d000e 0xbc015800b8016 0x40b8800b0002 0x40d5801a8017))) (q (q (w 0xfd400e88ba801b 0x30466783230027 0x17dc1a8831b0356 0x240008023001a) (w 0x7f200ac00b179a 0xc00f400f801e 0xb200cc00b0022 0x2fdc3268be50582)) (q (w 0x3400a8a3b0032 0x40048023006e 0xbc2006c00b0022 0x7f4132838f0526) (w 0x2400382390022 0x560058001001a 0x17640fe8c990ced 0x2c00a80170022)))) (q (q (q (w 0x335a008c00d000e 0x1440018bcd0026 0x6ac0088003000e 0x40058009001a) (w 0x92006c00102e2 0x5c4000800d1c2a 0x1aac24540118002 0x16fc1cd8bb9172e)) (q (w 0x342fc80030806 0x400580110342 0x6a001c00102e2 0x2e0018001035a) (w 0x3c00081ad0005 0xac000800b016e 0x190c2798e428017 0x75c1298016801b))) (q (q (w 0x23dc757400f8006 0x228442b878d00ca 0x3a2008c8810f62 0x2a0c0744013940e) (w 0x4c2ec85310cea 0x6b4003800f0027 0x4400080030016 0x93400181ad0012)) (q (w 0x1c05d800103ae 0x26e2007c00f0016 0x1c6c450878d1b7e 0xa478588af11aa) (w 0x2045e68bf71baa 0x3439d86450336 0x37bc0d680070166 0x1212006c1310336))))))) (q (q (w 0xc004834d19e6 0x34ba008c0010336 0x196c6df85910c92 0x188438e89010966) (w 0xdac11b86f10de6 0x1e341a184df0552 0x235c45787b11102 0x1c00280110026)) (q (w 0xc40198def035a 0x3c00681310336 0x2400080030016 0x1600180010352) (w 0x1400081af0005 0x102e2 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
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
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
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
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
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
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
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
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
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
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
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
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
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
  intro h57 h59 h61 h80 h94 h95 h97 h109 h111 h117 h128
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u53 := (R u117 Z2700 117)
  have u121 := (R u57 Z2912 57)
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u62 := (R u63 (R u61 (R u57 Z3125 57) 61) 63)
  have u29 := (R u63 (R u61 (R u57 Z3137 57) 61) 63)
  have good : Claims4 f s2520818 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3988,(R u1 Z8 1),(R u1 Z8 1)⟩,Z935,(R u109 Z1887 109),(R u127 Z2852 127)⟩,⟨⟨Z300,(R Z4078 u62 62),Z300,Z300⟩,Z1135,Z2061,(R u127 Z3257 127)⟩,⟨(R Z509 u66 66),(R u82 Z1316 82),Z2265,Z3635⟩,⟨Z691,(R (R Z1525 u29 29) u62 62),Z2634,Z3909⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4014,(R u1 Z102 1),(R u1 Z102 1)⟩,Z966,(R u98 Z1943 98),(R u61 (R u57 Z2918 57) 61)⟩,⟨⟨Z330,(R Z4113 u62 62),Z330,Z330⟩,Z1185,(R u98 Z2148 98),Z3359⟩,⟨Z544,Z1383,(R (R (R u109 Z2326 109) u111 111) u125 125),Z3721⟩,⟨(R u80 Z806 80),(R u98 Z1739 98),Z2671,Z3928⟩⟩,⟨⟨⟨Z159,(R Z4034 u29 29),Z159,Z159⟩,(R u82 Z1008 82),(R Z2009 u111 111),(R u127 Z3049 127)⟩,⟨⟨Z349,Z4145,Z349,Z349⟩,Z1214,Z2205,Z3467⟩,⟨Z564,Z1412,Z2368,Z3794⟩,⟨(R u80 Z822 80),Z1782,(R u117 Z2733 117),Z3947⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4056 u29 29),(R u1 Z212 1),(R u1 Z212 1)⟩,(R u117 Z1065 117),Z2041,Z3101⟩,⟨(R u1 Z411 1),Z1233,Z2235,Z3543⟩,⟨(R u109 Z651 109),Z1438,(R u34 (R u18 Z2557 18) 34),Z3864⟩,⟨(R u18 Z890 18),(R u98 Z1827 98),(R u117 Z2788 117),Z3969⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3994,(R u65 Z26 65),(R u65 Z26 65)⟩,Z948,(R u117 (R u109 Z1898 109) 117),(R (R Z2881 u55 55) u64 64)⟩,⟨⟨Z308,Z4087,Z308,Z308⟩,(R (R Z1155 u31 31) u55 55),(R u57 Z2067 57),Z3321⟩,⟨Z518,(R u82 Z1334 82),Z2269,Z3644⟩,⟨Z735,(R (R (R Z1630 u16 16) u31 31) u64 64),Z2642,Z3914⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4018 u29 29),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u18 Z972 18),Z1958,(R u61 (R u57 Z2930 57) 61)⟩,⟨⟨Z334,Z4118,Z334,Z334⟩,Z1190,(R u98 Z2157 98),Z3399⟩,⟨Z548,Z1391,Z2342,Z3756⟩,⟨(R u80 Z810 80),Z1751,Z2681,Z3933⟩⟩,⟨⟨⟨Z175,Z4039,Z175,Z175⟩,(R u82 Z1012 82),Z2014,(R u127 Z3062 127)⟩,⟨⟨Z353,(R Z4151 u62 62),Z353,Z353⟩,Z1218,(R Z2217 u111 111),Z3493⟩,⟨Z585,Z1423,Z2435,Z3817⟩,⟨(R u80 Z826 80),Z1792,(R u117 Z2745 117),Z3953⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4061 u29 29),(R u65 Z226 65),(R u65 Z226 65)⟩,(R u18 Z1082 18),Z2045,(R Z3118 u128 128)⟩,⟨(R u65 Z437 65),(R u57 Z1251 57),Z2247,Z3578⟩,⟨Z656,Z1443,(R u98 (R u82 Z2586 82) 98),Z3881⟩,⟨(R u82 Z903 82),(R u98 Z1837 98),Z2795,Z3974⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4000,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z952,(R u34 Z1916 34),Z2901⟩,⟨⟨Z315,(R Z4101 u62 62),Z315,Z315⟩,Z1162,(R u109 Z2103 109),Z3328⟩,⟨Z525,(R (R Z1364 u31 31) u59 59),Z2274,Z3670⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),(R u34 (R u1 Z1663 1) 34),Z2647,Z3919⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4023,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z984 18),(R (R Z1983 u47 47) u55 55),(R u57 Z2969 57)⟩,⟨⟨Z341,Z4133,Z341,Z341⟩,Z1198,Z2170,Z3437⟩,⟨Z555,Z1395,(R u109 Z2358 109),Z3762⟩,⟨(R u80 Z814 80),Z1766,Z2693,(R Z3939 u62 62)⟩⟩,⟨⟨⟨Z187,Z4044,Z187,Z187⟩,(R (R Z1048 u29 29) u53 53),Z2019,Z3091⟩,⟨⟨(R Z378 u16 16),(R Z4157 u62 62),(R Z378 u16 16),(R Z378 u16 16)⟩,Z1225,(R Z2222 u111 111),Z3505⟩,⟨(R u80 Z610 80),Z1427,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3829⟩,⟨Z830,Z1799,(R (R u117 Z2751 117) u125 125),(R Z3960 u62 62)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4067,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z1094 18),Z2052,(R Z3123 u128 128)⟩,⟨(R u65 Z446 65),(R Z1285 u121 121),Z2254,Z3614⟩,⟨(R u109 Z660 109),(R (R Z1494 u94 94) u95 95),(R (R Z2615 u55 55) u59 59),Z3899⟩,⟨(R u82 Z910 82),(R u98 Z1841 98),(R u127 Z2837 127),(R Z3980 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4006,(R u1 Z92 1),(R u1 Z92 1)⟩,Z962,(R u98 Z1932 98),(R Z2909 u128 128)⟩,⟨⟨Z319,Z4107,Z319,Z319⟩,(R Z1180 u95 95),(R u34 Z2134 34),Z3339⟩,⟨Z539,Z1370,(R u109 Z2311 109),Z3686⟩,⟨Z761,(R u34 (R Z1729 u2 2) 34),Z2656,Z3923⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4028,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z998 82),Z2003,Z3010⟩,⟨⟨Z345,Z4139,Z345,Z345⟩,Z1210,(R (R Z2196 u47 47) u59 59),Z3462⟩,⟨Z559,Z1401,(R u109 Z2363 109),Z3787⟩,⟨(R u80 Z818 80),Z1778,Z2699,Z3943⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4050 u29 29),(R u1 Z205 1),(R u1 Z205 1)⟩,(R u117 Z1058 117),Z2028,(R Z3095 u59 59)⟩,⟨(R u80 Z393 80),Z1229,Z2229,Z3536⟩,⟨Z620,Z1432,(R u80 Z2474 80),Z3854⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1813 34),(R u117 Z2781 117),Z3964⟩⟩,⟨⟨⟨Z249,Z4072,Z249,Z249⟩,(R u82 Z1109 82),Z2056,(R (R (R Z3226 u94 94) u125 125) u128 128)⟩,⟨(R u65 Z452 65),(R u18 Z1296 18),Z2258,Z3619⟩,⟨Z671,(R (R Z1498 u94 94) u125 125),Z2622,Z3903⟩,⟨Z917,(R (R Z1877 u45 45) u53 53),(R u127 (R u117 Z2846 117) 127),Z3984⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3989,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z936,(R u117 (R u109 Z1892 109) 117),Z2859⟩,⟨⟨Z302,Z4079,Z302,Z302⟩,(R (R Z1151 u31 31) u55 55),Z2062,(R (R u127 (R (R (R Z3263 u95 95) u111 111) u125 125) 127) u128 128)⟩,⟨(R Z510 u66 66),(R u82 Z1322 82),Z2266,Z3639⟩,⟨(R u80 Z701 80),Z1606,Z2635,Z3910⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4015 u62 62),(R u1 Z103 1),(R u1 Z103 1)⟩,Z967,(R u98 Z1948 98),(R u61 (R u57 Z2919 57) 61)⟩,⟨⟨Z331,Z4115,Z331,Z331⟩,Z1186,(R u98 Z2151 98),Z3363⟩,⟨Z545,(R Z1388 u95 95),(R (R u109 Z2327 109) u125 125),Z3722⟩,⟨(R u80 Z807 80),(R u98 Z1742 98),Z2678,Z3929⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4035,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u82 Z1009 82),(R Z2010 u111 111),(R u127 Z3050 127)⟩,⟨⟨Z350,Z4146,Z350,Z350⟩,Z1215,Z2210,Z3488⟩,⟨Z565,Z1413,Z2369,Z3799⟩,⟨(R u80 Z823 80),Z1789,(R u117 Z2736 117),Z3949⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4057 u29 29),(R u1 Z213 1),(R u1 Z213 1)⟩,(R u117 Z1069 117),Z2042,Z3111⟩,⟨(R u1 Z417 1),Z1234,Z2240,Z3572⟩,⟨Z652,Z1439,(R u34 (R u18 Z2560 18) 34),Z3866⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1828 98),(R u117 Z2789 117),Z3970⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3995,(R u65 Z28 65),(R u65 Z28 65)⟩,Z949,(R u34 Z1906 34),(R (R Z2883 u55 55) u64 64)⟩,⟨⟨Z309,Z4091,Z309,Z309⟩,Z1156,(R u57 Z2080 57),Z3323⟩,⟨Z519,(R Z1337 u94 94),Z2270,Z3651⟩,⟨(R (R Z745 u16 16) u31 31),(R (R (R Z1631 u16 16) u31 31) u64 64),Z2643,Z3916⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4019,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z973 18),Z1959,(R u61 (R u57 Z2931 57) 61)⟩,⟨⟨Z335,Z4120,Z335,Z335⟩,Z1191,(R u98 Z2160 98),Z3412⟩,⟨Z550,(R Z1392 u95 95),Z2344,Z3758⟩,⟨(R u80 Z811 80),Z1752,Z2682,Z3934⟩⟩,⟨⟨⟨Z176,Z4041,Z176,Z176⟩,Z1021,Z2015,(R u127 Z3063 127)⟩,⟨⟨Z360,(R Z4152 u62 62),Z360,Z360⟩,Z1222,(R Z2218 u111 111),Z3495⟩,⟨(R Z588 u16 16),Z1424,Z2446,Z3823⟩,⟨(R u80 Z827 80),(R Z1794 u97 97),(R (R u117 Z2747 117) u125 125),Z3955⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4063 u29 29),(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z1083 18),Z2046,(R Z3119 u128 128)⟩,⟨(R u65 Z440 65),Z1262,Z2250,Z3579⟩,⟨(R u109 Z657 109),Z1445,(R u98 (R u82 Z2587 82) 98),Z3895⟩,⟨(R u82 Z906 82),(R u98 Z1838 98),Z2799,Z3975⟩⟩⟩,⟨⟨⟨⟨Z88,Z4003,Z88,Z88⟩,Z953,(R u34 Z1917 34),Z2904⟩,⟨⟨Z316,Z4103,Z316,Z316⟩,(R Z1177 u95 95),(R (R Z2114 u97 97) u121 121),Z3333⟩,⟨Z529,(R (R Z1366 u31 31) u59 59),Z2275,Z3680⟩,⟨(R (R Z750 u31 31) u47 47),(R u34 (R u1 Z1666 1) 34),Z2652,Z3920⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4025,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z985 18),(R (R Z1984 u47 47) u55 55),Z3003⟩,⟨⟨Z342,Z4134,Z342,Z342⟩,Z1199,(R (R Z2191 u47 47) u59 59),Z3439⟩,⟨Z556,Z1398,(R u109 Z2359 109),Z3763⟩,⟨(R u80 Z815 80),Z1769,Z2695,Z3940⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4046,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1051,Z2020,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨(R u80 Z384 80),Z4163,(R u80 Z384 80),(R u80 Z384 80)⟩,Z1226,Z2223,Z3517⟩,⟨Z615,Z1428,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3830⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1803 34),(R (R u117 Z2752 117) u125 125),Z3961⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4068,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z1095 18),Z2053,Z3220⟩,⟨(R u65 Z447 65),(R Z1286 u121 121),Z2255,Z3616⟩,⟨(R u109 Z663 109),(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R Z2616 u55 55) u59 59),Z3900⟩,⟨(R u82 Z912 82),Z1850,(R u127 Z2840 127),Z3981⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4009,(R u1 Z99 1),(R u1 Z99 1)⟩,Z963,(R u98 Z1936 98),(R Z2910 u128 128)⟩,⟨⟨Z320,Z4108,Z320,Z320⟩,(R Z1181 u95 95),(R u34 Z2135 34),Z3341⟩,⟨Z541,Z1371,(R u109 Z2320 109),Z3688⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z1735 98),Z2664,(R Z3924 u29 29)⟩⟩,⟨⟨⟨Z139,Z4030,Z139,Z139⟩,(R u82 Z999 82),(R Z2005 u111 111),(R Z3013 u121 121)⟩,⟨⟨Z346,(R Z4140 u62 62),Z346,Z346⟩,Z1211,Z2199,Z3463⟩,⟨Z560,Z1403,(R u109 Z2364 109),Z3789⟩,⟨(R u80 Z819 80),Z1779,(R u117 Z2729 117),Z3944⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4051 u29 29),(R u1 Z206 1),(R u1 Z206 1)⟩,(R u117 Z1059 117),Z2031,(R (R Z3096 u59 59) u64 64)⟩,⟨(R u80 Z396 80),Z1230,Z2230,Z3539⟩,⟨(R (R Z643 u29 29) u45 45),Z1433,(R u80 Z2476 80),Z3858⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1814 34),(R u117 Z2782 117),(R Z3965 u29 29)⟩⟩,⟨⟨⟨Z262,Z4073,Z262,Z262⟩,(R u82 Z1115 82),Z2058,(R (R (R Z3227 u94 94) u125 125) u128 128)⟩,⟨Z455,(R u18 Z1299 18),Z2259,Z3620⟩,⟨Z679,(R (R Z1499 u95 95) u125 125),Z2624,Z3904⟩,⟨Z922,(R u109 Z1880 109),(R u127 (R u117 Z2847 117) 127),(R Z3985 u29 29)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3991,(R u65 Z24 65),(R u65 Z24 65)⟩,Z940,(R u109 Z1893 109),Z2878⟩,⟨⟨Z304,Z4081,Z304,Z304⟩,(R (R Z1153 u31 31) u55 55),Z2063,Z3317⟩,⟨Z512,(R u82 Z1323 82),Z2267,Z3641⟩,⟨(R Z722 u94 94),Z1617,Z2640,Z3911⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4016 u62 62),(R u1 Z104 1),(R u1 Z104 1)⟩,Z969,(R u98 Z1949 98),(R u57 Z2922 57)⟩,⟨⟨Z332,Z4116,Z332,Z332⟩,Z1187,(R u98 Z2152 98),Z3395⟩,⟨Z546,(R Z1389 u95 95),(R (R (R u109 Z2328 109) u111 111) u125 125),Z3724⟩,⟨(R u80 Z808 80),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2679,Z3931⟩⟩,⟨⟨⟨Z172,Z4036,Z172,Z172⟩,(R u82 Z1010 82),Z2011,(R u127 Z3051 127)⟩,⟨⟨Z351,Z4149,Z351,Z351⟩,Z1216,Z2211,Z3489⟩,⟨Z573,Z1414,Z2371,Z3800⟩,⟨(R u80 Z824 80),Z1790,(R u117 Z2739 117),Z3950⟩⟩,⟨⟨⟨Z218,(R Z4058 u29 29),Z218,Z218⟩,Z1070,Z2043,Z3112⟩,⟨(R u1 Z423 1),Z1235,Z2241,Z3575⟩,⟨(R u109 Z653 109),Z1440,(R u98 (R u82 Z2577 82) 98),Z3868⟩,⟨(R u82 Z901 82),(R u98 Z1829 98),Z2793,Z3972⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3996,(R u65 Z29 65),(R u65 Z29 65)⟩,Z950,(R u34 Z1910 34),(R (R Z2884 u55 55) u64 64)⟩,⟨⟨Z310,Z4095,Z310,Z310⟩,Z1158,(R u109 Z2091 109),Z3325⟩,⟨Z522,Z1341,Z2271,Z3661⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R u80 Z1649 80),Z2645,(R Z3917 u62 62)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4020,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z981 18),(R (R Z1979 u47 47) u55 55),Z2965⟩,⟨⟨Z336,Z4122,Z336,Z336⟩,Z1192,(R u98 Z2161 98),Z3417⟩,⟨Z551,(R Z1393 u95 95),(R u109 Z2356 109),Z3760⟩,⟨(R u80 Z812 80),Z1763,Z2690,Z3936⟩⟩,⟨⟨⟨Z184,Z4042,Z184,Z184⟩,Z1023,Z2016,(R Z3068 u121 121)⟩,⟨⟨Z372,Z4154,Z372,Z372⟩,Z1223,(R Z2219 u111 111),Z3496⟩,⟨(R Z590 u16 16),Z1425,(R (R Z2456 u47 47) u64 64),Z3826⟩,⟨(R u80 Z828 80),(R Z1795 u97 97),(R (R u117 Z2748 117) u125 125),Z3957⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z4064 u29 29) u62 62),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z1089 18),Z2047,(R Z3120 u128 128)⟩,⟨(R u65 Z441 65),Z1267,Z2252,Z3602⟩,⟨Z658,Z1446,Z2594,Z3896⟩,⟨(R u82 Z907 82),(R u98 Z1839 98),Z2805,Z3977⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z4004,(R u1 Z90 1),(R u1 Z90 1)⟩,Z960,(R u34 Z1922 34),(R Z2906 u128 128)⟩,⟨⟨Z317,Z4105,Z317,Z317⟩,Z1178,(R u34 Z2126 34),Z3335⟩,⟨Z530,(R (R Z1367 u31 31) u59 59),(R u109 Z2307 109),Z3683⟩,⟨(R u80 Z751 80),(R u34 (R u1 Z1668 1) 34),Z2653,Z3921⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4026,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z986 18),Z1985,Z3004⟩,⟨⟨Z343,Z4135,Z343,Z343⟩,Z1200,(R (R Z2193 u47 47) u59 59),Z3445⟩,⟨Z557,Z1399,(R u109 Z2361 109),Z3764⟩,⟨(R u80 Z816 80),Z1770,Z2696,Z3941⟩⟩,⟨⟨⟨Z194,Z4048,Z194,Z194⟩,(R u117 Z1053 117),Z2021,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨(R u80 Z387 80),(R Z4164 u62 62),(R u80 Z387 80),(R u80 Z387 80)⟩,Z1227,Z2224,Z3521⟩,⟨Z618,Z1429,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3831⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1811 34),Z2753,Z3962⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4070,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1103 82),Z2054,(R (R Z3224 u125 125) u128 128)⟩,⟨(R u65 Z449 65),Z1288,Z2256,Z3617⟩,⟨(R u109 Z664 109),(R (R (R Z1496 u94 94) u95 95) u125 125),(R (R Z2619 u55 55) u59 59),Z3901⟩,⟨(R u82 Z914 82),Z1852,(R u127 Z2841 127),Z3982⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4010,(R u1 Z100 1),(R u1 Z100 1)⟩,Z964,(R u98 Z1937 98),(R Z2911 u128 128)⟩,⟨⟨Z328,Z4110,Z328,Z328⟩,Z1182,(R u34 Z2137 34),Z3351⟩,⟨Z542,Z1381,(R (R (R u109 Z2323 109) u111 111) u125 125),Z3716⟩,⟨(R u80 Z804 80),(R u98 Z1736 98),Z2665,Z3925⟩⟩,⟨⟨⟨Z146,Z4032,Z146,Z146⟩,(R u82 Z1000 82),(R Z2006 u111 111),(R Z3015 u121 121)⟩,⟨⟨Z347,Z4141,Z347,Z347⟩,Z1212,Z2200,Z3464⟩,⟨Z561,Z1404,(R u109 Z2365 109),Z3791⟩,⟨(R u80 Z820 80),Z1780,(R u117 Z2730 117),(R Z3945 u29 29)⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4053 u29 29),(R u1 Z207 1),(R u1 Z207 1)⟩,Z1063,Z2039,Z3099⟩,⟨(R u80 Z399 80),Z1231,Z2231,Z3540⟩,⟨Z647,Z1436,(R (R Z2482 u111 111) u128 128),Z3860⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1815 34),(R u117 Z2783 117),Z3966⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4075,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z1121 82),Z2059,(R (R Z3228 u94 94) u125 125)⟩,⟨(R Z484 u2 2),(R u18 Z1306 18),Z2261,Z3632⟩,⟨Z680,Z1512,Z2627,Z3906⟩,⟨Z924,(R u117 Z1881 117),(R u127 Z2849 127),(R Z3986 u29 29)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3993,(R u65 Z25 65),(R u65 Z25 65)⟩,Z941,(R u117 Z1894 117),(R (R Z2880 u55 55) u64 64)⟩,⟨⟨Z305,Z4085,Z305,Z305⟩,(R (R Z1154 u31 31) u55 55),Z2064,Z3318⟩,⟨Z513,(R u82 Z1329 82),Z2268,Z3642⟩,⟨Z724,(R (R (R Z1629 u16 16) u31 31) u64 64),Z2641,Z3912⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4017,(R u65 Z115 65),(R u65 Z115 65)⟩,Z970,(R u98 Z1950 98),(R u61 (R u57 Z2929 57) 61)⟩,⟨⟨Z333,Z4117,Z333,Z333⟩,Z1189,(R u98 Z2154 98),Z3397⟩,⟨Z547,(R Z1390 u95 95),Z2329,Z3726⟩,⟨(R u80 Z809 80),Z1746,Z2680,Z3932⟩⟩,⟨⟨⟨Z174,Z4038,Z174,Z174⟩,(R u82 Z1011 82),Z2013,(R u127 Z3061 127)⟩,⟨⟨Z352,Z4150,Z352,Z352⟩,Z1217,Z2212,Z3491⟩,⟨Z574,Z1421,Z2381,Z3813⟩,⟨(R u80 Z825 80),Z1791,(R u117 Z2742 117),Z3952⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4059 u29 29),(R u65 Z225 65),(R u65 Z225 65)⟩,(R u18 Z1081 18),Z2044,Z3117⟩,⟨(R u1 Z426 1),(R u57 Z1239 57),Z2242,Z3577⟩,⟨(R u109 Z654 109),Z1441,(R u98 (R u82 Z2583 82) 98),Z3875⟩,⟨(R u82 Z902 82),(R u98 Z1836 98),Z2794,Z3973⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3999,(R u65 Z31 65),(R u65 Z31 65)⟩,Z951,(R u34 Z1911 34),Z2892⟩,⟨⟨Z314,Z4099,Z314,Z314⟩,Z1161,(R u109 Z2097 109),Z3327⟩,⟨Z524,(R (R Z1363 u31 31) u59 59),Z2272,Z3665⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),(R (R (R Z1654 u94 94) u95 95) u128 128),Z2646,Z3918⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4022,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z983 18),(R (R Z1982 u47 47) u55 55),(R u57 Z2968 57)⟩,⟨⟨Z340,(R Z4123 u62 62),Z340,Z340⟩,Z1197,(R u98 Z2163 98),Z3434⟩,⟨Z554,Z1394,(R u109 Z2357 109),Z3761⟩,⟨(R u80 Z813 80),Z1764,Z2691,Z3938⟩⟩,⟨⟨⟨Z185,Z4043,Z185,Z185⟩,Z1026,Z2017,Z3071⟩,⟨⟨(R Z377 u16 16),Z4156,(R Z377 u16 16),(R Z377 u16 16)⟩,Z1224,(R Z2221 u111 111),Z3498⟩,⟨(R u80 Z598 80),Z1426,(R (R Z2457 u16 16) u47 47),Z3828⟩,⟨(R u80 Z829 80),(R Z1796 u97 97),(R (R u117 Z2750 117) u125 125),Z3959⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4065,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z1093 18),Z2051,(R Z3122 u128 128)⟩,⟨(R u65 Z443 65),Z1273,Z2253,Z3613⟩,⟨(R u109 Z659 109),Z1490,Z2604,Z3897⟩,⟨(R u82 Z909 82),(R u98 Z1840 98),(R u127 (R u117 Z2834 117) 127),Z3979⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4005,(R u1 Z91 1),(R u1 Z91 1)⟩,Z961,(R u34 Z1924 34),(R Z2907 u128 128)⟩,⟨⟨Z318,Z4106,Z318,Z318⟩,(R Z1179 u95 95),(R u34 Z2128 34),Z3337⟩,⟨Z531,Z1369,(R u109 Z2309 109),Z3684⟩,⟨(R u80 Z752 80),(R u34 (R u1 Z1669 1) 34),Z2655,Z3922⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4027,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z997 82),Z1988,Z3007⟩,⟨⟨Z344,Z4137,Z344,Z344⟩,Z1202,(R (R Z2195 u47 47) u59 59),Z3460⟩,⟨Z558,Z1400,(R u109 Z2362 109),Z3784⟩,⟨(R u80 Z817 80),Z1777,Z2697,Z3942⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z4049 u62 62),(R u1 Z199 1),(R u1 Z199 1)⟩,Z1057,Z2025,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨(R u80 Z388 80),(R Z4167 u62 62),(R u80 Z388 80),(R u80 Z388 80)⟩,Z1228,Z2228,Z3524⟩,⟨Z619,Z1430,(R (R Z2461 u16 16) u64 64),Z3832⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1812 34),(R (R Z2778 u53 53) u62 62),Z3963⟩⟩,⟨⟨⟨Z244,Z4071,Z244,Z244⟩,(R u82 Z1108 82),Z2055,(R (R (R Z3225 u94 94) u125 125) u128 128)⟩,⟨(R u65 Z450 65),(R u18 Z1290 18),Z2257,Z3618⟩,⟨Z665,(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R Z2620 u55 55) u59 59),(R Z3902 u29 29)⟩,⟨(R u82 (R Z916 u66 66) 82),Z1856,(R u127 (R u117 Z2843 117) 127),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4013,(R u1 Z101 1),(R u1 Z101 1)⟩,Z965,(R u98 Z1942 98),(R u61 (R u57 Z2917 57) 61)⟩,⟨⟨Z329,Z4112,Z329,Z329⟩,Z1184,(R u98 Z2145 98),Z3357⟩,⟨Z543,Z1382,(R (R (R u109 Z2325 109) u111 111) u125 125),Z3719⟩,⟨(R u80 Z805 80),(R u98 Z1737 98),Z2670,Z3926⟩⟩,⟨⟨⟨Z158,(R Z4033 u62 62),Z158,Z158⟩,(R u82 Z1007 82),(R Z2008 u111 111),(R Z3016 u121 121)⟩,⟨⟨Z348,Z4142,Z348,Z348⟩,Z1213,Z2204,Z3465⟩,⟨Z563,Z1407,Z2367,Z3792⟩,⟨(R u80 Z821 80),Z1781,(R u117 Z2732 117),Z3946⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4054 u29 29),(R u1 Z211 1),(R u1 Z211 1)⟩,(R u117 Z1064 117),Z2040,Z3100⟩,⟨Z402,Z1232,Z2233,Z3542⟩,⟨(R u109 Z648 109),Z1437,(R (R Z2538 u97 97) u121 121),Z3861⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1826 98),(R u117 Z2787 117),Z3967⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4077,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1129,Z2060,(R (R Z3229 u94 94) u128 128)⟩,⟨(R Z507 u66 66),(R u18 Z1308 18),Z2262,Z3633⟩,⟨Z681,Z1514,Z2629,Z3907⟩,⟨Z934,(R u117 (R u109 Z1886 109) 117),(R u127 Z2850 127),Z3987⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
