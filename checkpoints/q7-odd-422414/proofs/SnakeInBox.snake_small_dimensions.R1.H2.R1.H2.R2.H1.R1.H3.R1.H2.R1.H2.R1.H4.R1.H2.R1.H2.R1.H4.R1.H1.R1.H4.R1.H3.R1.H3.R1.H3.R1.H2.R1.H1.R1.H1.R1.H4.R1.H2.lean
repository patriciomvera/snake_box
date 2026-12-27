import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s2404126 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 132503030849705) (lf 2040009) (lf 3195205)) (node (lf 97317584773261) (lf 68723570860061) (lf 1908965) (lf 3187075)) (node (lf 120409073901723) (lf 7047094345) (lf 9298226494919463764140) (lf 10940039198)) (node (lf 1876149) (lf 62127843434569) (lf 8658034801) (lf 119859250413626))) (node (node (lf 13355786375) (lf 4094107701) (lf 990912328639266970) (lf 3359067)) (node (lf 7748434236364146507923) (lf 1532063) (lf 62129454243913) (lf 86871082516496)) (node (lf 52228882915351) (lf 99739700883462732043010058) (lf 1085497268139327664) (lf 12214255651)) (node (lf 7046897705) (lf 1728595) (lf 3383707) (lf 126457662455886))) (node (node (lf 10403045515) (lf 1515577) (lf 121510733455517) (lf 3178857)) (node (lf 47830836371463) (lf 680003) (lf 9150634525732254580904) (lf 86871619387416)) (node (lf 2214846489) (lf 7315497035) (lf 112434676557187076642734132) (lf 16643981347)) (node (lf 8633913990596238000266) (lf 7852433491) (lf 3260709) (lf 128657491050586))) (node (node (lf 43432789794823) (lf 32439015923739) (lf 6376054815) (lf 3539313)) (node (lf 32437539397651) (lf 56630151012359) (lf 62129722712109) (lf 86871887822876)) (node (lf 417827) (lf 44535523139655) (lf 68727329366109) (lf 16912859260)) (node (lf 15906349229) (lf 14430134471) (lf 3211577) (lf 136354877866086)))) (node (node (node (lf 1204363) (lf 797232803100295312) (lf 1117010369560772760) (lf 3211591)) (node (lf 7674638256168252850312) (lf 8389107757) (lf 57731273482311) (lf 3416479)) (node (lf 1286173) (lf 13490512009) (lf 62129722499121) (lf 113260301500446)) (node (lf 56628540137479) (lf 14027448521) (lf 3187075) (lf 128655343566906))) (node (node (lf 13356032135) (lf 7852171285) (lf 1810525) (lf 3244381)) (node (lf 1237015) (lf 102266796621982) (lf 66528037642313) (lf 102264245534736)) (node (lf 10551960966121102950414) (lf 113813212455051) (lf 203417436569682) (lf 13825064995)) (node (lf 11879653513) (lf 50033618214931) (lf 3522841) (lf 138552290541646))) (node (node (lf 13624369291) (lf 8120639543) (lf 16980353237) (lf 3359083)) (node (lf 118207768879251) (lf 1679561) (lf 1630362445917470794) (lf 102264782405656)) (node (lf 2214830097) (lf 14027432139) (lf 1135043461982748884) (lf 12215238710)) (node (lf 7315234859) (lf 16443416787) (lf 3211559) (lf 15435874405))) (node (node (lf 113811198713999) (lf 1414163272302936090) (lf 1712289) (lf 3506547)) (node (lf 50029859659795) (lf 113812943986823) (lf 68727060930605) (lf 102265050841116)) (node (lf 1466531) (lf 12322848423588720623686) (lf 14020102025498287898684) (lf 117659958689846)) (node (lf 97318524477583) (lf 1761493) (lf 3506491) (lf 138554169589866)))) (node (node (node (lf 1105927) (lf 3959857203) (lf 50033349713947) (lf 3490127)) (node (lf 5570224147) (lf 139100906021037) (lf 1612345298024710182) (lf 3383707)) (node (lf 8117288054694580748428) (lf 1646729) (lf 13577380161132188794928) (lf 15369224222)) (node (lf 127005875364007) (lf 132505178595473) (lf 3293443) (lf 14362001475))) (node (node (lf 1812062219) (lf 31339772796967) (lf 68725718556701) (lf 3162467)) (node (lf 30238650343447) (lf 1441184869865881632) (lf 108807751488355205353373736) (lf 9664503824)) (node (lf 88521357582479) (lf 120410416439435) (lf 2007157) (lf 14630469667)) (node (lf 58827831861259) (lf 120410953392339) (lf 3359007) (lf 126458199326806))) (node (node (lf 774704907479523466) (lf 8120639529) (lf 16980353181) (lf 3244397)) (node (lf 1253401) (lf 1876173) (lf 129758144512170) (lf 119856968712216)) (node (lf 10805829785) (lf 14832771277) (lf 2039929) (lf 14362722390)) (node (lf 7315365933) (lf 16443482325) (lf 3309867) (lf 16107044965))) (node (node (lf 113811198697607) (lf 846779546229620890) (lf 106993846205060452603936802) (lf 3342709)) (node (lf 85232590831888008332066826) (lf 127007486173319) (lf 139104396091627) (lf 10469810204)) (node (lf 1384611) (lf 114912858300615) (lf 139104597278908) (lf 126456051843126)) (node (lf 1450033) (lf 2040023) (lf 3375425) (lf 1450033)))) (node (node (node (lf 2617368583) (lf 3959840787) (lf 12765570287405265141786) (lf 3424599)) (node (lf 14161191059) (lf 851282596235411612) (lf 127558852591782) (lf 3506559)) (node (lf 1302559) (lf 58829979639883) (lf 132506990739664) (lf 136350046027806)) (node (lf 3825541159) (lf 14027399313) (lf 3449251) (lf 117661569302606))) (node (node (lf 5033385995) (lf 1396146674501828630) (lf 14832853197) (lf 3408231)) (node (lf 30238650327059) (lf 1441222253261226016) (lf 136904835915977) (lf 131951059927056)) (node (lf 18144022470681) (lf 1053955576194228362) (lf 8389566549) (lf 15704342563)) (node (lf 129205167055019) (lf 117661972979858) (lf 3522847) (lf 138552827412566))) (node (node (lf 17043571204107) (lf 1116994424494424216) (lf 6376087639) (lf 3408241)) (node (lf 1269787) (lf 47834058006599) (lf 129207784521898) (lf 128653061865496)) (node (lf 10805780625) (lf 14832738445) (lf 1693423836756508728) (lf 15436464230)) (node (lf 12685025453) (lf 1540282755446358086) (lf 3408183) (lf 16912449637))) (node (node (lf 26940249612303) (lf 4094124061) (lf 860261) (lf 3424633)) (node (lf 120407060603019) (lf 1035945575462789254) (lf 139104396091597) (lf 131951865233436)) (node (lf 1482921) (lf 114363102445710) (lf 25636634718) (lf 138550679928886)) (node (lf 7583703081) (lf 16711868569) (lf 3506497) (lf 7583703081))))) (node (node (node (node (lf 1138823) (lf 132503030849681) (lf 1646745) (lf 3227973)) (node (lf 7674566190327676371080) (lf 4094074909) (lf 1941733) (lf 3219847)) (node (lf 120409073868947) (lf 7047028745) (lf 9298240007367613317292) (lf 11678236702)) (node (lf 1026919682631073954) (lf 62127843434513) (lf 1056889) (lf 12483076154))) (node (node (lf 10134610055) (lf 7852204085) (lf 120960977617050) (lf 3391835)) (node (lf 86321931657363) (lf 1499311) (lf 62129454243881) (lf 9663963152)) (node (lf 10551681742394114621454) (lf 99740291233316286277107722) (lf 7852548179) (lf 12215148598)) (node (lf 11879653543) (lf 5839167571) (lf 3375377) (lf 128656685744206))) (node (node (lf 11476787339) (lf 3825655861) (lf 139103053766861) (lf 3211625)) (node (lf 47832447049751) (lf 811075) (lf 9150666052578913616040) (lf 10200834072)) (node (lf 2214846481) (lf 6241787981) (lf 139104933028053) (lf 16644333688)) (node (lf 1417261) (lf 7852499029) (lf 3309861) (lf 131956025983066))) (node (node (lf 113809185431691) (lf 11584825526706189451290) (lf 6375989279) (lf 3359091)) (node (lf 32437539397643) (lf 98530627489893313900199942) (lf 68726792478797) (lf 10469269532)) (node (lf 811043) (lf 44535523106831) (lf 14020102025498824900700) (lf 102266795671606)) (node (lf 15906218125) (lf 14430134423) (lf 3359035) (lf 138553901154406)))) (node (node (node (lf 1335435) (lf 1466419) (lf 1794139) (lf 3342667)) (node (lf 1204243) (lf 8389107741) (lf 57731273482279) (lf 3441021)) (node (lf 85837127663781805736280076) (lf 1712329) (lf 62129454063665) (lf 117658348077086)) (node (lf 10846928731713944436742) (lf 132505178595529) (lf 3195139) (lf 131953878499386))) (node (node (lf 92918464454791) (lf 12685090997) (lf 68725718605909) (lf 3342685)) (node (lf 17044108140563) (lf 4094107697) (lf 66528037642281) (lf 113259361976336)) (node (lf 10551960965571011592206) (lf 129207314784459) (lf 203417436569650) (lf 13825761358)) (node (lf 15637815465) (lf 5839151123) (lf 3244315) (lf 119861129461846))) (node (node (lf 13624500363) (lf 66524279136281) (lf 14832803997) (lf 3391851)) (node (lf 118209782145171) (lf 1745097) (lf 1630362445917470762) (lf 10201096216)) (node (lf 2214797329) (lf 14832738507) (lf 1135043461982748852) (lf 12483674170)) (node (lf 4094042157) (lf 1810645) (lf 3309863) (lf 15436914790))) (node (node (lf 113810124955787) (lf 1414162721943142426) (lf 14765654176) (lf 3539315)) (node (lf 32437673615371) (lf 127008023060679) (lf 110016382146554406048989228) (lf 113260167282716)) (node (lf 1859747) (lf 12322848423588720623630) (lf 139104127525053) (lf 119858981978166)) (node (lf 11879702671) (lf 16711868629) (lf 3522875) (lf 136355548954736)))) (node (node (node (lf 1006706695) (lf 32439284424723) (lf 12765570287955625001034) (lf 3342675)) (node (lf 3422773267) (lf 139100906021021) (lf 127558852821190) (lf 3408255)) (node (lf 8117414157133615939732) (lf 1663051) (lf 13577380161131920359472) (lf 126454441230366)) (node (lf 127005338427527) (lf 16174948557) (lf 3326211) (lf 16107044931))) (node (node (lf 2885804043) (lf 31339772796951) (lf 68725718491165) (lf 3260771)) (node (lf 47830836387863) (lf 1441222253529727024) (lf 136905372803303) (lf 15369109520)) (node (lf 10805829775) (lf 129206509461643) (lf 8389599349) (lf 14631067738)) (node (lf 10994520700901422022666) (lf 118211795902611) (lf 3408159) (lf 128657222615126))) (node (node (lf 918828891648401546) (lf 8120639513) (lf 139103053717661) (lf 3342701)) (node (lf 84626873552489231146975240) (lf 1876181) (lf 1062978719843958954) (lf 10201374744)) (node (lf 10805829777) (lf 15906513101) (lf 1693423836756607080) (lf 14631157850)) (node (lf 11879686315) (lf 1761367) (lf 3211569) (lf 16108003440))) (node (node (lf 113811198828687) (lf 1548349) (lf 126459139874978) (lf 3252619)) (node (lf 85232590957988797898440714) (lf 127008023044231) (lf 132507057873101) (lf 15369207836)) (node (lf 1417379) (lf 114363102478534) (lf 139104060407996) (lf 128655075131446)) (node (lf 3288702993) (lf 1761433) (lf 3408193) (lf 3288702993)))) (node (node (node (lf 4764852231) (lf 92484965266054652776169490) (lf 121510733439179) (lf 3473751)) (node (lf 12013723795) (lf 1135011022429913260) (lf 127008761233574) (lf 3539327)) (node (lf 18144022454295) (lf 50033081278475) (lf 132506990739632) (lf 138549069316126)) (node (lf 3825606697) (lf 132505178546321) (lf 3482023) (lf 119860592590926))) (node (node (lf 5033517067) (lf 1396146674501730326) (lf 16980353243) (lf 3424615)) (node (lf 47830836371475) (lf 11806492700915523780640) (lf 136904835915945) (lf 136349106503696)) (node (lf 18144022470673) (lf 1053962173263995018) (lf 8389566517) (lf 15704809578)) (node (lf 129204361715851) (lf 119860996235410) (lf 3178789) (lf 14630559834))) (node (node (lf 17043571204103) (lf 1531963) (lf 6376087631) (lf 3441009)) (node (lf 17044376608787) (lf 56630151028807) (lf 1941613) (lf 131951596797976)) (node (lf 725166411895472272) (lf 15906480269) (lf 16712114409) (lf 15704899690)) (node (lf 11879686285) (lf 1540282755446358038) (lf 3424567) (lf 16913309820))) (node (node (lf 44533509398543) (lf 8389107771) (lf 893029) (lf 3449251)) (node (lf 120409073885339) (lf 1646665) (lf 139104396091565) (lf 136349911810076)) (node (lf 1876137) (lf 113813011087502) (lf 8658067577) (lf 12482797626)) (node (lf 7583703057) (lf 2040021) (lf 3522881) (lf 7583703057))))) (node (node (node (node (lf 1204359) (lf 132503030833297) (lf 2039961) (lf 3293509)) (node (lf 7674638247921714299016) (lf 8389107765) (lf 2007269) (lf 3375485)) (node (lf 120409073868939) (lf 14027399367) (lf 1974385) (lf 100066161770526)) (node (lf 1368103) (lf 14027448525) (lf 1056881) (lf 15369453626))) (node (node (lf 11208351879) (lf 4094074901) (lf 120960977551514) (lf 3440987)) (node (lf 117108525670547) (lf 1499295) (lf 66527500755017) (lf 11678122000)) (node (lf 10551960966121102983190) (lf 120410416455883) (lf 7852548147) (lf 12482723875)) (node (lf 15637749927) (lf 6107603027) (lf 3211543) (lf 131955220676686))) (node (node (lf 13624270987) (lf 3825655849) (lf 121510733389981) (lf 3260777)) (node (lf 47832446984199) (lf 630857) (lf 1925227) (lf 11678187544)) (node (lf 18143888220177) (lf 7315529805) (lf 139104933028021) (lf 16912449571)) (node (lf 3288703019) (lf 1745107) (lf 3326245) (lf 136354072559706))) (node (node (lf 113809185431687) (lf 1414163272303001642) (lf 1810641) (lf 3391859)) (node (lf 50031738724379) (lf 118211393167559) (lf 68726792478765) (lf 11678220316)) (node (lf 1368227) (lf 52232104534087) (lf 14020102025498824900668) (lf 12214362166)) (node (lf 11879702699) (lf 14430036119) (lf 3391803) (lf 131957099724906)))) (node (node (node (lf 1335443) (lf 32439284441139) (lf 51133398278219) (lf 3440975)) (node (lf 1812111379) (lf 95509714816837451367415836) (lf 1612345848116297798) (lf 3539325)) (node (lf 103914654638235) (lf 15638077641) (lf 13577380161132188991568) (lf 119857371365406)) (node (lf 10847144904496058220550) (lf 16174948559) (lf 3227907) (lf 136351925076026))) (node (node (lf 900812294652502150) (lf 16443220149) (lf 68725718605901) (lf 3318163)) (node (lf 47830433718291) (lf 4094107681) (lf 108807456308923179341512744) (lf 117657408552976)) (node (lf 88521357615247) (lf 120410282221707) (lf 203417436438578) (lf 14362001443)) (node (lf 1400875) (lf 6107586579) (lf 3277083) (lf 14362124374))) (node (node (lf 95118293082253) (lf 3825639449) (lf 16980353229) (lf 3457387)) (node (lf 118209782145159) (lf 1876169) (lf 1630361895557480490) (lf 113259898847256)) (node (lf 88521357631633) (lf 15906480331) (lf 1117027413064843444) (lf 1425475)) (node (lf 3288702989) (lf 2007253) (lf 3162411) (lf 15704342629))) (node (node (lf 113811198697611) (lf 12685107355) (lf 1859683) (lf 3178869)) (node (lf 50029859659787) (lf 127008023109831) (lf 110016824868412175078228012) (lf 117658213859356)) (node (lf 368681) (lf 12322848423588720590862) (lf 139104597410012) (lf 12214640694)) (node (lf 11745452175) (lf 14430150809) (lf 3277117) (lf 138554572243056)))) (node (node (node (lf 1543577607) (lf 3959873587) (lf 12765570287955625000986) (lf 3359063)) (node (lf 5570256915) (lf 139100905971869) (lf 127558852821158) (lf 3441023)) (node (lf 8117414157133615939724) (lf 50033081294923) (lf 132507057856721) (lf 128653464518686)) (node (lf 6715398561535624495238) (lf 14027432081) (lf 3350935) (lf 16643981379))) (node (node (lf 5033287691) (lf 30239992635415) (lf 12839352759550854397980) (lf 3309923)) (node (lf 47830433718279) (lf 1441222253529727008) (lf 132506789404873) (lf 126453501706256)) (node (lf 720663361889681550) (lf 129207314768011) (lf 8121131093) (lf 15435874339)) (node (lf 10994736873683535806474) (lf 120410819158163) (lf 3440927) (lf 131955757547606))) (node (node (lf 918828892453707914) (lf 94300641405253634983526424) (lf 139103053652125) (lf 3285391)) (node (lf 10330428900450345598996) (lf 125358554317000) (lf 129758144315562) (lf 15369175064)) (node (lf 10805813401) (lf 14027432077) (lf 13872528070710125199416) (lf 1425509)) (node (lf 12684992683) (lf 52232641470487) (lf 3277107) (lf 16643981413))) (node (node (lf 6420178585566483398790) (lf 4094124085) (lf 128658163130530) (lf 3375481)) (node (lf 120407194837147) (lf 963883583378350214) (lf 139104127639757) (lf 126454307012636)) (node (lf 1482915) (lf 936862535504150670) (lf 1139544861982818492) (lf 131953610063926)) (node (lf 7583703085) (lf 16711868617) (lf 3440961) (lf 7583703085)))) (node (node (node (lf 2617434119) (lf 3825639475) (lf 120410684874907) (lf 3490135)) (node (lf 14161240211) (lf 1532087) (lf 1908841) (lf 83572547584016)) (node (lf 18144022421519) (lf 58829174300683) (lf 132506990543024) (lf 1425443)) (node (lf 3288670217) (lf 16174948497) (lf 3514795) (lf 13825253454))) (node (node (lf 10403029131) (lf 1396146124410372118) (lf 14832853149) (lf 3457383)) (node (lf 47832446984211) (lf 581699) (lf 136905372803273) (lf 138548129792016)) (node (lf 2214846493) (lf 1679437) (lf 68727597867093) (lf 16107044899)) (node (lf 6862972516324592599178) (lf 1744981) (lf 3195173) (lf 15369715802))) (node (node (lf 43432789811215) (lf 33539064487979) (lf 6376087583) (lf 3457393)) (node (lf 32437673631771) (lf 56630687948871) (lf 68727060930667) (lf 136349643374616)) (node (lf 319523) (lf 8707854109071898132620) (lf 136905574121656) (lf 16107552880)) (node (lf 15906250925) (lf 1540282755446259734) (lf 3506487) (lf 128658296356966))) (node (node (lf 82209907429036952849072136) (lf 33539064504349) (lf 958565) (lf 3473785)) (node (lf 120407194820755) (lf 5436416071) (lf 139104127393965) (lf 138548935098396)) (node (lf 1482925) (lf 1712209) (lf 8658067569) (lf 113262180548666)) (node (lf 11216124826914660876304) (lf 1745049) (lf 3547567) (lf 11216124826914660876304))))) (node (node (node (node (lf 1335431) (lf 132503030800529) (lf 16711753881) (lf 3342661)) (node (lf 7674638256168252850316) (lf 4094009373) (lf 1892455) (lf 3391869)) (node (lf 6862900449933387776138) (lf 1646791) (lf 62129722695729) (lf 102265185058846)) (node (lf 56628540153895) (lf 132505178595533) (lf 3162371) (lf 126456320278586))) (node (node (lf 13355835527) (lf 7852236853) (lf 120410617757850) (lf 3490139)) (node (lf 954862087250813074) (lf 1433759) (lf 66527500754985) (lf 100065222246416)) (node (lf 10551960966121102983182) (lf 129206509478091) (lf 7852417075) (lf 12483584058)) (node (lf 12416589993) (lf 6107619411) (lf 3490073) (lf 136353267253326))) (node (node (lf 11476885643) (lf 3825655833) (lf 139103053766813) (lf 3342697)) (node (lf 84023517546404981246148614) (lf 11953940565911115726914) (lf 58830516477995) (lf 100065759117336)) (node (lf 2214830105) (lf 7315628109) (lf 139104664330421) (lf 16912769148)) (node (lf 4094009387) (lf 14832804051) (lf 3162407) (lf 138553095848026))) (node (node (lf 113810124972175) (lf 1414163272303001626) (lf 1810593) (lf 3424627)) (node (lf 32437673615379) (lf 127007486189767) (lf 68727060930637) (lf 100066027552796)) (node (lf 1400995) (lf 43435743043599) (lf 14020102025498824769596) (lf 113261912113206)) (node (lf 97318524510351) (lf 118211594469526) (lf 3440955) (lf 136355146301546)))) (node (node (node (lf 89070240874630) (lf 3691421747) (lf 51133398278171) (lf 3457359)) (node (lf 3422740499) (lf 139100906021045) (lf 1612345848116297766) (lf 3359103)) (node (lf 121506572230797) (lf 1908937) (lf 13577380161132188991536) (lf 10604027934)) (node (lf 127005338443943) (lf 14027448465) (lf 3260675) (lf 138550948364346))) (node (node (lf 1006739467) (lf 1499191) (lf 68725718605853) (lf 3514795)) (node (lf 17044108140551) (lf 3825606689) (lf 108807751456828358694338600) (lf 119856431841296)) (node (lf 10805829787) (lf 129207314800843) (lf 203416228479026) (lf 14362632278)) (node (lf 58827831877675) (lf 102157552558725185994768402) (lf 3490077) (lf 15369683030))) (node (node (lf 112710479126669) (lf 8120639541) (lf 14832738461) (lf 3178861)) (node (lf 7896026202252887867526) (lf 1745101) (lf 129758144512202) (lf 117657945423896)) (node (lf 10805829789) (lf 13758980237) (lf 1135041811574325428) (lf 13825851470)) (node (lf 7315267629) (lf 1745045) (lf 3244331) (lf 15705350250))) (node (node (lf 113810124955783) (lf 12550758555) (lf 7181492323) (lf 3277173)) (node (lf 50031738740763) (lf 118211393151111) (lf 110016824881924623227781164) (lf 119857237147676)) (node (lf 10773348927599370633250) (lf 12322848423038629232654) (lf 139104597409980) (lf 15369420854)) (node (lf 792729753094504590) (lf 1761481) (lf 3350935) (lf 138555109113976)))) (node (node (node (lf 1543626759) (lf 3691405331) (lf 12765570287955624935450) (lf 3408215)) (node (lf 5570453523) (lf 139100905906333) (lf 1044962122311188646) (lf 3473791)) (node (lf 8117414157133615890572) (lf 58829174317131) (lf 132507057660081) (lf 131951999451166)) (node (lf 3288670247) (lf 16174948553) (lf 3416479) (lf 16912449603))) (node (node (lf 2885902347) (lf 1396146674501828646) (lf 14832853205) (lf 3359079)) (node (lf 47832447000599) (lf 1441222253529661472) (lf 132506789404841) (lf 128652524994576)) (node (lf 1318945) (lf 981897982156300426) (lf 8121131061) (lf 15436374118)) (node (lf 129204361732267) (lf 120410953375891) (lf 3490079) (lf 136353804124246))) (node (node (lf 1171471) (lf 833265998702641304) (lf 9298154428528259072156) (lf 3375473)) (node (lf 10330428900450345598984) (lf 1630279) (lf 1062978719843958954) (lf 126454038577176)) (node (lf 10805813393) (lf 15906611405) (lf 1693423836756607032) (lf 1876142)) (node (lf 15906218155) (lf 47834326425623) (lf 3359031) (lf 16644874360))) (node (node (lf 26939175854089) (lf 4094124077) (lf 827491) (lf 3408249)) (node (lf 120407060603027) (lf 1035941177416278150) (lf 139104127639725) (lf 128653330300956)) (node (lf 1417385) (lf 114363102478478) (lf 1056863) (lf 136351656640566)) (node (lf 3288670225) (lf 14430052505) (lf 3473729) (lf 3288670225)))) (node (node (node (lf 4765048839) (lf 4094074931) (lf 120960977617098) (lf 3539287)) (node (lf 14161436819) (lf 1532079) (lf 66528037642343) (lf 85771570872336)) (node (lf 17044242358287) (lf 58829979607051) (lf 132506722107568) (lf 1425571)) (node (lf 7046832169) (lf 8855378520966094717072) (lf 3547567) (lf 15369617486))) (node (node (lf 13624254603) (lf 828762948696850582) (lf 139103053766869) (lf 3506535)) (node (lf 30238650327047) (lf 614467) (lf 136905372803241) (lf 85772107743256)) (node (lf 18144022437905) (lf 6241755211) (lf 68727597867061) (lf 16107462768)) (node (lf 8633913991695816810658) (lf 6241820755) (lf 3227941) (lf 126458467762266))) (node (node (lf 43432789794827) (lf 33539064487963) (lf 6376054863) (lf 3482023)) (node (lf 50029859676187) (lf 47834057990151) (lf 62129722712141) (lf 138548666662936)) (node (lf 352291) (lf 1695823) (lf 2072701) (lf 16644423800)) (node (lf 12684992653) (lf 12617996332616565440534) (lf 3522871) (lf 131956831289446))) (node (node (lf 97317584773263) (lf 68723570860077) (lf 1876195) (lf 3539321)) (node (lf 120407194820747) (lf 7047028807) (lf 8855504637150434525356) (lf 10603487262)) (node (lf 1876141) (lf 62127843434573) (lf 1056893) (lf 117660227125306)) (node (lf 132503030849709) (lf 16711852185) (lf 3178821) (lf 132503030849709))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x123a3f8c1fb0d49 0xb523f9c15d02c6 0xc141bb47f58616 0x1a4431b47f786f6) (w 0x16c634885b08c6f 0x1fee09287f98be2 0x4923fec6910be1 0x167c2fd47ff81de)) (q (w 0xae42ce85f88bf7 0x19ec33c45f98b6e 0x196a401c5f51003 0xae233cc6790cf6) (w 0xfdc16a480583f6 0x201e24f855287ef 0x20263df80ef0f0d 0x202e2d0868f0af1))) (q (q (w 0x1a3a406c6910ce9 0x18dc33a480f8d22 0x204624f8807091a 0x18f2409c6910bc5) (w 0x205e24888158b36 0x15e4407c80f0ce9 0x203640685d69033 0x130a40dc32f083d)) (q (w 0xd243fa44c3834a 0x195a40ec3790feb 0x16e240fc68f0d22 0x19cc32848218b3e) (w 0x15e2276c4ed0b7e 0x167c34d48238d32 0x1be22dcc5b90af2 0xb5c1bc482584f2)))) (q (q (q (w 0xad413c86ee904f 0x20ae07781269053 0xde240ec81d06f5 0x92411b482d871e) (w 0x20c613d82b2905f 0x1462419c8130be1 0xf143fa483589e2 0x1094211846b106f)) (q (w 0x18a433986029073 0x133a314c435058e 0x1cbc007483b89e2 0x183e32f860e907b) (w 0x176a308c62f0c21 0x1a242f945998b32 0x20fe15b85db8d0e 0x1882420c4590e19))) (q (q (w 0x16742f448438d22 0x179634485e4908b 0x211431348478b66 0x1cce399800e908b) (w 0x3a424c8430d09 0x1c9c007484b8e8e 0xb1c2ca86068e4f 0xe2416a484d8b8a)) (q (w 0x21461768372909f 0x15e2427c439109d 0xe1423546958d2a 0x100c1fe82d5089a) (w 0x113422482d490a7 0x110c192842490ab 0xfb61f683f690af 0xfde3de88530f35))))) (q (q (q (q (w 0x216622d845f0f55 0x1ee242dc38505a9 0x1e6242ec71b08c2 0x1c2a42fc70908c2) (w 0x217e42f846308be 0x155a430c6910bad 0x21842f848639006 0x219e2ce85dc90cb)) (q (w 0x21a624184850ad9 0x10ec235841f0fea 0x186633d861890d7 0x21be1ee886d8b6a) (w 0x19d4438c6910c29 0x21d62cc85b490e7 0x3a43bc3530ad9 0x197c34b47238e46))) (q (q (w 0x1da412487b690f3 0x21f622182d490f7 0x1a1a43fc2150479 0x16742db48818d12) (w 0x16de3fe86148b3b 0x5bc2f086830b79 0x1d9c42987788bc3 0x10ec1fb46158ede)) (q (w 0x1ebc39781829107 0x120c242856e8e5f 0x1f6c3a38182910b 0x5bc2ca85c48e8f) (w 0x165c332852c8b2b 0x171619884248b2f 0x1352443c2a10ec5 0x13b40b748898372)))) (q (q (q (w 0x222e10a826689db 0x2152446c2150d8d 0x1a24311488f872e 0x1c62449c6171123) (w 0x12cc3f648958b06 0x160c3db48978fc6 0x1ea41c687ec9133 0x227640a861a9137)) (q (w 0x227e38184610ea1 0xde41b9804500e9 0x1c4423087ae80eb 0xdcc1a582d49143) (w 0x21bc09448a388d6 0x229e3818751114b 0x1832451c3851145 0x118c381460d8cf6))) (q (q (w 0x210438548a98e9e 0x118422e87aa9083 0xcc420f48419082 0x22b61d387be9157) (w 0x22be13d82790df9 0x15e415b87fd0d1d 0x1bd23fec28b0d1f 0x1d82458c78704f2)) (q (w 0x1f12459c6e50516 0x1e9a45ac71908ba 0x1eda45bc71908c6 0x4a245cc71908c2) (w 0x178412a45f98bf2 0x1c7c00742558faa 0x1c7e395800e8bc3 0x147a395c46f0e29)))))) (q (q (q (q (q (w 0x130245dc1a3034a 0x22f628e851b061a 0x1e1c38980dd0de9 0x1a663178698917f) (w 0x1572460c5b90251 0x147a461c481090a 0x1972462c30b061e 0x135423a48c78b36)) (q (w 0x78426a48c98092 0x1a4432448cb83aa 0xde2466c6750c93 0x19ec33348cf85e2) (w 0xcea2f3c5e70ccf 0x1a4433148d18692 0x159a46ac5f111a7 0x69c10448d78a66))) (q (q (w 0x159c2ed82b4834f 0x236646986568bb7 0x236e33286890bb1 0x140246ec6750ab1) (w 0x220433b45018906 0x23862aa856311bf 0xad4471c83304cd 0x239e340858691cb)) (q (w 0x23a60b780010b76 0x1c62475c5350aad 0x1a2433248ed8a66 0x23be46986748ccb) (w 0x23c629588db0471 0x198c2d086750aad 0x155a479c5770cc7 0x14b41ea8239101a)))) (q (q (q (w 0x1f9a1eac57711e6 0x23b438d48f38492 0x16242c3800091db 0x162618282f88b0f) (w 0x14b232cc8810cb1 0x20342ac48f58a66 0x16241bb48f78476 0x178c445458986f6)) (q (w 0x8e22f1c5f10b42 0x16842eb88f9842a 0x175e15a85a18be2 0x23ee12382490db9) (w 0x9ec15a883304d1 0x40421148fd8aee 0x167e2cf85ea91ff 0x11ce0b5847f08e5))) (q (q (w 0x17ae023804909b1 0xf52480c32f06f5 0x92415c49038a66 0x241e24f8558920b) (w 0x17da484c4f109a1 0x9e4472459b8b36 0x166c32e48e58aee 0x14c413985708b37)) (q (w 0x242e278856c8cbb 0x14ba486c21511c9 0x10fc43e490f842a 0x153243ec41f087f) (w 0x219411c4911879a 0x40c2114913856a 0x193632f864c922b 0x197e2b9822d0ad9))))) (q (q (q (q (w 0x192a48bc4db0ad9 0xf241dc464b8d12 0x246e2cf82649233 0x15ca48ec4b50a31) (w 0x14cc3d4491f87a2 0x213e21b884e9243 0x248e03780730bc1 0x2012492c32f084d)) (q (w 0x150c2b848058aee 0x107c08183b8924f 0x1fc43ae4929884a 0x241e2bb89069257) (w 0xb52496c4dd0ad1 0x24be1f382e507d2 0xbde1f3830705ed 0x18ea498c4dd0a21))) (q (q (w 0xbb41bd467b8cf6 0x24d621c84249267 0xb5249bc04106ed 0x10e420f49398872) (w 0x24f61e582d49277 0xdda49fc3510616 0xb941b9494180e6 0x25161a584229287)) (q (w 0x146428e81ab0981 0x25261e682d4928f 0x252e1f483ef05a9 0x11aa177c2ef07cd) (w 0xf2c211494d829e 0x100416a494f85aa 0x254e099846a92a3 0x14cc2ab88ef0a59)))) (q (q (q (w 0x24e621b893892ab 0x216a4abc13306ed 0x19c1ba485b8712 0xe341b94959871e) (w 0x1e7c22d87bc92b7 0x447385fe92bb 0x84c47445ff858e 0x116c3e24213841a)) (q (w 0x5c400748e78f4e 0x257e1cb82d482e3 0x25863b5845b0ecd 0x258e366845b0da1) (w 0x21643cd84590f31 0x1ebc22f879e90b3 0x2136426816e92cb 0x11aa4b3c1f10a41))) (q (q (w 0xf342b649698616 0x25b61e2841e92d7 0x25be3d1845f0f65 0x25c6356845f0d55) (w 0x25ce3a7845f0ea1 0x25d63da845f0f49 0x25de3a884590ea5 0xdca4bcc30705e9)) (q (w 0x10ec2b8497b865e 0x25fe18383e692fb 0x260611c88650571 0x4924a2c945084d) (w 0x16ca4c1c4610166 0x203c2ab49858d12 0x261e299880f8af2 0x104c4c4c8910d25))))))) (q (q (q (q (q (q (w 0xc6c2ff498b8af2 0x7842b64315862a 0x107c0248338931b 0x21d4094498f8846) (w 0xa2c15a49918472 0x218c15a49938afe 0x98429749958b06 0x13742644261899a)) (q (w 0x84184802c932f 0xc26259851e8043 0xb52311c9850c45 0x147a4c2c40307fa) (w 0xae42ac81f1093a 0xfec4a8499984a6 0x257e1c9895e92a3 0x1fd416a835309a5))) (q (q (w 0x37409244d38616 0x267617683e69337 0x267e1bc802500e9 0x156249bc049126d) (w 0x133a4d0c6c504a6 0x18724d1c32709ea 0x8e2433c23910ce 0x269e09289a590ea)) (q (w 0x26a61ed886d0251 0x30c437c86f0249 0x15e434c861c9357 0x15e24d6c3dd0d33) (w 0x1a2434949af8d26 0x158c343c5790d0e 0x181e30382c68d13 0x18f2349c6850ac9)))) (q (q (q (w 0x127c246857910f2 0x18bc30e463d8eba 0x21e606189ac8c3b 0x9ac4d6c59f0d35) (w 0x19e428649b18af2 0x17f42ef4679900e 0x15e411c869b0bbf 0x26d614086e49367)) (q (w 0x26de1bb802706e5 0x1c0a4dcc28104cd 0x26dc17c49bb80ce 0x206440349bd86e6) (w 0x27060a88702937f 0x15e24e1c0c30249 0x564362481f903e 0x143c2ac87f104a6))) (q (q (w 0x12324e2c6570cea 0x180c16349c7893e 0x125401482f48c07 0x272624e82f58926) (w 0x130e24984c30935 0x1b1249dc32b1275 0x10141ee89cb8166 0x181630282c6939b)) (q (w 0x109a313c62f0c4d 0xa8438149cf820a 0x26b42bc49d18e96 0x274e24e848c935b) (w 0x1d724eac0c30471 0x18f43ac49d7937e 0x275e4eb87588c7b 0x274606f80e513a1))))) (q (q (q (q (w 0x1344267804b066d 0x26b64d68266866f 0x206a306c60d0c75 0x105231dc977086e) (w 0x11aa4c4c5791312 0x12cc28c49d98796 0x2776459856693b7 0x105431086910d0a)) (q (w 0x1d84372845b01be 0x1a4602e81268c43 0x15220cac1650329 0x12142a64549890a) (w 0x153e242854e8a9b 0x6f223ac16b08e9 0x59c0df41bd82ce 0x7060b381c0837f))) (q (q (w 0x13fa2a5c4850a95 0x120c28144ff8906 0x130624084c08a07 0x2442491c06b1245) (w 0x57c0da4911890a 0x201e2c08806836b 0xc8a256c4790959 0xafc1904323857e)) (q (w 0x12be23c84ae8643 0x1502258c4790961 0x58410d454188fa 0x62e0ae818a8437) (w 0x13aa277c47b09dd 0xb041d744eb88f6 0x6ce0af81b2875f 0xb8a0c6c15d0319)))) (q (q (q (w 0x58c23842e3857a 0x1ffe22e87fe88e3 0x952408c5811021 0x5ac46442558e82) (w 0xafe15f83149193 0x1ff218ac2c91145 0x11844e647fd8afe 0x229e44f88a69147)) (q (w 0x22c8c5910001 0x162c00045938b26 0x16362c680008b17 0x5ba000c58f0001) (w 0x16f40b7458f8b76 0x16f62df816e8b77 0x5ba2dfc5c102dd 0x1804163416f8b86))) (q (q (w 0x170634d8578858f 0x169a2bcc6970af1 0x18bc2d745a78c5e 0x16a62fe85a88b5f) (w 0x171a2e1c6810c61 0x1a042e645c78d02 0x162e341858a8b9b 0xb1a2ddc6830b75)) (q (w 0x19cc2c642c78d06 0x16f633985bc8b1b 0x18ca2fec6730c05 0x195432246018caa) (w 0x632a80008c07 0x16422dfc6550b7d 0x18b430245918c5a 0x164e2f785928c0b)))))) (q (q (q (q (q (w 0x3a0b2c165001d 0x5ac007417582ea 0x59e0b3800e82d7 0x3a0b4c169001d) (w 0x1c04007417382e6 0x18b639b800e8bdf 0x3a317c73f001d 0x1cec00746318e86)) (q (w 0x1e0038182801f 0x60a005c00b0305 0xb0c238400d801a 0x11fc23a418388ee) (w 0x11d62bf883088e3 0x2322319c4611385 0x118443c4047808e 0xc5616883148c8b))) (q (q (w 0x268232ac89d0919 0xb5c1b9467387e6 0xf7c08f836e8d03 0x224430c860f0832) (w 0x1a0e4d786950af2 0x147a34bc5e504cd 0x14040ee81770982 0x26e234dc9470983)) (q (w 0xaac2aa470181ca 0x220433a850f0aca 0x15e44d7880b118e 0x1cee13c82b48e6f) (w 0x147239fc2531325 0x116c3a7474386ae 0x20c61c9838513ae 0x213243cc2530571)))) (q (q (q (w 0x159a44ec4a5094e 0x202c2f848c9936a 0x26d640f85109343 0xf6a4dcc59b0a21) (w 0x1022439c55710e6 0x26f24e1c46b02a2 0x1a5c2d949cd864a 0x277e27c89468d2f)) (q (w 0x1c0a4f0c8930831 0x11419d49e3824e 0x279e1bc837313cb 0x146428f81dd0a01) (w 0x27ae0f084fe93d3 0x1fc428849ed8ae2 0x16524f7c37d071e 0x22cc15b49f18512))) (q (q (w 0x212420b49f38fe2 0xa0421780e50ad2 0xb7c16c85fe93eb 0x272623689c893ef) (w 0xe544fcc15708d5 0x26e415b49fb889e 0x27f64d082b89373 0xae4401c8030ab1)) (q (w 0x147428c81f1093a 0x2806125880e93ff 0x260a501c1af1099 0x13744da4a0581be) (w 0x281e495868e936b 0x15cc25b81d90411 0x282627c85190a3a 0x282e06580cd0bc1))))) (q (q (q (q (w 0x1b9413d80fb0e95 0x1c0a506c993056a 0x51c0a086e501ea 0x28361298a0d141f) (w 0x54c0a788b3140d 0xd2420f4a11826e 0x28564e889889427 0x16740924a17874e)) (q (w 0x1a1c2b34a199046 0x105250ec8b31437 0x274420a48499092 0x287e26d833693a3) (w 0xad2439c0b710e5 0x1d5c49e4a219342 0x39442485669447 0x17ec15d48498502))) (q (q (w 0xbe41bc42bb8d1a 0xcec17cc0450006 0x1c042938414944b 0x17944488a278ace) (w 0xa0440589af0d0a 0xa743a54a2981ca 0xf6c2db82b89457 0x1b1438182530166)) (q (w 0x55c0aa814f0fe2 0xa943a445b7826e 0xf62517c703145b 0x18742ce812706ce) (w 0x26bc44884191046 0x269e10a89a69463 0x10bc145883f0acd 0x9cc347483f8a66)))) (q (q (q (w 0x28d60eb85029467 0x1b1251bc4cf09b2 0x1a340ac85fb0e7e 0xa2c41f85670fe2) (w 0x1a3609b8533085e 0x261a39fc21510cd 0xc420c483f84a6 0x163c15f858706d6)) (q (w 0x12a43a780ad016a 0x27bc1ed81f503f2 0x187429b82b30a1a 0x17c432b88910c22) (w 0x202c4d78823101e 0xe9c38e874d0eaa 0x28ba056c25306fa 0xf6c0598867816e))) (q (q (w 0x28e62f8887113df 0x15b413984db0159 0x11ac41f87610ae2 0xf343ae8a23077a) (w 0xfa43a883fd0d8a 0x2b63af875705aa 0xad21dec24b10e5 0x94c2b882731472)) (q (w 0x1b9409b868d0ec2 0x2b43ae83a70b6e 0xff41e687510d8a 0x288c3ab82d507d2) (w 0x4fc4d440ad8ebe 0x27242a948738166 0x9ec51549c98a52 0x14cc1de89950e92)))))))) (q (q (q (q (q (q (q (w 0x9cc5104a2b84a6 0x28e651587610ae2 0x11ac1ce86a50296 0x1d4436283a704a6) (w 0xb541f483fd079a 0x2b43af8a230eae 0x28ee2788336815b 0x1c0c37280df1461)) (q (w 0x28c609b815102aa 0x19d415a865d0aad 0x27bc30f88710bf6 0x1b141298a2b0ec2) (w 0x1324326861a947b 0xc6416e846f07b2 0x94c51c4a3f874e 0xf343a886c5074e))) (q (q (w 0x2b409b83e907fa 0x1d7c511875705aa 0x201c4668996815b 0x209a466c53308de) (w 0x2684506482780ae 0x24dc4db85e09343 0x1744394a39883a 0x29062dc869090e7)) (q (w 0x1d2c521c29d0e91 0x9cc5078a20948b 0x94c4d0876112fa 0x4fc4c149a18846) (w 0x94c4318a0c941f 0x263c48587610a66 0x268436248638846 0x1d4c1e283fd079a)))) (q (q (q (w 0x288c3ab82d5015a 0x1a3437240ad8ebe 0x94c4868a2c8d1b 0x11ac1c786a5028a) (w 0x5164b9889f0ebe 0x19243b089170991 0x265429285f10a66 0x94c13c88e5056a)) (q (w 0xc4c3af8145026e 0x3d43ad874b0dca 0x18ec36280d90202 0x227c4b9841f0846) (w 0xf141fe83cd12ee 0x1d5c16a80ad07d2 0x37434840ad9446 0x5440fe84350e06))) (q (q (w 0x165436285d30c56 0x93c26e84e30b76 0x15940cd81cf04a6 0x9ec15b82b50ace) (w 0x17042f886851042 0x4dc38e87551016 0x10bc42441458a66 0x13a4273884c89c7)) (q (w 0x18ee23884c289cf 0x178607f80fd0bc1 0x2126129827b1329 0x1d4240fc81f0a19) (w 0x27b42b648e5874e 0x108a4f6c543122f 0x150c2b64a0d81b2 0x1d5c1fd82d49447))))) (q (q (q (q (w 0xc4c20f4a2d815a 0xcbc51b4a478742 0x10bc0728a26946f 0xae42cd8512944f) (w 0x1fc443c86c49493 0x15ca43cc13702aa 0x21cc3624a4b845a 0x21ce0ab81550d4a)) (q (w 0x157c299842f0c41 0x8b42a646218dca 0x21e60ab8878949b 0x20042a9849d0a31) (w 0x10a450a4a4f8c4a 0x291250ac44f0dca 0x1b142998a291402 0x28541d3875107e6))) (q (q (w 0x2806214844f0dca 0x20c43a883a71391 0x28b434a88010cce 0xfcc41f86c49063) (w 0x14cc2358831107f 0x154a418ca2d1402 0x13cc28c849d1032 0x20c43af48198a66)) (q (w 0x272652784129063 0x28062b68a4d0ae5 0x28b4226835308d5 0x28b422682cf1402) (w 0x20c63a988310ec2 0x272250ac34b099d 0x262a4e4c3130692 0x61424a498b8632)))) (q (q (q (w 0x8542ac882f093a 0x12b60d084ac9453 0x1156229845505a9 0x2804522c3cb12d5) (w 0x293e26e8562949b 0x124a275c65109d5 0x14aa175c2eb096a 0xc3428d465188da)) (q (w 0x5c1b74a518a3a 0xda2529c2df07ba 0x124a52ac343067e 0x12b42ab4a5785ae) (w 0x11b424944ad8aa6 0xcac2674a598a52 0xd41914a5b89e6 0x1322191c36d06d2))) (q (q (w 0x191a19fc347067e 0x14cc5274a5d8b2a 0x41419a8424949f 0xc2c187883494bf) (w 0x298e2f882b894c3 0x2996212809d0771 0x10e4533c32b1276 0x218c3624a69859e)) (q (w 0x261436248638806 0x29ae3af87571342 0x10f437282811435 0x286e3af85330852) (w 0x4dc2018a2b0d89 0x1d443af87571072 0x28ae1d083b9013a 0xb2c2a48a1b14d6)))))) (q (q (q (q (q (w 0x286e3b08a69015a 0x28b43af83931031 0x1d742db88309033 0xe9c3af835f1032) (w 0x1c0a2dbc7510ea6 0x11aa439c14f10e6 0x25a42db4a6b92be 0x1d4c1d388730ec2)) (q (w 0x14cc27186e50ea2 0x1d443a983a70ec2 0x97c2b344e38ebe 0x2244440852d082a) (w 0x10a434a89af0cce 0x286c3a983a709c6 0x1d7c3b085330ea2 0x127452c875889c7))) (q (q (w 0xf642a982d705ba 0xb3c53581450746 0x1d7c29987510eae 0x1a5440086670c32) (w 0xb2c51541458816 0xd7c0a280ad131e 0x9ec2b240ad8eb6 0x14cc056875d09ba)) (q (w 0x1d6c4d788810ebe 0x10a421e88c8815b 0x22043af8533015a 0x3bc51740ad935e) (w 0xc642968419042a 0x22440568753074e 0x1d6c34a89af0cce 0x1d84299875109c6)))) (q (q (q (w 0xc3c4f440ad8ebe 0x2b6056874a828b 0x1482271c27b0d1d 0xaac0f8856509b6) (w 0x55424e86e50ffa 0x4dc2048553101e 0x1d7c299875714d6 0x20045168393059e)) (q (w 0x16de4d788810d2a 0x10e43a983a71315 0x20643ad85b70852 0x218a2dbc751145a) (w 0xb243af835f1456 0x10f450e48198596 0x1d7c29988190852 0x1d842db82cb0a92))) (q (q (w 0x1b141de8a429033 0x20643a983a70806 0x16dc3af85330ea2 0x18822dbc761015a) (w 0x1d441d3875f10e6 0x206616e83d88c43 0x11ac20481551165 0x218c1a4892890c7)) (q (w 0x29a43ad84dd0aca 0x1d7c3b085330872 0x1022431ca2d059e 0x1d4c41886211382) (w 0xd7c51682cf10c6 0x26bc44080ad0ec2 0x2772056c5b70eba 0x2682310c429087a))))) (q (q (q (q (w 0x275c3628a590742 0x199c2018307061e 0x1884418c5330d2a 0x1d8429989af1102) (w 0x1d7c439868c8c43 0x1d6a346c751074e 0x10a45278563143e 0x14a4236868d12d2)) (q (w 0x15243108753074e 0xd7c05682c90596 0x220434a86670ea2 0x14cc2db875d135e) (w 0x1ff2056c75f0ec2 0x5540ac86e50fe2 0x5244f945b7826e 0x5ba346c6a50dca))) (q (q (w 0x7e4159486383ea 0x14fc29e84e704a2 0x29aa29ec5690ace 0x20fc056453f87d2) (w 0x27a2056c75f0ec2 0x14b2439c2c9096a 0x24a621188c98742 0x28024d0c1830a51)) (q (w 0x28b44e0c353059e 0x27424eec96908d6 0xfbc3a849d19122 0x10ec3728753142e) (w 0x2774214885508a2 0x218a4eec0ad0eae 0x203c15c86050a6e 0x94c25584a911d6)))) (q (q (q (w 0x1c743a68755138a 0x1a54400880b026e 0x1b1438ec5c10bf6 0x1d7404e83b907e6) (w 0xd3427c841f084a 0x1d7c0568a0109b6 0x1d5619e82cf13ba 0x1d4420483a71461)) (q (w 0x2802431ca2d059e 0xb3c05689c589f2 0x19cc28382b893e7 0x1b1409b871d04a6) (w 0x17ec34a880107e6 0x27cc3ae86738b82 0xcf43aa875310c6 0x1c764ee875f145a))) (q (q (w 0x2404e83390849 0x25f219cc98f0772 0x203c15a853104e6 0x1d562e085fb04a6) (w 0x1b1409b80ad0ebe 0x2b638e89dd0806 0xe9c09b84031479 0x1d4405687530ebe)) (q (w 0x1c741f7871d13ba 0xe0c0fd8512815b 0x277423380ac8e3b 0x100c4e583da815b) (w 0x203c32e82b490c7 0xffe1ff82d48cbb 0x1106222844105a9 0x133c26c83571469))))))) (q (q (q (q (q (q (w 0x16f42e781b4888b 0xd24280851a9397 0x10940bb81a31176 0xa9401485e1032a) (w 0x14062598493092a 0x15b2014c0290329 0xa424945e189f2 0x2ec1ef4029892a)) (q (w 0xfac16a48bb8756 0x12e424943eb87ea 0x124c18382f48973 0xffe20383fe93bb) (w 0x101e1d08a0d0c65 0x107a4f9c4f30a31 0x232c2b94a1794ca 0x9ec15a48cb89ee))) (q (q (w 0x287613d82b69437 0x17362c785cd0365 0x14a250fc47309ad 0x17e2515c6950cce) (w 0x11bc4e945f980ba 0x7c43ac852105ba 0x1b9450887fd0a02 0x1d6c34a867b029e)) (q (w 0x2b423581370ec2 0x3641d089448a03 0x1c0c059812507b6 0x11ac09b850113a7) (w 0xfec50b87f5069a 0x11c420286c50872 0x29a4411861d0b3a 0x1d443a9875712a2)))) (q (q (q (w 0x124a280c0ad07e2 0x259c15b4a11893a 0x274c09b8153140e 0x15cc09b855b04e6) (w 0x1fd41a6846b0ada 0x167430e8501142e 0x1b1440588230be2 0xfc420284390ea2)) (q (w 0x1d5c3a9895107f6 0xb3c5164501815a 0x13f42b949678596 0x20661d3881889fb) (w 0x1b14411861d13dd 0xfc43a883a7080a 0x2b628080ad13a7 0x2062280c95f13e5))) (q (q (w 0xc2c43949ef8d32 0x281e058812493e7 0x28be1ab834d083d 0x15ba518c35105a9) (w 0xc4c3404a3589f6 0x289e1408a26947b 0x210c1ec8a3d0825 0xb3c50b484390e2)) (q (w 0x285a438ca37088a 0x296640d8a43878a 0x26f2532c2ed0925 0x206a536c373060e) (w 0x248c4f14a6f878a 0xc9450b492380ae 0x29c619382d493c7 0x174a0ebc1d70379))))) (q (q (q (q (w 0x206a0fec1fd0b76 0x16522e9c3d10792 0x27b416a4a7383f2 0x29d616789e293db) (w 0x288e21f8a2305a9 0x2802438c32f10e1 0xdda53bc2d509ea 0xccc26c80438086)) (q (w 0x29be1e58a6e94f3 0x109451cc09d1471 0x182253dc32f1036 0x7d453942c7858e) (w 0x129c0c3848e8c13 0x29ce1188554830f 0x4a253ec5270471 0xb5c2464a7f8186))) (q (q (w 0x24f61a5893c9503 0x1462199c33306ed 0x12cc4288a83869a 0xc9c1b94a85870e) (w 0x2a2652282d4950f 0xde2545c4f114c2 0x2796176885113ca 0x1302546c0c30ffd)) (q (w 0x2a0c4f444c1869a 0x130626089469507 0x1332547c3010919 0xf141dd4a918362) (w 0x124c18784c29527 0xb5c34c83d8952b 0x19a630e8668952f 0x12e24e2c2cf1389)))) (q (q (q (w 0x3f438144b985ce 0x15c06c8923024e 0x68e0d181949247 0x27aa54cc5190eb9) (w 0x27ae2b8856d06a6 0xc9442b8a39083d 0xba617483789473 0x106254dc3a707b5)) (q (w 0xde418982ed11ca 0xe9c54b48e586ee 0xe9c1ec4a9786f2 0x22441d38412953b) (w 0x1c0c05981290b66 0x14cc4eb4a9f8ea2 0x1c0c0a08a9e9543 0xdcc02b80670626))) (q (q (w 0xc1c362875306f2 0x26144a58429087a 0x216c4fd846b145a 0x1d5c056874f12ce) (w 0x14cc4ca4aa382ae 0xbb44ff89d6954b 0x1d7c20482530a66 0xc1c516834d0d8a)) (q (w 0x259c42d837706f2 0x2a9e056874f0eae 0xfc43a886991145 0x216c1bc82d7154e) (w 0x1d5c056874f12ce 0x2cc1d389a88d33 0xfc441f875e9147 0x1a6402b88a30ea2)))))) (q (q (q (q (q (w 0x229a41fc6c50ea6 0x1d441b980b305ae 0x1d5c4a883f1064a 0x231451648a78e06) (w 0x10943ae81f1064a 0x17ec07d88790572 0x155c13d867f0e96 0x1d7c1298533154a)) (q (w 0x1b140a78137114e 0x259c42d846b02aa 0x20fc34c80570eae 0x4dc0a781550e06) (w 0x1d3c4b3885b08d6 0x1a663b08757015a 0x1d2429983a70779 0x10a454f874b854a))) (q (q (w 0x1b143af87610ea6 0x25444a58751130a 0xc4c1bc8057087a 0x113c516830706e6) (w 0x1d3c4b3885b0d32 0x1c0a4d4c757015a 0x1d444d4813f0e96 0x26144a5875f0d8a)) (q (w 0x1a943b0875712a2 0x10f43a9844f1546 0x224c1ef46998d32 0xc9c23846a58826) (w 0x1d2e16484c306e6 0xbb43af89471541 0x1d3c4b3885b07e2 0x185a4d4c757015a)))) (q (q (q (w 0x1d441d38a9d13a2 0xc541ab82d71352 0x216c23584570592 0x1d5c056874f12ce) (w 0x1b943b08753085e 0xbb43a543158d32 0x1d3c4b3885b13ae 0x1d2e3af8757015a)) (q (w 0x1fc4cf81311339 0x272428e849b0742 0xc9c1a684c108e2 0x1a22098c37906e6) (w 0x1d2c09889a909b6 0xfbc4a5875f0a66 0x1d3c4b3885b07e2 0x1d4c2178757015a))) (q (q (w 0xc5434c86e50ec2 0x2a5c41f89ba8263 0x1d7c28e84051256 0x15a429981f109b6) (w 0x1a144598567056e 0x1d441d388430be2 0x1d3c4b3885b0262 0x1d4c2178757015a)) (q (w 0x4dc34c86e50ec2 0x16e44914131862a 0x4dc1f08421062b 0xc94235837306ee) (w 0x259c42d894b0872 0x16e63ab80ad0e9e 0x25443af85490c41 0x1d5c4b38439145a))))) (q (q (q (q (w 0x54c34646218262 0x15c2e088a70bf6 0x101419286c506ee 0x1d3c4b3885b12a2) (w 0x1d7434c8757015a 0x16dc204468d826e 0x16de3ae89670592 0x15242db88311459)) (q (w 0x1884235868d0ebe 0x2b43a7896710b6 0x1d8409885b90eae 0xc1c4bd89e88a93) (w 0x259c42d8a2d061e 0x10e44f145b78eae 0x16e42a485b70c43 0x4c4056874f12ce))) (q (q (w 0xfc421c8a168263 0x4cc381454992a2 0x215453b45b79146 0x11ac09b85b68b73) (w 0xfbc3a884030d8a 0x216c183837900ae 0x1d5c056874f12ce 0xf6c43188668b6f)) (q (w 0x10a420986250c32 0xdcc1d383130b6e 0x100c18387510d8a 0x259c42d85b907de) (w 0x4c43ab80ad0e9e 0x11bc31e45b793a6 0xde447282d70eb2 0x2b43a7896710b6)))) (q (q (q (w 0x19cc204463d8eae 0x28b419e875f02a2 0x216c098885508d6 0x2b43a7875712ce) (w 0x49c02b863c8ce7 0x1b94339870301be 0x2154235813710f2 0x2b43a7896710b6)) (q (w 0x17ec3ae81310eae 0x208c31385c11042 0x279a31ec9d30ebe 0x1d6c31e82c9060e) (w 0x1d3c4b3885b0b6e 0x16de3a98757015a 0x7c42ad8a330ae9 0x11ac28e8519026e))) (q (q (w 0x10044a8885509f2 0x4c43ab896710b6 0x271231ec0ad0e9e 0x4c43ab8a2d10aa) (w 0x29844f346738c7a 0x19cc346c2c9060e 0x1d3c4b3885b0b6e 0x16de0988757015a)) (q (w 0x5f40f0854d12f9 0x10ec4a88a0109fe 0xf8418a83748ce7 0xc9442b8a17083e) (w 0x29ec23581370ce6 0x216c09885b70876 0x2b43a7875712ce 0x26143aa86c4862b))))))))) (q (q (q (q (q (q (q (q (w 0xc5431e8a390ebe 0x16dc21d846b026e 0x1d5c4b3885b0262 0x1d82056c0ad0e9e) (w 0x2152098c0ad0afe 0x15b218ac46b0802 0x25442ad846709ea 0x18f62ad856c8b6f)) (q (w 0x1d72339c0b11321 0x195234cc0ad0b0a 0x1d6c16e881908de 0x127425985b70eb2) (w 0xfc427c87510a32 0x1d5c18a875712a2 0x1d7a2dbc74f0ea6 0x2b42db86e58b06))) (q (q (w 0x1b922dbc6990262 0x1d5c1c980ad12a2 0x9a22dbc6990b6e 0xd5c28c46998b3e) (w 0x18f428c474b85aa 0x16143ae863d89f2 0x10044a88855070a 0x4c42db80ad0eae)) (q (w 0x263a098c0ad0dca 0x13c416a85b7878a 0x161454c475589f2 0x285c1a6856d0ab6) (w 0x1d5c4a883f107f6 0x4c42bf87610876 0x1d54526475b815a 0x1b923aac43b0eae)))) (q (q (q (w 0x285a418c0ad0eb6 0x25441f883fb0692 0x1d542c0875c907f 0x20c4185883f0ebe) (w 0x1d5c2bf87610876 0x2542098c131015a 0x1d5c3ad8755870a 0x2b605686e50262)) (q (w 0x14a098c3cd0a9d 0x39420a434f869e 0x1b9612987768a9f 0x139a3adc1fb0ee9) (w 0x24c2273c4a90956 0x14cc3bb48318b36 0x93c14282b4907f 0xad411185669087))) (q (q (w 0x112c16a4863850a 0x93415a4867889e 0x114c493487984ea 0x34005872288a7) (w 0x7a40d148a78ede 0xdcc3b341a3804a 0x229e00388a691cb 0x7b626c81ed06ed)) (q (w 0x107a491c32f14b1 0x229204ec425013a 0x14044a848a58166 0x9ec552492787f6) (w 0x1ce039837892cf 0x26a61d389e11031 0x26ee20c889307b1 0x11aa453c76f114d))))) (q (q (q (q (w 0x27ec4c249c9871e 0x21c0d4802093a3 0x76428e40218106 0x44c0ef8052810f) (w 0x11c424d40538222 0x274e21f84228353 0x23c24ebc1450981 0x76c02848f1842a)) (q (w 0x278610a852a80a3 0x23da46cc8d90a19 0x124c24d849d030a 0x5dc0ff88bc91ef) (w 0x15dc1238912917b 0x26024f1c2791227 0x26c0b44981848e 0x10941e38a308137))) (q (q (w 0x23441bc4a31884e 0x20de41b837891a3 0x2602519c4e50ac9 0x25144a749818aee) (w 0x7ec4188a1c929f 0x28e610a89809063 0x124c24d81a50329 0x69610a8236832b)) (q (w 0x201253bc3c505dd 0x8544894a7b8296 0x253e4bf894e952f 0x75e26c81d7099d) (w 0x126a4bfc30f0931 0xc145184a9985da 0x652518c37b06ee 0x2a4c1f3419585da)))) (q (q (q (w 0x29dc00283ba9527 0x11bc29442ef85de 0xaf416382e28777 0x120453287ca858f) (w 0x20dc4ce42e388fe 0x207241bc2ed1266 0x23a2499c3c507c2 0x1c9a4cec2c308ee)) (q (w 0x14643e94a7784f6 0x126a54fc4810906 0xee2550c025004e 0xf1e4e78425078e) (w 0x33e0018009019d 0x2a92481c2151205 0x841bc49cf8516 0x19c09a846b021e))) (q (q (w 0xb9c4bf410f871e 0x25fe29987c685cf 0x278a551c75508d5 0x11bc3e049e3842a) (w 0x2aa61c28984954f 0x25de42082a712ed 0x1462555c46f0a55 0xd3426c4aad897a)) (q (w 0x30c1ed4aaf89a2 0x24d619589349563 0x1df438480dd0dd5 0x1c5c06e86f89567) (w 0x30c4c84ab58f16 0x2ae62c287ec956f 0x1e943ef82dd06dd 0x9ec48d85c09577)))))) (q (q (q (q (q (w 0x6cc2c885d09237 0x2c0038726957b 0x17ba393c00d0f0a 0x3438880070016) (w 0xaec4964abf8e22 0xaee1458149085e 0x15cc2b783d10a99 0x153648f854c87a3)) (q (w 0x134245ec4fb1179 0x152a0dbc1b709ee 0x257c28f44f78a9a 0x1536278851a8a97) (w 0xb5248fc31906d1 0xd344a543b38766 0x2b0e469852c9583 0x1af2013c0271525))) (q (q (w 0x11bc3b84a938a66 0x2b1e1ab84fe958b 0x25a416482cb08ad 0x15bc56385709593) (w 0xe541cc82d4958f 0x8040ff8abe872b 0x2b2e24f850e8733 0x242a566c3e710bd)) (q (w 0x15ca525c4f11496 0x12cc28d4acf90aa 0x29440ff870295a3 0x25ac4af4ad389f6) (w 0x1c4427d8ad310aa 0x2b4e278856e92d7 0x1c444a888550bc1 0x25422f0c4bd0ab6)))) (q (q (q (w 0x14643888ad589f2 0x2b5e2f08711127e 0xe6628f83990e05 0x145c3888a4512bd) (w 0x2b5428d43998732 0xe662f087110732 0x15142b8822b0ab9 0x8ae2f08ad70732)) (q (w 0x108a1ccc319082d 0x183424640fb81f6 0x15f426e881e882f 0x178625d84948a2f) (w 0x183627984b505a9 0xdda40fc96b0a39 0x15e24b5c38f00d2 0xe7a40bc46f102e))) (q (q (w 0x15d21cfc2cb059e 0x2b56167844909fe 0x261256bc85b06ed 0x19a42974ad98592) (w 0x281a334c3a71536 0xa943834a078272 0x13d42b94adb853a 0x2b7e21e883895bb)) (q (w 0x25222a3c54705a9 0x24fc567857106a6 0xfbc49c4ae18616 0x117c4b0876915c7) (w 0x25da572c76f06be 0xfc1a74ae787a6 0x28762bf8a1c869f 0x2ab2498c57d1261))))) (q (q (q (q (w 0x15ec46b438b8716 0x24b62be892c91af 0x2a6a558c4611561 0x5fc45e4a9b88b2) (w 0x11e23f8046917b 0x20aa348c4630d21 0x116c40c482b88ba 0x22ee23088ba9033)) (q (w 0x1a32502c1391409 0x15ec421468d8616 0x29fe2308a7e9087 0x2672087c14d021d) (w 0x120c306414d82c6 0x267622d89ee8c1b 0x2af2418c5851061 0x51c4f149ef82be))) (q (q (w 0x26fe2c089be93c7 0x294a4c3c57b130d 0xb244e64a5388be 0x176e2bf85da939b) (w 0x26ea4d4c45b1351 0x116435249bb88b2 0x139e23c84e68d4b 0x228a431c57f10c5)) (q (w 0x11e444e48a388ba 0x229623088a4913b 0x152215dc5850575 0x118c341454987f6) (w 0x1cde2bd87368d07 0x26624ffc58313fd 0x116454e49998b06 0x293e2c08a4e953b)))) (q (q (q (w 0x138a4c5c45b1315 0x15fc48d44e38afe 0xaee0fd82ba9237 0x1c9a51fc45f147d) (w 0x1408347278f0a 0xa2c2ed4abd8006 0x2bae534895095d3 0x28c2576c46f091d)) (q (w 0x137c4264aef865e 0x120c28d484d89c2 0xb743f14af18902 0x12c2c44af38f52) (w 0xb5c18989ba8b13 0x127c3f74af586ee 0x12c0de4af78fc6 0x62a57cc4d1099e))) (q (q (w 0x29742574afb8b92 0x29762288570895f 0x140e2688aaf0a05 0x1c005800d0c61) (w 0x14cc3dc4afd8fae 0x2c0618c84cc95ff 0x15240fc4fb103d 0x1a4042435b86b6)) (q (w 0x13ec27b8a349607 0x28d6227894a89ef 0x2c163eb85330fb5 0x3431885331095) (w 0x2c1e58280070016 0x1c005800d02d5 0x14cc3f64b0988fe 0x1bec21787c49617))))))) (q (q (q (q (q (q (w 0x2c3e0e385cc961b 0x29b22f6c5bf0bd9 0x127c2aa4b1188d2 0x24b432c89309627) (w 0x2c5646389308cb3 0x2bea58bc6650a55 0x1a1c46b4b198b76 0xb7438446878af6)) (q (w 0x15ec27385529637 0x1b3c57186d0963b 0x2c7e36a846108ba 0x2c7c36082a70d89) (w 0x2c861f78854963f 0x59a4c6c98d0ae1 0x1bba591c00d000e 0x49c4158b2581ba))) (q (q (w 0xa62598028964f 0x1e22592c0ef1649 0x2c43674b29842a 0x3bc3704b2b8186) (w 0x11743844b2d81ca 0x37c3744b2f88b6 0x1b1c05987689663 0x1c3164b339656)) (q (w 0x2cd63e5800b001a 0x15e259bc3910a3d 0x30c11d4b398afa 0x2cf606e8a069677) (w 0x2cfe12381410569 0x99413380370369 0x664111816e9683 0x160c3f54b4388fa)))) (q (q (q (w 0x5043894b458b0a 0x9244fe4b478dae 0x1da459989a693fb 0x27c614289f0934f) (w 0x233a5a4c01d0319 0x19342654b4b80ca 0x2d3e197809c969b 0xdda5a8c32f136d)) (q (w 0x161a031c0630662 0x2bfc2ab4b5381d6 0x15fc2af87b710f6 0x17860c785e095ff) (w 0x2bfa275c5bd09d5 0x2d3459c45bd880a 0xe7428e4aff89ba 0x1a6634c85c096ab))) (q (q (w 0x2d5e279832b09a9 0x48647c812104cd 0x2d6642f832f1081 0x19d459f85bd0d9d) (w 0x101436745bd8be2 0x20c25adc87b048e 0x27443764b5d8286 0x46c15a4b5f8d5a)) (q (w 0x202c4d689b30be2 0x2184409812096c3 0x15fc5b085bd042a 0x1da410a870b04f6) (w 0x4863bf876916b6 0x1ebc0a1813d16bd 0x26b22dec1410d9e 0x1c2c3d5884101de))))) (q (q (q (q (w 0x486153812096b7 0x161a310c2cf0c41 0x12dc2a64b5f817e 0x2d8e528843e8a9b) (w 0x36407784250f55 0x2d9e1a9898496cb 0x15025b4cae108d5 0x171c2c74b6b8782)) (q (w 0x2fc019858696db 0x1ffc41589b10172 0x10143db4b6f81de 0x2dc25b9c9fd16e3) (w 0x217c5b98b718b06 0x1da43d7815510a6 0x214a5b9c1f10f72 0x2dd63d7885f02aa))) (q (q (w 0x21ec5b2834d07fd 0x8543d78b61135a 0xffe2b68b710ed2 0x26b433280d91251) (w 0x14c45b88b5b135e 0x1da410a870b07fe 0x4843dc8b750efe 0x7bc0c2823687ff)) (q (w 0x163c02b81ad048a 0x3bc5b7882b1362 0x17042ef88230b3a 0x61412281a49253) (w 0x15c01981ef029a 0x49c05c80bf035a 0x108c06c8a191362 0x14b41d089290f56)))) (q (q (q (w 0x19942ce85df0a56 0x1e444d788230b82 0x2dc410a872d0f5a 0x9dc13a85710a62) (w 0x2dd45b983ff04e6 0x4843dc87690efe 0x101443d43ff8e16 0x204c2f882b510f7)) (q (w 0x85438580dd04ce 0x1bb45b882790ed2 0x1dfa1ffc77f07fe 0x34a494c769042a) (w 0x1dc02d814d0452 0x14b429786ad03ee 0x108c41c83a102ae 0x39c07587ab038a))) (q (q (w 0x1ffc13282b101b2 0x179433285f1024a 0x176443085a70b3a 0x1ebc11c89910bba) (w 0x1c2c5998913048e 0x2cf203bc6cf0ed2 0x1bb4069c0dd0d2e 0x1c2c599891300ee)) (q (w 0x232203bc7690d9e 0x1eac4be84230a62 0x176406c80ef0cca 0x7c44c088f9134e) (w 0x91c3858b330f72 0x1dc13987690d9e 0x8a650689a6829b 0x6b43d8819303dd)))))) (q (q (q (q (q (w 0x9ac41e846f00ae 0x36407b87b30246 0x108c20f8331065e 0x1c2c3ff87ab10be) (w 0x14ac29683a10452 0x1ffc3d585710a62 0x17642ce85e50cca 0x1bb40a688f90bba)) (q (w 0x91c03b827304f2 0x1dfc1ff86cf1666 0x1c2c09087b90ed2 0x37447140779252) (w 0x7c443d82b08247 0x2fc0178586829b 0x3744cd81270172 0x8a621d8840805f))) (q (q (w 0x42c0e6802f0b1d 0x99c2f485af0b3a 0xadc15a82450486 0x1da439687ad0f22) (w 0x152a017c0dd0852 0x2154224810b897a 0x160c2c287b70f6a 0x1bb4091814d005e)) (q (w 0x8a438587af08a2 0x9e422886ec805f 0x9e4069402f805e 0xbc36784510dda) (w 0x1dfc49480770452 0x1c2c09087b90ed2 0x29aa017c70b0b7a 0xa9c017407787f6)))) (q (q (q (w 0x34e1e78116805f 0x45e23583fd0729 0x2c4a090c2151359 0xbfc25841238b02) (w 0xb520a6c48f0922 0x73628e88c506ae 0x1d42135c4b3124d 0x39c5a9402f805e)) (q (w 0x2d7a1ffc58f079f 0x113c4a844b18172 0x14ba296c46b097b 0x60c2d3c52b16d6) (w 0x163c2ca85c30ce2 0x60c29b852a8b5f 0x14722eec63502de 0xe74235469789e2))) (q (q (w 0x27e2396c1530d5b 0x11442b94791873a 0x21ee599870a8f5b 0x29320e6c3cb0399) (w 0x232621d846b16ce 0x1352471c38d0a3d 0x1d42489c1d303ba 0x14ba494c02f0546)) (q (w 0xe6c48e499188de 0x27e61a084ee934f 0xe6e25a839b0a3d 0x14b2506c3710985) (w 0x21025a9c38f02ae 0xa9442f4b5b854a 0x45e0ac811696bf 0x2d860a780f51071))))) (q (q (q (q (w 0x2d96225895f0a59 0x1b9a58acb150bed 0x12dc59b4b678492 0x2dae4e786e0966f) (w 0x3ce2c685ab01e5 0x163612281f70571 0x16ae06189a50c65 0x163a146c5ed0519)) (q (w 0x18407945ed8486 0x76456849a580be 0x15c53f4b6f83c2 0x12ee25d849896e3) (w 0x1b1a5b9c05d1181 0x1b02372c8fb0dca 0x2dd61e98b33016e 0x2a6a591c00b1645))) (q (q (w 0x133a5bbc5b50c32 0x9243534a7194e2 0xcd426a4b798d76 0x1be414587ec96f7) (w 0x1be406f87c296fb 0x193e2c3864e96ff 0x222a5c0c0ef1431 0x9245104b8384e6)) (q (w 0x1daa510c7190e0a 0x17fa3d5c7ab0186 0x8b414c4b8581d2 0x1694063422d8ada) (w 0x16961038b36818f 0x164259bc2dd0921 0x2d9c37d4b878066 0x1d9c12487a696cf)))) (q (q (q (w 0x229c1248afc9713 0xa5c14a8726914f 0x1c006862e9717 0xe9c297400b8016) (w 0x13e44ed400d842a 0x2a6c08d8414971b 0xc7c20c4b8f874e 0x74c591431f81da)) (q (w 0x1e325c9c1ab1723 0x2c4e3c3878b1626 0x2e563c7882b0e35 0x2a5cbc48315f1) (w 0xb743ef400b8fa6 0x1f14077878c9733 0x2be62788af89737 0x2e7654d886d0ffd))) (q (q (w 0x1f1a5cacb950f8d 0x1fb25cfc78f01de 0xb8c54a4ba1930e 0x10925d1c48705da) (w 0x12042494ba5869a 0x237640588dc974f 0xbb440e4ba9893e 0x14741a689e69757)) (q (w 0x2a625d6c2ed10a2 0x37c3c0499f933e 0x1ffc3774baf8dd2 0x59c26c4bb19336) (w 0x78e0f1835a89b3 0x2dd21adc15d1685 0xa4c5c54b43845e 0x247e22d891e96eb)))))))) (q (q (q (q (q (q (q (w 0xc7a38ec5850e39 0xb44280431f88ba 0x2b2e2c08aca8a03 0x13da257c479095d) (w 0x57c2e644f782fa 0x2c3e0af8b0e8b9b 0x13aa55bc461156d 0xb2c08544eb88f6)) (q (w 0x26ae23089aa8217 0x2902109c1610425 0x11645c74a4188c6 0x14f62c2853c9717) (w 0xe6256cc2cd15b1 0x1164334439988b6 0x19a62c189fc88b3 0x7324dac57d1369))) (q (q (w 0x27142a341cd95e2 0x151e0c0843f0ae2 0x266a4fecb1b0e25 0x27642044b1b8166) (w 0x2ece07286fc971f 0x2ed63c0842f0dd1 0x2ede46e898715ed 0x1be2069c44b01a5)) (q (w 0x285a09cc7170272 0x29aa225c46b0fea 0x3943df4bb987fa 0x10ec2354bbb8dea) (w 0x2e865db8ba0977b 0x1be25dbc5330dbd 0x2c6e36d87171636 0x1ea4579805d1149)))) (q (q (q (w 0x1ee438d86bd0dbe 0x1ed458d878a977f 0x4e609c86da9637 0x2cd25e0c8010aa5) (w 0x2c5838555093e 0x2f0e29a82c6966b 0x79e50f81e706ed 0x99a50fcbb511ad)) (q (w 0x2f1e1408bc581ba 0x267e176838d133d 0x2f2606c89d31649 0x1c325e5c43b1035) (w 0x140a5e6cb2d164a 0x27c4303416782ce 0x2f3e15180ac8a07 0x2e1a5e8c4470845))) (q (q (w 0x1bea5c3c16f002e 0x12c0214447888e 0x12e1d389908087 0x13da4c8c9df05a9) (w 0x277e57c890903aa 0xb24168834d128d 0x264257cc9e706e6 0x9a25e9c2cf070e)) (q (w 0x17c432e4bd58362 0x94c331465d9016 0x15ae2b58b628cc7 0x10825b1c32f09b1) (w 0xe440314bd7864a 0x1c5423087b280c7 0x2f6619289508f67 0xa945edc2a3113d))))) (q (q (q (q (w 0x1c34231879a97bb 0x2f7e1528b2f965e 0xba642d82e905a9 0x1b025f0ca6f10b5) (w 0xc944db4be3930a 0x2f9615188a8936f 0x26da5f3c5771459 0x2f741f78be7070a)) (q (w 0x118c3cf49b78546 0x118c3d04be98e22 0x5043664beb8e26 0x26de4db8be497db) (w 0x2fbe38b84630f49 0x1b324dbc2a5136d 0x1c6a5f8c6c108c6 0x22cc5524b6b96d6))) (q (q (w 0xcbc26b48b38ec2 0x5fc2418be9037a 0x127c4018804837b 0x2d6a26bc2530aee) (w 0x11743894803936e 0x117438d4b5b8f7e 0xbbc5974bf38f8e 0xbbe40180cd136e)) (q (w 0x200e388845d0f79 0xbba013c005004d 0x116c35742ef854a 0x248422d897e936f) (w 0x235646a88f492ff 0x2e5e23f817f172d 0x1c7e2f784630e3d 0x2fd638d84630f51)))) (q (q (q (w 0x1cce2f7845d0e65 0x2fde3e1845d0e2d 0x1c0e3a9845d0e05 0x2fe6368845d0d81) (w 0x17ba5fdc45d0f01 0x1c4a2f7c83d08c2 0x1c5a3d8c7b108c2 0x245a41ec7b508c2)) (q (w 0x188411488ab1232 0x8a6004884110be 0xf1e0048105078d 0xa6248cc2a31415) (w 0x9642b8885302aa 0x246411f8911053a 0x5d40b2886917b6 0x10ec0b8817302d2))) (q (q (w 0x2f6c1f882ef0e3e 0xbdc192892e82cb 0x59406583b7013a 0x2f6c177843b10d2) (w 0xfbc1d9892e82cb 0x8fe151870282d3 0x2f04345416582ca 0x29da12cc49f0aee)) (q (w 0x14cc12c8565053a 0x18bc42584dd0aee 0x18c2007c2ef001e 0xbbc316800f07e2) (w 0x1f5a007c16517b6 0x1f4c3e787db119a 0xc4c19281690f96 0x10e41518be68767)))))) (q (q (q (q (q (w 0xfc41f783b3013a 0x3c06583b705ee 0x3e0b28bdb05de 0x5965fb88cd16b5) (w 0x1c521d9c46f138d 0x8fa316c7c108ba 0x2d8c38f400f801e 0xbdc5e58a368c63)) (q (w 0x18c406583b71276 0x3c5ed847305de 0xa7415181d68c63 0x1ccc0658169064e) (w 0x3c3188b2f1006 0x3e5ed847305de 0x10941d8804115ad 0x10ec43483311156))) (q (q (w 0x252c5178a4c8083 0x5a621d886907c6 0x2f6c007804117c9 0x1f6c5ae87848083) (w 0x1acc3e987110f9e 0x24dc1be838f10b6 0x22ac21283b1020a 0x3c198804117b6)) (q (w 0x216c4a182d483af 0x964527463197b6 0x1f6c58287d704b3 0x1cce3e587d30f9e) (w 0x1041f884290c62 0x10dc21c800f0662 0x107a0ebcbdb03ae 0xf8c4a58631865a)))) (q (q (q (w 0x1924237899687c7 0x15dc26e850d0cae 0x1c5423187a29097 0x234c1d083ba9233) (w 0x14341898657083e 0x15dc24f85331096 0x2f6a497c91909ba 0x75c5f4800f07c6)) (q (w 0xeec477880687c7 0x23be1f888b70a66 0xbbc1f182f70742 0x1045fa8bef17b6) (w 0xbde0eb8beb1232 0x2b8a12cc53304b1 0x2f6c17b83e397d2 0x17ac21241d783ae))) (q (q (w 0x3c0eb833508e6 0x75c19a8041088a 0x3e11f800f08e6 0x2042020c3851295) (w 0x11bc46681d7947a 0x19e211fc7cf160a 0x1f3c3ed8b0509ba 0xeea17bc49f0aee)) (q (w 0xcd62bb84dd11b2 0x5f40f0891112f9 0x13fa0f0c43b149a 0x10ec52681e11246) (w 0x3fc2e244ff8c42 0xb3c1a68a1681ff 0x1edc22f87a68b8b 0x3e152800e8cf3))))) (q (q (q (q (w 0x25445888b5913ad 0x21041c689cd1142 0x24e45ac81449023 0x2734450846b14da) (w 0x26420a2c841071a 0x23661f883e907de 0x248e1c6843b10d2 0x250e4ad83e1083d)) (q (w 0x130626084811505 0xfc41f784671286 0x250a4e6c923071a 0x3c4e6832f08ce) (w 0x27a4240869a939b 0x11fc53c81bc8d37 0xfbc21c869b1272 0x248c4e6846b07e2))) (q (q (w 0x2f6c14e82a3071a 0xe3446c41bd801e 0x200c5ed800f11b3 0xa745fd8ada9247) (w 0x11ac09b8aa4939b 0x2fe44a3825306ae 0xfcc1f7894b116a 0x2fcc401838d07e2)) (q (w 0x251c1ab869a93af 0x275a172caf905ca 0x248c5f989cd04f6 0x6f65ed800f037a) (w 0xcbc260830f1505 0x6e4104469b94da 0x120424185189247 0x275e1c688d9139b)))) (q (q (q (w 0xce20dec2a50379 0x6f45af49e9878a 0xcb408284249417 0xe8433183ba820b) (w 0x1df2331c577145e 0x2a945b5827b08c6 0x198a51ecbf504a6 0x2fd427989190a66)) (q (w 0x252c5f88991128e 0x22dc1f983e907de 0x2fac5f4800f07e2 0x198e0de8a0b165e) (w 0x29de3be845b0f01 0x29e63e3845b0f51 0x252a331c2a50cc5 0x282c0de8ad797d2))) (q (q (w 0xa9400786630726 0xcc449b8424801f 0x198e5d38a94837b 0x267a199c06b0665) (w 0x6445d6807f054a 0x11c4261853f1532 0x252c49e8325150e 0xbb41bc83f107de)) (q (w 0x3c24382e310a2 0xedc48a493797ba 0x18ea082c1050e3e 0x28bc500463b87c2) (w 0x1c7c07b8a3c933f 0x414211841f065a 0x252c2358137133e 0x22dc1f48be905de))))))) (q (q (q (q (q (q (w 0x24dc5ee83f317e2 0x1df42318706865b 0x3c31d832c933f 0x24dc5ee8be907de) (w 0x16e407c8a3c865b 0xcac49a809d0e3e 0x4dc5f8832d053a 0xfcc1f483ef1296)) (q (w 0x22dc5f48bdd08d6 0x263a07cc2ef126e 0x2b8c07c432d8c62 0xa9449b8bdd17d2) (w 0x1d4a07ccbdd07e2 0x1aaa318c74f08b6 0x3e45ef474f936e 0x116c37740f9926e))) (q (q (w 0x25fc4ca445b8dd6 0x21244cf47538516 0x27145fa8533053a 0x14fc09b83f1116e) (w 0xfcc5f889cd1296 0x24dc1528bdd01f2 0x27341528b2f15c6 0x3e65ee893701f2)) (q (w 0xe341c98ad710bd 0x27044a5493781f2 0x26de5fa897f87e2 0x28744e0c4610e0d) (w 0x27043bf4a0b9252 0x121c171894a8eff 0x3e45f28385001e 0x28f60a58be29383)))) (q (q (q (w 0x10940b584db008d 0x2d6451b8511013a 0x20c42fb87b3118e 0x11843508a3d1416) (w 0xa743f8877f1252 0x228441e885d0546 0xbbc2bb89c11082 0xe141c7893706fa)) (q (w 0x3e2023c0f917ca 0x9cc4dc4a0b88ca 0xdc404e49b989b6 0x27b411484c30bde) (w 0x3c49b82ef08e2 0x3e45f283850712 0x11c4e088411142 0x26e42b6400f9416))) (q (q (w 0x28f400785d312fa 0x1fc449484610d42 0x20f414e885b0546 0x11c4e088411142) (w 0x24dc1be85771416 0x3e45f28385071e 0x118c3b3400f854a 0x175a023c00f0e0a)) (q (w 0x4dc42440f98aee 0x2fd4299846b0453 0xfc445b83f317e2 0xa7c45442ef90be) (w 0x252c4e282ef133e 0xbbe42f83f117d2 0x23e414080b10dc1 0x41438f899f01ee))))) (q (q (q (q (w 0x18ec1798945065a 0x2fa44a583ef0986 0x22042b2867f0bbe 0x2fc412585570cee) (w 0x1374023885f07e6 0x14cc2bb8bef1232 0x28ba082cbf5116e 0xbbc0828a010c76)) (q (w 0x252c1f783e908e2 0x41642f83f117d2 0x14a42368a5b0cc5 0x14cc2ab867511a6) (w 0x24ec5fa83a107c2 0xfa42bb81050b72 0x92c5f4894b07de 0xfc445b83f317e2))) (q (q (w 0x107a082c04710be 0x234c1dd83a10982 0x2fd429985570cea 0x252c1f78577138a) (w 0xfcc5f8824b17d2 0x11c42f83f1116e 0xb1a177cbeb1232 0xbf41b083bf0f3a)) (q (w 0x24bc12c88ef119a 0x2fa44a5833d07a6 0x18dc24789c7003e 0x2fc412589070cea) (w 0x127c023885f07e6 0x2f0a163c91908de 0xeec1b282fd08fa 0x136c1d084c90a1a)))) (q (q (q (w 0x2fd40b48a01159a 0x123c16b801f058e 0x192446988c7138e 0x241c33a867d0c6e) (w 0x11bc1778bef093e 0xfa41e985771232 0x92c5f4894b067a 0xfc445b83f317e2)) (q (w 0x4145f5804710be 0x267c1378aae82d3 0x19d446988f5042a 0x2fd41d08bef120e) (w 0x16e449d893514b6 0x4145f5847302d2 0xfbc4a58bf10496 0x11c5f483f307d2))) (q (q (w 0x41642f83f1116e 0x24ec33a83a11585 0x5a62bb894b0aae 0x29341d0895517e9) (w 0x1fd41a9824b083e 0xfa44a588b717e2 0x217c2bb83f107e6 0x263a137c04717d2)) (q (w 0x198c5f542c79426 0x217c1f888ef07c2 0x11c448c8bef0742 0x217c16383b112be) (w 0x217c4db810517d2 0x22a2177c10517d2 0x85426a899f0372 0x252c13787f506a6)))))) (q (q (q (q (q (w 0x11c5f4885f07d2 0x11d2023c2ef020a 0x416124821511aa 0x240a0dcc3251295) (w 0x1184382826f8492 0xbdc3e942ef801e 0x27340dc42f78f96 0x8fc3eb432d9286)) (q (w 0x6e43e587d30fb6 0xdca11fc4711746 0x8fc1b0c41f07c2 0x8fe023832d07e2) (w 0x8fc43481b906c1 0xf8440d423f808e 0x8fe023823f12f6 0x1da2082c1fb0209))) (q (q (w 0xcb6007870508c2 0x20441b0caa1119d 0xd821b2c5ef08e2 0x23343d8436188e2) (w 0x17bc1b2883d06c2 0x228431089511172 0x11ac11f87b310ba 0x107c18980471156)) (q (w 0xbc177877e86c3 0x24541b042ef801e 0x254445c885d05de 0x8fc45080470c42) (w 0xc1c439866286c3 0x1a6c466883c86cb 0x102418983650f62 0x26141b083c5142e)))) (q (q (q (w 0x11c31089511172 0x1ecc238885d1142 0x2d6452c4361847e 0xa3c55e4365808e) (w 0x12dc0038547052a 0xbc40128497096a 0x14c44784007919e 0x2d0c47d897d0e56)) (q (w 0xbc3bf810d08c2 0x96196800f157a 0x25f403283cd05d1 0x9407d826d02b6) (w 0x11c44c280070f62 0xd8427f846b03c2 0x2284310895106ca 0x1e2118047047e))) (q (q (w 0x17642b885e51705 0x92c1ea82390a62 0x11845a186c1042a 0x17bc48a802f0efe) (w 0x3c21180d9000e 0x6f445c8985065a 0x18844a8836506c2 0x1e023823f1142)) (q (w 0xde403f81eb00e9 0x10240028307118a 0x11ac00383c50772 0x25441b2836109fe) (w 0x8fc31088a1130a 0x2e8c17b4007808e 0x252c23f87d7146e 0xdf41c6838507e2))))) (q (q (q (q (w 0x25fa012c047000e 0x1c01281bd90d2 0x786299885c804b 0x22841c48a0d083d) (w 0x1c1c6802508e2 0xf1c2f7423f808e 0x130c14ac2f106e2 0x216c1c4823f076a)) (q (w 0x1c1c684711142 0xcd211fc047004a 0xdf424f884b148e 0x11c003838d107a) (w 0x1ecc45c81e110ba 0x8fc17742e9804a 0x22e442e82e90f62 0x1c444f423f804a))) (q (q (w 0x297c14a816b1202 0x2d6404e800705de 0x21c42398047004a 0x1c1c688b9047e) (w 0x1d54012885d008e 0x11c00380251142 0x222c2f3852e80e3 0x41c2f5846d042a)) (q (w 0x9b406c832d0efe 0xe842b88273021a 0x13fa11fc09d084a 0x11c0038025071a) (w 0x8fc40d426d80e2 0x2a8c4f6854316b2 0x228442d807104da 0xe341c48385004a)))) (q (q (q (w 0x1472003c047000e 0x2eac4f2834d0346 0x1daa012c8511532 0x11e007870508ba) (w 0x132401d8479161d 0x854107848d0aca 0xb5c26d81870996 0x2be44a3846f1556)) (q (w 0x234c440802516b6 0x19d433b86370c92 0xfbc5fc824b0aae 0x3c2bb83f307d2) (w 0x11c4018b2f1082 0x1c31688b50a66 0x75c0b2407188e2 0x11bc5fb8533165e))) (q (q (w 0x21040388ba316b6 0x1c31688b5165e 0x29cc555407188e2 0x18dc4698801091e) (w 0x11bc28686570cb6 0x2e8c26e8b5b093e 0x1c41be838d17ee 0x21042bb862d08e2)) (q (w 0x22d42998047165e 0xc9c4a54071800e 0x251c279894a82cb 0x75e1f7816510a2) (w 0x1c0a11fc16510a1 0x200c420816503da 0x210411f8473165e 0x2fcc0388803165e)))))))))) (q (q (q (w 0x252c4204071800e 0x92402341ed9006 0x1c41c281ec808f 0x21041f88007165e) (w 0x945d14071800e 0xd34526402588e2 0xb5c4f3837303db 0x241c33a8637138e)) (q (w 0x2d6c23788d917ee 0x3c1f48047004a 0x1c459788031082 0xfc400388b50c5a) (w 0x210402080071082 0x11e0038803165e 0xfc41f483ef0b71 0x21044018071008e))) (q (q (w 0x2d0c43d4007800e 0x1c61f18006808f 0xb52136c9cd15c5 0xa561f883ef0fae) (w 0x2e8c428832f08e1 0x10a4399894a85d3 0xfc400384390876 0x9b41748473146e)) (q (w 0x1c421c843b07e2 0x237c5274071800e 0x1f6c3eb87cf166a 0x6040bd817f0fa6) (w 0x4db 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,14765244511),(5,1080962878159519856),(6,13651032017342168522807),(7,1499231),(16,62871485144761566481203340),(18,41210814525176861516209750011287298230),(19,981902926334255239),(20,75264524642109965081100456),(23,117660227911766),(32,125358755684559),(33,114363102224523),(35,7896026205551489114135),(37,13651072556336153288754),(40,797222905616375946),(41,544755278406032920444406988938),(49,1085487920612253835),(56,986406529854062687),(57,936862535235526815),(58,62871780463815627174445190),(59,1121528813669023904),(67,1085497266528559277),(77,98416425255046),(78,120960977551507),(86,1425502),(99,118477903405421912725274630),(103,963870386017198219),(105,959370085461631116),(121,1825580289944514897476308764278790),(124,28714202090879456077152278),(125,990912328639144093),(127,990912328437588107),(130,37783396483974841250537489),(133,1121528813668868272),(135,7637668205178370834577),(139,125359090770065),(144,4722789854223926747162),(145,13872496542763753201720),(152,16913440948),(156,8855148809893817745441),(162,623994626066929597993777872991),(166,891425031574052344718489354278),(178,1058471271187734731),(179,623994324019996159026714984582),(180,4766930823712677951884933437259826),(181,124804368777350),(183,14905419600110310195234),(184,92918531571846),(185,95117554827398),(186,99515601338502),(193,194620672491619),(195,13208413748962376736809),(197,1324087979945549830),(198,1324114368224616454),(202,69823804979453883109982342),(209,100067437764751),(210,1396148323836420134),(211,833263249520951440),(212,128658364219558),(217,1342104577746755594),(218,1342130966025822218),(219,1139539913509036205),(220,1026941125993816267),(222,139102986625233),(223,1053944579064430763),(224,1053944578930204810),(230,132505983910064),(235,74962293205221808023404751),(240,9298122870339411026015),(241,130302598029450),(243,584378731421040985658298343599),(246,1139547059932209355),(254,277328793864097631546246447120),(265,2028404386284037923462673126735878),(269,11289668611578937106450),(276,5940414608216135524377),(277,1139547611096924190),(278,76473265944723920562520220),(287,8671010171516167520463),(298,614054529363309102598229131288),(300,37783396483988588099002460),(304,916185040805901156987932467227),(309,1121528814138876132),(310,5111781310923889784509120809500728),(311,4612231006214941007927),(326,2515266397298923014271456770277404),(330,118211728736376),(349,37783101309053011734274065),(351,2028466290842674116885172300431366),(355,8634067138824709480654),(369,125908511481958),(370,343045836812815443503227091004199345455311),(371,127007486189734),(373,1085494518957662409),(378,8560329705974331457736),(380,69521130771167260804972683),(388,1121528813870252208),(394,1139547610224918688),(399,12765628834200420605963),(400,12175256455500821782538),(401,6775141880085588885621298107613254),(406,117658348150838),(409,1058460275534192779),(411,8707921672962785788108),(412,70730278001254219290099916),(415,1630361895557636173),(423,111611974123661),(429,1819518574713471015),(453,1121528814205788361),(458,125358554357905),(460,12765628834750780792858),(461,1085494517279621265),(463,1080981022584717456),(471,12470404365078758055954),(473,13208413754460539248710),(478,316949224343168704206558650393),(487,117570471193471488694116358),(488,1139547061005811892),(490,36574286115857430265389106),(501,136904500240588),(502,125358755643545),(507,9335034373986998501454),(511,16616688732437931716369072554770653190),(515,708168201471382084932696539167),(523,1508763056686776390),(543,1139536064883155144),(544,1026942225773822109),(546,9298240006267967611082),(547,9335169515515353694236),(549,8412706209940463321248),(553,1139547609218121885),(554,1139536064882999453),(556,441402797100253206),(557,981897978934190108),(568,1917155),(569,1884387),(570,1441220604195176496),(598,931039717589282765553613455432),(599,297137347494716228791800496162),(600,117570471175457090184601610),(604,1121523315976560841),(605,1121523314097201318),(606,136904500289693),(608,623996742093032377856596467912),(609,74962256293719262832951494),(617,8670996659617572462762),(619,36574175471426181462695953),(620,8670987639219748421766),(625,563001634427633696),(627,2535600816102142132265419658395682),(629,277331515939561726010775109666),(630,2515288693821595256373964144181282),(631,13429788193594314162220),(635,1139547061341356205),(638,1139531665762648237),(639,9335169525960714928335),(640,1085496718383546573),(641,2535548813854562320350263904632866),(651,4612194984016132948048),(662,1121521665500774557),(670,517282369375258677201055587897399556145186),(671,1085492869287567520),(672,13724936103172250435636),(676,136904500273354),(677,1085495068847669424),(678,9335137998015349260457),(679,104575551798932480008347677),(693,76473450448211049077776560),(700,28455207006),(707,14351864145614343323654),(708,69521130766643865874161798),(709,14499438098204019736582),(710,11806492698165737947153),(711,14315123789751604543522),(712,14942159955973048975366),(713,15089733908562725388294),(714,15089887040847405711394),(715,229255959691314),(716,3449143),(717,3023169),(718,3514655),(719,3547451),(720,1445687919737495574),(722,1085494517682217105),(723,112443752373287389384572978),(724,3547417),(725,26296202859679909463449626),(727,503638508511075218679651362702857299361826),(728,3383583),(731,8634067138824910782668),(732,9335169523212539822280),(733,14499591230488700059682),(734,117653515804703),(735,14794739135668052885538),(736,28992077918),(737,3187043),(738,1067474072664457421),(739,3186983),(742,30225285546889652440727562),(749,4612208486565724749856),(750,67133518578305132504567109716080394274),(751,3547447),(752,1121523315976298665),(753,1445688469694636058),(754,3416379),(758,117269494108169190139822114),(764,2596381185873150654672487250575377),(765,3547457),(766,14647165200672710262850),(767,2028448957264014187361744988487686),(768,3285347),(769,3285353),(770,14942313105852063088706),(771,15052993570294320398402),(772,15089945614031377539106),(774,8892398125847945208020),(775,3481935),(776,3514703),(778,6715335502891617730614),(780,3449175),(782,3514711),(784,120410886234317),(785,2842911),(787,3514715),(788,247616118703174372530829410332),(790,1053962170176192607),(791,1080944184179867760),(792,119860593279071),(793,10551929453568162258970),(798,9335174030110165172429),(802,576508585757302815),(805,3416427),(806,3481963),(807,13466420430076284846086),(808,203424885801010),(810,1544791853705740358),(812,37783101309053563100954672),(814,76472675234545006568472608),(815,139104060407989),(817,1117024664487215302),(818,3416435),(819,3449203),(820,544987235649716256),(825,232749654376493142173167067150),(828,1117010369157464159),(829,3449191),(832,114363102478407),(833,316940156329556390618482655263),(835,563016480183779388),(836,4722929496601989464156),(838,1139543211507310793),(839,576512433376854048),(840,10551893412126692425745),(841,15200693646216236204092),(842,28186771550),(843,1139543212648169648),(844,4722789854223926640666),(845,623996742093014357411175727311),(850,27808651550416138681237526),(854,132505916407953),(882,136351656902713),(896,11585118278274758623261),(910,1657386792259280913),(913,819735405792378934),(915,837768498281513018),(917,1053929181136314398),(918,132505916399761),(919,963869287847886934),(923,37783396497502685851615326),(925,11806492700365767835677),(927,1544767111539646486),(929,1085489020191482032),(931,1135006073687965820),(933,72846340947973834312122568),(935,981897978128883728),(937,5111707024241641313794178700017693),(938,136904500191439),(941,1080963969751326737),(968,132505916383377),(981,8043744286519219970071),(982,139104060145821),(985,1053959971152937055),(1017,196819561537571),(1018,125358554357963),(1019,113813011112078),(1020,2629919),(1021,11843233051280771596310),(1022,563001633689305117),(1023,10551947470165694996502),(1024,3449209),(1025,125908712407135),(1026,11806425166162566578193),(1027,1693419988130340967),(1028,8486484160886587252763),(1029,27717009502),(1030,3088695),(1031,576527280542302264),(1033,3383611),(1034,3481959),(1035,4722848424660931493926),(1036,1540287703517159503),(1038,1026937277166174350),(1039,9335137965575863779358),(1040,3547423),(1041,28723642462),(1042,1080949679992578107),(1043,114363101405199),(1044,792347517355773034457127649312),(1045,10551947470165694996494),(1046,113812742217870),(1047,1396182408629731366),(1048,37783101309046964621672465),(1049,2629947),(1050,1139543212648366288),(1051,8523422700980246069390),(1052,1026941676017680538),(1053,1139543212648317130),(1054,1080981568917209183),(1055,1116992771535577142),(1056,119861130018911),(1057,1441220608355901472),(1058,2842939),(1059,2580767),(1060,4612231017757933830169),(1062,18777556488058129388781529378379333666),(1063,1026942225773895887),(1064,1040449725382910154),(1065,1139536063943147673),(1066,139103523545288),(1067,1139531116141191322),(1068,119861130412127),(1069,125358554357967),(1070,1135024764445753439),(1071,117661569892447),(1072,3383607),(1073,14020966716625668972576),(1074,2629943),(1075,125359158263965),(1076,16980418780),(1077,1139531116476776608),(1078,2810143),(1079,28412966809682179250143254),(1080,76171182131347190535864527),(1082,2547999),(1083,1139544860908986573),(1084,11806492700365566509081),(1086,9335079442422691348680),(1087,1396148323769171990),(1088,3416445),(1089,9335047884785880612942),(1090,16980418748),(1091,100066228912182),(1092,1062978718233223343),(1093,1414163272303042586),(1094,819738699024982040),(1095,1139543212178514129),(1096,3416411),(1097,2842967),(1098,136350046101534),(1099,9298280537558256320614),(1100,136353804197974),(1101,1135022013384884302),(1102,2454431560583041301546289728946210),(1104,125908443971679),(1105,3357699252176986251278),(1106,3210048738393644539918),(1107,9150404814659709632569),(1110,1035947767908458579),(1111,138548934582331),(1112,1035930179346415677),(1113,9297942725254804078624),(1114,1117012564959494239),(1116,1117010365936238687),(1117,1540278906014392339),(1118,9335169526511208620205),(1119,8486340030308973068315),(1120,4722789838828884639758),(1121,16711983288),(1122,16174882992),(1123,3481969),(1124,9335169519363644719257),(1125,1139539913106604205),(1126,4612231016111888195658),(1128,70730204160228680669446282),(1131,1711436585998450748),(1132,9335137995266369183951),(1133,3039543),(1134,576527279736995896),(1136,316950433453554850310979813432),(1137,132506722099376),(1138,7674755370651767914550),(1139,1117012568180719711),(1140,2028404384168011861222355525255174),(1141,1693423836756353080),(1142,1135043456143368222),(1145,1117021357562339383),(1146,1666400589724663858),(1147,571996609764141094017264181270),(1148,1396148323836420118),(1149,136349642858551),(1150,37782437010074333683646490),(1151,990912328639144095),(1152,1058466322848465038),(1153,37783396402912796736946231),(1154,11806492734450561318944),(1155,13872496541113814605880),(1156,1139543212648317098),(1157,1139544862318485724),(1158,28714165183879958476595226),(1159,1666385743700254775),(1160,16645005492),(1161,129206173704365),(1162,990912328639144083),(1163,9335151511563212128460),(1165,563001634427650090),(1166,1085497268072218825),(1167,12322906976431257542726),(1168,1135020363916157006),(1169,71031291781874734907850896),(1170,1058466323049865370),(1171,1121528814138884324),(1172,14362820694),(1173,131953073455153),(1174,14020088508102268911676),(1176,13577366650333239574576),(1177,1026938926702125198),(1178,129207314784410),(1180,125359158419656),(1181,129207314825421),(1182,125359158288584),(1183,15302631633),(1184,936862535503962271),(1186,120410617782426),(1187,74962293209726508034818248),(1188,134705476894920),(1189,15302582476),(1190,120960239001757),(1191,8412701704141543784598),(1192,16711975116),(1193,120960239001743),(1195,936862535503847583),(1196,932356186828955793),(1197,132505044336838),(1198,125908712800351),(1199,132506453704913),(1200,981897980679020598),(1201,981897978665754648),(1202,125908444364895),(1203,563016477834674208),(1204,14765596832),(1205,113813010899089),(1206,120960977641674),(1207,1053959974374162527),(1208,963883579619401744),(1209,117661570023519),(1210,1080981572138434655),(1211,14631485535),(1212,117661570228358),(1213,1058466322915647686),(1214,139104597270716),(1215,1139536064816013521),(1216,28714017582901922745229334),(1217,10551929440923711389721),(1218,15302492313),(1219,68727597678648),(1220,4722789871818260496410),(1221,4722848418613416312911),(1222,139104597278893),(1223,8634067138824709456076),(1224,626472622171585122908642083016),(1225,1441220603993653277),(1226,544999330613231648),(1227,13356005721448725102666),(1228,113650834045464184061427737),(1229,86441664356061815668711446),(1230,576517383259873359),(1232,13652184952591946137682),(1233,1139539913509298381),(1234,14955417426364607916704153666395979791),(1235,1085497268072161425),(1236,3800439154584316362778),(1237,3210048751038095417370),(1238,4722789854223926706202),(1239,27918336094),(1240,4722789853673566847002),(1241,4722789852024635015190),(1242,4612194984015461744688),(1245,3357699279667662995482),(1246,8486466158589753508040),(1247,544999334170386526),(1249,74961518347386323484606623),(1250,1139547061341618381),(1251,13208413754460270772294),(1252,120960171901073),(1253,262473513392650549699564290058),(1254,16175112400),(1255,563016477633151005),(1256,125354862911633),(1257,9335079442422691332250),(1258,11437373169657520209951),(1259,1139543212312682703),(1260,14295892128),(1261,1121528814205984976),(1262,1044962122311319758),(1263,76473708761182573218447534),(1264,1666395640378646583),(1265,3505147116621345792022),(1266,70730683825120790760251596),(1267,8634058125577939419334),(1268,70730278001254219222991052),(1269,9335151511563212128465),(1270,626472924366164552817562976456),(1271,19949416044135956002979846),(1272,15089999657227509891106),(1273,1135039612953878729),(1274,316950432973840415854866948125),(1275,16617114724944771795730637837180223498),(1276,13429788193594314154028),(1277,13758603409),(1278,8486430102296889712670),(1279,8892393607397393236000),(1280,1139547061006074068),(1281,145657470096019569166547312004427082432546),(1282,10551947485558790660121),(1283,86441664338046867269173273),(1284,626470506182420868841535291536),(1287,10551929440373620023313),(1288,127008761233513),(1290,1062978719844114637),(1291,990912328907784394),(1292,4722789838828884672534),(1293,11806492736649853075488),(1294,1441220604195110944),(1295,940900323176949431902776295482),(1296,614073271440088721703009779742),(1297,76473745632148873740386504),(1298,4746653365566915466453483746058440),(1299,7708172398800220013483082117505053),(1300,7626953603621189602768032213958711),(1301,576524530555273298),(1302,112163609231488),(1303,130306826453197),(1304,8412701699742960402574),(1305,114852675792886373519163437),(1306,125359158386845),(1307,76171182131347190535807180),(1308,28714165179372510558494742),(1309,76473450479738995181469900),(1311,3984978661712348241999),(1312,4722722284834474115089),(1313,990912328907776202),(1314,16980476117),(1316,38689795660247137419395104),(1317,1139543212648267957),(1318,139104865845468),(1319,14020088512500718198876),(1320,132506990485680),(1321,12619077196526933065735),(1322,12322848430735546228806),(1323,127558852821063),(1325,1085496717980950733),(1326,139104597016733),(1328,139104396075209),(1329,1855553418979311648),(1330,1044962122311327951),(1331,8670960626972397043917),(1332,129207314858189),(1333,1085492869287542944),(1334,1035945575999725770),(1335,129207314849999),(1336,71335294353922738880110792),(1338,990912328907743437),(1339,981897980947456058),(1340,1135026966690234463),(1341,11806425166162566520849),(1342,11437508292489815449622),(1343,10551929453568162258958),(1344,1612398074985767010),(1345,9298244509318241714379),(1346,9187564043225576104141),(1347,1058460275534569670),(1348,1139540463399305416),(1349,1139543212648333516),(1350,86441553801713007995387935),(1351,13208332681419164295238),(1352,13355924648406880313355),(1353,1134986279055695888),(1355,28714202090878904777777174),(1356,1040455773166624934),(1357,188022595969046),(1358,188022595969094),(1359,15369633904),(1361,1121521666306465952),(1362,563016477901783072),(1363,1053962166485147738),(1364,125358353014937),(1365,1666395640982986802),(1366,1121528814205796553),(1367,129207784546474),(1368,1540278906819895327),(1369,7600896314770914394139),(1370,8855274911783164182555),(1371,26296202859679909463449614),(1372,138554572284028),(1373,6774919088359350094984720541106190),(1374,837756402579759239),(1375,810742502202261534),(1376,130307430473931),(1378,1035927977034801206),(1379,9335151511563211866284),(1380,1135026966354985116),(1381,13577348635934797389872),(1383,1139540463399272636),(1384,1121528814205984944),(1385,1139544862318485692),(1386,76473561182725833286451372),(1388,1646745),(1390,1139539913106628796),(1391,1026941122302419098),(1392,139103523446972),(1393,125359158419671),(1394,995395579582996534),(1395,14630510679),(1396,4612208486565456117789),(1397,1121525515134132438),(1398,1612347497450889254),(1399,8670996655768945770638),(1400,16175112368),(1401,9298194954321929101383),(1402,515045625596326953934933082138),(1403,9298276032309361516649),(1405,1765440743427858438),(1406,1116991675178483832),(1407,4612194984015730294826),(1408,13355924648408021327914),(1409,62871780364736984255660168),(1410,138555109974133),(1411,9298276004824792498293),(1412,124806650757288),(1413,1135039055613829232),(1414,9150566931049000927325),(1415,30225396254380090508771338),(1416,1035945575932575905),(1417,7626800101776549144912080545464376),(1418,11843372707404541722672),(1419,229255959822386),(1420,247604330274300416515931127814),(1421,47524769157510176551841460063268749344),(1422,62476251402708055010567875212901515298),(1423,121506236194840),(1424,139103523545303),(1425,1026919682631098536),(1426,981870484633411611),(1427,708167594684214036332414230542),(1428,1053944574500069427),(1429,963853886832238615),(1430,711654509138894875),(1431,119860593147999),(1432,6862891406993494630427),(1433,963870386016215063),(1435,13208332681419566997542),(1436,233104854622302),(1437,11437373169657520111647),(1438,86441664356074460052430873),(1439,11806492700915456532505),(1440,94911671576630870917136428),(1441,711652309847171095),(1442,16644964481),(1443,1035914785915191329),(1444,1324114368224616471),(1445,1040445877024596103),(1446,1914089222441812010),(1447,1058466873409659027),(1448,1058466322915647623),(1449,1121521665433641105),(1450,132506990280849),(1451,1085496717511073962),(1453,1035947771666677855),(1456,1026941676017672349),(1458,9187564041576710930589),(1459,1116992773615460380),(1460,1139536064815792288),(1462,10884029392041627942946),(1463,1121528813870096557),(1464,10552181672741024563231),(1465,38689094571355955815170065),(1466,1139514620849135674),(1467,157786026205206),(1468,1116992772810154000),(1469,1062978719373934731),(1470,1135039057962598461),(1471,8855419025868774957083),(1472,38689094625413994817773590),(1474,136128068440738034159215693611858126782470),(1475,16616688715104353277841031299877453839),(1476,1117005969499996217),(1477,104584701383993040281280543),(1478,9335174030110903369933),(1479,9150548945242827260056),(1480,1026919682966642856),(1481,1049464069583937707),(1482,708177872841491411418101317646),(1483,129207985717422),(1484,8855473044873370263623),(1485,9150566947541339070491),(1486,3357699267020460384278),(1487,9298140900131283918875),(1488,623996742056120819229735501880),(1489,9150666051479267893455),(1490,1067474072664383642),(1492,4722911480553876996152),(1493,8523422700980582080654),(1494,596757829619378413292138127536),(1495,8043618171433854951451),(1496,708167594684214036332414230550),(1497,9297861642867312123931),(1498,8043618171438351753274),(1499,1134990677102207000),(1500,1085492869287116953),(1501,8486484144393913065499),(1502,139102919458976),(1503,5111736737223424341354503776206880),(1506,11584825526706189361181),(1507,11585118260681968443421),(1508,626466576398653769611267530779),(1510,981871590654828571),(1511,1499230),(1512,1139531116342124698),(1513,626472622171585122908306514120),(1514,11585037196439035527179),(1515,8117553796213210980506),(1516,1121521666239357131),(1520,1058471271456186575),(1526,927825091356794911),(1529,1135026963469008991),(1531,1080983767940464735)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404126,get4 s2404126 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404126 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c60388465000d 0x137417381451079 0x220411d8563030a 0x155c33f86770bbe) (w 0x11c4bd824b0f66 0x119c4c28307163e 0xcb4214800f0aee 0x217c427843b10ba)) (q (w 0x10dc21c88a105aa 0x10ec0f08071000e 0x22e20a2c071000e 0x10e4450814512a2) (w 0x1a6a038c00700e2 0x516183897b13e6 0xb94428834b13c9 0x2104003838d03c3))) (q (q (w 0xb960388803165e 0x2fdc5d1825916b5 0x10a4316847105ca 0xfbc42a8bf3116a) (w 0x1c4018841165e 0x21444a3425980e2 0xe344a5834b06ae 0x2cbc00388031082)) (q (w 0xd2c22242e580e2 0x1c4003880310aa 0x200c11f84731296 0x2cbc1f7825905ca) (w 0x1c23280711082 0x8fe2bb88e0800f 0x1c442083f1000d 0x27fa038c12f000f)))) (q (q (q (w 0x3c3bb86c704a6 0x23ec4ff875e84b3 0x1c4212834d04b2 0x252c235813707e6) (w 0x1d2212cc007054e 0x273c3f142e5801e 0x273412c42e78dea 0x53c09b88b284b3)) (q (w 0xb9447d875f000e 0xe0c41842e587e6 0x1d9c3b986a70ec6 0x2652174c7750ef2) (w 0x53c09b8b0b16fa 0xa9c17242ef800e 0x4bc5d242e5800e 0x252c00382e5149a))) (q (q (w 0x155c4348b0485cb 0x229c40285f51002 0x5fc3e987d70d66 0x964172818102f6) (w 0x54c09b800f0aee 0x29e212cc00708d6 0x24343be42e58ea6 0x964153863085ef)) (q (w 0xa843c74259800e 0x1c457828b065b 0xd860a4869c866b 0x16e2172c14705c9) (w 0x1d9a1b2c3e910d2 0x26521ddc00f15ca 0x2c14379828b028e 0x10ec49c83c78fb6))))) (q (q (q (q (w 0xfcc58f824b087a 0xf8e1f48439052a 0x252c22782e508b5 0x239c125895d10aa) (w 0xeec1f98b1f07c6 0x4dc4e7425984b2 0x144429b884c85cb 0x12ac254855711d6)) (q (w 0x17dc5248801118e 0x7ec53d83830bea 0x1e5c3ec86bd0f52 0xbbc17287e90e8a) (w 0x1c0a981370aee 0x29ec1c18b148777 0x1a7c35f86f703f6 0x116e37c86fd0dd6))) (q (q (w 0x1a22ec90d0f1d 0x259442c89391386 0x117c3d4446184b2 0x118416785b688c7) (w 0x9644b288591272 0x1d9c17b86ea88c3 0x404372802f08be 0x4dc0a7842301b2)) (q (w 0x3c2358985078a 0xb5442c8965000e 0x216449c846114d2 0x1a7a12cc25912ca) (w 0x264a17bc1470296 0x3c09b81510dca 0xaec54f4461800e 0x1f3c3ed86f30d66)))) (q (q (q (w 0xa9c00345438f7a 0x137424f823e8a8f 0xa2c5be86f70dea 0x255a11fc5330bb6) (w 0x130600382590982 0xc4c35b88cd0d79 0x22cc2fd8941100a 0x130417789070cfe)) (q (w 0x1b941f4802505ce 0x4dc0a7815102a6 0xb9e12c8007001e 0x1c4ac80670041) (w 0xbbc17b823e85df 0x2c7c214845706b2 0x250400786e50ec2 0x78449e8867000e))) (q (q (w 0x276423583f3004a 0x78612c800f05ce 0x136c1f48025128d 0x17cc3f588810ad2) (w 0x23ec14584610576 0x54c37d8b0d0d76 0x1c2bb814f02a2 0x3c3bb87c504b2)) (q (w 0x8fe0f087e70fde 0x1d7a15dc2a10f19 0x8fc235893d1282 0x78612c800703c2) (w 0x5440a988fb0a85 0x3c3b78007029e 0x92c4e6826c847f 0x11ac1f98429163e)))))) (q (q (q (q (q (w 0x1f5c3b789e5047e 0x3c2bb81e105a2 0x25043ae41e184b2 0x1d620f6c1ed000e) (w 0xae42fa8801120e 0x151c3af85771256 0x944eb86e503da 0xfa44a5813702a6)) (q (w 0x3c42a846b07e6 0x960f08259000e 0x54c36a84d70d65 0x786003813702a2) (w 0x9601285470ead 0x1b6a0f6c3610d7d 0x1a7a11fc6b90296 0x9b654986bd15d2))) (q (q (w 0x11cc12c835714e1 0x21441f4894b12a6 0x9640b2800706ee 0x84087805482cb) (w 0x54c033837907ca 0x861f980070666 0x17ec0108a7b0d65 0x92c3e589070cfe)) (q (w 0x273436a800b14ca 0xb4424087d70ede 0x60423f817b02fe 0x9400783f302ca) (w 0x5cc0b3400b84b2 0xf8409683748043 0x11ac003841f084a 0x2c12c81b91272)))) (q (q (q (w 0x82428f87d2804b 0x5fc0bd854703c2 0x11fc2408a650f96 0xf8c235800702a6) (w 0x3c01287d70ede 0x1a005c00b04b2 0x2c4bb40258542 0x596150802e821f)) (q (w 0x10241e280710845 0x1c23581510016 0x155a038c10f1272 0x293c34588010492) (w 0x28dc3e987cf160a 0xb4423f8577139a 0x10a4007876f0fae 0x9641af88830fb6))) (q (q (w 0xb4c204815108d6 0x43c20580070016 0x1c61f7800b80e2 0x2b9c003800f02ca) (w 0x5960fd8658821f 0x820b3c26d0d75 0x118c3dc402182d6 0x1bb422f86ea8373)) (q (w 0x1c153897283c3 0x76c02a425980e2 0x1df202ac0830112 0xcd455240899206) (w 0xb9e145892c84db 0xb2c18381331039 0x1c12c800b059a 0xcce05b898085df))))) (q (q (q (q (w 0xb2c535843b0289 0x964087800b059a 0x22ca0a2c2ef00e2 0x2074039806705ee) (w 0xb341658007060e 0x43c21e82590016 0x2dc4f182ba866b 0xcd43db87770df6)) (q (w 0x1c4003800f0dca 0x11ac58f810f087a 0x13fc08742bb85de 0x1c60a2807104b2) (w 0x2c03884030575 0x1da422f87668017 0x117c3674071801e 0x95c461410f8d9a))) (q (q (w 0x1df20a2c18102f6 0xbc22f80b713c6 0xa8412bc071001e 0x2c1f881e1021e) (w 0x9660038151029e 0x14640d581d31245 0xcca0d5c51d09a2 0xfc44bb41d3826e)) (q (w 0x2f6450b42bb8016 0x1c0a8800f028a 0x119c1fd83f104b2 0x24e212cc2bb0016) (w 0x1004235800f028a 0xaec0058259080a 0x18c212cc4650017 0x2c5453d42bb8a8e)))) (q (q (q (w 0xbbe005837d03f6 0x17d443088011451 0x2a199c5770be2 0x135c3ee433592fe) (w 0x292457b82ef0fce 0x2c1be857703f6 0x52c00780d10dca 0x1b540a584d681a3)) (q (w 0xa5417187d30d66 0xe341c283e91296 0xfcc15d800b071e 0xa2c35f42e392ee) (w 0x17ec40282b7048e 0xdf42bb89310cc2 0x2a1acc1fb0016 0x24e429f436188d2))) (q (q (w 0x2ba21f1c00b072e 0xe5437c86b90292 0x2c2148437087a 0x2df407a811487cb) (w 0xd5411f8aa504e6 0xfcc1f4894b072a 0x1fac1248b0b07ca 0x1c00783e30eea)) (q (w 0x4561b082e30016 0x52c42480250f09 0x2c1435983f30daa 0x4543eb87d3073a) (w 0xe4c4a541158016 0x2c08a87db0fda 0x53c172845a822b 0x1414003815302a2))))))) (q (q (q (q (q (q (w 0x1f9c1ac86ba85cb 0x1b9409b82e905ca 0x54c0a8814f001e 0x1c1508505000e) (w 0x7ec35442e5822a 0x231c2b2893104f6 0x155c33b867d1102 0x2c1be85770a66)) (q (w 0xbbc36e42e989ba 0x3c37282e90d76 0xbbc29987e686ab 0xbdc22d816715d2) (w 0xe541f68b1f0dca 0x10a41a88437087a 0x1414171800b001e 0x4143c44167822a))) (q (q (w 0x41600787730d6e 0xf8e00783f30dc9 0x4161f182e90209 0x20c2174c83905c5) (w 0x1aec3c686fb0292 0x40407a81050fce 0xe841d8839505d2 0xdf40038167058e)) (q (w 0x45417282e30016 0x2c1858938820b 0xeec36f416785c6 0x1c0a781510dfa) (w 0x3c3bc82490a0a 0x29ec19980d085cb 0x1b7c1f483950d7a 0x1fbc124800b07e6)))) (q (q (q (w 0x11c43c7800f0ef2 0xba2068c115020a 0x59c17280d10202 0x1fbc08a82e3000e) (w 0xa9c51640d1820a 0x15dc06882cd05a2 0x10ec0de40d1800e 0x346171800b01a2)) (q (w 0x344020c0410015 0x344153875681a3 0x9ec07c40d1800e 0x41634e86a9048e) (w 0x592068c3f101a1 0x25d44b881158516 0x25940dc895f072a 0x3441be81e112de))) (q (q (w 0x10dc21d800b0852 0xb520b2c2e3087a 0x45437941678fa6 0x213c3e786b30fb6) (w 0x10f421d842906fa 0xe341c48167071e 0xd44171843702ca 0xf1416341158016)) (q (w 0x454171800b12be 0x25c20b2c0d112ca 0x54c08788fb05de 0x6f6038800702a2) (w 0x1df4068826f00e1 0xba4080802f08be 0xb8c003800f037a 0x259433c896f022a))))) (q (q (q (q (w 0x6f6068816512ea 0x231c28884db1401 0xe7c53d81fb0bee 0x54c08788fb12e2) (w 0xdf4003857702a2 0x6e40b2897500e2 0x454068800b037a 0x5941e2844a82cb)) (q (w 0xb8c0058965058e 0x1dd20b2c11501a2 0x3c005838d0492 0x240c150878a837b) (w 0xd7c003889b037a 0x1dd43f580d10f6a 0x2c0b2838d001e 0x854080878a84df))) (q (q (w 0x14c41e483d513a6 0x59c1378917037a 0x1ed43e987eb0eea 0x3441718007001e) (w 0xe241c68385022a 0x1e22080c00b02ca 0xe3c1aa81bd9206 0xbc080800b02ca)) (q (w 0x9be124800f01a2 0x1a7435f814906b1 0x24c42cd82b285cb 0x15dc12481fb04f6) (w 0xbba199c00b06fa 0xd543b943bb91f6 0x5941c7800f04de 0x2a137c1010016)))) (q (q (q (w 0xccc3c243559552 0x2c1c783550d66 0x4040b28249037a 0x6f600780d1005e) (w 0x9bc0de876f1309 0x2c0b28385001e 0x4041dd86dc837b 0x1aec3f3800f0eee)) (q (w 0x2c0b2838f037a 0xe140de87d7130a 0x28e20dec1650016 0x1af408081fb0296) (w 0x594005878f071e 0x1de4068802f016e 0x6f436f800f037a 0xe140de87db130a))) (q (q (w 0x1c15081650016 0x245c1e6885a8203 0xe141c6810110d2 0x406005811502ca) (w 0x1e2c5be80b7152d 0x4dc00787750db6 0x1b6208ac007029e 0x2ca40e9416585ca)) (q (w 0x2dc08281fb06b2 0x3c068802f02ca 0x416003814f026e 0x1dcc35388310ec5) (w 0x2c1be800f020a 0x2dc4f14105826e 0x1de436f878f0dfa 0x1c0a78115020a)))))) (q (q (q (q (q (w 0xe3400780d1005e 0x91c1774105871e 0x3d421e82e8822b 0x95c07c86eb026e) (w 0x1df405b824704f6 0x1c44b2810f0372 0xbc22f82e3000e 0x2a8a07cc00f01a2)) (q (w 0x4140054165909e 0x1f4c0b2410581f2 0x2c1c6810105c6 0x1f6c08a86d482cb) (w 0x2a8c3b787cf0d66 0xe3c082816504b2 0x404005800f01f2 0x78207cc0070542))) (q (q (w 0x1c0a7810584ae 0x1522068c0d1021e 0xb1c0688839083a 0x10ec08088690016) (w 0x27b2068c2e301f2 0x2c1c2838d0712 0xb8c21d810110d2 0x45401280d0822b)) (q (w 0x346080840501f2 0x19e422f824b0111 0x3c03881b9005e 0xe540a5874e80e3) (w 0x216400583e9154a 0x3c4b0824b12ba 0x258c4738a7904f6 0x22642c83f114ee)))) (q (q (q (w 0x23f43c6826d0dd1 0x1de422e86fc81f3 0x135417b81ad01f2 0x252c3fa839506a6) (w 0x20e406c80f507d2 0x344005800706c2 0x1b9403882590112 0x2640534071801e)) (q (w 0xf1c07a81130846 0x2c143c2829b0452 0x5fc16987d70fb6 0x3c37280710302) (w 0x1c612c8089000e 0x1b5406886e502d1 0x1b1c10a86dd0a66 0x43c36f86c9001e))) (q (q (w 0x2baa038c08900e2 0x259204cc0d107e2 0x154416882d3052a 0xa8404480710132) (w 0x2e5c0204071800e 0x1c4020c0d10a8e 0x2260078ae7005e 0x8403782f11201)) (q (w 0x11cc49c80ff013a 0x2241978a3708fe 0xe341c280d1000e 0x9400580710712) (w 0x841f988588043 0x1be1f98020804b 0x840688a691309 0x96012806f12ca))))) (q (q (q (q (w 0x3c1508041005d 0x2612007c025000e 0x3c5738a3708fe 0x840128385071a) (w 0x133a007c0d10016 0xcd4007402186a6 0x96007843b10d2 0x10ec4348b61000d)) (q (w 0x4140874041801e 0x10400382a1004a 0x2bac46440258576 0x21a4012815107e6) (w 0x3c00382bb0876 0x21a45f0400781a2 0x3c00382e30876 0x7b2003c00b01a2))) (q (q (w 0x51c374400b85ee 0x15ec3f6400f8d92 0x2ecc3e340258b02 0x15ec2be87ea8083) (w 0x50c09e869e80df 0x1dbc05886d480e3 0x1c07784148113 0x2c412385f88133)) (q (w 0x55c36486a903f6 0x29e003813702aa 0x34636881470ddd 0x3e6386813d0ddd) (w 0x1fea07fc1410d7d 0x4060038b3f0162 0xd2c48983510e85 0x3fe09e80fe820b)))) (q (q (q (w 0x1aaa087c319132d 0x1e9a08ac7090286 0x160c3e241658b06 0x6e6101839a82d3) (w 0x99a0dec4f114a1 0x160c3f741d3965a 0x11b408741e18afe 0x1b040a386e083db)) (q (w 0x4f437e422981fe 0x9662bf87c684af 0x81610282070e4d 0x2ae20c7c18f0975) (w 0x50c348426d8afe 0x1b840a486a084df 0xa6e0038988852b 0x221415dc4f1159d))) (q (q (w 0x1c60388294858f 0x7c402b818503dd 0x177c15c81290476 0x7be00385fb1042) (w 0x4a2092c0070249 0x1c1ec4129800e 0x49e0038126852b 0x104a095c0070255)) (q (w 0x1c1ee42e3800e 0xba600383de85cb 0x1062177c00707b5 0x1c1b542f1800e) (w 0xcce003836c85ef 0xdba19ac00706d1 0x1c4604351800e 0xd6600387fc86ab)))))))) (q (q (q (q (q (q (q (w 0x266a1b0c007130d 0x1c4d94369800e 0xdb6003880a86d7 0x1cda1b7c007101d) (w 0x1c2e04389800e 0xf1e00386948777 0x208a1eac007135d 0x1c2bc43d9800e)) (q (w 0xc8e003832287b7 0x26c21dec0070779 0x1c50c43dd800e 0xf8e0038a2687bf) (w 0x29521f2c00713e9 0x1c0564413800e 0x10560038aba815b 0x246a20cc00709c5))) (q (q (w 0x1c2a74457800e 0x1176003851688b7 0x28aa22fc007102d 0x1c4df4461800e) (w 0x11a60038a0688c7 0x2c9a25dc0070d11 0x1c34344c1800e 0x135600389ac89a3)) (q (w 0x19a226bc0071679 0x1c59c44e3800e 0x145e0038afe89ff 0x1a3a2a1c0071369) (w 0x1c5104547800e 0x158e00386988a9f 0x19ca2bbc00716e5 0x1c0904579800e)))) (q (q (q (w 0x166e0038ba08243 0x2ec22dbc0071751 0x1c58d45c1800e 0x175e00388dc8ba7) (w 0x21ba2ecc007179d 0x1c5c045db800e 0x1e003865c8bcf 0x26f22f5c63d12a1)) (q (w 0x176a2f7c35713b6 0x187417245db8166 0x2ccc02387048bef 0x17e62bf87b8808f) (w 0x2bcc3f186550529 0x18c62bf86de8c5b 0xd4231bc57f0fb5 0x1ea220bc2dd082e))) (q (q (w 0xe84174463b8afe 0x19562bf871a8c93 0x116a32cc86d05d1 0x1ffc598445b908a) (w 0x174094465b824a 0x198619288508cbb 0x2e32011c023004d 0x37409340278726)) (q (w 0xefc04a85fe8cd3 0x21e27d80868bff 0x7764ed81dd0611 0x2ac06a808d0249) (w 0x19ce41083ba811b 0x14f233bc45116d1 0xeec1b685fb0d0a 0xf5229ec57f04f6))))) (q (q (q (q (w 0xc4401646799102 0xc2c183897a805b 0xdee468837a8617 0xa6a0eec38d03b9) (w 0xdf419a429b874e 0x1a1e10080ac8cfb 0x260a311c62305e1 0x1b7c0a080b316ee)) (q (w 0x11c44ee4689880a 0x2efc345c4b3124e 0x2292347c40507e2 0x256c1bb82d700ae) (w 0x207440a8a808d2b 0x2a6c23780570c36 0x96424e88971146 0xc9c5ec87e91506))) (q (q (w 0x1c6c059868f0d2a 0x14b44fd8137029e 0xfc42fc83fb0a0a 0x25441c984050c62) (w 0x1a3e136863703c2 0x2f6412c80df0d11 0xe4c1f885f90d2a 0x51c136863712a2)) (q (w 0x1014318868f0dfa 0x104196463183c2 0x2f6431886550d1e 0x2b2196c1e10c6e) (w 0xcb44dd82d700e6 0xc4c5ec8259074e 0x25441c983f10bf2 0x1954136863703c2)))) (q (q (q (w 0x5e409840738c62 0xc240d382090aba 0x26f44a084b303ba 0xfc4233872d00e6) (w 0x7844a883930802 0x18c432a826d0c6e 0x29ac1a585ee80e7 0xfec20083f100e6)) (q (w 0x18dc0f089510726 0x133c3f4407384da 0x11cc24e862d08de 0x276c28c83a70fc6) (w 0x100449c835704b2 0x25441c983f10bf2 0x1cc136863703c2 0x824153815a8263))) (q (q (w 0xd7425f81db0102 0x11ac20285190a3a 0x18dc0f089510726 0x152412c408184da) (w 0x136c27987e9147e 0xfc42fc87e30102 0x4c4039863b0d1e 0x9b431b81e112a2)) (q (w 0xfc413686370d16 0x13ba040c07303c2 0x13340e480330c9e 0x18743258a530992) (w 0xeac31f86390c22 0x1274316848d082e 0x14143f4846f0a32 0x18ec3cb8745067a)))))) (q (q (q (q (q (w 0x276c57987e30626 0x25441c98081069a 0xfc42fc826d0c6e 0x6aa098c07303c2) (w 0x10432a878f0e5a 0x29a412c89a901be 0x276c3f184730262 0x204189834d127a)) (q (w 0x1a3c37e80730c76 0xe4c1f885f90802 0x9b431b81e112a2 0xa9c05640738afe) (w 0x21401f81e28103 0x80c581403f86ee 0x4c60f481a8810b 0x5f404389110ae9))) (q (q (w 0x12dc09880878412 0x75c27c851d0a32 0x215416a82ed1756 0xfa41f789cd1322) (w 0x1cc1f88b45071a 0x69e2c1878c8263 0x16220b3c58502cd 0x6fc0e0800300da)) (q (w 0x1ed41d387c28007 0xa840ad41a98b0a 0x6fe1c689cc8357 0x2d120edc2150f15) (w 0x160c3f341dd8802 0x8262c18afc83c3 0x207446281eb0159 0xc1c16682cb03ba)))) (q (q (q (w 0x434096815a83d7 0xe34235898506f2 0x274c21f83cd0ae2 0x6fc19282d5078a) (w 0x56a096c07303d6 0x11ac4c2810d025e 0xdc403983cd0ae2 0xb541e289d3025a)) (q (w 0x1cc0f581bf087e 0x21a44a8410d864a 0xc940868b450876 0xfec50b410d80e6) (w 0x1cc0988b450876 0x290c43e412d821a 0x1cc0f58131087e 0x43609681bf021a))) (q (q (w 0x5cc0b881750411 0x4be2c186dc825b 0x15c41498929114a 0xb544c283cd02b6) (w 0x1b40358a09112a 0x11ac09b80570262 0x6fc0f5807310aa 0x4cc38c406b871a)) (q (w 0x15c1fe86dd114a 0x14720b8c583026e 0x13e41ae815500a2 0x14642a82d50812) (w 0x1442c181710f6d 0xb5c09889bd00d6 0x2154235837712b6 0xe340df81eb00e6))))) (q (q (q (q (w 0x26f401382d480a3 0x7ac0df838d07f6 0x14602880730262 0x1c5a035c38502cd) (w 0xb5c02b88a50266 0x1b6c09b837306ee 0xb4418a85850f6a 0xfec202806b02ce)) (q (w 0x4c40398051168a 0xfec5a2405183d6 0x1cc1938a8b02ce 0x2892099c05103d6) (w 0x1f5c1c6813317a6 0x7ac0988073168a 0x5c62c18051021a 0x1cc0f5893d0c79))) (q (q (w 0x5ce028817112a2 0x1e2c29882930add 0x208433287ff0a52 0x2cc54d861f0c2e) (w 0x2b4153871702b6 0x1b6c3f283a708de 0x5cc3da87c30fbe 0x254418a834d026e)) (q (w 0x43409880730266 0x5c4202858500a2 0x1aa0adc585153e 0xfec0ad806b871a) (w 0x1bea0adc17103d6 0x3bc44a814f0b06 0xa4c0d5417181ca 0x5d6039857102e7)))) (q (q (q (w 0x69c1d381711375 0x276416b81751252 0x5a4022838d06f2 0xff4099833b168a) (w 0xb3c1e683cb07f6 0xc4c086813105a6 0x21c28e404580a2 0x2d1428c84b700e6)) (q (w 0x7fc32f8208810f 0x147428c84b7010e 0xe344c2893d069a 0x1cc5a28409037e) (w 0x56c02881eb0262 0x16143c54087808a 0x6fe2c286f88357 0x9661d380e51375))) (q (q (w 0x1c5a136c5850f85 0x3bc4a6832d8b0a 0xe9c12c89bb037e 0x1140f5806a84b3) (w 0x11344e6816680d7 0x6aa1aec073127a 0xb5c0b9892904b2 0x15cc238855b0926)) (q (w 0x9c1a6826d0ada 0x11ac434813312a2 0x21c202806b06ba 0x144189815b008a) (w 0x1cc09881eb021a 0x1462c286da808b 0x36406f885704d9 0x16143da406b80e6))))))) (q (q (q (q (q (q (w 0x15c451826c810f 0xb5c1b9881d064a 0x14403580870bb6 0x254401381bf065a) (w 0x4dc03983f107f6 0x11ac0ac815702a6 0x1fc5d5410d808a 0xb3c27c851d0812)) (q (w 0x247454441318592 0x56e03f881c8267 0x5ce16a839b060e 0x18c0f180850159) (w 0xb5c2ed812e80c7 0x69c5e4806313ce 0xf142b8828f1252 0x8240b982cb079a))) (q (q (w 0x252c545813309f6 0x22542d2802d0262 0x21a45a5810d168a 0x55c0a9813700e6) (w 0x216022846b02b2 0x2af403181790059 0x5640ab81530532 0x15c452284fb008a)) (q (w 0xbe419d89d3079a 0x21423588d91622 0xb2c43482cf1516 0xb65a28073078a) (w 0x1940158207007d 0x2454147812d0412 0x15c427d833b005a 0xf1452282f91516)))) (q (q (q (w 0x55c16582cf079a 0x21a446c8b11008a 0x2142358b4500e6 0xc1c0ad88c48057) (w 0x2d1446c802b0812 0x11ac0ac807310d2 0x107a015c085008a 0xbbc1d081a917b2)) (q (w 0x2cc4c185b50c32 0xcb4028808700d6 0xfec2f58167037e 0x56401583f10802) (w 0x11ac09b815302ae 0xae0398869008a 0x2b2016c38f0089 0xb401581cd0406))) (q (q (w 0x1a3442a403f808a 0xfc0ee8166808b 0x1cc0158449089a 0xa7c056402b805a) (w 0xfe4a881e0805b 0x18e015895102c9 0x1962c189510fc1 0x136c28a8a3f13ba)) (q (w 0xfc03188990056 0x29341c980731516 0x2a2c238898f02d2 0x1cc16983e907f6) (w 0x1ae1c984650056 0x1aa042c86900e5 0x1194042895f078a 0x1b7405b877680d7))))) (q (q (q (q (w 0x81c0ba40858b06 0x82403284b70a3e 0x136c27d828f147e 0x5c40d38a4d0ae2) (w 0xf3430b889105e2 0xc6403589d907fa 0x22641d3803f00c6 0x2a2c4c7816907d2)) (q (w 0xf2c16783c505a6 0xfe1fd80730056 0xb5c24d81910159 0x2a6c0428471153a) (w 0xfc40c806507fa 0x5a41f4889900c6 0xf2c1e28a8b131e 0xb4c1fd80730056))) (q (q (w 0xc3c4ee403f859e 0xce2031c2d51296 0x10a417140858876 0x185c26d8891149a) (w 0xc6440c8a3f074e 0x19444c808502d2 0xac0b280731296 0x5fc104406583c2)) (q (w 0x2712086c18102f6 0x11c4031412d889a 0x4340968a8b00ca 0x18e01f802b00e6) (w 0x224c40c406592a2 0xc641d387cb05c6 0x1f3c3de89db0852 0x120c3cf88690f5e)))) (q (q (q (w 0xac039808500ca 0x18c1f8803f00d6 0xfc226863c807f 0xfe031806b00e6) (w 0x12042ad88551215 0x1ac039803f106a 0x1dd201fc0630802 0x2dd42b840638546)) (q (w 0x21c50287ff037e 0x1134202805107e2 0x7745a283fb02ce 0xcb2032c073007e) (w 0x4dc032806b854e 0x21dc2354065807e 0x17844ee855b00ca 0x59c22683f10056))) (q (q (w 0xfc0ee8b4507f6 0x16143ef406580e6 0x6404989ee810b 0x116426682610392) (w 0xb7451f84910062 0x1e4c3ef841508de 0x186c32688150c1e 0x185c44882f10cca)) (q (w 0x161418c83a705de 0xbbc30f882100ca 0xe9c26284710056 0xfc5a283f1010e) (w 0x194059806a80cb 0x101402883f1010e 0x11aa032c03f168a 0x1dd2035c153072a)))))) (q (q (q (q (q (w 0x1940564093854a 0xbbc436812480cb 0x28bc21283a101b2 0x124c042410d869a) (w 0x1994294846f010b 0xbbc002861712f2 0x11c401583a10772 0x15b42ad8531098a)) (q (w 0x1440598141021a 0x21c040832d080a 0x1134032826d07e2 0x1cc0ee83fb02ce) (w 0x212097c03f168a 0x3642ed82d705ba 0x11c42ad812f128a 0x2cc0a0810d0ada))) (q (q (w 0xfc40438081065a 0x59c226840500a2 0x13140ee8b4507f6 0x1cc01f806504da) (w 0xac2c287a480cb 0xa7c4fd85d28057 0x187c05686b91042 0x5044518a9b00ba)) (q (w 0x24a042c1190166 0x187c2fd82b1048e 0x2dc049410d8b0a 0x24ac11f810d1536) (w 0x21419682a700d6 0x15cc534827304da 0x21c2c287e509ea 0xb44202805107e2)))) (q (q (q (w 0x2d141fd8167089a 0xac032807303ba 0xe9c174402b807e 0x1464af8518807f) (w 0x17c2032c36d14c5 0xac039c2b506da 0x170432d8780810b 0x133c1a48336810f)) (q (w 0x4140ea85728127 0x402082c4fb1212 0xc1424941018282 0x2cc177410d85ea) (w 0x4c60fd8510825f 0xba2099c1411305 0x4f4375415b8c3a 0x59e2cb83d482cb))) (q (q (w 0x10ac178831f1709 0xb7c16c8891085a 0xc6434183d51316 0x11f423b846082d3) (w 0x57c0b184cc82e3 0x5c415e816882e7 0x192c0b983a70d06 0xba20b4c31907aa)) (q (w 0x5c6178812b06ce 0x16f449482a10e15 0x2b644338bb882e7 0x5e601583d882eb) (w 0xf6a0c8c1250b3a 0xdb434941a78c9a 0x21520d4c4dd0afa 0x1d420d5c1170806))))) (q (q (q (q (w 0x152a017c02f053e 0x6fe42a8449096a 0x5320bac15502e9 0x18441ec41c98462) (w 0x189430c8ab0839b 0x19e42b441dd874e 0x78e09b854683c3 0x23a20f5c02b1051)) (q (w 0x9a40198017035e 0xf642ce83df024e 0x2932103c3d50bca 0x19d44cc42099642) (w 0xdfc30342318be2 0xac2a3423f8702 0xf62136c27904b3 0xac616e828f8bee))) (q (q (w 0x4c0e5822511d1 0xae404680d5033a 0x78206ac12901ae 0x14cc25d419d84f6) (w 0xde4183893c83c3 0xfbc1b2422586ee 0xb2e09e873a857b 0x18ba06ac0d50569)) (q (w 0xf52065c0cb019a 0x4f41ac40cd8056 0xe3c034822485a3 0x1332112c38f08d6) (w 0x4f437b41a7834e 0xb943d5870c85a7 0x9243c642f5953a 0xc16015806485f3)))) (q (q (q (w 0x7ae3c080f903d5 0xc1e08b84031271 0x2b218fc13d0df5 0x3bc3c54225844a) (w 0x8541ee432d8f86 0xce64238bc6866f 0xb9219dc57d07b1 0xd9605b835d8e7e)) (q (w 0xd9e47c88651435 0x91413b83ff024d 0x151c41080bf0486 0xac1dd835500ca) (w 0x99c13a858e86e3 0x17b208fc11f0962 0x47c1ef836b079e 0xac1dd859f0426))) (q (q (w 0x91402f8061023f 0xadc15c837104ee 0x84e015836d0be2 0x66c11b825d0569) (w 0x11aa1b8c02b032e 0x15e21bfc45102aa 0x16e21cdc2470282 0x1e621dcc3fd0806)) (q (w 0x1e6c3d187a10096 0x10264fd89508803 0x13f201fc2dd007d 0x1bda20ac44d0522) (w 0x22b417744179556 0x2c5c066441f8562 0x1c6a216c7130e56 0x11663c786fd0cd2))))))))) (q (q (q (q (q (q (q (q (w 0x1432233c6731055 0xda217ec2fd05fe 0x11423543398672 0x1161c689cd177a) (w 0xad2248cbed0e11 0x124e01585b10be2 0x112a24dc44314e9 0xf365de83cd12fe)) (q (w 0x42a225c2cf0a01 0x110c4e2410b859a 0x12fe2bf8a1a896f 0x8921abc3570b89) (w 0x27344a3422582b2 0x133e4428ace899b 0x272a0ebc38d03ad 0x92c1b244ef82be))) (q (q (w 0xd9e2bf836686cb 0x15ca1dcc4050771 0xb042ff44fd89f2 0xbd61e982f48a03) (w 0x1a012c0250b35 0xac15b40078b06 0x14562c085b687a7 0x6720f0c57b03c1)) (q (w 0xfc415e419d8afe 0x1196232897e857b 0x29fa012c5510049 0x1c1228fc0f30062) (w 0x9fc519455d8492 0x824560842484ff 0x2a2c4c742098876 0x21a45358393078a)))) (q (q (q (w 0xe9c47a4579977a 0x14745c985188aff 0x146655784f30126 0x160e36880b10ed5) (w 0x161636482530f19 0x1df22c4c24b06dd 0x165e384879b01de 0x13062608baf024d)) (q (w 0x1d8a2cdc55d0e31 0x9243f542f985f2 0x2cb42b145a58eea 0x146628c8a3a8b6f) (w 0x1a822dec249097d 0x151a2e0c71703f6 0x32405045c583f6 0x1ba4145878e8193))) (q (q (w 0xb7414a45d3915e 0x10e1c680428bb7 0x1e922f5c3ef0999 0x24fc3a545ed9732) (w 0x2dc36b45ef8796 0x17e62ed82ef0ee2 0x163a2ffc92b0a8d 0x66c2b48863039e)) (q (w 0x13ba15bc2b7056a 0x99401b8617838a 0x9e40e9461b84ce 0x13f416a46258dc2) (w 0xa4c114445588aa 0x13f629981a88527 0x2522316c9fb1295 0x151a318c45112d2))))) (q (q (q (q (w 0x220406646378b82 0x18ee25985ee8c73 0xb9a31ec28b09a1 0x10a438a836d0d0a) (w 0x1c5c2be88670dc2 0xb9e38888550e36 0x1c6c214863d0e31 0x1c4443386e110aa)) (q (w 0x2154145871a8c7b 0x18fe38888670dc2 0xb8c18988890159 0xf5444883e30e0e) (w 0xeec2cf89390e1a 0x15a426d88670dc2 0xb9c1b686850c7e 0x215438d87170afa))) (q (q (w 0xba173c4290e22 0xb9c1d3856987e2 0x176449c870d0c7a 0x10a426842e78e22) (w 0x1c6c173863b0e32 0x1c6c145871110aa 0x1c4443386e110aa 0x2674536870885cf)) (q (w 0xfc449f893d0e16 0x1c4c38889390e1a 0xb9e015863d05ce 0x13da2bec2a70e2d) (w 0x24143f3463d83b2 0xc6417b463f8ee6 0xece16e83b28c9f 0x37e06f8b2d0dd1)))) (q (q (q (w 0x195622886f310a9 0x1e02339c78510a9 0x1baa06fcb2501be 0x91c368467984f2) (w 0x1a260a186ae8d07 0x18da100c2010a99 0x4f437c46378056 0xe0c098468b8e2e)) (q (w 0x1f9402587de8263 0x252a346c7b50f86 0x6ac35d468f8896 0x1f5c0a381490dba) (w 0x1a4e12986be8293 0x123e0d08199091d 0x1a563c4846f0f0d 0x2a2a34ccac50ee5))) (q (q (w 0xc2c16a469b896e 0xac1dd430b94de 0x1b3e30883508d57 0x28ea376c2a50dc9) (w 0x1c5a381c4f1142a 0x5d238fc6b90286 0x5040a1869d0d66 0xe9c0ee80988d67)) (q (w 0xa0614084d083bb 0x1af2032c1f100c9 0x15fe35786bb0afe 0x1c52344c6890e19) (w 0x1cb6389870d0096 0x1cce36e81410e31 0x1bca39bc61d05dd 0x8a41128711027a)))))) (q (q (q (q (q (w 0x1d0e375873f80e2 0x19d22eec21d0bb9 0x2aa4235474986da 0x1d3e0fd86b68e97) (w 0x18d429c818308c1 0xc6c18c8591057e 0x58c58087388ea3 0x149422b475382be)) (q (w 0x13fc32684dd0996 0x8e2292c27b0352 0x83425f84d50236 0xeec2ef85fb0486) (w 0x3bc21a420d84f6 0x18ac10a888b178e 0x9ec1dd859f0c12 0x10d6106819d0686))) (q (q (w 0xd0c29283011405 0x11d42a1850f048a 0xeec2fd84ff118e 0x67413d81a90786) (w 0x2e8c494430189ba 0x148c19a82950f4e 0xd0e30e8611098e 0x1644199801705c9)) (q (w 0x103404a8321075e 0x1f841a1852f132e 0x1d0430382ff0942 0x187430887d50f2a) (w 0x199427f864d07b2 0xf0c282806f07aa 0x13740ce827b0352 0x184c305878d0362)))) (q (q (q (w 0xcfc23784ae812b 0x19342858095058a 0x1374304819d09fe 0x1d040fa816f0f1a) (w 0x1c6204ac7d503f2 0x117421a82c5854e 0x8544458471012a 0x1d041808525015a)) (q (w 0xeec2cf87d50f2a 0x6a41e1850500de 0x1f9c26e819d04f6 0xb143af40958f1a) (w 0x1bc04a820d033b 0xf3a037c78d0a0a 0x16e094812500b6 0x18c4069804d15a9))) (q (q (w 0x114423589fb072a 0x25643c83fe809b 0x34e56c89391771 0x83603b843912a1) (w 0x8e2162c34509d9 0x177c05883df04be 0x211c33442e58776 0x15ac4854321978e)) (q (w 0xd160de82ba8687 0x5c61d480bb02e1 0x27c40d4822300e5 0xe1454343a98c12) (w 0xc24471810c875f 0x97c1b5410d8966 0xf5601583df00e6 0x13321efc253000d))))) (q (q (q (q (w 0x1972164c2c909f2 0x147c09243ff827e 0x16e45db8462886b 0x1b5c23ac6dd0daa) (w 0x252c1f7832710a2 0x1b341f883e90daa 0x205434089c6895f 0x1b3442d858107b6)) (q (w 0xfc436e83e90daa 0x8840e3889c8967 0x19342a985650996 0xf6c1df86750d0a) (w 0xd840f0846106da 0x1b7c26d85330af6 0x1b2c3618bd3099a 0x11bc36e833d0daa))) (q (q (w 0x293436f44c78dae 0x12cc299834b069a 0x11bc26386db08c6 0xfc436e83ef0dae) (w 0x1b54366885b1296 0x1d2259c6d907d2 0x68c0f4807f054a 0x2e8c54c8bad0a7e)) (q (w 0xbb41f884710046 0x21441928bab0696 0x1b341f4885b0966 0x1b6a011c6d51296) (w 0x216c01181d7095e 0xfa436a83f10d9a 0xfa41f784748047 0x17aa03ac3f10dae)))) (q (q (q (w 0x1d436d895f09e6 0xfa436a894b07e2 0x15ec3a4855280eb 0xfbc2dc86df0a66) (w 0x112c24e83f10dba 0x1fe36a83e91296 0x163c1d285c31341 0x68e29981d109ce)) (q (w 0x68c0f0842b0a05 0x1b4c36586c30442 0x6842c083c70cce 0x18142ee41a38952) (w 0x159421584e909ce 0x1b2c36181a30ace 0xdb434285330da6 0x6842c083c70cce))) (q (q (w 0x11b433141a38952 0x24ec1d083e10a52 0x199c2a981a30da2 0xd841b683c70cea) (w 0x1b544a5833d0a66 0x160403a8487098a 0x1fc36d83f10dba 0x1d42dc86de80eb)) (q (w 0xfbc36a83f107d2 0x15c4149800680eb 0xdbc36f853110aa 0xac37286d506c2) (w 0x1b741f7829d0542 0x136c028407f87e2 0x6a42b2849d0db6 0xfa429986d50aa6))))))) (q (q (q (q (q (q (w 0x1a1433a83f10dba 0x9ec03a86d906da 0x822028c07f0d92 0xa8c44641a387e2) (w 0x1a720ebc4d5015a 0x13e431686db0262 0x9e42b986bf09b6 0xdb432b81d704e6)) (q (w 0x1fc36480231296 0x68c06c83ef1272 0xac36a80510dbe 0xb5c307891e80a3) (w 0x16041c184c307b6 0xa8c36241a38a0a 0x75e36e80070dca 0x1e415986ed0d81))) (q (q (w 0xbdc34e827300ba 0x11ac1be839515c2 0x17ec30781d7026e 0xfa41f883bb07b6) (w 0x8c02886d10632 0x1b5442a80750db2 0x1ca03cc02b07de 0x9ec05682a30dca)) (q (w 0x1b7c2bd807f0d92 0x4dc1f886dd00f2 0x1afa039c6d50a7e 0x1cc21488670502) (w 0xfc436e83ef0daa 0x1e436f807f0d92 0x68c32681ec80e7 0x18b434e857b07b6)))) (q (q (q (w 0x1b6c26e83e50d7e 0x1e436f857b00e6 0x1b2402886d10632 0x1b741f786d500fe) (w 0x8c03a86d907e2 0x11ac30481e280a3 0x2b1c232860704e6 0x1b7c16d8855082a)) (q (w 0x14c42998535138e 0x175c231867b0446 0x1b4c36586c3078e 0x1b544a5833d07de) (w 0x1b6c24f85810046 0x1b5c23783f10dba 0x1ce03a86d900a2 0x165427081af0995))) (q (q (w 0x19344e382db0c0e 0x19ec111848f0a6a 0xf1c2eb846307b6 0x127c23780730d92) (w 0x1b2c36186db0b02 0x1b544a5833d0da6 0x1b5c01180750db2 0x8e1f886dd00a2)) (q (w 0x227413d83bf0acd 0x154c13f852b0422 0x118433a86850cce 0x15ec299836d078e) (w 0x1b0c23782c90dbe 0x1b7436b833d0d96 0x1d436c894b0d92 0x8c4af83f100a2))))) (q (q (q (q (w 0xdba011c6d507d2 0x1b7c2bd829d0dca 0xfc403c80230dba 0x1b7403c86df0a66) (w 0xe34049402387e2 0x1ce0e6891e80a3 0x1d60fd81430831 0x59a03cc46f021d)) (q (w 0x8542688121081e 0x11b4006407f8a66 0x1a9c02e87668127 0x1aec02e87a6821f) (w 0x11421d857882cf 0x68e0588022808b 0x1b220e6c43b0845 0x11bc58041d78162))) (q (q (w 0x78e52884ce83c3 0x7a613e821104cd 0x2caa0f6c0c3005d 0x37437d41a38346) (w 0x2a3c0394209833a 0x27bc2e782e10bfa 0x19ec18c81a70366 0xc12039c02b078e)) (q (w 0x8862cd81b38b82 0x1e2c412868b0a8d 0xabc2eb427d8056 0x195c25483810a26) (w 0x45a13fc02b06da 0x1ad2140cad905ce 0x73c27542938286 0x1a840a0869c8567)))) (q (q (q (w 0x52c0a186c085b7 0x14cc230414b85b6 0x99a16dc02b074e 0x12ea170c0ef04f6) (w 0x182c19184130682 0xccc01a80610b26 0xac1ec8611066a 0x3b418d82f08647)) (q (w 0x5c607481708637 0xcce3c589c70f0d 0x66c10a82430c35 0xae601582b88683) (w 0x15621a5c02b0aad 0xac2a943818056 0xeee0158554874b 0x14321ecc02b0a21))) (q (q (w 0xac28743e18056 0xfbe015856487cb 0x144a15ac02b0569 0xac1aa440f8056) (w 0xdae015836a86ab 0xdb2209c02b0c89 0xac1b7436d8056 0x105601584ac86df)) (q (w 0xf6a1e3c02b078d 0xac4c543db8056 0xef601583bc8897 0xf8a1eec02b07b9) (w 0xac4ce43e38056 0x11d6015887888cb 0x117a254c02b11ed 0xac230445f8056)))))) (q (q (q (q (q (w 0x12b601584d488c3 0x2902257c02b167d 0xac2a744b38056 0x130e01585628977) (w 0x15da263c02b0b19 0xac58944cf8056 0x486015812089ab 0x179a273c02b0bad)) (q (w 0xac08044ed8056 0x7be01581ee8203 0xa6a053c02b014d 0xac165429b8056) (w 0xcde01583368597 0x1cea103c02b040d 0xac06a45038056 0xac601582b081ab))) (q (q (w 0x69a0b4c02b02d1 0xac20f41a78056 0xa3e015828e883f 0x17fa17ec02b05f9) (w 0xac2e2450b8056 0x4c601581308a1b 0x119a287c02b0b11 0xac15b44678056)) (q (w 0x144601585b6856f 0x192289c02b0c7d 0xac18040658056 0x25601580948603) (w 0xb9228fc02b0ea1 0xac1d442e58056 0xae015807e8753 0x9dc13181c507a5)))) (q (q (q (w 0x91412182330b1e 0x1e2a03fc59f0bf6 0x91c0424263904a 0x116e22d87008a47) (w 0x14961ed846f1699 0x14a63c4845f0f0d 0xdaa29fc49f15d9 0x1840954543842a)) (q (w 0x153e37280068a8f 0x13e42b98b6f0459 0x1b940a38084845b 0x9e41f883f30046) (w 0x13e601687630dce 0x263a2a9c96d142d 0x9cc12c455593d2 0x15661678a668aaf))) (q (q (w 0xb3c1958443142d 0xd3409888e4859f 0x29343ba84db06a6 0x6ac42a86a7025a) (w 0x1dbc2028403130a 0x2a7416b836d0cae 0x1dac01781790c3a 0x204023434d89f2)) (q (w 0x5e430e8a9b069a 0xd3627c876b005e 0xf7c1ab89850d8d 0x13e43b78777149a) (w 0xf4a1a9c34d0876 0x9cc35389db0eb6 0x1d9c2b981530bf2 0x10145ec8357008e))))) (q (q (q (q (w 0x20e409b835312a2 0x1dbc1e2841d0fea 0x17c41a6843b0aa6 0xbc0bc861d06da) (w 0x64c28543c589f2 0x156c11687230932 0x54c07e85f904e6 0x15cc2b6813711fe)) (q (w 0xd5c43580470ece 0x25441fd840517b2 0xb5c0bc861d0ede 0xf5c1e284230092) (w 0xd3421d8553005e 0x51c1a9404989f2 0xd5c4c286c70dce 0xd3427c843b149a))) (q (q (w 0x12602481938ede 0x9cc353807b07a5 0x4dc0a9833506a2 0x21ac02387670ae6) (w 0xfec2028bd906ae 0xa541d0819312a2 0x17c4308861d0092 0xbc3b7836d02f2)) (q (w 0xd3421d85530626 0x295c3b8404989f2 0x11c4158855b051e 0xd5c16787670ada) (w 0x1240c9895117b2 0x1dbc1a6843b0aa6 0x1822024c4f9005e 0x1d8c3ba826d08ea)))) (q (q (q (w 0x1dc430388ff13b6 0x64415882d90e0a 0x29d41a480d90ece 0x1db42a9842306ae) (w 0xdb42f887650e42 0xbbc1d183a1051e 0x10143638147067a 0x1dac3b789510872)) (q (w 0xbc0bc861d1536 0x53203dc6e709f2 0x190c3b886990316 0x16ec1c983090b8e) (w 0x7cc12687750b1e 0x264c0f881fb03ee 0x1ac0a386a706b2 0x1c843b6843914d2))) (q (q (w 0xdb42f886e70ede 0x1ae2a883c70cf6 0x1ac3b583e3110d 0x10143638047016a) (w 0x1dbc03d895107f6 0x189c1b686850dce 0x1de4355859f02f2 0x1ae27c802f0092)) (q (w 0x10c45358b1d0ee9 0x93c46b83ef0852 0x1b941fe81510516 0x1b9c3b787650e42) (w 0x20fc1b686750d0a 0x1de4035877706c2 0xe4c290407b8092 0x7c428384db0eea)))))))) (q (q (q (q (q (q (w 0x127414582d107de 0x1b941b040b5930a 0x1243bc806b0eee 0xe9403d8705016a) (w 0x1a140358777107e 0x1243bc836d0cea 0x60a024c76f0dce 0x170c2c383cf17aa)) (q (w 0x163c274841480d7 0x9ec1f7806b0c82 0x105414484fc80d7 0x180430185bf0306) (w 0x1224035821b0baa 0xf5c17f88f508c2 0x1a143b287210eda 0x1aac2cf83c70cce))) (q (q (w 0xdb433a83a50342 0x3041b0824f0a66 0x9ec0d4406b8176 0x1dcc3ba876300f7) (w 0x29a41d0817501f6 0xbc3b782f5052a 0x18a44f884d0816b 0x2a6c17783a30c0e)) (q (w 0xcf405a82ff00d6 0x100c4c2802f10ce 0x1d94390876d07e6 0x1c1402481090ede) (w 0xe940d081790c3a 0xd84299836d0cea 0x1ae2a883610dca 0xffc06c8bd70ecd)))) (q (q (q (w 0xe8420486a7141e 0x187454d82ef0ed6 0x113c36381790b3a 0x2544202802f1666) (w 0x1dbc035877707e2 0xdea035c7050092 0x1d5454383750652 0xb5c02b810f0936)) (q (w 0x2544382828f06aa 0x1ac3bc876f0812 0x4fc1f8802f0092 0xfc42048b330d4e) (w 0x1b1c02487050ede 0x108c06c8132816b 0x4bc54d83a10ed6 0x2ccc0bc859d0c3a))) (q (q (w 0x1b1c2288705005e 0x2ee024806b0ef2 0x2d43bb84510a9d 0x2ec31686a7027e) (w 0x12403587790ede 0x1daa05ac6c70e0a 0x43c1be86110c9e 0x5e430a88c90ee6)) (q (w 0xee40d5874b06fe 0x114405a840502aa 0x1dbc382806b0ef2 0x18641e340498092) (w 0x12205aca9b00d7 0x13c4c240498102 0x2ee0fd8304809f 0x2632060c1ff0159))))) (q (q (q (q (w 0x76428d843b0ab6 0x4be27d843b0ae6 0xbe404281370089 0x46c153881e8267) (w 0x4840ec808511f2 0x177c09784f704e6 0x3740ce41938d56 0x2b40c9824916ce)) (q (w 0xa5c139822f0242 0x8bc099812f09ee 0x4bc27b829104e6 0x4ce0a486fa825f) (w 0xb54187863d0a41 0x5fc49f83cb089a 0x5f4488898d09f6 0x5f414883d08293))) (q (q (w 0x64e32a857482fb 0x4dc03b888f0629 0x1eb20a4c17f0292 0xa20d0c29709f6) (w 0xa60bb8ad103fe 0x5de59d81a50e0d 0x39428182790bc5 0x7fe3e086f70f12)) (q (w 0x19bc32381c90b4d 0x90c12285bf0b2a 0x21413981e28393 0x1e0c39281c900ca) (w 0x13ec0e1855f0a0a 0xf1c333867b0292 0x414545422d805a 0xe2c2f7410582fe)))) (q (q (q (w 0x3040f1426d8ab6 0x8b434a829109f6 0x30623981050aa2 0x5f417c82730109) (w 0x78a116c4fb09ee 0x19614884fb00ca 0x112c45683f9005d 0x9b43d041e38f7e)) (q (w 0x19412386d703c6 0xa442b9856f0852 0x41406087870fba 0x13ec0bf822f045a) (w 0x196239812f0292 0x2eec37a82790241 0x242455381c88183 0x3940af81ad0f76))) (q (q (w 0x140c44582650492 0x70c2af850504f2 0x17ec10a84730292 0x199c33d86ab0b3e) (w 0x68403280c1078e 0x11bc37b40e5825e 0x14c4082841683c7 0x722082c4fb0ade)) (q (w 0x214484824903c6 0x1bc4082827303aa 0x199c06080e50dc6 0x19410a83c70cf6) (w 0x70c2af850508e6 0x19609781a10292 0x13dc29886510051 0x212060c4fb0ade)))))) (q (q (q (q (q (w 0x2dbc44582090492 0x8bc10a80c104e6 0x167c03281a10292 0x3061e386670d56) (w 0x2dbc23883970575 0x13ec0bf802913b6 0x14c40df856c8053 0xad42fa88010776)) (q (w 0x146c24e878d05f2 0x5f413981d90182 0x8bc032802909ee 0xa60a484fb02fe) (w 0x19611c8b49046d 0x122060c5df0d55 0xafc36640e5854a 0x11e429a82e30d86))) (q (q (w 0x189c05e80c5016e 0x5e405a84e706de 0xf409a4105874e 0xf602a8083019e) (w 0x8bc01e80670209 0xf62a88b8f05f6 0x15636a81470de5 0x1b9409983110079)) (q (w 0x2c114813712a2 0x394117817300aa 0x2c1148055072a 0x15442a80d11296) (w 0x10a4224843b089a 0x4f432a400b88a2 0x100c173800b0806 0xf0c230400b8016)))) (q (q (q (w 0x14cc1de403d8746 0x19e33383c680ab 0x24b2041c2490569 0x10ec43440cf8c72) (w 0x39626e852481a3 0x9ec13c81930fb5 0x120c24282cd04e6 0x21a42288298820b)) (q (w 0x5fc24281810ade 0xdf41f041338906 0x5260f88af0826b 0x2afc0a083f30da9) (w 0x5f60c0817f02f6 0x229c11d83f30111 0x5fc0c0817b07e2 0x230c45340898ede))) (q (q (w 0x5fc0bd81810482 0x51620281448327 0x1dbc0a4817d09c5 0x1eba0a4c1450fae) (w 0x64c0608b3b0112 0x1e12044c5d90ede 0x177c11c8215005a 0x64c39786ab0186)) (q (w 0x1dbc0c0817b02fe 0x12543e540c18bb2 0x120423f8b070246 0x5fc0c0817b0326) (w 0xf1c4008089030a 0x5243e981450fae 0x2262ec81190182 0x2214139800b0109))))) (q (q (q (w 0x176408c819310d2 0x4cc3ed400b8112 0x1ef43c281050056 0x17640a287d70ede) (w 0x2e00587110542 0x1f5a015c43d01f5 0xa8c0c9814506c2 0x5fc00580d10e8e)) (q (w 0x2e056817b0302 0x186417740898356 0x3bc31140c1878e 0x56c0bc40d18ffe) (w 0x4162e9808481f7 0x3463e380d10f1d 0x18b2091c24907a9 0x2c16a41338016))) (q (q (w 0x52600587f4828b 0xfb20adc00b10a5 0x2c41c417b8016 0x5fe005893e82fb) (w 0x216a0c0c00b087d 0x2c4a541938016 0x6ae00584d28343 0x20720e1c00b12bd)) (q (w 0x2c4a841d58016 0x78e005898483b3 0xfaa104c00b1445 0x2c4f6422d8016) (w 0x8ee0058a8a846f 0x1522120c00b0881 0x2c3aa426d8016 0xa56005894e8523))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(1,70730646913613845308473515),(3,1139531660124422176),(5,229),(6,13651032017342168522807),(7,837755302798901281),(16,1058470171273437386),(17,14429650968),(18,1135039062928728120),(19,1139547611097522381),(20,139104395567159),(21,120410617634973),(22,187),(23,14362787926),(30,53882311598165),(31,12618036867212570648598),(32,9298140883638609731611),(33,132505044082827),(34,139104395944096),(35,963870386419859479),(36,1490998),(37,13651072556336153288754),(38,626470204061682447425381572753),(39,1026907036972097677),(40,8892393622247847968977),(41,544755278406032920444406988938),(42,4612231001816558919705),(45,7890565457472423925014783756255249),(49,131953140301878),(50,93702598165047054264844328),(51,371),(53,343),(55,74962034730071763123576887),(56,86871888756769),(57,9774940824157369249809953751065190916739494461450),(58,563012079787958289),(59,1121528813669023904),(60,109412398870107956376723535),(61,563013732679901243),(63,71952335094390630085134960507564015639),(64,159),(65,1441218405239021600),(66,4026990624),(67,86446239720617418101612566),(68,16979796113),(70,86448526531346436739768339),(73,13651612981694099316791),(74,3568255355678995814374085643310471410817900550),(76,12765561280206010277919),(77,98416425255046),(78,120960977551507),(83,460562359671187540424050270239),(86,174),(90,6107619350),(93,62126165327889),(96,5839142934),(99,118477903405421912725274630),(100,64987511238522682488291475),(101,8855405529915917942896),(102,416),(103,563012083009683516),(104,5111707018196975146580953457221654),(105,1085492869220008089),(106,3568508561317665513105349144517811958295216138),(111,8043618172539943247899),(114,563012083009773610),(121,1825580289944514897476308764278790),(124,981871590655082529),(125,47834259308566),(127,85772107784223),(128,270246216292581401),(130,1135009371148189728),(133,136905372541104),(134,9187564043226314358960),(135,7600878292668978028559),(138,927828394321231905),(139,125359090770065),(143,1115127104275570395223909618900013957127421958),(144,32989308706842),(145,4464377808454443851798),(146,1288047087694594070),(147,1288047087694594062),(148,1288047087694561294),(149,1288046537603203086),(150,139104865886413),(151,1139543211574140983),(152,1657386792527716369),(153,14429692049),(154,1657439569421631592),(156,8855148809893817745441),(162,14228750536),(164,14228791499),(165,86871620321313),(166,891425031574052344718489354278),(173,139102113759385),(178,927827290380050463),(179,9150512881256066441231),(180,4612167953621134729247),(181,124804368777350),(183,14905419600110310195234),(184,856757880895007686586643243027),(185,14362001441),(186,132506453254297),(187,93698613920545754631823398),(188,428),(189,14430077081),(190,120960977207450),(191,1810641),(192,139103053766856),(193,194620672491619),(195,13208413748962376736809),(197,1324087979945549830),(198,1324114368224616454),(199,1121523314097250473),(200,17594266632214),(201,14228791503),(202,69823804979453883109982342),(206,16643981342),(208,1761484),(209,83566574952471),(210,1396148323836420134),(211,58830449360938),(212,563013732679901244),(213,1058470171474796714),(217,8855148803290304872478),(218,1342130966025822218),(219,1139539913509036205),(220,1085494517279613073),(222,1139543212648112304),(223,9335137995816125046960),(224,1053944578930204810),(225,16174973137),(228,4126125166683064166212123992908129399002726434),(230,139102919475354),(233,94906506713487256108621874),(234,116562125701262),(235,6862873374452841963543),(236,2040012),(237,1080966172666945587),(238,3394610784961363894303),(240,13355924651156800397354),(241,1671321),(243,584378731421040985658298343599),(244,1414162722144362522),(245,96722109187342873920225336),(246,963870379506655255),(247,1072108970797892674968132771862),(254,277328793864097631546246447120),(255,579421831705618381182509441056),(256,9335137998015349252265),(258,8892168412026620747834),(259,1193225992035504769351963476334033625973735442),(260,9335174027361318961352),(262,1121528813669015712),(265,2028436574840827119644608366379039),(269,11289668611578937106450),(272,74962256073004392680521758),(274,125358218354833),(276,86871888822305),(277,1139547611096924190),(278,16711868620),(280,15201202598604196544537),(283,76473745650166570851860680),(285,139104396075212),(287,123314603015258981840576578),(288,121510733349021),(298,614054529363309102598229131288),(299,1134992876326101023),(300,4026925088),(304,916185040805901156987932467227),(305,1080966175620202557),(309,1121528814138876132),(310,16711901386),(311,1288072926217846801),(318,8855274911783164182576),(319,544997682620997665),(320,1026907586727911454),(326,2515266397298923014271456770277404),(327,5839044630),(328,16711819471),(329,1035907085977788447),(330,986406529988247702),(333,50583642497050),(345,277331515939561726011110653986),(346,175925887434784),(347,7870515857365382719099762496520224),(348,175925618933792),(350,139103993299159),(354,2515288693821595278891962281033762),(355,1139543212648104124),(356,9335169526511208890573),(357,1441184320109928477),(361,1053928081825472543),(365,563016480452206679),(368,11585118278274758623263),(370,18438295717155610491609113),(371,121509457936414),(372,1540278906820018198),(373,1085494518957662409),(375,188022327492630),(376,1558295504352788506),(379,1504246261309063182),(380,1116994974383554617),(382,1657386792527667271),(384,20771479611373917140677596261791432738),(386,3758489632),(387,125359023661201),(389,1058471271456170188),(397,12765556771658379026443),(399,1116978477548183583),(400,37781108803955435071840270),(401,170160459416566384387424135450638334287890),(406,8855419042361449373723),(409,886437612163849164542370693178),(410,1504246261309063238),(411,32439284351002),(412,37781108803955435071840278),(413,28723617905),(415,1630361895557636173),(416,777458384895057663468750954545),(417,626471413245788026278073835696),(418,9335137998015148032176),(421,206716307144760),(423,111611974123661),(426,17594266599438),(429,1819518574713471015),(430,3210048753238729482262),(432,8389599288),(434,4464503917492159569945),(435,4611951761595419590678),(436,10551803340134145040406),(437,30790016974870),(438,413),(439,8121122872),(440,792375319070627035314632597536),(447,139102180843673),(448,206716307046456),(452,4612231017761558331496),(458,125358554357905),(460,12765628834750780792858),(461,247725469376651278),(463,1080981022584717456),(466,206716307144808),(468,8295815047059457006195102043095072),(471,129206509478086),(473,108203325476540737525571663),(476,139103993364633),(477,1693419988130267192),(483,420),(486,9335156008564830199968),(487,117570471193471488694116358),(489,175925887369248),(490,2176968032515577339926),(492,1657386792527724592),(493,424),(494,32438948806682),(498,1657386792527921200),(503,1711436585663037500),(507,9335034373986998501454),(512,916146359718113035518801985586),(515,708168201471382084932696539167),(516,136904499765393),(519,1657386792259289136),(521,47833453879327),(524,68723436552224),(527,12618608894184235065366),(534,8634112141279569002526),(538,26125345419253054536899987026500122338348176130054),(546,9298240006267967611082),(547,9335169515515353694236),(553,1139547609218121885),(554,76473450448206100000374941),(555,68723436568618),(556,708177871660773688811612012558),(557,37782326473739374294351901),(558,563012083009781840),(559,58830784872486),(560,7785431122),(561,66528239034471),(562,56630956449871),(563,409860003831472142),(564,10551785325185745502233),(568,1917155),(569,1884387),(570,1441184319908610073),(583,1612345298024603689),(584,927828394858102817),(585,157783945576480),(589,1139531116610969805),(596,69823804902845401987997718),(598,32989308665882),(599,1441184869798633497),(600,117570471175457090184601610),(601,355801964828901393),(603,1139547061341610189),(604,1121523315976560841),(605,9150404802557564420126),(606,136904500289693),(607,1441220604195176480),(608,86446239720617418101612558),(609,32989308600346),(611,1441182120080048145),(614,9150670557827942711496),(615,355801964828868625),(616,68727597662268),(618,931005871798895159290219675704),(619,10551803352778528759833),(620,8670987639219748421766),(625,66524144861216),(627,8121024568),(629,277331515939561726010775109666),(630,409860003831472150),(631,32040223802813787805122570),(638,563016481458970684),(639,28455182449),(640,2028471242300489109506482273075206),(641,1441184320109936669),(646,62126433763345),(647,66528238559257),(648,5829873738865894187050),(649,96723216208173269390852128),(650,66528037625912),(651,563012083009732650),(652,626470506330030860124707995828),(655,1393935426731063538870501657262182734351187974),(657,32989040082969),(660,8634112156669644849190),(662,1121521665500774557),(670,2535600816101810032318700660940834),(671,13208413754460539248678),(672,13724936103172250435636),(673,32439351566358),(675,10551893411576601034759),(677,1085495068847669424),(678,9335137998015349260457),(681,120960977649866),(682,8634067138824977891532),(683,12683968544),(684,1058466873409716429),(686,819742001720664094),(692,16711598166),(702,131953140301854),(703,916151800548384049512738865168),(705,8043600154838469697559),(706,1116994972370288697),(707,14351864145614343323654),(709,14499438098204019736582),(711,14315123789751604543522),(712,14942159955973048975366),(713,15089733908562725388294),(714,15089887040847405711394),(715,8043708259925788049435),(716,3449143),(717,1116992773749678110),(718,3514655),(719,3547451),(720,1445687919737495574),(722,1117024661197946937),(723,112443752373287389384572978),(724,3547417),(725,26296202859679909463449626),(727,503638508511075218679651362702857299361826),(728,3383583),(733,14499591230488700059682),(734,11806479223651947700256),(735,14794739135668052885538),(736,1080950781651591198),(742,30225285546889652440727562),(745,138550948626493),(748,183),(749,1540287703248683087),(751,3547447),(752,1121523315976298665),(753,1445688469694636058),(754,3416379),(758,8855473096552094556231),(763,235851083202582),(765,3547457),(771,15052993570294320398402),(772,15089945614031377539106),(774,8892398125847945208020),(776,3514703),(779,32040223802816536584192010),(780,3449175),(782,3514711),(784,120410886234317),(786,94906506713487256041439262),(787,3514715),(791,1080944184179867760),(793,10551929453568162258970),(795,8855148803290573307934),(797,9187564043226448634056),(804,1540347076876484630),(805,3416427),(806,3481963),(812,1292580927314640918),(813,86445058993852977741291542),(814,10551893412126692392977),(815,139104060407989),(816,8523382168583667310797),(818,3416435),(819,3449203),(820,10551803340134145040398),(825,1139532215182901306),(827,1139536062668079261),(828,927827290380279867),(829,3449191),(830,1504317179809054790),(833,981868287690743863),(835,16174686377),(836,981871589849776161),(837,1080950782457413665),(838,916148173254470455447329308722),(839,1085496718383677655),(840,10551893412126692425745),(841,702645112874147868),(842,1053968769124950074),(843,1139543212648169648),(845,9335169526511544598747),(850,27808651550416138681237526),(853,432),(854,132505916407953),(857,1085453831523016735),(871,1932087675817869326),(882,136351656902713),(897,76473450479738995382894798),(910,1657386792259280913),(911,1080950781652107297),(915,837768498281513018),(917,1053929181136314398),(918,916146359718113004724490223646),(921,1116979579208007713),(923,235851083300886),(927,113810057953313),(929,711654508266266652),(933,1026941675212374169),(935,1053921485226065969),(937,1630431714076123171),(968,132505916383377),(981,8043744286519219970071),(1017,196819561537571),(1019,113813011112078),(1020,2629919),(1023,10551947470165694996502),(1024,3449209),(1027,1693419988130340967),(1028,8486484160886587252763),(1030,3088695),(1033,3383611),(1034,3481959),(1040,3547423),(1043,114363101405199),(1045,10551947470165694996494),(1046,113812742217870),(1047,1396182408629731366),(1049,2629947),(1051,8523422700980246069390),(1053,1139543212648317130),(1057,1441220608355901472),(1059,2580767),(1063,1026942225773895887),(1064,1040449725382910154),(1067,1139531116141191322),(1072,3383607),(1074,2629943),(1075,125359158263965),(1080,76171182131347190535864527),(1082,2547999),(1087,1396148323769171990),(1088,3416445),(1093,1414163272303042586),(1096,3416411),(1105,3357699252176986251278),(1112,1035930179346415677),(1117,1540278906014392339),(1118,9335169526511208620205),(1119,8486340030308973068315),(1123,3481969),(1124,9335169519363644719257),(1125,1139539913106604205),(1131,1711436585998450748),(1133,3039543),(1142,1135043456143368222),(1145,1117021357562339383),(1146,1666400589724663858),(1148,1396148323836420118),(1156,1139543212648317098),(1159,1666385743700254775),(1162,990912328639144083),(1163,9335151511563212128460),(1168,1135020363916157006),(1170,1058466323049865370),(1172,14362820694),(1174,14020088508102268911676),(1177,1026938926702125198),(1178,129207314784410),(1180,125359158419656),(1182,125359158288584),(1186,120410617782426),(1203,563016477834674208),(1205,113813010899089),(1206,120960977641674),(1214,139104597270716),(1223,8634067138824709456076),(1227,13356005721448725102666),(1233,1139539913509298381),(1234,14955417426364607916704153666395979791),(1235,1085497268072161425),(1237,3210048751038095417370),(1251,13208413754460270772294),(1252,120960171901073),(1256,125354862911633),(1257,9335079442422691332250),(1258,11437373169657520209951),(1263,76473708761182573218447534),(1264,1666395640378646583),(1267,8634058125577939419334),(1269,9335151511563212128465),(1272,15089999657227509891106),(1273,1135039612953878729),(1275,16617114724944771795730637837180223498),(1276,13429788193594314154028),(1277,13758603409),(1278,8486430102296889712670),(1287,10551929440373620023313),(1288,127008761233513),(1294,1441220604195110944),(1295,940900323176949431902776295482),(1303,130306826453197),(1304,8412701699742960402574),(1306,125359158386845),(1307,76171182131347190535807180),(1317,1139543212648267957),(1318,139104865845468),(1325,1085496717980950733),(1326,139104597016733),(1328,139104396075209),(1330,1044962122311327951),(1332,129207314858189),(1342,11437508292489815449622),(1343,10551929453568162258958),(1346,9187564043225576104141),(1350,86441553801713007995387935),(1352,13355924648406880313355),(1356,1040455773166624934),(1357,188022595969046),(1358,188022595969094),(1362,563016477901783072),(1366,1121528814205796553),(1367,129207784546474),(1368,1540278906819895327),(1369,7600896314770914394139),(1370,8855274911783164182555),(1371,26296202859679909463449614),(1375,810742502202261534),(1380,1135026966354985116),(1381,13577348635934797389872),(1385,1139544862318485692),(1390,1139539913106628796),(1391,1026941122302419098),(1393,125359158419671),(1398,1612347497450889254),(1399,8670996655768945770638),(1402,515045625596326953934933082138),(1405,1765440743427858438),(1406,1116991675178483832),(1412,124806650757288),(1415,30225396254380090508771338),(1420,247604330274300416515931127814),(1422,62476251402708055010567875212901515298),(1425,1026919682631098536),(1429,963853886832238615),(1435,13208332681419566997542),(1440,94911671576630870917136428),(1441,711652309847171095),(1443,1035914785915191329),(1447,1058466873409659027),(1448,1058466322915647623),(1449,1121521665433641105),(1450,132506990280849),(1451,1085496717511073962),(1458,9187564041576710930589),(1459,1116992773615460380),(1462,10884029392041627942946),(1464,10552181672741024563231),(1468,1116992772810154000),(1469,1062978719373934731),(1471,8855419025868774957083),(1475,16616688715104353277841031299877453839),(1476,1117005969499996217),(1477,104584701383993040281280543),(1479,9150548945242827260056),(1480,1026919682966642856),(1482,708177872841491411418101317646),(1485,9150566947541339070491),(1486,3357699267020460384278),(1487,9298140900131283918875),(1489,9150666051479267893455),(1498,8043618171438351753274),(1502,139102919458976),(1506,11584825526706189361181),(1510,981871590654828571),(1512,1139531116342124698)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404126 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x28c214bc00b106d 0x2c4e942a58016 0xaee00589328563 0x213a15fc00b0729) (w 0x2c49e42cd8016 0xb46005854a859f 0x274216ac00b1191 0x2c25e42d98016)) (q (w 0x45e005811685c7 0x2c8a17ac00b0a59 0x2c49c42fb8016 0xc260058a3485ff) (w 0x19da187c00b10cd 0x2c0ba43118016 0x896005822482eb 0x2e420dfc00b037d))) (q (q (w 0x2c5a943158016 0xd2600584088653 0xf321a6c00b15bd 0x2c1dc43518016) (w 0xd5e005845486a7 0x1a3a135c00b04d5 0x2c57743598016 0xdee005851886eb)) (q (w 0x1d2a1c5c00b0c75 0x2c06943958016 0x136005804c81a7 0x8321a1c00b0685) (w 0x2c185420d8016 0xe5e005869a8617 0xc1a03bc00b00ed 0x2c14043078016)))) (q (q (q (w 0xd1600583448503 0x13a1dcc00b16c9 0x2c571404f8016 0xb2c3fc83688017) (w 0x2a6a1dec13d0186 0x5e430e822f008e 0xf162e083d2808f 0x2872023c0470e15)) (q (w 0xf2e13d84bf0682 0x20c0f882730689 0x243a1e6c2490572 0x19e03382c10586) (w 0x13c411d8a851499 0x19e033877a8583 0x1d32161c81507b5 0x682033c067053e))) (q (q (w 0x9e45e243af875e 0x5fe0bf885087a3 0x1d3403382a30ec9 0xbb41f481d480cf) (w 0x17c076812683ab 0xf5e249812481db 0x9be3d0826f0d69 0xf7e0fd81430609)) (q (w 0xf8609387f90571 0x28dc197802116a1 0xec61d881448043 0x41e212809d020d) (w 0xf8e11481330295 0xb5c1768413005d 0x51e0a3850287d7 0x1dd43f585bd0f15))))) (q (q (q (q (w 0x2a414b43ed8fda 0xe9625283a487fb 0x1cd21ffc7031495 0x10260ae8163166e) (w 0x27da1bdc3ff06f5 0x21d409243ff80ce 0xfe45d141258472 0x105613180848827)) (q (w 0x40638b82630201 0xb2c3da83f90b49 0x204c2ce85f10c66 0x1b6c34583d10bd2) (w 0x3f438b80d90202 0x1e2c10a80f70df2 0x19a207ec7750206 0x8440e2819b170e))) (q (q (w 0x130c20a827d0b3a 0x1cf40bc8191095a 0x1be43c587170fa2 0x40e033868b04c6) (w 0x3f213ec3070d71 0x4ec13e40fd8546 0x4e637c87170272 0xa5207ec0fd0159)) (q (w 0x7343f640cb8196 0x1be409c83388277 0x26e04d829484fb 0x3f404f80050012) (w 0xd6c0c48590852b 0x19c06189d5047a 0x10f413e871686b7 0x1c5c06184230f16)))) (q (q (q (w 0x4ec3da85d90eea 0x3f410580ad054e 0xde204fc295013e 0xac166813916e2) (w 0x17da015c59d0e2e 0x1ed43ba87170186 0x4ec16b802a8277 0xae3ba87b5122a)) (q (w 0x187401583a11561 0xa843da87750e2e 0x40e55a81028057 0xa9209dc4970fbd) (w 0xc3409d420b8836 0x8f41bc846f030a 0x19942cc82d70a5e 0x30c06683c701f6))) (q (q (w 0x1c5c1db87b50742 0xdd423887e5054e 0xc940a2806301fa 0xa7c3c5413b876a) (w 0xa8c3ba827d842a 0x82c21280570276 0x109214ac0fd00ae 0x9f407e820b0276)) (q (w 0x1c7c1aa406380c6 0x30c0318069052a 0xa9c38b82a30eea 0x18e05683b70f6a) (w 0x108a09dc5e50199 0xca438f420b8482 0x166411e801906aa 0x90c2c783cf078e)))))) (q (q (q (q (q (w 0x1f4439e85a5048a 0x19c3c58717045e 0x1f940d782150a86 0x99c132878b124a) (w 0x20410a80a90276 0x18c5e887ed04f6 0xd9a09dc78b01fa 0x90612380b10282)) (q (w 0x4ec05080a30db6 0x27c04087170f16 0x3f40318bd10fda 0x28604580810206) (w 0x28605085d90ee9 0xa74015413b853e 0x1c5a015c1790142 0x1dd413982a1095e))) (q (q (w 0x5ec36d836d0be2 0x3f40508945053a 0x9c213ec02b00c6 0x69c0d6827d0136) (w 0xac0ca87df08de 0xa7421383130276 0x24943f284710142 0x3f4004800500c6)) (q (w 0xae016809e800b 0x1092031c46f0fc9 0x4440ef804f069e 0x28c0aa843d0226) (w 0x16cc2f283d0809f 0x1c5c37c813906d2 0xb43c580fd009e 0x1ae402e839a809f)))) (q (q (q (w 0x8543d2834d02ae 0x2ad4080409b8eea 0x30c02786db0136 0x3f42ec8775042a) (w 0x1c5c016878b000a 0x2406540058f6a 0x13e00283b701fa 0x92c3f583f50415)) (q (w 0x2c426b836b0df2 0x5e42ce87170db6 0x40a04dc775042a 0x13c04d80c90146) (w 0xb43c580fd0116 0x20400283b70056 0xae2d08502800b 0x13e1ca8403061d))) (q (q (w 0x187419a840d0bb5 0x1f7c2f681790c22 0x91c0a3408b8f4a 0x13e0aa804e8137) (w 0xfcc3da80c30169 0x20438b80050f86 0x1e9204fc5d90eea 0xc242358385099e)) (q (w 0x1dd40d1813f0342 0x27c36d86b90bb2 0x1faa050c0810e2e 0x11443f6805505c6) (w 0x27c36d85d90eea 0x1f0c05087b5074e 0x29402940a3800a 0x283c1c2819301b2))))) (q (q (q (q (w 0x187c3d2882108d6 0x28c4518a9b00ba 0x1ae409f80a10f6a 0x1b6c00287c30012) (w 0x20438b809f0346 0x2d2004c5d90eea 0x1dd404087170346 0x143e1809f0bb2)) (q (w 0x14c09987b480a7 0x85409240098012 0xb4029c78b065a 0x2409b86db048e) (w 0x17643ba809f0346 0x2600280810e2e 0x17ec41085a901a9 0x2a6c451861f00b2))) (q (q (w 0x2dfc0c8409f80ce 0x1404087170012 0x1604080090d16 0x30c0d183f30f69) (w 0x160408717000a 0x1642000c0670001 0x19c2c9400980ce 0x28e03386068143)) (q (w 0x162a052c0670b0d 0x19c58e40c980ce 0x35603384b08197 0x3ca07ec067079d) (w 0x19c4d240f380ce 0x40e033853c8203 0x47a088c067040d 0x19c109411380ce)))) (q (q (q (w 0x4e6033823e823f 0x25209dc0670601 0x19c28f409580ce 0x16e033805a828f) (w 0x1ca0cac0670869 0x19c191407380ce 0x77e12d892880cf 0xaf206fc11901bd)) (q (w 0xee403b400b8016 0x27e09f809e840f 0x130a09fc6b300e1 0x484024420b81ba) (w 0xad40fd8b788427 0x1aac2fd823f84b2 0xbfc4b6819284b7 0xcc403683770fee))) (q (q (w 0x30c32c863280db 0x8de24d82368327 0x1dcc3c485bd0fcd 0x1b405642718fd2) (w 0x1b45a784d880db 0x27604e806d02d6 0x1d143ec81110fd1 0x78c0a086de84fb)) (q (w 0xb0c57642958e36 0x5e42938736853b 0x92c05b850f06d6 0x92453e834a853f) (w 0xa3c02f83fe8543 0x1d143ec833d06aa 0x3043d483ab0746 0x101436f814103b2))))))) (q (q (q (q (q (q (w 0xa3e0a880d28183 0xfc16e88bb0201 0xa9e18e8a90854b 0x9d42c780d50af9) (w 0xaf639e87d10f16 0x99e132803704cd 0x1c7c0a082d90db5 0x642161c7170d16)) (q (w 0xf4a119c4ad0466 0x199c0e442cd8bc6 0xc142378277102a 0x106412c83db078e) (w 0x1cf43e887e509c6 0x91c05880528603 0x2a414b89288613 0x85402985ab052f))) (q (q (w 0x13ba186c32d0f16 0xdc4089430f8066 0x119c2f885df0362 0xc761b686ab066e) (w 0x1cf43e887df0602 0xc7408f43238fca 0x1f4419184130f4a 0xc7623887e50e7a)) (q (w 0x1f0c18e82770109 0x14c05f83090db6 0x85419685ab1252 0x16406a40538f16) (w 0x23400980f2863b 0x163a009c03101ae 0x1b3c0bc408d814a 0x6ec5bd40d785ba)))) (q (q (q (w 0x6ee0ed877481e7 0x4920edc48b0a55 0x92e10a824b0162 0xc8e44588330105) (w 0x150412682270569 0x31e06480c6844f 0x9d413b819703f9 0xcc604184e3105e)) (q (w 0xcd604083f307c5 0x3de1db80f70841 0xcf6114830700e1 0x4821a6c2570e35) (w 0x4f4383434f979a 0x1bc3f743718dd2 0x16002862e80df 0xab609082ad0a85))) (q (q (w 0xdd65bc81430b35 0x117a15dc2bb07cd 0x69a00dc0190036 0x2b201bc0370072) (w 0x9ec2914039831e 0xdde54d87c4831f 0x4e319801314fd 0x166430c82a105dd)) (q (w 0xdc09342a19002 0x63400485ca85df 0x8541d38780870b 0xd0615583408737) (w 0xa841bb43b591f2 0xf343e343778c32 0xddc3e285f50b7a 0x77e0ef80c3173a))))) (q (q (q (q (w 0x6921bbca4b157d 0xe0624e8381101a 0x47a1dbc0c310fd 0x11821dcc0c3076a) (w 0x6ec34643cf8a62 0x1e020ddc0cd0cca 0x1c343e386af00ea 0xdb42f883ca80eb)) (q (w 0x1daa1e5c0cd0bca 0xef21edc77302d2 0x1dac37787c50492 0xf8e5b68064877b) (w 0xf9e1e682a30ec5 0x1aa4099c1331251 0x5d40d184cf1536 0x68c08b86a887eb))) (q (q (w 0xfd406f865b0d22 0x1d8c27181f1037e 0x5e430e859d0546 0xd820dfc0ad0f1a) (w 0xffe3c683f58b0a 0xffc0ba85d3143d 0x33444081bf0f1e 0x2240d141bf8f1a)) (q (w 0x100e3bb816707ff 0x13c4087820316a9 0x5d43784203879a 0x8540d183d10662) (w 0x141410187530092 0x2b4151805d06be 0x177c05682a30806 0x1aac2f885e50c96)))) (q (q (q (w 0xdb42768467019a 0x222a101c1bf06be 0xcc63bb87ef04f6 0x8440cd876d0c2d) (w 0x9641a78511010a 0x3342f285d303a6 0x1240ba81a28807 0xf6c12980c6881b)) (q (w 0x58410c84c50ef2 0x74c201834f010a 0x17c276840d0ba6 0x3342f2846700c2) (w 0x2b415183310232 0x3bc10180cd0bca 0x10a45c540c7837e 0x5e423588910c3a))) (q (q (w 0x5cc09f839d019a 0x4640638137066a 0x7ac0ba8582818f 0x1dac10a824906d6) (w 0x1aac2fd87810232 0x5040ba86d082c3 0x5820dfc11901f2 0x31e06387c50bb2)) (q (w 0x19720b0c27b0645 0x74e2f886a90b62 0x8ea0f5c05707f9 0x2243544203825a) (w 0x2984167817e8663 0x6c4089417f8582 0x69405f8277032e 0x119c19184e3066e)))))) (q (q (q (q (q (w 0x1e8c3b38b8909da 0x1ca43be85970f4e 0x1aac2ef81190f3a 0xfac09689e68363) (w 0x80c0d8838d0092 0x1ea2096c0c70bb2 0x1df43d387670b7a 0xbe41b0878e8363)) (q (w 0x7ac23342c18f1a 0x1220f5c2c109da 0x7ac49483a71562 0x1aac30e85fb0362) (w 0x31c09685d902f2 0x6c657a8378825b 0xf5a0f5c057052d 0x77a14bc0df0ba6))) (q (q (w 0x1e04063879b02fe 0x5fe09685d90ed6 0x2a6453281850701 0x5d411886d0830b) (w 0xef44ea8861071a 0x5fc23881851252 0x1f1412480c70f36 0x1e042ec876b042a)) (q (w 0x259c3e3417f825a 0x1dac124878102fe 0x4b609687c50bb2 0x464248817502c9) (w 0x1b2421481dc82cb 0x4dc0a0822508d6 0xe440df833502e6 0x31c0b28119027e)))) (q (q (q (w 0x31e09685d90092 0xcc0fc80d50b1d 0x119c276827704ea 0x85425683dd023e) (w 0x1f543a087770fd6 0x7e4089412d81de 0x6160ab831082ff 0x541818411028d)) (q (w 0x1f432e871d05ee 0x195c02e81fb0706 0x196a00ac0e906da 0x2240d18a9b0266) (w 0x187435482c100fb 0x1e2c0bc83df0b3a 0x1fb2074c76305f2 0x58402986db06a6))) (q (q (w 0x3bc3ba85a50612 0x14e06385d901d2 0x1ac4271827702fd 0x4ce087825b0d46) (w 0x51e04481a30091 0x1d143ec817f09c5 0x84c13b827b0ef2 0x17c0308133028e)) (q (w 0x14c259846709da 0x176407480ef025a 0xfcc4944053818e 0x92c2d586cd025b) (w 0x1e9c3b38b89042a 0x176407480ef00a6 0x2243574053818e 0x23e41ef87c70b06))))) (q (q (q (q (w 0x17643b582490b7a 0x1f0c35585fb0bbe 0x31c02987810f8a 0x3a60ab89c880a7) (w 0x61437d413388a2 0x15c23341478d76 0x1dd43c585a5061a 0x5862ec8053018e)) (q (w 0x2084415831d0ffd 0x8542c785af0cd6 0x4940f583e082ff 0x9d40bf82450b56) (w 0x121c0fd82cd04ee 0xeba092c21501de 0x10a4074417f85da 0x30c0c986a501be))) (q (q (w 0xc4c16b8929074e 0x1a44b5837903aa 0x2b41ef86a9071e 0x17640b0876305f2) (w 0x2a3402440e980a6 0x208402b81d51252 0x14c07486ab08ce 0xf7c3e140e98bb2)) (q (w 0x1f1c1fb86d082c3 0xef41b3836502ae 0x20b449487ab05ae 0x584357806903aa) (w 0x1f143b58249015a 0xd7c2ec80e90f02 0xab2029c0c700a6 0xb7c54e40c78186)))) (q (q (q (w 0xc6c0c186350012 0x189c0b482db02e2 0x5e43c788210c3a 0x1aa436480890d56) (w 0xe9c392877d0f1a 0x1a2416c86d081d3 0x3bc156416181f2 0x30c0a0814301d2)) (q (w 0x150a074c33502e6 0x3a43c087c50492 0x121c2ec80490186 0x3a6029833502e6) (w 0x5c635482250d91 0x60e35482d90d91 0x56c47c88db0afd 0x5cc09b814b06ea))) (q (q (w 0x64e0248215066a 0x64c1c780690361 0x1d0c0c180ef015a 0xe9c2ec80490186) (w 0x4f40a181730232 0xd7c02983350282 0x14c0a0816101d2 0xf2415840538232)) (q (w 0xd140de81450686 0x35402d4069896e 0x6d400485d081d3 0x5861e587a8828b) (w 0x292c102854d0e4d 0x13c409789a70302 0x60e1008afc8303 0xd042d782750109)))))))) (q (q (q (q (q (q (q (w 0x7d40fc859f0cca 0x85408f86ab019a 0x1f543a087770fd6 0x1ddc1e587ee8327) (w 0x7e41f141b18faa 0x44a0dac27704ea 0x7d40fc805f00c2 0xd9a0eac11f06aa)) (q (w 0x30c15041dd8186 0x174c268878e83bf 0x7ae214843d0876 0x18345ab81e50a39) (w 0xfa40e183590342 0x59c19041c38552 0x10ec0dc86fb0fde 0xc8a0b3c2ff087a))) (q (q (w 0x1e3c3bc86fd01ba 0xf4c2f9888111ae 0x12d42e982d103e2 0xbfc21b843d0876) (w 0x292c0c141e58852 0x5d437d412f825e 0x1fbc12083390dba 0x8540568167025e)) (q (w 0x24a43c687770186 0x1542da8406825f 0x4140ba86c903be 0x6040e940558f1e) (w 0xbe40618055079a 0x794494877d0ec6 0x4642ec81c3025e 0x77437e405580a6)))) (q (q (q (w 0x1220b3c6e716ce 0x174c0b380dd0646 0x1b9459583d48303 0xe5c0c081750092) (w 0x70c494812f00aa 0x1562ec811900a6 0x1e340c9855f0361 0x2c160412f8f4e)) (q (w 0x1b92005c5d900a6 0x9e412d8085022e 0x1a7a0c0c6e70eea 0xfcc0d141838112) (w 0x2c02482490a86 0x13142ec8055025e 0x85c080400b890e 0xd541b581090203))) (q (q (w 0x7ac00381050322 0x1df43b182f90186 0x48a0c9c40b0e4a 0x24a40c980490186) (w 0x154243812f0016 0x2e02984c50bb2 0x2c0bf86210615 0x1ab409f400b80a6)) (q (w 0x1b2202ac1370232 0x8440654123822e 0x45e21e81168197 0x1241ba85430d51) (w 0x4bc0a08122825f 0xcd40b980490186 0x14c19e843d0bb2 0x48e08c800b0286))))) (q (q (q (q (w 0x48c08b86e50a85 0x176402480c3025e 0x46419e814302e6 0x2e029800b066a) (w 0x1ddc37d821507a1 0xec44c741178f1a 0x48e23882eb096e 0x9920bfc1b50105)) (q (w 0x75c2544193835e 0x5ee33082ed02f6 0x37413c82330595 0x4a20d8c36d0be2) (w 0x27ac5de40bf817e 0x4a621d804506a2 0x1540dac9f305fd 0x14c21d81b48387))) (q (q (w 0x48c2aa41b58016 0x6d40058053096e 0xc1c0d8810e8247 0xbe43728b670cd2) (w 0x14c0bc80850b3a 0x48c2e9810f8bb2 0x1c94080877c8247 0x150c1b583550322)) (q (w 0x1b940d181018212 0x48c0248175036b 0x48e2ec80530816 0x45c0e9c2f9000d) (w 0x10ec2ec86ab0b3e 0xffc34f41d780a6 0x4c437186f103aa 0x75c33c82790302)))) (q (q (q (w 0x9cc131857309b6 0x48c1b68657021e 0x43e029843b0bb2 0x43c02481550369) (w 0x1764029840b0252 0x13f43bc410f8016 0x6062e981170106 0x4b6061812d0345)) (q (w 0x12403782490202 0x43c1f682710302 0xdb435585f10b3e 0x2c029840b0246) (w 0x23c08841018bb2 0xda43b68721043a 0x66c06e81b107a2 0x174c042825916ce))) (q (q (w 0x1aac2cf81790b3a 0x48e003878c821f 0x8541ae8827156d 0x24a437281a30246) (w 0x12dc0d0804903c6 0x14c21d8101071a 0x74c3c641238bb2 0x6062ec80530876)) (q (w 0xf54372804f16cd 0x60402480c30362 0x11c40918ba31252 0x48e00585d90202) (w 0x16d436485a90025 0x77c06181750cfe 0x24a42e9828b0696 0x1e3c0bd8aa50a66)))))) (q (q (q (q (q (w 0x102c392878d05f2 0x2c024838d08e2 0x176408080530246 0x8e443282b48027) (w 0x26aa0bdc6e50346 0xdcc0b382d701ba 0x78c1f983251252 0x8541c685d302f6)) (q (w 0x14c09180490026 0x1b7a0b3c5d90202 0xd9c43087ef0462 0x5d437281a30472) (w 0x124009821502ce 0x17640918101071a 0x59e2ec80488027 0x5ee09185d90581))) (q (q (w 0x1be2d2824900dd 0x59c061817b07aa 0x11c40098ba31252 0x2c09181010bb2) (w 0x150c18386c88027 0x4a4024806f025e 0x4640a18141026e 0x12419a81730186)) (q (w 0x4dc09481c30bb2 0x4e029800b0026 0x4dc02789c90295 0x1be13c820a80a7) (w 0x36406e84470849 0x48e2ec87768203 0x5fa097c2a30eed 0x1dc410a84e30492)))) (q (q (q (w 0x17c43ef87c90e6a 0x5ee1e3859906da 0x163a097c3cb025d 0x14cc231417f81fa) (w 0x6bc27284ca8303 0x132c4fc81a6836b 0x194c33885a704ba 0x199c13a82770b2a)) (q (w 0x7343e241c3878e 0x84408880d901de 0x118429583a10432 0xf1c33387410faa) (w 0x6bc0e784ca83a7 0x67c0cb829c835f 0x11bc04283050386 0x45c0ba86e4833f))) (q (q (w 0x167c325819f0bb2 0x80c3f386ab019a 0x1f843a087d50a0a 0x45e3f7878d0026) (w 0x1aec49480b300b5 0x163c0ab81a10dba 0xdf4251846b06fe 0x136c27a83d907ca)) (q (w 0xaac37d84510ae6 0x9cc13c827504ee 0x2ce3c687410faa 0x2cc12c83410245) (w 0xdb432b878d0faa 0x1aac2cf81790b3a 0x9cc0a340b3898a 0x2cc04283df0a06))))) (q (q (q (q (w 0x2ce1b685f10f1a 0x69c00b80350011 0x97c12e8191024e 0x5bc33885a70432) (w 0x167413a82770b2a 0xd61e3866702f2 0x26418981010f89 0x149c1e1811104c2)) (q (w 0x1b742d382270432 0x1aec30480890ce2 0x9640e981fb0446 0x1d043ea848f006a) (w 0x189c1b685f10fde 0xf1c333867b02f2 0x7e401a409988de 0x11bc04c8085060a))) (q (q (w 0x33432580b30fce 0x1e343f781170fd6 0x4c3ea87410fc2 0xdb42f883e68133) (w 0x1bd40ba86d68167 0x45e53082c68203 0x36434b806900a1 0x13c412c84c303e2)) (q (w 0x45c1398909035a 0x4c23989df0166 0x2402c812680a3 0x16c05780ab012a) (w 0x16e0b7858f03fa 0xc1402d84a709cd 0x9dc0ba86df04a6 0x1e3c28285d304ea)))) (q (q (q (w 0xdb42f887450fb2 0x185a034c1790b3a 0x1bf422c806f0066 0x94c12886df02ea) (w 0x1a40428259049e 0x1e3c08c81790b3a 0x68c47c40958fb2 0x14404a87e28157)) (q (w 0x14604c8013098a 0x17426084b703c5 0xb240f1405d82ea 0x1743be8095871a) (w 0x5e42ce80890d52 0x2acc02181c0815f 0x11a40fe84cf03de 0xa8c3b181870346))) (q (q (w 0x141408c86e90506 0x19ec0bc859d0d56 0x1b243928783078e 0x10e2c283050396) (w 0x68c146821f06d5 0x4241518763030e 0xf1c33d88bd0086 0x1a543c387250f06)) (q (w 0x2bc2c283050396 0x176417c4043815a 0x14404c8043010a 0xa8c36340438026) (w 0x17404a86ea815f 0x1760ba80890d3e 0x4c0bc859d015e 0x9e41248253015a))))))) (q (q (q (q (q (q (w 0x2ac1518048812b 0x167402e83c70b32 0x9e404a80ad02f2 0x10e02180130132) (w 0x10c02ec08302cd 0x10e04c836d0be2 0x9f204ac3a10399 0x1bf406e83d10432)) (q (w 0x94c12886df02ea 0x167c0348085049e 0x10c3c787e30d56 0x10e04c801300a2) (w 0x2b2c20781d10589 0x127c12782510556 0xdb432b851500a3 0x10c3c587250f06))) (q (q (w 0x131400987870132 0x16140fd833080d3 0x2c62057c08504b2 0x9441558acb09c2) (w 0xdb432b8249049e 0x2ce05787250f06 0x17243c0807d0315 0x14dc35485bb12fa)) (q (w 0xf7c0fa81f90a62 0x7c059830509aa 0x1e2434a853f0666 0x1e2c057827300d2) (w 0x2643c187250f0e 0x16741b686750086 0xf1c33d81790c3a 0x14436b40698026)))) (q (q (q (w 0x94c36d86d30d86 0x1b9a03ec4c506a6 0x114400340af8bb2 0x166405580af000f) (w 0x60a057c279078e 0x1c059c26307be 0x195c13c807d015e 0xc3c334400786da)) (q (w 0x1f60bc859d00de 0x293423584db0269 0x1f4349845102ae 0x127c0fd81f50d3a) (w 0x195c36d86d30dae 0x944129824f06da 0x5c10c814480fb 0xf440af81c50066))) (q (q (w 0x167403783690cd2 0x1be355859f02f2 0x21412c835300f9 0x10c04c84c5000e) (w 0x118a003c0690026 0x114426d85750a62 0x1b6c36b86931596 0x2be00f8afa80fb)) (q (w 0x11bc29f85bb138e 0x22c437b86e30de2 0x9241e3867b04c6 0x3bc137410984a2) (w 0x45e3df8089009e 0x1f0c027808b0535 0x127c207408b865a 0xfcc49481170116))))) (q (q (q (q (w 0x5541bf812906fa 0x94c155807d0212 0x5e42ce836d0cae 0x9dc13a827904e6) (w 0x16ec057848c80fb 0x127c0fc853f08de 0x22c437b86e30de2 0x55c02640af84c6)) (q (w 0x1ae40fb805a809b 0x1cf43e886db009a 0x145402686b48213 0x2ac057810907be) (w 0x5e42ce836d0be2 0x9cc1e3867b0b32 0xc1413b827504f2 0x22c49440ab80fa))) (q (q (w 0xdf408b83f30a2a 0x2cc0aa837f0252 0x167413c807d0156 0x1a4003805d02f2) (w 0xdb42f880430132 0x14401240078026 0x1f643f1836d0cae 0x14626287ed0e8a)) (q (w 0x14404185d90ef1 0x4c1b685f10132 0x2c62028c043000e 0x1d143ec824904a2) (w 0x1e3c13b8275003e 0x11bc4e3853f004a 0xf1c33d87e30fd2 0x7d458c40258fda)))) (q (q (q (w 0x964041824f04a2 0x271c00f8025010a 0x1443f4846f0a7e 0x1f8c3ec87450fda) (w 0xf1c2f8867b000e 0x10c04c801306da 0x9a40e2805a800f 0x167c0bc859d01de)) (q (w 0x10640cd827b0d56 0xdb42f88475097e 0x1aec0f9805a803f 0x7c3e2843d0f22) (w 0x1bec0ba86dd08ea 0x106425f819b00de 0x14143ea87410f1a 0x5e42ce836d0be2))) (q (q (w 0x961fa8006803f 0xfbc12884330565 0x1ba4042825909a2 0x1c9401281750ba6) (w 0x14cc34285050abe 0x17c4262801f1086 0x1fca012c00706da 0x40428d84eb093a)) (q (w 0x94c26d81cf068e 0xfbc0f8819b00de 0x9ec20c84bf09a2 0x7c2998843004a) (w 0xf1c2f886850cf6 0x1414003801306da 0x93402d401f898a 0x7a412a40258336)))))) (q (q (q (q (q (w 0x43c37d822f01ba 0x6bc01286dd02ea 0x16742f8859f0c96 0x1aac06680850336) (w 0x10640bc836d08de 0x1f843c687e704f6 0x157c00987d50e82 0x9600f8505000e)) (q (w 0x17541f784e50b7d 0x9440ba821b0ba6 0x1e0c2af85850492 0x14ac04b83610e4a) (w 0x17c434286671086 0x1a541b683c708c2 0x28a021c5330f12 0x165449483a5007a))) (q (q (w 0x1b0c36b802308de 0xf61b686750db2 0x43a028c73909d5 0xf402881750bb2) (w 0xfbc23d8347039e 0x1a140cd824f04a6 0xdb420c808509a2 0x9ec29985050abe)) (q (w 0x4c00f80250086 0x1314097401f800e 0x963c680ad0faa 0x28c25082fd0919) (w 0x6a41d4833f0a72 0x1f9c26e846f019e 0x2054326819b004a 0x13fc20c8085118e)))) (q (q (q (w 0x1f843c687eb04f6 0x1e2a012c7d50e82 0x14cc3c3803d88c6 0x21412481668087) (w 0x94021802504f6 0x1e0038013003e 0x12b404782110221 0x30c1ea401f8322)) (q (w 0x16406a807e804b 0x10e0c886ab07be 0x14636b80890d69 0x1cd43b880b10086) (w 0x167409381910f92 0x11ec1f7404382f2 0x107c2cb405b88fa 0x18740b981190236))) (q (q (w 0x1e9a02ec33502f2 0x5cc3f087c508ca 0xb645a34069866a 0x4f414986f500df) (w 0x4c003807d8232 0x2240c087c680ff 0x6fc34486d10f86 0x5cc03f84650117)) (q (w 0x46403483350282 0xe22047c013000e 0x23d4215849f0196 0xa6c3d289210f52) (w 0x1ca40b28089074e 0x4543be879b0f42 0x174034808f0922 0x199c1b6867502e6))))) (q (q (q (q (w 0x1c19a8119078e 0x50c0b8405d8026 0x6045cf40698282 0x1a2436887c30112) (w 0x2e6c03480ef037e 0x4c08c81411012 0x1cca034c05d000e 0x23e08c831f009e)) (q (w 0xe5408c805301fd 0x5cc14d8429026e 0x23c03e808b066a 0x504009805d00d2) (w 0x2b2a02ec0070232 0x201c28a8561055e 0x1b24044878e80d3 0xabc207407d8d52))) (q (q (w 0x1144235837d0a2a 0x40a045c49f026e 0x19d432b827f00d2 0xc4c2a9406986da) (w 0x1fba047c11d01ae 0x25e09b873305aa 0x11419e808b0585 0xa52028c13700a2)) (q (w 0xb0c1d987e90ab2 0x1ea412b80d3087a 0x25c02887e30dbe 0x50c0b981370232) (w 0xdb432b805d0282 0x1c19a83c70cf6 0x1924211408b8026 0xcd40b980d90236)))) (q (q (q (w 0x4e40d480668133 0x17c05083a30a4e 0x1674095854705d2 0x23c0bc861d1176) (w 0xb743f58099095a 0x1e9c13d843d01a6 0x1f843c6831f0e66 0x4dc08c87d50e82)) (q (w 0x187402e840b02e6 0x4c003833502f2 0x1bc149405f8116 0x1a41614067867a) (w 0x102401e827b00b6 0x19ec1b6868502e6 0x10f402a8335078e 0x1740038119067a))) (q (q (w 0x17c04585330026 0x118c3d2403d80fe 0x154299807f007a 0x1c08c833d087a) (w 0xf602f808b00ba 0x14435e82d90dbd 0xcf41b68657012e 0x1ccc31081e280a3)) (q (w 0x1ec35b405b866a 0x14cc4e4871f0d52 0x1442af887100b6 0x10f419a813708e6) (w 0x10f402a803d067a 0x50c0098119067a 0x1e02e80070282 0xf612281f90571))))))))) (q (q (q (q (q (q (q (q (w 0x722028c061017d 0x156237819f035e 0x16e3e683cb0fd1 0x15b202ac0550601) (w 0x14c41d08917145e 0x1d1202ec52b0a5e 0x57c0b187390a2e 0x90c0e2817e80bf)) (q (w 0x12fc22b8121048a 0x1f443f6811f04f6 0x1441b685f10e7a 0x18610a81790b3a) (w 0x1a60cc815d0709 0x8f2037c3490d51 0x85447c80e700d2 0x1ee217845a80d3))) (q (q (w 0x1bba03fc29f0d91 0x71c0a2408b809e 0xcdc05c815f0066 0xaea00bc0170242) (w 0x1df2047c52905ae 0xfe3c38781007e 0x76c1dd406b80d6 0x25e10a8533034a)) (q (w 0x1c4c39588ed13c1 0xe4c26640998e0e 0xb9a050ca610476 0x81c03b820d1592) (w 0x1fe03f878c8147 0x25ac05640ab9252 0x2c60f380ac815f 0x2b2059c1ef0159)))) (q (q (q (w 0x6e405640b98bc2 0x32e0db80ac817f 0x2b2067c2bd0159 0x80405640d381e6) (w 0x35e19a8172815b 0x1c6a06ec5150e2d 0x13c405040e786c2 0x28638985150e2e)) (q (w 0x199433a85df012d 0x1c6c066836d0d56 0x8bc2cd87130142 0x25e04080070e0e) (w 0x2863c7853309a9 0x25e04b80070339 0x3ce23e84770a55 0x11cc04b89a303b1))) (q (q (w 0x4061f8809681ff 0x1ac07d80d90129 0x1aac41080c30c66 0x2563c3877d05ba) (w 0x25407dc0810e0d 0x8bc080802f01fe 0x6cc0448b4281ff 0x1aac2ef802511f2)) (q (w 0x640ae817e804b 0x22653f83b70c66 0x224081c4050d81 0x90c1a0825904ee) (w 0x177c4108025048e 0x85407986ab0b3e 0x9412283c70cce 0xbc07f8081004b))))) (q (q (q (q (w 0x25c262822f0202 0x40627a81d881ff 0x7640a589fb0451 0x43e0408109880a) (w 0x27207fc09701fe 0x861978021088a 0x1aa4364824707bd 0x196c04ec329009e)) (q (w 0x1e041f8802f0186 0x1674239822f0042 0x1e3c04b878b0676 0x564354411181fe) (w 0x148c12c86c903f6 0xada053c0a70ba6 0x294145817d0852 0xc415280d901b6))) (q (q (w 0x30c53f863300d6 0x14405383f1005e 0x17c434281110efa 0xcec1b6859d0c3a) (w 0x1e1c3c7878b0e0e 0x3fc11787250f06 0x5c0c840a5812e 0xf2c38d8b95173e)) (q (w 0xf1c410866701e6 0x8400bc2150d56 0x29423980ff098a 0x1ea409681d48043) (w 0xf2c38d87450fda 0x841e3866701e6 0x3fc26280a5042a 0x50c03740218102)))) (q (q (q (w 0x31a037c70706e2 0x29606b871b173e 0xd3c029c2e300a5 0x31e03780a504f6) (w 0x25c029c0530e7d 0x29a40ec40db8042 0x6aa08ac3350223 0x45e1a482f5073e)) (q (w 0x9ec22b834f035a 0x85406d8115014a 0x25c23980ff00de 0x860408021026e) (w 0x36e0a7829105e9 0x3fe12384050d91 0x3a08dc4050dad 0x2c428e411d880a))) (q (q (w 0x2c62798387064e 0x48e546884705c1 0x25c01080b103b1 0x9cc2a28ad28163) (w 0x6f41328687062a 0x13c44848209035a 0x19f4556412b94b6 0x13c441d82090626)) (q (w 0x3cc0b0412d94b6 0x4be10a83c70cce 0x2de12380b706cd 0x1b7c12382e5095d) (w 0x4d61b685f10e36 0x31407880010b59 0xdac2568267017a 0xdea000c6ab0b3e)))))) (q (q (q (q (q (w 0x4b41bd40f18256 0xc1c29186c88257 0x19740ca86a90516 0x208406180511176) (w 0x1c940bc861d0d56 0x174c291412d8816 0x5440a786c90283 0x1e3c106812d0e0e)) (q (w 0xfc06180fa828b 0xbc16e812b028a 0x8bc3c3877d07e2 0x184423980b10042) (w 0xfe04b81790c3a 0x1aac2cf85df0771 0xf1c333821501e6 0x53c0a086de8257))) (q (q (w 0x104090414182a2 0x50410682070ba6 0xfc4017812b0e36 0x3c41e5812f0e8a) (w 0x199c01f821501e6 0x131435583c70b3e 0x8423980b1012e 0x30c19c403f845e)) (q (w 0x25c040806e8083 0x2041a740f1807e 0x8341bd80f10ba6 0xfc09b80b108e6) (w 0x4dc10380970042 0x860108097007e 0x9e438d81850dc1 0x12ec0d983cb04e6)))) (q (q (q (w 0x1c642ae87070e1e 0x8400584c5045e 0x5741f1403f8102 0x69413b8275032e) (w 0x1aac2ef8085060a 0x8541e3866701e6 0x16ec13b8266812f 0x5dc0c685c90192)) (q (w 0x31405e84ab0a6e 0x139c1b785e50bbe 0x85406686ab06d6 0xfc06b84870163) (w 0x1c5c11787190aba 0x2c38786ff0e0e 0x2c406b403f8042 0x1c3c37f822f0aba))) (q (q (w 0x20401f40b18e0e 0x2f64b3871a807f 0xa422880ad06ed 0x2d02056c719017a) (w 0x172c2e8806502da 0x204c417801d0012 0x17c407180e110c2 0x9e4281802b0646)) (q (w 0x121c26280ad0dc2 0x7610a86ff0e32 0x52c1ce80bf171d 0x1c2015c335026e) (w 0x7401581750502 0x8bc38c855d0e0e 0x20401f80210016 0xe200ec22d0017))))) (q (q (q (q (w 0x232c0b58b0905e6 0x34c32f810701ee 0x7427a84430656 0x25a00ec00b0042) (w 0xe6c230402b848e 0xe61e386670a56 0x2abc32f80b905f5 0x32c0ec84f5089a)) (q (w 0x196080865e807f 0x2b7400e80f50531 0xfc0ec8a69126a 0x2c010843b00ca) (w 0x232c19581d8803b 0x76005843b003a 0x2a032c1d90015 0xe4017407187e2))) (q (q (w 0x15b4298801d08da 0xfc032844d09ea 0x1c411780210016 0x30c1d380d0803b) (w 0x76201cc71b0f8e 0x2a01fc3f10c42 0x27c364406581fe 0xa5c1a4804f0d52)) (q (w 0x1e0c39280c300ca 0xbc01f8781003a 0x3ec117800b07e2 0xc4c05786bc80cb) (w 0x1f1c38d8039024a 0x13143a287d90fda 0xfc4017801d0aa2 0x8bc010800b007e)))) (q (q (q (w 0x22c368403980ca 0x1b82020c1230082 0x1b041d3804f00f6 0xe405b80410e1a) (w 0x2c01f83f1005e 0x2040328215045e 0x1bc06d811c8073 0xe404080c68083)) (q (w 0x9ac005803f003a 0x9b201cc00b0042 0xd2417a839f0292 0x1b2418386a8807f) (w 0x174c12c852303f6 0x1df438380a7007e 0xac01140658f16 0x44401f8155090e))) (q (q (w 0x199c07983408057 0xf1c04b82590b3e 0xac2e982150d56 0x8424384c500ca) (w 0xae01c801d0016 0xada00ac0150965 0x174c5da808701aa 0x3b400a86a90692)) (q (w 0x168c34288210c22 0xdb435581790be2 0x1e3c3c0877d0e0e 0x121c39287830f16) (w 0xe400e800b0042 0xac00e84c5002e 0x2c010826b0102 0x24c1a48688802b))))))) (q (q (q (q (q (q (w 0x9ec0d6834f022e 0xf1c05284570cce 0x1bc08a8215026e 0xe400a80d70016) (w 0x2c1358081003a 0x6d42d3400b8042 0x90c336811308de 0x275407e80eb00d2)) (q (w 0x20840618a7f0c66 0x33432586ab0bbe 0xf1c333821501e6 0x3bc1fc8682802b) (w 0x11bc01a801f010a 0x199c10a80f30aa2 0x17c401e855f078e 0x3ac156401786da))) (q (q (w 0x30c1db815d06b6 0x85406b86ab0bbe 0x4ec1578000803b 0x7438b86ff04f6) (w 0x33432581b50a76 0xeac079852b001a 0xf1c333846f0a5e 0x1f82000c0d7042a)) (q (w 0x9d4046400d82f6 0x5740c4809103ea 0x69447c8305010a 0x85407986ab0bbe) (w 0x17c401e83c70cce 0x1543ef401d86da 0x334325867b0e7a 0xf1c333821501e6)))) (q (q (q (w 0xe841e78916803f 0x8621d81cd10ae 0x2a411a8057011d 0x18cc0c88127005e) (w 0x2c3558821045e 0x8406c80fb0057 0xf1c333869500ba 0x15a2010c43b0016)) (q (w 0x8bc3838007012a 0x1aa412380ba806b 0xd40a881530d92 0x1e2c00581290042) (w 0xd61428b0e8043 0x96412181f50b99 0x265c01d8035010a 0xf4010878f01ca))) (q (q (w 0x1e1c34a87890f16 0x192c1b685f10f06 0x15a2010c00b019a 0x8bc38a8007004a) (w 0x22fa012c0810016 0x1b5c3ef8043009e 0x11bc04b8713048e 0xe61178081004a)) (q (w 0x1bdc3a782d90345 0x1e8c0d8811f03aa 0x55436b403f8e2a 0x1c4c02188bf048e) (w 0x8bc01f846f012e 0xf1c333821501e6 0x1f7a021c00b02c6 0x26c37b405580c6))))) (q (q (q (q (w 0x91c36b40578db2 0x53c02b846f012e 0xe402a804302a2 0x17c4094843b00ba) (w 0x2c1e3866706da 0x1bd201cc021042a 0x91c0d886d7009e 0xba021c0970e26)) (q (w 0x1b0401180578112 0x4d40c781b50a76 0x1aac2ef8821045e 0x14ac07980cd0c96) (w 0x17610a83c70cce 0x90c1fc81f500ad 0x21411f82590c6e 0x8bc02783070ba6))) (q (q (w 0x3cc35585df1042 0xf41e38667042a 0x23b2027c36d0be2 0x13c02e4057800e) (w 0x11bc1b685f1007a 0x440bf8120809f 0x12fc0da853b0336 0x1c5c180800504f6)) (q (w 0x14ac027873d0fda 0xdb42f8804308de 0x85407980cd0c96 0x16c03683c70cce) (w 0x204010800b0072 0x7541f881ec800b 0x11bc38987a1001a 0x3cc117816300aa)))) (q (q (q (w 0x461e38667042a 0x208453f801b0029 0x9ec1e240158d56 0x101402e401b8e36) (w 0x441b685f1007a 0x1843d2404f80b6 0x14ac02b804f0e2e 0xf1c333805b0022)) (q (w 0xe401082150016 0x15a2002c081000a 0x27406f40218096 0x8bc00380210056) (w 0x1e243c383c70cce 0x3ec3c0878b0016 0x155c2ba402b800a 0xe6417b84290a12))) (q (q (w 0x14c403980370066 0x14bc29583c1075a 0x199c0bc86270c22 0x138426d81e1078e) (w 0x192c18c84c909be 0xefc09c4039819a 0xcc1cc82f105ee 0x83c2e68595006e)) (q (w 0xc6426484e10072 0x1844015877d03c2 0x33432581790c4e 0x1a543c387830e4a) (w 0xf400287810f12 0x2c1b685f10f16 0xd428686a88057 0xc4c01d877d015e)))))) (q (q (q (q (q (w 0x1e3c072899700f2 0x1e2c3c0803d0056 0x1e0c3c386950f12 0x334325836d0be2) (w 0x94015c0050016 0x1c340998624804b 0xce11780070442 0xf400a8017005d)) (q (w 0x15441b685f1045e 0x84398870d003e 0x10c01280330aa2 0x167c117855f0102) (w 0x2c1e386670d56 0x560158215000a 0x1d40d883290ddd 0x15c010870d0f86))) (q (q (w 0x199c021846f0a56 0x1410a805b078e 0xac0058015045e 0xfc3f240158102) (w 0x166c06e40178e72 0x8611780070e32 0x1cb4061840903a9 0x19ec117802f0802)) (q (w 0xf1c333821501e6 0x8bc010800c804b 0xfc4012801e8043 0x3cc00b80210aa2) (w 0x157c1e38667042a 0x2c002802b002a 0x1d3c139804c802f 0x23cc289808503fe)))) (q (q (q (w 0x2c1b685f1045e 0xfc4232802e8043 0x1e8c3ee87c10042 0x1452010c00b045e) (w 0x16fc33785a70492 0xdb42f8803d01e6 0x8541e3866708de 0x1ca2019c27704ea)) (q (w 0xd60af873103c2 0xdb42f880830339 0x3401a8033006f 0x36066864b045e) (w 0xa9c00e84050d05 0xfc401784010096 0x199c117846f0a5e 0x854066864b078e))) (q (q (w 0x25c123811a803b 0x157c010800d003a 0x2c002802b002a 0x23e2006c0170232) (w 0x92404182a7019e 0x7c02a81af030e 0x1f7c3f283010f4a 0xdb42f8855f001a)) (q (w 0xf1c33d86ab0bbe 0xac00580cd0c96 0xfc402b400d802a 0x199c00880250a56) (w 0x5402d8215078e 0xac005800d000a 0xfc41f640118102 0x1400680110376))))) (q (q (q (q (w 0x2c1b685f1045e 0x1040ad807e800b 0x1a006c0d7026e 0x854040872d0212) (w 0x4dc09480d7001a 0x3600583c70cce 0xb7402582350a51 0x1e243c0806b0efa)) (q (w 0x1cb2008c00b0f0e 0x199c06b80070102 0x5610a800b078e 0x4a40068011021e) (w 0x4dc00583c70cce 0x282006c00501ae 0x3a00bc78d05f2 0x4c435484050692))) (q (q (w 0x137400b80410efa 0x8bc3c4878b0f1e 0x2c1b686750cae 0x262007c00d000a) (w 0x2c0298017800e 0x20404c401d8102 0x341e38667000e 0xd2435b401f8016)) (q (w 0x8638a82d30286 0x4f406180010181 0x1284280402581ae 0x48449683170312) (w 0x9ec4cb845f091a 0x1c2438d89fd054e 0x1a14237852f004a 0x334325867b06da)))) (q (q (q (w 0x199c10a80f301ae 0x1c4a012c2c3078e 0x17c010802500ce 0x7400f80810586) (w 0x3400783c70cce 0x1efa00fc00b000a 0x8409e81690002 0x5406b80a50e5a)) (q (w 0x3400e82150802 0xcd400783c70cce 0x2040058005003e 0x3ac00c80688003) (w 0xedc0618a7f0c66 0x400980fa800b 0x1e02007c3f1001b 0x12e433980b5046e))) (q (q (w 0x7d4046401588e2 0x27541828217041e 0x14432e807d048e 0x18cc01880150efa) (w 0x157c00080c314fe 0x1c9435585df1042 0x17c43c5803d0f06 0x8bc017800b06da)) (q (w 0x36006800f01f6 0x8bc00980810b35 0x40a007c487012e 0x8bc1f8802f000a) (w 0x91c35585df1042 0x121c0068097001e 0x1c62006c0810002 0x4e16180130162)))))))) (q (q (q (q (q (w 0x3400084870212 0xfc4003400d8102 0x41419486a8802b 0x1e2c00380ff07be) (w 0xb5c508845c8033 0x4b406f401f86c6 0x4c43548349003e 0x29fc31980190efa)) (q (w 0x13740038015005e 0x1e243c5878f0e0e 0x340008471045e 0x1aac410836d0cae) (w 0x101401140158016 0xd3a00cc097048e 0x1b0413d82d9060e 0xbc002871b0036))) (q (q (w 0x25c00782470032 0x4243822f002a 0x20841b685f1001a 0x5604086ab0bbe) (w 0x66383806f000d 0x5400084870025 0x50c1a486bc8003 0x52a009c71b069a)) (q (w 0x11ac20283fb057e 0x4c13d892d0852 0x6400080210586 0x1a1400a8137001a) (w 0x6040800b06da 0x2972006c00701f5 0x9e421686e10a62 0x2c01b800f04e6)))) (q (q (q (w 0x3e0068215000e 0x11c2cf81750c49 0xcd4022870d0d56 0x4003800f026e) (w 0x36040800d042a 0x722007c0810455 0x167c23781c30326 0x334325867b0d56)) (q (w 0xf1c333821501e6 0xc0594015848a 0xa400580950186 0x341f8802f0d56) (w 0x4007822f0002 0xa1c3744003801a 0x1b240f9817504b2 0xc12381c900fa))) (q (q (w 0x1c943c186950f0e 0x157c00085050016 0xf1c333867b0aa2 0x114c1ab4003801a) (w 0x9cc0f886f70216 0x2141828503033e 0x4282800b012e 0xdb42f885510abe)) (q (w 0x85407980cd0c96 0x6940ae83c70cce 0xc00686ab0bbe 0x9dc1da82588037) (w 0x14044815d002a 0x177c41083b70186 0x85407986ab0b3e 0x91412183c70cce))))) (q (q (q (q (w 0x8bc1f8802f001e 0xc00d80010a0a 0xe2af800d0aa2 0x4001802703b1) (w 0x43c0064003801a 0x16417740038006 0xdaa002c6ab1042 0x62400480d5042e)) (q (w 0x5bc2c78647029a 0xad4142828913e2 0xf1c33d836d0be2 0x1d1400a87e28013) (w 0x25c3a2819e801b 0x192c1b685f1097e 0x199c10a80f3019a 0x14004400f878e))) (q (q (w 0x81c0ab86a9098e 0x428282b50ba6 0x1e0c392836d0be2 0xc3c7800b0f12) (w 0x1e1c07f80070aa2 0x1c1c003800b0d2a 0xc00b40058102 0x3a408140098016)) (q (w 0x57c0e2858f03fa 0x9ec22b841904ce 0x90c1238245001a 0x14140048551001e) (w 0x4355859f1042 0x1410a80f300b6 0x2c00183c70cce 0xa3c05540058102)))) (q (q (q (w 0x400c8011041a 0x7406b8335026e 0xc1e38667000a 0xd2410680f8801b) (w 0x4c051813f05c2 0x1aac2cf80010012 0x4dc00183c70cce 0x2040068215000a)) (q (w 0x166c0738718800b 0x2040018007045e 0x261f8810c800f 0x91c36484190dbd) (w 0x240f88305080a 0xc002800708e2 0x1da004c0010016 0x27cc00481370716))) (w 0x14001800b000e 0xb42ec80490002 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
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
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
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
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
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
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  intro h23 h32 h55 h57 h59 h61 h95 h96 h97 h108 h112
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u44 := (R u108 Z2223 108)
  have u48 := (R u112 Z2435 112)
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2404126 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1215,(R u112 (R u108 Z2266 108) 112),Z3633⟩,⟨Z393,Z1510,(R u98 (R u82 Z2583 82) 98),Z3866⟩,⟨Z660,(R u34 Z1811 34),Z2804,Z3962⟩,⟨(R u82 Z914 82),Z2017,(R u63 Z3269 63),Z4055⟩⟩,⟨⟨(R u65 Z118 65),(R u18 Z1299 18),(R Z2324 u111 111),Z3733⟩,⟨Z455,(R u127 (R u95 Z1595 95) 127),Z2653,Z3897⟩,⟨Z737,Z1874,(R Z2911 u128 128),Z3983⟩,⟨(R u18 Z985 18),Z2064,Z3341,Z4108⟩⟩,⟨⟨(R u65 Z231 65),Z1394,Z2362,Z3793⟩,⟨Z530,(R u34 (R u1 Z1668 1) 34),Z2697,Z3919⟩,⟨(R u32 Z783 32),(R u34 Z1911 34),Z2991,Z4013⟩,⟨Z1074,(R u34 Z2125 34),Z3493,Z4128⟩⟩,⟨⟨Z318,Z1464,(R u63 Z2401 63),Z3832⟩,⟨Z624,Z1765,Z2757,Z3940⟩,⟨(R u18 (R u1 Z838 1) 18),Z1959,Z3194,(R Z4033 u23 23)⟩,⟨(R u82 Z1120 82),(R u108 Z2198 108),Z3582,Z4156⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z1229 u96 96),(R u108 Z2273 108),Z3644⟩,⟨Z404,(R u32 Z1515 32),Z2597,Z3875⟩,⟨Z671,(R u98 Z1829 98),Z2875,Z3969⟩,⟨Z937,(R u112 Z2042 112),Z3318,Z4060⟩⟩,⟨⟨(R u65 Z130 65),(R u18 Z1308 18),Z2329,Z3745⟩,⟨Z512,(R (R u95 Z1600 95) u96 96),Z2664,Z3902⟩,⟨(R Z749 u31 31),Z1882,(R (R (R u57 Z2933 57) u59 59) u61 61),Z3993⟩,⟨(R u82 Z1008 82),Z2077,Z3439,Z4113⟩⟩,⟨⟨(R u65 Z238 65),(R u32 Z1401 32),(R u112 Z2367 112),Z3801⟩,⟨Z542,(R u98 Z1735 98),(R (R Z2721 u55 55) u61 61),Z3924⟩,⟨(R u32 Z791 32),(R u98 Z1932 98),(R Z3012 u121 121),(R Z4017 u23 23)⟩,⟨(R u18 Z1083 18),(R u98 Z2151 98),Z3500,Z4141⟩⟩,⟨⟨Z336,(R (R Z1471 u31 31) u61 61),(R u112 (R u108 Z2479 108) 112),Z3840⟩,⟨Z631,Z1779,Z2768,Z3945⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z1979 u55 55),(R Z3201 u61 61),Z4039⟩,⟨Z1161,(R u112 (R u108 Z2250 108) 112),Z3595,Z4161⟩⟩⟩,⟨⟨⟨Z88,(R u57 Z1242 57),Z2294,Z3686⟩,⟨(R u1 Z421 1),Z1535,(R (R Z2620 u55 55) u59 59),Z3881⟩,⟨Z719,(R u108 (R u98 Z1840 98) 108),(R Z2883 u55 55),Z3974⟩,⟨Z961,Z2047,Z3325,Z4081⟩⟩,⟨⟨(R u1 Z205 1),Z1343,Z2348,Z3765⟩,⟨Z518,(R u32 (R Z1627 u31 31) 32),Z2673,Z3910⟩,⟨Z755,Z1893,Z2965,Z3997⟩,⟨Z1043,Z2091,Z3460,Z4118⟩⟩,⟨⟨(R Z294 u66 66),(R u32 Z1412 32),(R u112 Z2371 112),Z3813⟩,⟨Z565,(R u98 Z1740 98),(R (R Z2748 u119 119) u125 125),Z3930⟩,⟨(R u112 Z810 112),(R u98 Z1942 98),Z3071,(R Z4023 u23 23)⟩,⟨(R u18 Z1094 18),(R u98 Z2160 98),Z3524,Z4145⟩⟩,⟨⟨Z345,(R Z1498 u125 125),Z2511,Z3849⟩,⟨Z640,Z1791,Z2781,Z3953⟩,⟨(R u82 Z901 82),Z1985,(R (R Z3226 u125 125) u128 128),Z4044⟩,⟨Z1182,(R u112 (R u108 Z2255 108) 112),Z3614,Z1182⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u57 Z1254 57),(R Z2302 u61 61),Z3719⟩,⟨(R u65 Z441 65),(R Z1547 u96 96),(R (R Z2645 u119 119) u123 123),Z3885⟩,⟨Z724,Z1866,(R (R Z2906 u119 119) u128 128),Z3979⟩,⟨(R u18 Z972 18),(R u112 Z2055 112),Z3333,Z4103⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z1364 u31 31) u59 59),(R u112 Z2357 112),Z3786⟩,⟨Z524,(R u32 (R Z1631 u31 31) 32),Z2681,Z3914⟩,⟨Z778,(R Z1901 u97 97),(R u57 Z2971 57),Z4007⟩,⟨Z1064,(R (R Z2114 u97 97) u121 121),Z3467,Z4123⟩⟩,⟨⟨Z302,(R Z1446 u96 96),(R u63 Z2394 63),Z3827⟩,⟨Z618,Z1751,(R (R Z2752 u119 119) u125 125),Z3935⟩,⟨(R u112 Z821 112),(R u98 Z1949 98),(R (R Z3096 u44 44) u59 59),(R Z4028 u23 23)⟩,⟨(R u82 Z1113 82),(R (R Z2191 u44 44) u59 59),Z3574,Z4151⟩⟩,⟨⟨Z361,(R u32 Z1503 32),(R u34 (R u18 Z2557 18) 34),Z3860⟩,⟨Z653,(R Z1796 u97 97),Z2793,Z3957⟩,⟨(R u82 Z907 82),(R (R Z2009 u111 111) u119 119),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4049⟩,⟨(R u32 Z1200 32),(R u108 Z2259 108),Z3618,(R u32 Z1200 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1218,(R u112 (R u108 Z2267 108) 112),Z3635⟩,⟨Z401,(R u32 Z1512 32),(R u98 (R u82 Z2586 82) 98),Z3868⟩,⟨Z663,(R u34 Z1815 34),Z2805,(R Z3963 u23 23)⟩,⟨(R u82 (R Z916 u66 66) 82),Z2021,(R u63 (R u32 Z3271 32) 63),Z4057⟩⟩,⟨⟨(R u65 Z125 65),(R u18 Z1303 18),(R (R Z2325 u111 111) u125 125),Z3735⟩,⟨Z486,(R u127 (R u95 Z1597 95) 127),Z2654,Z3898⟩,⟨(R Z745 u31 31),Z1877,(R u57 Z2920 57),Z3984⟩,⟨(R u82 Z997 82),(R u57 Z2067 57),Z3392,Z4109⟩⟩,⟨⟨(R u65 Z232 65),(R u32 Z1395 32),Z2363,Z3794⟩,⟨Z531,(R u34 (R u1 Z1669 1) 34),Z2699,Z3920⟩,⟨(R u32 Z785 32),(R u34 Z1916 34),Z3003,Z4014⟩,⟨Z1076,(R u34 Z2134 34),Z3495,Z4129⟩⟩,⟨⟨Z330,(R Z1468 u31 31),(R u63 Z2402 63),Z3833⟩,⟨Z626,Z1768,Z2761,Z3941⟩,⟨(R u18 (R u1 Z840 1) 18),Z1965,(R Z3198 u61 61),Z4034⟩,⟨(R u82 Z1121 82),(R u108 Z2200 108),Z3589,Z4157⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1235,Z2276,Z3670⟩,⟨Z406,(R u32 Z1516 32),Z2598,Z3876⟩,⟨Z695,(R u108 (R u98 Z1836 98) 108),Z2878,Z3970⟩,⟨(R Z938 u23 23),Z2043,Z3319,Z4061⟩⟩,⟨⟨Z173,(R u82 Z1325 82),Z2335,Z3749⟩,⟨Z513,(R u32 Z1617 32),Z2665,Z3906⟩,⟨(R Z750 u31 31),Z1886,(R (R (R u57 Z2934 57) u59 59) u61 61),Z3994⟩,⟨(R u82 Z1009 82),(R u57 Z2080 57),Z3445,Z4114⟩⟩,⟨⟨(R u65 Z239 65),Z1404,(R u112 Z2368 112),Z3803⟩,⟨Z554,(R u98 Z1736 98),(R (R Z2722 u55 55) u61 61),Z3926⟩,⟨(R u32 Z794 32),(R u98 Z1936 98),(R Z3013 u121 121),(R Z4018 u23 23)⟩,⟨(R u18 Z1087 18),(R u108 (R u98 Z2154 98) 108),Z3505,Z4142⟩⟩,⟨⟨Z341,(R (R Z1473 u31 31) u61 61),(R (R u112 (R Z2485 u111 111) 112) u128 128),Z3841⟩,⟨Z632,Z1780,Z2776,Z3949⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z1982 u55 55),Z3223,Z4040⟩,⟨(R u95 Z1163 95),(R u108 Z2252 108),Z3596,Z4163⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1247,(R Z2297 u61 61),Z3706⟩,⟨(R u1 Z423 1),Z1536,(R (R Z2641 u119 119) u123 123),Z3882⟩,⟨Z720,Z1852,(R Z2884 u55 55),Z3975⟩,⟨Z962,(R u112 Z2051 112),Z3327,Z4095⟩⟩,⟨⟨(R u1 Z206 1),Z1344,Z2349,Z3771⟩,⟨Z519,(R u32 (R Z1628 u31 31) 32),Z2678,Z3911⟩,⟨(R u95 Z758 95),Z1894,(R u57 Z2966 57),Z3998⟩,⟨(R Z1044 u23 23),Z2094,Z3462,Z4119⟩⟩,⟨⟨(R Z296 u66 66),(R u32 Z1413 32),Z2374,Z3817⟩,⟨Z586,(R u98 Z1742 98),(R Z2749 u119 119),Z3932⟩,⟨(R u112 Z812 112),(R u98 Z1943 98),(R (R Z3092 u44 44) u59 59),(R Z4024 u23 23)⟩,⟨(R u82 Z1103 82),Z2170,Z3546,Z4146⟩⟩,⟨⟨Z346,Z1500,(R (R Z2538 u97 97) u121 121),Z3854⟩,⟨Z643,Z1792,Z2782,Z3954⟩,⟨(R u82 Z902 82),(R (R Z2005 u111 111) u119 119),(R (R Z3227 u125 125) u128 128),Z4045⟩,⟨(R u32 Z1196 32),(R u112 (R u108 Z2256 108) 112),Z3615,(R u32 Z1196 32)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1256,Z2307,Z3721⟩,⟨(R u65 Z446 65),(R Z1548 u96 96),(R (R Z2646 u119 119) u123 123),Z3886⟩,⟨Z725,Z1867,(R (R Z2907 u119 119) u128 128),Z3980⟩,⟨(R u18 Z981 18),Z2056,Z3335,Z4104⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z1366 u31 31) u59 59),(R u112 Z2358 112),Z3787⟩,⟨Z525,(R u32 Z1632 32),Z2682,Z3916⟩,⟨Z779,(R Z1903 u97 97),(R u57 Z2972 57),Z4008⟩,⟨Z1065,(R (R Z2115 u97 97) u121 121),Z3488,Z4125⟩⟩,⟨⟨Z305,Z1447,(R u63 Z2396 63),Z3828⟩,⟨Z619,Z1752,Z2753,Z3936⟩,⟨(R Z824 u96 96),(R u98 Z1950 98),(R u108 Z3111 108),(R Z4029 u23 23)⟩,⟨(R u82 Z1114 82),(R (R Z2193 u44 44) u59 59),Z3575,Z4152⟩⟩,⟨⟨Z363,(R u32 Z1504 32),(R u34 (R u18 Z2560 18) 34),Z3861⟩,⟨Z654,Z1799,Z2794,Z3959⟩,⟨(R u82 Z909 82),(R (R Z2010 u111 111) u119 119),(R u63 Z3265 63),Z4051⟩,⟨(R u32 Z1202 32),(R u112 (R u108 Z2261 108) 112),Z3619,(R u32 Z1202 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1224,(R u112 (R u108 Z2268 108) 112),Z3639⟩,⟨Z402,(R u32 Z1513 32),(R u98 (R u82 Z2587 82) 98),Z3873⟩,⟨Z664,(R u98 Z1826 98),Z2859,Z3964⟩,⟨Z917,(R u112 Z2039 112),(R u63 (R u32 Z3273 32) 63),Z4058⟩⟩,⟨⟨(R u65 Z126 65),(R u18 Z1305 18),(R (R Z2326 u111 111) u125 125),Z3737⟩,⟨Z492,(R u127 (R u95 Z1598 95) 127),Z2655,(R Z3900 u23 23)⟩,⟨(R Z747 u31 31),Z1880,(R u57 Z2921 57),Z3985⟩,⟨(R u82 Z1000 82),(R u57 Z2070 57),Z3424,Z4110⟩⟩,⟨⟨(R u65 Z233 65),(R u32 Z1399 32),Z2364,Z3797⟩,⟨Z532,(R u34 Z1719 34),Z2700,(R Z3922 u23 23)⟩,⟨Z788,(R u34 Z1917 34),Z3004,Z4015⟩,⟨(R u18 Z1077 18),(R u108 (R u98 Z2145 98) 108),Z3496,Z4131⟩⟩,⟨⟨Z333,(R (R Z1469 u31 31) u61 61),(R u112 (R u108 Z2472 108) 112),Z3835⟩,⟨Z628,Z1777,Z2762,(R Z3943 u23 23)⟩,⟨(R u82 (R u65 Z859 65) 82),Z1969,(R Z3199 u61 61),Z4036⟩,⟨(R u95 Z1157 95),(R u108 Z2205 108),Z3591,Z4158⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1236,Z2281,Z3683⟩,⟨(R u1 Z411 1),Z1525,(R (R Z2615 u55 55) u59 59),Z3879⟩,⟨Z700,(R u98 Z1837 98),(R Z2880 u55 55),Z3971⟩,⟨(R Z940 u23 23),(R u112 Z2045 112),Z3321,Z4063⟩⟩,⟨⟨(R Z191 u66 66),(R u82 Z1332 82),Z2337,Z3756⟩,⟨Z516,(R u32 Z1618 32),Z2670,Z3907⟩,⟨Z752,Z1887,(R (R (R u57 Z2935 57) u59 59) u61 61),Z3995⟩,⟨Z1023,(R u57 Z2083 57),Z3446,Z4116⟩⟩,⟨⟨Z287,(R u32 Z1406 32),(R u112 Z2369 112),Z3806⟩,⟨Z558,(R u98 Z1737 98),(R (R Z2726 u55 55) u61 61),Z3928⟩,⟨Z805,(R u98 Z1937 98),(R Z3015 u121 121),(R Z4020 u23 23)⟩,⟨(R u18 Z1088 18),(R u108 (R u98 Z2157 98) 108),Z3517,Z4143⟩⟩,⟨⟨Z342,(R u95 Z1476 95),Z2488,Z3842⟩,⟨Z633,Z1789,Z2778,Z3950⟩,⟨(R u18 Z890 18),(R Z1983 u55 55),(R (R Z3224 u125 125) u128 128),Z4042⟩,⟨(R u95 Z1169 95),(R u108 Z2253 108),Z3602,Z4164⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u57 Z1248 57),(R Z2299 u61 61),Z3716⟩,⟨(R u1 Z424 1),Z1545,(R (R Z2642 u119 119) u123 123),Z3883⟩,⟨Z721,Z1854,Z2897,Z3976⟩,⟨Z964,(R u112 Z2052 112),Z3328,Z4099⟩⟩,⟨⟨(R u1 Z207 1),Z1355,(R Z2351 u48 48),Z3773⟩,⟨Z521,(R u32 (R Z1629 u31 31) 32),Z2679,Z3912⟩,⟨(R Z772 u111 111),Z1898,(R u57 Z2968 57),Z4005⟩,⟨(R Z1046 u23 23),Z2097,Z3463,Z4120⟩⟩,⟨⟨(R Z298 u66 66),Z1418,Z2375,Z3823⟩,⟨(R Z588 u44 44),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2750 u119 119) u125 125),Z3933⟩,⟨(R u112 Z816 112),(R u98 Z1944 98),(R Z3093 u59 59),(R Z4026 u23 23)⟩,⟨(R u82 Z1107 82),Z2183,Z3559,Z4149⟩⟩,⟨⟨Z347,(R u32 Z1501 32),(R (R Z2539 u97 97) u121 121),Z3858⟩,⟨Z648,(R Z1794 u97 97),Z2787,Z3955⟩,⟨(R u82 Z903 82),(R Z2006 u111 111),(R Z3229 u128 128),Z4046⟩,⟨(R u32 Z1197 32),(R u108 Z2257 108),Z3616,(R u32 Z1197 32)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u18 Z1290 18),Z2320,Z3722⟩,⟨(R u65 Z450 65),(R u127 (R u95 Z1592 95) 127),Z2647,Z3895⟩,⟨Z729,Z1868,(R (R Z2909 u119 119) u128 128),(R Z3981 u23 23)⟩,⟨(R u18 Z982 18),(R u112 Z2057 112),Z3337,Z4106⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z1367 u31 31) u59 59),(R u112 Z2359 112),Z3789⟩,⟨Z528,(R u34 (R u1 Z1663 1) 34),Z2690,Z3917⟩,⟨(R u32 Z780 32),Z1905,Z2977,Z4009⟩,⟨Z1070,Z2117,Z3489,Z4126⟩⟩,⟨⟨Z309,Z1452,(R u63 Z2398 63),Z3829⟩,⟨Z621,Z1763,Z2755,Z3938⟩,⟨(R u18 (R u1 Z833 1) 18),Z1955,(R (R Z3119 u123 123) u128 128),(R Z4030 u23 23)⟩,⟨(R u82 Z1115 82),(R (R Z2195 u44 44) u59 59),Z3578,Z4153⟩⟩,⟨⟨Z378,Z1506,(R u34 (R u18 Z2561 18) 34),Z3862⟩,⟨Z657,(R u34 Z1800 34),Z2799,Z3960⟩,⟨(R u82 Z910 82),Z2011,(R u63 Z3266 63),Z4053⟩,⟨(R Z1205 u23 23),(R u112 (R u108 Z2262 108) 112),Z3620,(R Z1205 u23 23)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1227,(R u108 Z2269 108),Z3641⟩,⟨Z403,(R u32 Z1514 32),Z2594,Z3874⟩,⟨Z665,(R u108 (R u98 Z1827 98) 108),Z2872,Z3965⟩,⟨Z926,Z2040,Z3317,Z4059⟩⟩,⟨⟨(R u65 Z127 65),(R u18 Z1306 18),(R (R Z2328 u111 111) u125 125),Z3739⟩,⟨(R Z509 u66 66),(R u127 (R u95 Z1599 95) 127),Z2656,Z3901⟩,⟨(R Z748 u31 31),Z1881,(R u57 Z2922 57),Z3986⟩,⟨(R u82 Z1007 82),(R u57 Z2076 57),Z3437,Z4112⟩⟩,⟨⟨(R u65 Z237 65),(R u32 Z1400 32),Z2365,Z3800⟩,⟨Z536,(R u34 (R Z1729 u2 2) 34),Z2719,Z3923⟩,⟨(R u32 Z789 32),(R u34 Z1922 34),Z3010,Z4016⟩,⟨(R u18 Z1081 18),(R u98 Z2148 98),Z3498,Z4132⟩⟩,⟨⟨Z335,(R (R Z1470 u31 31) u61 61),(R u112 (R u108 Z2474 108) 112),Z3837⟩,⟨Z630,Z1778,Z2767,Z3944⟩,⟨(R u82 (R u65 Z862 65) 82),Z1971,(R Z3200 u61 61),Z4038⟩,⟨Z1158,(R (R Z2222 u111 111) u123 123),Z3593,Z4160⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u57 Z1239 57),Z2283,Z3684⟩,⟨(R u1 Z420 1),Z1533,(R (R Z2616 u55 55) u59 59),Z3880⟩,⟨Z706,(R u108 (R u98 Z1839 98) 108),(R Z2881 u55 55),Z3973⟩,⟨Z950,(R u112 Z2046 112),Z3323,Z4064⟩⟩,⟨⟨(R u1 Z195 1),Z1341,Z2339,Z3763⟩,⟨Z517,(R u32 Z1623 32),Z2671,Z3908⟩,⟨(R u95 Z753 95),Z1892,(R (R (R u57 Z2938 57) u59 59) u61 61),Z3996⟩,⟨Z1032,Z2086,Z3456,Z4117⟩⟩,⟨⟨Z288,(R u32 Z1407 32),(R u112 Z2370 112),Z3810⟩,⟨Z562,(R u98 Z1739 98),(R (R Z2747 u119 119) u125 125),Z3929⟩,⟨(R u112 Z807 112),(R u98 Z1938 98),(R Z3016 u121 121),(R Z4022 u23 23)⟩,⟨(R u18 Z1089 18),(R u108 (R u98 Z2158 98) 108),Z3521,Z4144⟩⟩,⟨⟨Z344,(R u95 Z1487 95),(R u57 Z2499 57),Z3847⟩,⟨Z634,Z1790,Z2779,Z3951⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z1984 u55 55),(R (R Z3225 u125 125) u128 128),Z4043⟩,⟨(R Z1178 u119 119),(R u112 (R u108 Z2254 108) 112),Z3613,Z4167⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u57 Z1251 57),(R Z2300 u61 61),Z3718⟩,⟨(R u1 Z426 1),Z1546,(R Z2643 u119 119),Z3884⟩,⟨Z723,Z1855,Z2901,Z3977⟩,⟨(R u18 Z971 18),(R u112 Z2054 112),Z3331,Z4101⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1363 u31 31) u59 59),(R u112 Z2356 112),Z3784⟩,⟨Z522,(R u32 (R Z1630 u31 31) 32),Z2680,Z3913⟩,⟨Z777,(R Z1900 u97 97),(R u57 Z2969 57),Z4006⟩,⟨Z1053,Z2103,Z3465,Z4122⟩⟩,⟨⟨Z300,(R Z1441 u96 96),Z2380,Z3826⟩,⟨(R Z590 u44 44),Z1746,(R Z2751 u125 125),Z3934⟩,⟨(R u112 Z818 112),(R u98 Z1948 98),(R (R Z3094 u44 44) u59 59),(R Z4027 u23 23)⟩,⟨(R u82 Z1109 82),Z2185,Z3572,Z4150⟩⟩,⟨⟨Z359,(R u32 Z1502 32),(R u34 (R u18 Z2551 18) 34),Z3859⟩,⟨Z651,(R Z1795 u97 97),Z2788,Z3956⟩,⟨(R u82 Z906 82),(R (R Z2008 u111 111) u119 119),(R u63 Z3235 63),Z4048⟩,⟨(R u32 Z1199 32),(R u108 Z2258 108),Z3617,(R u32 Z1199 32)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u18 Z1293 18),(R (R Z2323 u111 111) u125 125),Z3724⟩,⟨(R u65 Z452 65),(R u127 (R u95 Z1594 95) 127),Z2652,Z3896⟩,⟨Z735,Z1872,(R (R Z2910 u119 119) u128 128),(R Z3982 u23 23)⟩,⟨(R u18 Z983 18),Z2060,Z3339,Z4107⟩⟩,⟨⟨(R u65 Z227 65),(R Z1391 u123 123),Z2361,Z3791⟩,⟨Z529,(R u34 (R u1 Z1666 1) 34),Z2691,Z3918⟩,⟨Z782,(R u34 Z1910 34),Z2978,Z4010⟩,⟨Z1071,(R u34 Z2122 34),Z3491,Z4127⟩⟩,⟨⟨Z315,Z1453,(R u63 Z2399 63),Z3830⟩,⟨Z622,Z1764,Z2756,Z3939⟩,⟨(R u18 (R u1 Z836 1) 18),Z1958,Z3177,(R Z4032 u23 23)⟩,⟨(R u82 Z1119 82),(R Z2196 u59 59),Z3579,Z4154⟩⟩,⟨⟨Z387,Z1509,(R u98 (R u82 Z2577 82) 98),Z3864⟩,⟨Z659,(R u34 Z1802 34),Z2802,Z3961⟩,⟨(R u82 Z912 82),Z2014,(R u63 (R u32 Z3268 32) 63),Z4054⟩,⟨Z1212,(R u108 Z2265 108),Z3632,Z1212⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
