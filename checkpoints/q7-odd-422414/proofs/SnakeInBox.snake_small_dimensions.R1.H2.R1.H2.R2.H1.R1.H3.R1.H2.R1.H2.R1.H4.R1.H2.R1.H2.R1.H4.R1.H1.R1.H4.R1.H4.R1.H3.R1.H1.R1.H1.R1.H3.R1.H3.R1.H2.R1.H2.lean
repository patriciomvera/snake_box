import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s2568013 : Store4 := (node (node (node (node (node (lf 1161964990027153414) (lf 4228341815) (lf 1908965) (lf 13825064995)) (node (lf 12550643867) (lf 6241787981) (lf 7449960495) (lf 131955220676686)) (node (lf 15436415143) (lf 120410953392339) (lf 545000433077911608) (lf 15436415143)) (node (lf 1080961228892078224) (lf 52233044189259) (lf 3211625) (lf 1080961228892078224))) (node (node (lf 10537279629) (lf 1679561) (lf 127558852821158) (lf 131953073193006)) (node (lf 8117414157133615939732) (lf 4058707078566841499718) (lf 16175145169) (lf 126458467762266)) (node (lf 10994736874783114616866) (lf 14832836821) (lf 68727732019293) (lf 10994736874783114616866)) (node (lf 16443220149) (lf 68725987057693) (lf 9664118800) (lf 16443220149))) (node (node (lf 13892968591) (lf 126457663258823) (lf 9150666052578913616040) (lf 16643981366)) (node (lf 53328528777233) (lf 62128917192783) (lf 134156727763122) (lf 16107044965)) (node (lf 15906250925) (lf 118211661586583) (lf 778303) (lf 15906250925)) (node (lf 8120639529) (lf 6376087639) (lf 10200989720) (lf 8120639529))) (node (node (lf 14362542231) (lf 58829979639883) (lf 68727060930667) (lf 14362001475)) (node (lf 1008894837687255184) (lf 132505178595473) (lf 8121147447) (lf 15704490090)) (node (lf 3288719405) (lf 123709622509781) (lf 3227973) (lf 3288719405)) (node (lf 103366643761306) (lf 15101206689) (lf 10469425180) (lf 103366643761306)))) (node (node (node (lf 109962438246537) (lf 279256166004293664) (lf 61029942616163) (lf 16643981347)) (node (lf 1794203) (lf 15906480331) (lf 110620845065368920025317422) (lf 119861129461846)) (node (lf 7046897705) (lf 119861130461395) (lf 1121530463204868280) (lf 7046897705)) (node (lf 133603213615283) (lf 121510733439179) (lf 3309933) (lf 133603213615283))) (node (node (lf 918828892453732493) (lf 1876173) (lf 66528037642343) (lf 12482723894)) (node (lf 10805797007) (lf 114912858300615) (lf 1990771) (lf 136354072559706)) (node (lf 129204361732267) (lf 16443416725) (lf 563017031416119356) (lf 129204361732267)) (node (lf 4353710855362368127014) (lf 121510733455517) (lf 117657408552976) (lf 4353710855362368127014))) (node (node (lf 7674566190327676371080) (lf 7047094345) (lf 4501501009324950700106) (lf 117660227125306)) (node (lf 6509830169) (lf 53331750395921) (lf 68727329415253) (lf 16643981413)) (node (lf 1433647) (lf 118211594469526) (lf 1974497) (lf 1433647)) (node (lf 101716906541208) (lf 53332555800657) (lf 117657945423896) (lf 101716906541208))) (node (node (lf 119307817394327) (lf 129206509478091) (lf 68727060930605) (lf 15704342595)) (node (lf 1417385) (lf 123709085524113) (lf 7986798679) (lf 136355683172466)) (node (lf 62125695688721) (lf 136904298930391) (lf 3211591) (lf 62125695688721)) (node (lf 8389107771) (lf 106993846205060452603936802) (lf 117658213859356) (lf 8389107771)))) (node (node (node (lf 1663117) (lf 34088618950688) (lf 4353927054535982596134) (lf 113261375242286)) (node (lf 33537319477275) (lf 15906611405) (lf 62129722695729) (lf 126458199326806)) (node (lf 15637749927) (lf 1744981) (lf 8389615675) (lf 15637749927)) (node (lf 7852204085) (lf 120960977551514) (lf 3342709) (lf 7852204085))) (node (node (lf 11745239183) (lf 47834058006599) (lf 108807751456828358694338600) (lf 14630469686)) (node (lf 10738679958) (lf 936862535504150670) (lf 4501537042520553046066) (lf 128657893703776)) (node (lf 129205167055019) (lf 48934106488855) (lf 1007727) (lf 129205167055019)) (node (lf 1515577) (lf 1008927827197329612) (lf 126453501706256) (lf 1515577))) (node (node (lf 5570453523) (lf 15638012103) (lf 130307900334251) (lf 15369453626)) (node (lf 15100813469) (lf 123709085573325) (lf 136905641320661) (lf 128658296356966)) (node (lf 4058562945784431820814) (lf 66526963769431) (lf 3350935) (lf 4058562945784431820814)) (node (lf 4501284810151336230954) (lf 436900847076114464) (lf 126454038577176) (lf 4501284810151336230954))) (node (node (lf 7969822190145161576596) (lf 15772262603) (lf 1080994218402152620) (lf 1015875)) (node (lf 1876141) (lf 8855446076609906933904) (lf 2039929) (lf 1876141)) (node (lf 7583703081) (lf 136903762043033) (lf 3244363) (lf 7583703081)) (node (lf 8389107757) (lf 128658297356515) (lf 126454307012636) (lf 8389107757)))) (node (node (node (lf 1400987) (lf 680003) (lf 128108608643239) (lf 11677769774)) (node (lf 121506840682637) (lf 1695823) (lf 508967238012370992) (lf 136353804124246)) (node (lf 15637749897) (lf 14564368595) (lf 8255266907) (lf 15637749897)) (node (lf 16443154611) (lf 53332555816989) (lf 3219847) (lf 16443154611))) (node (node (lf 113811198713999) (lf 127007486189767) (lf 136904835915977) (lf 15435874358)) (node (lf 1318945) (lf 1712209) (lf 134706483716275) (lf 15033401440)) (node (lf 7315365933) (lf 4353854987594686316566) (lf 974943) (lf 7315365933)) (node (lf 8120639543) (lf 1008927826794610844) (lf 136349106503696) (lf 8120639543))) (node (node (lf 1237015) (lf 15638143177) (lf 129758144512170) (lf 133053390143546)) (node (lf 88521223381137) (lf 132505178595529) (lf 1117027413064843444) (lf 15436054630)) (node (lf 96768768688270) (lf 53332287332377) (lf 3326251) (lf 96768768688270)) (node (lf 103916399648939) (lf 123709890896033) (lf 136349643374616) (lf 103916399648939))) (node (node (lf 50031738707987) (lf 15772377291) (lf 7584211023) (lf 13825253454)) (node (lf 30239724199943) (lf 63228026216531) (lf 66528306077785) (lf 30239724199943)) (node (lf 132503030849705) (lf 8265118743802991411352) (lf 3318163) (lf 132503030849705)) (node (lf 103915929829532) (lf 860261) (lf 136349911810076) (lf 103915929829532))))) (node (node (node (node (lf 2617368583) (lf 4228341807) (lf 1941733) (lf 14362001443)) (node (lf 14698127515) (lf 7315529805) (lf 7449927759) (lf 133054732320846)) (node (lf 1384489) (lf 133605092925651) (lf 16712114409) (lf 1384489)) (node (lf 1466419) (lf 4501428942933745877066) (lf 3309929) (lf 1466419))) (node (node (lf 13758505101) (lf 1745097) (lf 127558852591782) (lf 133052584837166)) (node (lf 8117414157133615939724) (lf 4058707078566841499662) (lf 132506789224625) (lf 128657491050586)) (node (lf 10994736881380184383522) (lf 16443449557) (lf 68727732019261) (lf 10994736881380184383522)) (node (lf 31339772796951) (lf 123709890978005) (lf 102264245534736) (lf 31339772796951))) (node (node (lf 1187857) (lf 126458200129735) (lf 1925227) (lf 1015862)) (node (lf 6509830173) (lf 53331750412305) (lf 133605831098546) (lf 16108003440)) (node (lf 12684992653) (lf 118761685926086) (lf 549504033107984446) (lf 12684992653)) (node (lf 8120639513) (lf 6376087631) (lf 102264782405656) (lf 8120639513))) (node (node (lf 1253401) (lf 12175328513094859710530) (lf 62129722712141) (lf 14630469699)) (node (lf 352291) (lf 132506252353741) (lf 7986896999) (lf 133057014022256)) (node (lf 3288719401) (lf 136903762043093) (lf 3260741) (lf 3288719401)) (node (lf 102816283967642) (lf 1013430876934635680) (lf 102265050841116) (lf 102816283967642)))) (node (node (node (lf 1171597) (lf 34088887451696) (lf 65427989127267) (lf 11677384750)) (node (lf 14698373275) (lf 14832771277) (lf 1974385) (lf 123159664394326)) (node (lf 11879653543) (lf 133055269994707) (lf 8389615731) (lf 11879653543)) (node (lf 12483723443) (lf 121510733439131) (lf 3211631) (lf 12483723443))) (node (node (lf 1171471) (lf 1876181) (lf 66527500755017) (lf 548918)) (node (lf 10805764239) (lf 114912858300559) (lf 65428794531939) (lf 14630748250)) (node (lf 12550774955) (lf 9003002018649834406036) (lf 563017031415988284) (lf 12550774955)) (node (lf 4353710855362368126998) (lf 121510733389981) (lf 119856431841296) (lf 4353710855362368126998))) (node (node (lf 5570224147) (lf 7047159881) (lf 4501501009324950700074) (lf 119859250413626)) (node (lf 6509830161) (lf 62128917192777) (lf 68727597867093) (lf 16644874360)) (node (lf 61026184060967) (lf 1777753) (lf 16644964576) (lf 61026184060967)) (node (lf 136351858458792) (lf 53332555800609) (lf 119856968712216) (lf 136351858458792))) (node (node (lf 101715094462601) (lf 13893214411) (lf 110016382146554406048989228) (lf 16107044931)) (node (lf 1482921) (lf 8265082710607389065360) (lf 7986798647) (lf 16241361010)) (node (lf 3288702993) (lf 123709622509721) (lf 3342663) (lf 3288702993)) (node (lf 68723570860085) (lf 106994141352965631956762658) (lf 119857237147676) (lf 68723570860085)))) (node (node (node (lf 1269903) (lf 32989107322912) (lf 4353927054535982366758) (lf 117659421818926)) (node (lf 121506840682651) (lf 14832738445) (lf 508967238281003088) (lf 128657222615126)) (node (lf 12416589993) (lf 6241853525) (lf 8255332459) (lf 12416589993)) (node (lf 12416622771) (lf 120410617757850) (lf 3252619) (lf 12416622771))) (node (node (lf 13892722831) (lf 56630687948871) (lf 136905372803303) (lf 15033172022)) (node (lf 10738679950) (lf 114363102478478) (lf 4501537042520552914994) (lf 131956428636256)) (node (lf 15772016811) (lf 4353854988144777773126) (lf 1007711) (lf 15772016811)) (node (lf 3825655861) (lf 1008927827197329564) (lf 128652524994576) (lf 3825655861))) (node (node (lf 117108525703317) (lf 13490512009) (lf 130307900137643) (lf 126456320278586)) (node (lf 10805780625) (lf 132505178595533) (lf 136905641320629) (lf 131956831289446)) (node (lf 97318524510375) (lf 53332287348761) (lf 3178789) (lf 97318524510375)) (node (lf 4501284810151336230938) (lf 436900846807679008) (lf 128653061865496) (lf 4501284810151336230938))) (node (node (lf 7969822190145161576584) (lf 129207314800843) (lf 1080994217999302828) (lf 117661569302606)) (node (lf 1876149) (lf 8855446076609772716176) (lf 66528440393785) (lf 1876149)) (node (lf 7583703057) (lf 123709622493337) (lf 3162451) (lf 7583703057)) (node (lf 8389107741) (lf 133056343867619) (lf 128653330300956) (lf 8389107741)))) (node (node (node (lf 1663131) (lf 811075) (lf 128108608413863) (lf 15369355310)) (node (lf 121508719763613) (lf 61028331806795) (lf 16175177937) (lf 14362312790)) (node (lf 1400875) (lf 14832804051) (lf 8255266875) (lf 1400875)) (node (lf 12685090997) (lf 68725718605853) (lf 83572547584016) (lf 12685090997))) (node (node (lf 1433743) (lf 127008023060679) (lf 136904835915945) (lf 15704342582)) (node (lf 2214830105) (lf 53331750412365) (lf 133605898215603) (lf 15435874405)) (node (lf 12684992683) (lf 119311441748167) (lf 974911) (lf 12684992683)) (node (lf 66524279136281) (lf 6510338139) (lf 9664692240) (lf 66524279136281))) (node (node (lf 47832447000599) (lf 14564270217) (lf 129758144315562) (lf 136351925076026)) (node (lf 123705863938201) (lf 114912858284177) (lf 8121147507) (lf 131957099724906)) (node (lf 96768768655502) (lf 66526963769417) (lf 3350935) (lf 96768768655502)) (node (lf 102816351084699) (lf 15101304993) (lf 10201563160) (lf 102816351084699))) (node (node (lf 1286299) (lf 1053962173398221003) (lf 7584210991) (lf 15369617486)) (node (lf 56628540203047) (lf 102157552558725185994768402) (lf 545000433883349080) (lf 56628540203047)) (node (lf 132503030849681) (lf 9150593986187843141784) (lf 3162467) (lf 132503030849681)) (node (lf 516155) (lf 893029) (lf 10469998620) (lf 516155))))) (node (node (node (node (lf 4764852231) (lf 4228309039) (lf 2007269) (lf 15435874339)) (node (lf 120409073885339) (lf 14027432139) (lf 7449927727) (lf 136353267253326)) (node (lf 7046766631) (lf 133605361361107) (lf 16712114393) (lf 7046766631)) (node (lf 63225878454323) (lf 4501428942933745877018) (lf 3342697) (lf 63225878454323))) (node (node (lf 13758603405) (lf 1876169) (lf 127008761233574) (lf 136351119769646)) (node (lf 8117414155484147122316) (lf 4058707078566841466894) (lf 16174948529) (lf 131956025983066)) (node (lf 102816082665643) (lf 16443482325) (lf 68727731888189) (lf 102816082665643)) (node (lf 65424767508519) (lf 123709890977997) (lf 9664225296) (lf 65424767508519))) (node (node (lf 114910844690577) (lf 1646665) (lf 61030211084387) (lf 12482797626)) (node (lf 2214797329) (lf 62127843434513) (lf 2007157) (lf 16241279077)) (node (lf 15906349229) (lf 118761685926038) (lf 2040049) (lf 15906349229)) (node (lf 136901614280857) (lf 6376054863) (lf 10201096216) (lf 136901614280857))) (node (node (lf 101715094462613) (lf 12175328519691929477186) (lf 68726792478765) (lf 15033172035)) (node (lf 811043) (lf 123709085556881) (lf 7986896983) (lf 136355548954736)) (node (lf 3288719377) (lf 119311441764505) (lf 3293509) (lf 3288719377)) (node (lf 1548349) (lf 1859683) (lf 10469531676) (lf 1548349)))) (node (node (node (lf 1269901) (lf 34088887451680) (lf 65427989127207) (lf 102266258800686)) (node (lf 14698373275) (lf 15906513101) (lf 62129856946225) (lf 14362124374)) (node (lf 12416524455) (lf 133055538430163) (lf 8389615723) (lf 12416524455)) (node (lf 16241819827) (lf 120960977617098) (lf 3285391) (lf 16241819827))) (node (node (lf 43433863553039) (lf 125358554317000) (lf 66527500754985) (lf 13825065014)) (node (lf 87971266216078) (lf 114912858267791) (lf 65428660183091) (lf 15369764960)) (node (lf 129205167038635) (lf 1761367) (lf 563017030879117372) (lf 129205167038635)) (node (lf 4353710855362368028694) (lf 123709890928797) (lf 123154966773776) (lf 4353710855362368028694))) (node (node (lf 3422773267) (lf 14027399367) (lf 4501501008774590709802) (lf 123157785346106)) (node (lf 10805813401) (lf 53331750363153) (lf 68727597867061) (lf 1015909)) (node (lf 4058562945784431853606) (lf 53332287348821) (lf 3293443) (lf 4058562945784431853606)) (node (lf 1531963) (lf 436900847076180048) (lf 123155503644696) (lf 1531963))) (node (node (lf 119307280507017) (lf 129207314784459) (lf 132507057873101) (lf 16241279043)) (node (lf 1876137) (lf 8855378520966094717072) (lf 7986667575) (lf 16644014200)) (node (lf 7583703085) (lf 136903762043081) (lf 3162443) (lf 7583703085)) (node (lf 68723570860061) (lf 106994141370980030466244642) (lf 123155772080156) (lf 68723570860061)))) (node (node (node (lf 1400975) (lf 581699) (lf 4353927053985891008550) (lf 119858445107246)) (node (lf 121508719730843) (lf 15906480269) (lf 508967238281003056) (lf 131955757547606)) (node (lf 15637815465) (lf 7852466261) (lf 8255332443) (lf 15637815465)) (node (lf 12685058227) (lf 1810525) (lf 3342711) (lf 12685058227))) (node (node (lf 11745239183) (lf 98531217821732469624815622) (lf 132506789404873) (lf 827446)) (node (lf 10738647182) (lf 114363102445710) (lf 4501537041969656250418) (lf 133055940280416)) (node (lf 15772115115) (lf 4353854988144777773078) (lf 1007679) (lf 15772115115)) (node (lf 3825655849) (lf 1008927827197264028) (lf 131951059927056) (lf 3825655849))) (node (node (lf 116560313385109) (lf 14564335817) (lf 129207851638955) (lf 128655343566906)) (node (lf 15100813465) (lf 114912858316945) (lf 134706483601589) (lf 133056342933606)) (node (lf 97318524477583) (lf 66526426882073) (lf 3309861) (lf 97318524477583)) (node (lf 4501284810151336165402) (lf 15101305049) (lf 131951596797976) (lf 4501284810151336165402))) (node (node (lf 1269787) (lf 14698537163) (lf 7584211051) (lf 119860592590926)) (node (lf 125356406571176) (lf 1728595) (lf 66528440295513) (lf 125356406571176)) (node (lf 132503030849709) (lf 123709622395033) (lf 3277139) (lf 132503030849709)) (node (lf 103916399665309) (lf 133056612303075) (lf 131951865233436) (lf 103916399665309)))) (node (node (node (lf 1663147) (lf 696393) (lf 127008828350631) (lf 126455514972206)) (node (lf 6936696433977169445004) (lf 52232238784583) (lf 16175177905) (lf 123159932829786)) (node (lf 32438747504683) (lf 16443416787) (lf 8255135803) (lf 32438747504683)) (node (lf 12416622741) (lf 68725987057749) (lf 85771570872336) (lf 12416622741))) (node (node (lf 1695887) (lf 127008023109831) (lf 8855486620552901755048) (lf 16107044918)) (node (lf 53328528777241) (lf 62127843434573) (lf 134156727894226) (lf 15436914790)) (node (lf 15906218155) (lf 119311441748119) (lf 909407) (lf 15906218155)) (node (lf 8120639541) (lf 6510338135) (lf 85772107743256) (lf 8120639541))) (node (node (lf 47832446984199) (lf 15638012041) (lf 129207784521898) (lf 12483264570)) (node (lf 123705863938193) (lf 132506252353743) (lf 8121147495) (lf 133056611369066)) (node (lf 96218677297294) (lf 53332287234073) (lf 3178821) (lf 96218677297294)) (node (lf 103366643826858) (lf 123709622460577) (lf 10469269532) (lf 103366643826858))) (node (node (lf 12550643867) (lf 1679437) (lf 7449960551) (lf 126457662455886)) (node (lf 127005338443943) (lf 102158438002440724053245970) (lf 545000433883349048) (lf 127005338443943)) (node (lf 132503030833297) (lf 9150593986187708924056) (lf 3228003) (lf 132503030833297)) (node (lf 516151) (lf 958565) (lf 442403) (lf 516151))))) (node (node (node (node (lf 110511187435657) (lf 4228259873) (lf 1892455) (lf 16107044899)) (node (lf 1532059) (lf 14832738507) (lf 7449731119) (lf 13825441870)) (node (lf 3825606697) (lf 133605361377491) (lf 16712016089) (lf 3825606697)) (node (lf 63225878470707) (lf 4501428942933745811482) (lf 3244397) (lf 63225878470707))) (node (node (lf 95118293082253) (lf 1745101) (lf 1908841) (lf 11677958190)) (node (lf 10805797015) (lf 4058707078016750108686) (lf 1085497268139327664) (lf 133055537627226)) (node (lf 11745468587) (lf 14832803989) (lf 563017031416119388) (lf 11745468587)) (node (lf 65424633258023) (lf 123709890977949) (lf 113259361976336) (lf 65424633258023))) (node (node (lf 6493974569610265067656) (lf 5973352521) (lf 61030211084363) (lf 113262180548666)) (node (lf 53328528744465) (lf 62128917192781) (lf 68727597867123) (lf 16242221170)) (node (lf 15906218125) (lf 118761685827734) (lf 2040033) (lf 15906218125)) (node (lf 136901614182553) (lf 1843297) (lf 113259898847256) (lf 136901614182553))) (node (node (lf 101715631349911) (lf 120410416455883) (lf 68727060930637) (lf 15435874371)) (node (lf 10773348927599370633250) (lf 132506252353737) (lf 7986896951) (lf 16107143280)) (node (lf 7583703087) (lf 123709622509769) (lf 3342661) (lf 7583703087)) (node (lf 4094124061) (lf 63229100089443) (lf 113260167282716) (lf 4094124061)))) (node (node (node (lf 1400973) (lf 34088887386144) (lf 4353927054535982596166) (lf 11677491246)) (node (lf 1286173) (lf 14027432077) (lf 62129856716849) (lf 15369683030)) (node (lf 11342766217) (lf 133055538446547) (lf 8389615707) (lf 11342766217)) (node (lf 3825639475) (lf 120960977617050) (lf 3309941) (lf 3825639475))) (node (node (lf 1187983) (lf 1630279) (lf 108807456308923179341512744) (lf 14362001462)) (node (lf 87971266216078) (lf 114363102478534) (lf 4501537042520553046098) (lf 126458870415456)) (node (lf 12550791339) (lf 65426915254343) (lf 1007735) (lf 12550791339)) (node (lf 4353710854812276670486) (lf 123709890863261) (lf 15369109520) (lf 4353710854812276670486))) (node (node (lf 5570256915) (lf 14564270279) (lf 130307900334283) (lf 12483076154)) (node (lf 10805813393) (lf 62128917192721) (lf 112434528969722038816768052) (lf 1876092)) (node (lf 4058562945784431853582) (lf 53332287348809) (lf 3326211) (lf 4058562945784431853582)) (node (lf 67624059232307) (lf 436900847076180000) (lf 15369175064) (lf 67624059232307))) (node (node (lf 7969714099905612644488) (lf 14698520779) (lf 132507057873069) (lf 16643981379)) (node (lf 1482925) (lf 8855446076609906966672) (lf 113038991888536552793096246) (lf 1482925)) (node (lf 3288670225) (lf 119311441666201) (lf 3195211) (lf 3288670225)) (node (lf 8389107765) (lf 133606435250403) (lf 15369207836) (lf 8389107765)))) (node (node (node (lf 1663119) (lf 614467) (lf 128108608643271) (lf 123156980039726)) (node (lf 103914654638221) (lf 8707854109071898132620) (lf 508967238280806448) (lf 133055269191766)) (node (lf 12416524425) (lf 7852499029) (lf 8255332411) (lf 12416524425)) (node (lf 12148170901) (lf 68725987057755) (lf 3187075) (lf 12148170901))) (node (node (lf 13892722831) (lf 118211393167559) (lf 132506789404841) (lf 1876022)) (node (lf 10335993998) (lf 113813011087502) (lf 134706483716307) (lf 136354475212896)) (node (lf 1417261) (lf 4353854988144777674774) (lf 974959) (lf 1417261)) (node (lf 3825655833) (lf 995415378645057692) (lf 133050571571216) (lf 3825655833))) (node (node (lf 116560313417877) (lf 15638077641) (lf 129758144512202) (lf 131953878499386)) (node (lf 15100813457) (lf 123709085573321) (lf 1103514964915290292) (lf 136354877866086)) (node (lf 96768768688294) (lf 66526963769429) (lf 3326245) (lf 96768768688294)) (node (lf 4501284809600976371738) (lf 15101305041) (lf 133051108442136) (lf 4501284809600976371738))) (node (node (lf 50031738724379) (lf 15772278987) (lf 7584211047) (lf 123159127523406)) (node (lf 1368103) (lf 63227757764691) (lf 66528440295481) (lf 1368103)) (node (lf 97318524493969) (lf 9150593986187843240136) (lf 3342675) (lf 97318524493969)) (node (lf 103916399599773) (lf 827491) (lf 133051376877596) (lf 103916399599773)))) (node (node (node (lf 909820593553129612) (lf 11953940565911115726914) (lf 127558852821190) (lf 128654538260526)) (node (lf 8117288054694580748428) (lf 61028331806791) (lf 132507057660081) (lf 15369715802)) (node (lf 58827831894059) (lf 14295916693) (lf 68727732084797) (lf 58827831894059)) (node (lf 12685058197) (lf 68725987057741) (lf 95667175669776) (lf 12685058197))) (node (node (lf 13892968591) (lf 117661570236615) (lf 9150634525732254580904) (lf 16241279030)) (node (lf 2214830097) (lf 53331750412361) (lf 134156727894194) (lf 15705350250)) (node (lf 12685025453) (lf 119311441649815) (lf 909375) (lf 12685025453)) (node (lf 3825541145) (lf 6510338127) (lf 95667712540696) (lf 3825541145))) (node (node (lf 14429659287) (lf 1663051) (lf 1941613) (lf 13825065027)) (node (lf 123705863905425) (lf 123709085573265) (lf 8121147479) (lf 136355146301546)) (node (lf 1450033) (lf 66526963769369) (lf 3195205) (lf 1450033)) (node (lf 103366643826842) (lf 15101272225) (lf 95667980976156) (lf 103366643826842))) (node (node (lf 14698127515) (lf 5436448843) (lf 7449960527) (lf 128656685744206)) (node (lf 11678318759) (lf 102158438020455122562727954) (lf 545000433883217976) (lf 11678318759)) (node (lf 132503030800529) (lf 1794139) (lf 3342691) (lf 132503030800529)) (node (lf 516143) (lf 1876195) (lf 12482723875) (lf 516143))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x167a377c3070685 0xa82378c17302ce 0x1bce1608479077e 0x1bd623b84790cf9) (w 0xaca37bc2550459 0x103a37cc2b7049a 0x1bc424c46fb89ba 0x1b4c23d861c8dfb)) (q (w 0x11dc24286208dff 0x59410846ff8dfe 0x1c0e07d84148e03 0x1752382c35f0ba1) (w 0x1c1e37286b306be 0xaca384c0150565 0x1aba385c03905aa 0x77a382c6d70e0a))) (q (q (w 0x5cc108470d80ea 0x1c461f7841e8e1f 0x13ea1b7c36f0459 0x182a389c42909ba) (w 0x84238ac1ff03fa 0x14742a147178386 0x1c6e23b85428e33 0x1c760fe81b90351)) (q (w 0x110238fc2730719 0xc1c1c647218222 0x1c9614286f68e47 0x9ac1164727856a) (w 0x1cae00b82b48e53 0x1cb616a82db0459 0x90a397c22f0665 0x572398c2b70df2)))) (q (q (q (w 0x59c10847338262 0x1cde0f385f48e6b 0xd1239cc35109fd 0x146c325473b80be) (w 0x7f4314473d8a32 0x137c348473f83f6 0x11f4369474189ba 0xef4344474388ea)) (q (w 0x13a434c47458776 0x1a723a0c7410dae 0x1d163a2868b0782 0x1d1e31284df0c25) (w 0x1d2626f84ed0c81 0x1d2434c84e10c5d 0x1c9e39382b68e93 0x1d2e26e84e10c71))) (q (q (w 0x1d2c32084eb0dad 0x1bf621486fc8e97 0x18323a6c11f029d 0x1a823a7c1ff03f6) (w 0x2d23a8c689047a 0x106c21f475381ae 0x7a4105441b84a2 0x1d560b3814c887f)) (q (w 0x7ae26681eb0a51 0x1d5e1268255068d 0x116a3acc4290a01 0x1c323adc159002e) (w 0x64c0c5470d83ca 0x1d760f4820c8327 0x17ac2f382730be5 0x1d8602f80b48ebf))))) (q (q (q (q (w 0x184c3b1c05f0161 0x2c402f862e8ecb 0x1da602080b28ecf 0x189a3b5c03b0c15) (w 0x7ec107476d8076 0x192c287865c8edf 0x87c2a885668ee3 0xb5c11647738aae)) (q (w 0x1dde11e82ae8eeb 0xdba3bac3a50ee9 0x10433a436f86ca 0xf1434447798c2a) (w 0xf433a477b8786 0x1dfe01e86768efb 0x1e061df83c50d15 0x1e0e33b8275003d))) (q (q (w 0x1e1630983bd0c2d 0x18c23c3c2d10459 0x1a7a3c4c62f0782 0x1aaa3c5c6ad0776) (w 0x1a623c6c6b90776 0x190a3c7c62f0372 0xd44320479189da 0x1ada3c9c6330c5e)) (q (w 0x2ca3cac6330372 0x1e660438797807a 0x18b23cdc04102b1 0x142c295479d8f32) (w 0x1e8634780f48f3f 0x3d23d1c55d043d 0x15442ab47a58d9e 0xfc0ae455181ce)))) (q (q (q (w 0x1e9e13a83908aaf 0x12fa3d4c03b0165 0xada3d5c3ff080a 0x1ebe1c987ad8682) (w 0x1ec60ef801903b9 0x19223d9c08b016d 0x185a3dac64d077a 0xec30847b7825e)) (q (w 0xec05b47b9807a 0x1ef6098845a8f77 0x2da3dfc1fd0c65 0x138435b47c18082) (w 0xfbc22c47c38c66 0x1f1e11e82b48f8b 0x1f2630e84330c41 0x1f2e15a8017055d))) (q (q (w 0x1cf432a851d0d45 0x1f3613a838c8e7b 0x1f3e0f481e70bf5 0x189a3e8c50b0a85) (w 0x1a423e9c5df03e6 0x12f23eac6730906 0x5623ebc3ff080a 0x1f6e01f87d9825e)) (q (w 0x1f7623e84770db5 0x1f7e27484e30d2d 0xadc12a828505e5 0x120431047e1856a) (w 0x11d430f47e38db6 0xfd23f1c7e308f6 0x18923f2c01b08b6 0x1ac23f3c61306a2)))))) (q (q (q (q (q (w 0x1fae30b87e98902 0x17b435c839b0d39 0x100c14684728fdb 0x88c11382f28fdf) (w 0x1fce26384fe8fe3 0x7523fac1f30419 0x1c023fbc1ed023e 0x1fee05c87f98a82)) (q (w 0x124a3fec18703a5 0x200623087ff8852 0x17c401c0cd0161 0x3a407781ca900b) (w 0xdc3fc85aa900f 0xefc1dd86750ef2 0x18c407d86a08ff3 0x202e23085269013))) (q (q (w 0x2002406c1870961 0x61c0d748018a7a 0x204604580b2901f 0x204e33b83c30d39) (w 0x1e7a40ac1b90dbd 0x1184296481783da 0x206e0dd81ac9033 0x83240ec1b70359)) (q (w 0xc6c1dc481f8f1e 0x208e0af820e9043 0x1d760db85410eb9 0x1762412c1830355) (w 0x182a413c1b70372 0xefc34148298372 0xefc316482b8d6a 0xefc342482d8c66)))) (q (q (q (w 0xefc35c482f8d6e 0x22c1c748318d0e 0xeec1df86749067 0x6ec27f48139026) (w 0x20de1d0852a906b 0xfca41cc2d90459 0x78c32643f387fe 0x117241dc183030e)) (q (w 0x14b241ec0190036 0x5c22e483f88be 0xef43394841802a 0x6e410848438cee) (w 0x3dc08d815c908b 0x21260f3820c908f 0x61c0d4484b8a82 0x21360c384b48353))) (q (q (w 0x2ca427c45f092d 0x2241c94851802a 0x210e3c0884290a7 0x6b242ac0fb02a1) (w 0x4fc0ac485780b2 0x42c0ac413b8276 0x216e00c815c90b3 0x20b242ec1e5041d)) (q (w 0xefc326485f807a 0xeec3be48618c8e 0x1df640982990efe 0x218e32583bb0c99) (w 0x219635783bb0d41 0x219e35883bb0d45 0x21a635783bf0cf9 0x15ca435c1b9105d))))) (q (q (q (q (w 0x21b62ae85738b2e 0x1a1a2b6c5970ad9 0xe8c3ba486f898e 0x21c613983928eeb) (w 0x16d2439c5410e1d 0x59c43ac62102ca 0x1bc443a48778292 0x1d6629c875890eb)) (q (w 0xe4a43cc0890721 0x118424b487b860e 0x21fe11e82b690fb 0xaca440c3a50721) (w 0xe9411648838026 0x221e1d2838c910b 0x22260ac80190165 0xaca445c3210459))) (q (q (w 0x8dc157488d8082 0x224600e8158911f 0x602449c089016d 0xd9c116489581de) (w 0x131c257489786c2 0x226e143838e9133 0x221244ec31b0459 0x131c27e489f8746)) (q (w 0x1eb601e87ac9143 0x2ca451c0fb0821 0x6c1c748a587b6 0x22a618388a7871a) (w 0x2ca455c01b0719 0x6c15948ad87c2 0x10a424a48af914a 0x22ce099815c9163)))) (q (q (q (w 0x1e1a45ac4610925 0x10415b478785ae 0x22e616e82ae916f 0x22ee33d83c30d3d) (w 0x1362451c4291145 0xf0c35448bd8342 0x14e445148bf8d0a 0xb9c11648c18a7a)) (q (w 0x230e01780b285cf 0x231631883c30c59 0x231e2e383c30b95 0x1dec33a83c10ce5) (w 0x1a3c1e2867a9193 0x1dce3b980e69197 0x23362d483c50b4d 0x233e30883c50c25))) (q (q (w 0x234634a83c50d01 0x234e32483c10c95 0x6ba46ac5410421 0x235e07d85390a82) (w 0x236630983c10c29 0x236e2e483c10b95 0x1a9246ec39b0a59 0x2ca46fc6950782)) (q (w 0xfc2470c02f01ae 0xefc35843f187fe 0xefc30b48e38cfe 0x89c1da48e58c22) (w 0x6c15b43b38766 0x23a601e80b491cf 0x12f2475c3070689 0xc141c788ed864a))))))) (q (q (q (q (q (q (w 0x23c60f3876e91df 0xaba479c5350419 0x18443c388f584e6 0x186c1f7861d0466) (w 0xe9c1c748f7845e 0x57c0ac887491f3 0x226e44d839291f7 0x150a47ec41d07e5)) (q (w 0xeec2a148ff89b6 0x240e17c83849203 0x93421149058a3a 0x22c0ef490784ae) (w 0x242e38a85429213 0x22c1c9845503c5 0x11e416082a2921b 0x11d42308448921f))) (q (q (w 0xdcc11644498a1a 0xb8c173491186ea 0x6640d081dc85cf 0x245611e83489227) (w 0x245e2878397070d 0x220a42cc85902b9 0x45c00448838036 0x13742a1411780e2)) (q (w 0x246e06980b49233 0x34c059801b0e61 0x1fc059491d806e 0x188c1838614923f) (w 0x149a490c50b0a1e 0x2b2491c3970a1e 0xcda056c02f01a6 0xe641e7492580b2)))) (q (q (q (w 0x24a603d85de924f 0xf3a495c50f0c4d 0xe5c1e7492d86be 0x24c61ca83ce925f) (w 0x177a499c2c30b3d 0x14a41cd81e5014a 0xe5c29349358a4e 0x24e61d083ce926f)) (q (w 0x187449dc4830a85 0x24fe1cb8626927b 0x24ac26289370c4d 0x159e2b3821e9283) (w 0x18824a1c5110a85 0x10a437d49458e26 0x252631086ff128f 0x3ac28485450879))) (q (q (w 0x11a4a5c18b0326 0x151c179806700d6 0x142444180130392 0x5140a3843d03c2) (w 0x151423980e90282 0xd14228894b0312 0x13441b184bd0982 0x117c49b4067844e)) (q (w 0x1ae313850f098a 0x4f422e83e50df5 0x188437f84730852 0x8bc03586170a92) (w 0x89c30d83230686 0x252430e406b8c3a 0x252601e80b688a3 0x324106494d810e))))) (q (q (q (q (w 0x183410081e9129f 0x25360dd8627129a 0xcfc4a8c03d056d 0x182c1b285bf129a) (w 0xacc24d8450929b 0x254e1a1822f007a 0x254a4aac2b907a1 0x1ac25e83e5129a)) (q (w 0x185430d80670c4a 0x254e2a48450929b 0x185c44b8343045e 0x1ac25e83e5129a) (w 0x89c30d80670c4a 0x151417940678c2a 0xadc11385470066 0xf32035c243055e))) (q (q (w 0x1ffa4a6c627072e 0x25323ffc6210dfe 0x90c15787e70572 0x22e43ff494d80d6) (w 0x1ac312894d0c2e 0x236412182af0572 0x185430e845f00ce 0x143c1e1890a80cf)) (q (w 0x1374035c4830c4e 0x18741a183630c4a 0x22e628785428fff 0x185a035c4e900d5) (w 0x1ac309494d8a8e 0x255e214840e80d7 0x256625e83e512a5 0x255a207c3e5081d)))) (q (q (q (w 0x1ffc035495b8906 0x185403386110482 0xf9422840678c3a 0x1ffe06a806080d7) (w 0x902033c85300cd 0x24d24aec34304ee 0x46008801b0a1e 0xca4262845f0c2a)) (q (w 0x113c25e8627064a 0x1872033c06704f2 0x2e40594935928a 0x257e00b80b2928b) (w 0x25860f6807703a5 0xf324b1c0c9079d 0x251c31249658572 0x25a611786fa92cf))) (q (q (w 0x15244b5c6ff1215 0x25be4a1860c92db 0x14024b8c2b90925 0x4d40c549738376) (w 0x25d4008845c92eb 0xca426a84c508be 0x12f431384c3064a 0x8fa008c06707de)) (q (w 0x135622e841f04ee 0x23ba008c0110c29 0x12f419280111156 0xd0a008c06707de) (w 0x13ac4b540678482 0x167a455c61d0c16 0x90c15748ef806e 0x25de01e82b28487)))))) (q (q (q (q (q (w 0xeec455c50f1155 0x44116862708da 0xb0424b49798c36 0x25f61a583cc92f7) (w 0x11741f2854712cd 0x1bfc30e8621002a 0x259e15782b3045e 0x151c31284dd1215)) (q (w 0x189c28786ff0c3a 0x185c4b386110786 0xa24236828d12f2 0x259e008861b045a) (w 0xa244b3838d0c29 0x186c008822d0522 0x11740cc897492cf 0x259c1f784bd0986))) (q (q (w 0x186c008822d0512 0xeec45586268023 0x25924b3c6171157 0x177a4bac3970776) (w 0x79403a80910142 0x8cc19940918172 0x25d412186110143 0x184c27485450fce)) (q (w 0x11b4313822d0606 0x4417a861b12ce 0x259e30b83bb0c3a 0xe0a4bcc3bb0705) (w 0x97c313850f072e 0x4417a83bb12ce 0xef448549678c2e 0x184c30e84e90dfe)))) (q (q (q (w 0x11b430b830712ff 0x259c30a8305045a 0x18324c0c61b0022 0x261628889838116) (w 0xa4414483911302 0x1854182822d0c4e 0x259e30d801112ce 0x25cc30549818a8e)) (q (w 0xcc378849492e7 0x37c2df49878566 0x262e12083469313 0x261c30883c312d5) (w 0x137418389210c2a 0x187431084290dfe 0x15ec2cb855c9243 0x1374199455d843e))) (q (q (w 0xb14249496b8466 0xf8c2df80df0b3e 0x233c4b5834b06aa 0x248430982430c22) (w 0xa24148828d0c4e 0x259c00882f508be 0x189431084290dfe 0x90a490c61d1302)) (q (w 0x44116830304ee 0xe0a4b5c61b1242 0x11741cd898784be 0x256c06d83e50bbe) (w 0x8cc19983550b7e 0x143c09e896b0c22 0x13741f1862708e6 0xc0c46c86130c42))))) (q (q (q (q (w 0xc6418d83050c2a 0x1894490861b045a 0xbd430e89671302 0x1bfc21489710022) (w 0x2604312845f0c42 0x24864b385490c3a 0xf324adc1930a11 0x97c22e49678582)) (q (w 0x89c2398383027a 0x25c600c839092d7 0xa4422e89230c2a 0xc7411686270512) (w 0x4422f861b098a 0x256a491c92107de 0x109c20f833b026a 0x184423c82c10926))) (q (q (w 0xa24146877708ba 0x117c30d822d0612 0x24841f78923097e 0x143c1cb896b0022) (w 0xbd430d837f0776 0x188449083ef0022 0xa444b8845c9247 0x256e182822d0512)) (q (w 0x2484491861507de 0x253430d80110c4e 0x15862b0821e9247 0x13524b5c4f50925) (w 0x1356074813d0882 0x10924b8c23f083d 0x42390c41f0e42 0x2da4c0c37f0612)))) (q (q (q (w 0xa2422e80150032 0x186c1818341045a 0x26044c6c3ef0022 0x248430d83ef0e42) (w 0x135423949819246 0x1c844c68981044e 0x248c490861b07de 0x13544ad861489ab)) (q (w 0x24841f780110c36 0x9dc384845c89ab 0x10924adc3ef1247 0x25c421b823f01fe) (w 0x1f9c4ba498187de 0x189c2a4895b0c2e 0xc0c30a85451302 0x1354236822d060a))) (q (q (w 0x4649080110c36 0x143c26ac39712f1 0x256e03a83849243 0x25d6160897d00cd) (w 0x260a4bcc3bb1171 0x23944ba497d8402 0xe5414588830c22 0x185444d826d071a)) (q (w 0x186c11683c71156 0xf32455c94d0c42 0x25fa4bac2c1077a 0x26142a1497f8a1e) (w 0x25fc30a889b12fa 0x1bfc30d822d077a 0x182c30e861309d2 0x1e1c134824292fb)))))))) (q (q (q (q (q (q (q (w 0x1bfc2a1497f845a 0x22ac4be894c9303 0x221e13688869157 0x1d3a455c8ab0c4d) (w 0x4d4306494d8116 0x189426e85430402 0x186c116826908b6 0xeec287860b0022)) (q (w 0x6444d497d8c2e 0x116c4be86151307 0x186c116801104d2 0x26162b2821e92fb) (w 0xe5c30a826d0719 0x19c1a58967072a 0x185c4be861111ca 0x188430d822d0c3a))) (q (q (w 0x25a24bec8ab0dfe 0xb4422b82af07ca 0x188421486ff04d2 0x66426c49698c3a) (w 0x18924c6c4bd0986 0x13744b9498f88a2 0x187431086250852 0x19c1a5836b0b7e)) (q (w 0x8b4008897d12d2 0x25a645586250c36 0x184413489650485 0xf043f3839712ce) (w 0x8cc37d49738c26 0x25cc30b897f0c22 0x189421486ff045a 0x26341f2861d0c42)))) (q (q (q (w 0x25a4309861b1156 0x233c3f389668df7 0xe9412186170c22 0x9b41c683950516) (w 0x8b44b486fb0c2a 0x1bee45586210c36 0x832455c13508b5 0x25ce0e189698176)) (q (w 0x151437dc6fb0c4d 0x23be06588ee92fb 0xb4c384c70908b5 0x8b400882691323) (w 0x1d924c9c6fb0c36 0xcb405c80c31252 0x1c5424189008ecb 0x185c4c986111203))) (q (q (w 0x187431284dd0a1e 0x189c37d854912fa 0x24a61cb83d08df7 0x9b4008898308b5) (w 0x1bec30a861b045a 0x21b6436821e8df7 0x257422d81351295 0xf424a5c61b06c6)) (q (w 0x143c485497d8196 0x23642a286270dfe 0x187430984e906fe 0x134426080111296) (w 0x2341c9494b8df6 0x116c00c83929307 0x25ba4c9c36312ba 0x25be22d839303b6))))) (q (q (q (q (w 0x9cc30882330de5 0x189c4b7899584be 0x13a426884c10e2a 0x1bfc4c98613077a) (w 0x151c2a286170c42 0x1874008894b0c2a 0x1dc1c3494b8df6 0x257422b49938a3a)) (q (w 0x25d61cb8974932f 0x19a4ccc4670925 0x2394467899b86c2 0x267e05d884a933b) (w 0x8cc4a989010c2d 0x184c30e862509ba 0x13744b649018a1e 0x25b6287861d12a7))) (q (q (w 0x1ee603e87b90165 0x7424d0c2b90485 0x7824d1c45b0236 0x1f43dc809b026a) (w 0x7a413b89a28f73 0x441da87b90c1a 0xed638a86110306 0x1ee62ef80c3125d)) (q (w 0x26962df80c9125d 0xed419587b900a6 0x24044b686170fce 0x189437d82270a1e) (w 0xf94260837f1296 0x115a029c627097a 0xdfe22c832b803a 0x18921dac0870161)))) (q (q (q (w 0x143c30e894b12a6 0x4e429547b98c4e 0x15942bc858908d6 0xf3415f82bb043e) (w 0x1864307861112ea 0x15961cb850f0886 0xf3c48b80910a55 0x2682048c3970a1e)) (q (w 0xe5c04883cd04be 0x185c3f389410aca 0xca419286270f72 0x1bec1888053098a) (w 0x24ba029c6131296 0xdec48e859f0196 0x2404308896d0c2e 0xf94313834b0c4a))) (q (q (w 0x1bec0298323097a 0x12e44cb40539296 0x24403584c28123 0xd841a1822f12b2) (w 0x189437d80110a92 0xd7c1e640919296 0xacc15c805f0b7e 0xd144ae845b002a)) (q (w 0x252c312801100ce 0x2692194c0910c2e 0x186c194834b06de 0x185c1cb86fb044e) (w 0x14e31380530122 0x1374241827912dd 0x268c30640918c2a 0xe4c3e9853103b6)))))) (q (q (q (q (q (w 0x9cc1d4845b12de 0x1c5404886110e3e 0x4426081830c4e 0x252c31284dd0df6) (w 0x76e02986150c3a 0x130c288890d0c19 0x137400880910a86 0x120c313894b0c4a)) (q (w 0x14c30a894d0c3a 0xc941c7871f0c22 0x14c30a86fb03b6 0x24613c838c80a7) (w 0xef438f83a30c2d 0xaca0edc61311b2 0x116c00c8015115a 0x26740ed836112ba))) (q (q (w 0x1854139885283b7 0x26740ed86170776 0x14e37d801100a6 0xe4a0edc3a30e3d) (w 0x8f41a14329932a 0x1f141f7832a86f7 0x14e00880530657 0x159605880130169)) (q (w 0xa9237dc1c30419 0x6dc10847b9845e 0x13a42a48980915b 0x143c46c861d0c26) (w 0x240638a86270c2a 0x106a26bc40509ad 0x101426c441b8802 0x10f6200843c89b3)))) (q (q (q (w 0x11ca220c4010881 0x100c23844738806 0x22f619288bc88e3 0x10ba090c0e30241) (w 0x14440f5442f87f2 0x8d610a823483d7 0x98a132c21704c9 0x38c0914263842e)) (q (w 0x48e1fc843081c7 0x11aa218c3fd099d 0x86417f43fb87f6 0xbee10c82fa85ff) (w 0xfaa17ec21905f9 0x3941f443eb81ca 0x39607283ec87d3 0x245a1f6c03b1165))) (q (q (w 0x7ec21f446b8776 0x133e28887f6887f 0x1bf23fbc03d115d 0x8040d746fd88ee) (w 0x22be1de83368403 0xf4a459c50f0705 0xeec497490d877e 0x247623b8492922f)) (q (w 0x25aa497c4ed0a85 0x153400049418a6e 0x62a780008a9b 0x39a2a7c55301cd) (w 0x157c10f40e78aaa 0x87e2b1821e8aa7 0x13ba244c58b0911 0x165c2bd44ef8b2a))))) (q (q (q (q (w 0x157e2cc856e8aab 0x15f22a9c5990aa5 0x164c2b045638b26 0x87e2c6821e8ac3) (w 0x26122a6c5790a99 0x156c2ac456f8af2 0x62ad80008ab3 0xfa21f5c21b07d5)) (q (w 0x86c07243e98436 0xfae1fb83ea81cb 0x3921f4c3f707d1 0xffc1fa40e587ee) (w 0xfde088841a87eb 0x1c7220dc4051179 0x80c267455b89c2 0x133e1df890e8407))) (q (q (w 0x24122bcc0190fc9 0xc14480457b8782 0x186c029822d0606 0x184413487088afb) (w 0x187437f848305c6 0xb44134897685c7 0x1bf22c5c3c30c22 0xaba2c6c2b905ca)) (q (w 0x143c48c4593845e 0x18742a386270c4a 0x162c00882e30e2a 0x263a171c6150afa) (w 0x115c1f285490a8e 0x184c22b88f704da 0x44171830704da 0xb8e2be822700a6)))) (q (q (q (w 0xb8e17180110655 0x150a2bec0d50b7d 0x20a427e458b88fa 0x1894262842909ba) (w 0x15242a384bd0c42 0x1656171861d07e2 0x184c46c84e91215 0x185428c85950606)) (q (w 0xb8c30f861d08fa 0x229a2cac61b045a 0x8b42ca83050746 0x14642a145958c36) (w 0x166613083828b2f 0x10ae215842d0ee5 0x1dba37ec70d0709 0x9ac159470d83d2))) (q (q (w 0xf0c30882d1007a 0x151c31287151232 0x187423e86150a32 0x1c762ca82e30c3e) (w 0x25343f2c26f0721 0x24061338242917b 0x22f448088cf0a85 0x143418384dd0b1a)) (q (w 0x189c4c686210c4a 0x1c741d285490a8e 0xfc430d8595044e 0xb8c30f861d08fa) (w 0x165618d88ec8b1b 0x1c7625f831d0985 0x165a45ec2610891 0x1f8c2a1459788fe))))))) (q (q (q (q (q (q (w 0x240623f854291db 0x150a482c37b0c21 0x1124310490b8e8e 0x229c30a490f8c3e) (w 0x184446783c30606 0xc1418188d89297 0xeb43e9852c92a7 0x189c230850d072a)) (q (w 0x2576270860a92b3 0x18943f187150a86 0x1524313850d0a8e 0x11224b5c2e30c3e) (w 0x7c42a8496d87ca 0x25d604380b292df 0x261637887d3041d 0x252e30f89591295))) (q (q (w 0xc841d1837b11b1 0x263e3e688d892b3 0x25644c7836106f5 0x18844b589531296) (w 0x8b42c682e30a92 0x7b446e42e38c36 0x252e480861e91bb 0x1c5a3e3c03d0f8d)) (q (w 0x1524a9c5bf0de2 0x27e04f80a3033e 0x13842a1419f804a 0x60c17a84c092b3) (w 0x26560e184fe931f 0x18324cbc50d0a85 0x8342ef81e9010a 0x1fc2ef499d8fea)))) (q (q (q (w 0x26760e1899d0176 0xf0c30882d10f8d 0x233a4d0c61511b2 0xa14168838d060e) (w 0x99c4bb49a3874a 0x9bc1c64977919e 0xe944d18977060e 0x1634171896b1342)) (q (w 0xe543e9852a85c7 0x185428a83ad0c4e 0x189c31184c70746 0x1894171861b045a) (w 0x25ae1f284ae8b1b 0x185446c83c31209 0x25de13088b2920b 0x18322c6c5470b19))) (q (q (w 0x1dc1c249a1902e 0x269623c84929347 0xe6c4d3c1f30a55 0x18944d4c4c70a2a) (w 0x1d3c03e88e09357 0x11e44d585df0a86 0x145426d861105da 0xb8c31186270c42)) (q (w 0x1f43cb49ad8c4a 0x1834414843e935f 0x26ac2ef8627135e 0xf8c4d682df0de2) (w 0x188c31386210b1a 0x15f24d5c62505c6 0x35c37882130386 0x15f605c80d10fa6))))) (q (q (q (q (w 0x26ae31086251356 0x11ca06dc0db12a5 0x26b622e8953827a 0x11e42a149af88ae) (w 0x26ce26d86111363 0x1fca4dac51511fd 0x189426d86270386 0x26ac1b985bf0696)) (q (w 0xb8c311861b045a 0x286050861c9357 0x16224d5c5491355 0xe422c4c3fb0ade) (w 0x25364a6895f92be 0x25324dbc2730721 0x15f6310858d0afa 0x18924a6c4c70e25))) (q (q (w 0x15f64d586150afa 0x15f24dcc2f50665 0x26cc310457d8a92 0x26ce31286270a16) (w 0x243c39083e70c39 0xaa6154861f07ea 0xaa2487c50b11fd 0x188c30d825f04e6)) (q (w 0x26ee23a85428553 0x189c4d982a910f1 0xf8c17186230afa 0xaa64d586150b1a) (w 0x26c24d9c301114d 0x142c310862509b6 0x23b24dec2e30c46 0x1844441839104e6)))) (q (q (q (w 0x142c15483e1137a 0x189426d858d0c4e 0x26ac30a82e30c46 0x150a154c5490afa) (w 0x267431349bd8a2e 0xc641b985bf071e 0x26ac30a857d0552 0x18942c6861b045a)) (q (w 0x189c41488a08553 0x136c482861d0852 0x1d821b9c5490c42 0xd04473457d81aa) (w 0x20a601e80b3016a 0x20a406889a90bbd 0xf0c30883730c4e 0x21ca1b9c61511b2))) (q (q (w 0x22405948298386 0xaca473c03d1143 0x239c1f0890584ea 0xdcc4d988cf007a) (w 0x1f3446743738c46 0xdcc1b0831911b2 0x186c11682e30552 0x205a154c6250b1a)) (q (w 0x119c3b943738736 0x23fc312446788d2 0x16364d8862088d3 0x26ba3b9c4e30a85) (w 0x151c15447cd84e6 0x136c28a89b08553 0x37405c80da902f 0x37610e82fc81b7)))))) (q (q (q (q (q (w 0xf3210ec98708ad 0xa6e2a183830536 0x189211ac0050469 0x145423442fd902e) (w 0x10be084842e902f 0xe0a46cc2f90535 0xbd410e48e785ea 0x1f1210ec05307de)) (q (w 0x143c2c648ff8236 0x26a63b285be933b 0xe0c11782f50685 0xc341a149ab8de6) (w 0x1e7c09c83fa935f 0x10d420f41398a4e 0x2e41e843fb8476 0x15842c38138937f))) (q (q (w 0x183c30c82bb0273 0x1d9426383d108fe 0xd5c1af85bf0c4e 0xbf431287e706b6) (w 0x3244d442fd902e 0x184c3b2c3cf0b0f 0x189426d82fd11b2 0x8ec20f42fd927e)) (q (w 0x1184195861e902f 0x13744a0861d08be 0x18841608627133a 0x236631282fd0c46) (w 0x24f44a0c3ef07f5 0x187c3118011133b 0x17c1a349a99202 0xa8c11a82a09383)))) (q (q (q (w 0xfbc1388456846b 0x8b42a184830c3a 0x188c30d80530606 0x26744d489010c3e) (w 0x257431189010c3e 0xbf431287e711b2 0x23661f7898c84e3 0x186c0088223127a)) (q (w 0xa6c17a82fd0c46 0x187214dc94b04e2 0x188c1bf893b07de 0xa6e17e829b1296) (w 0x9c414d87650e8d 0xa6e1f7845684e3 0x24ea138c93f04e1 0x12c17f42fd8e8e))) (q (q (w 0x1c42025c333066e 0x263217fc011086a 0xbfc111822f1372 0x1d1c309861b0022) (w 0x11fc30f83ef0fce 0xafc436804a85ff 0x91410f486d853e 0x12c17a857500a6)) (q (w 0x188c30786190666 0x8b418280528097 0xbfc195421f8c36 0x13fa17fc47f0c3e) (w 0x154c2c084fb085e 0xccc17a8090885f 0x244118842e8123 0xe42048c60f0c32))))) (q (q (q (q (w 0xe540484231802e 0x122c3f387470c26 0x189431184c7073e 0x187c30a82ff0c4e) (w 0xbf430e890b08fe 0xe74313409184e2 0x68c30540918122 0x2442c641a38966)) (q (w 0x14417d40918e8e 0x10ba028c4b1095e 0x9b422b42fb898e 0x20c1c842fd88da) (w 0x99613282a085ff 0x11fc30f827905fd 0x18541d085df0a86 0x136c1388627072a))) (q (q (w 0xe5404888a90c46 0x24613886150c4a 0xaec17d82f70665 0xf34241829f057e) (w 0x189430786190c4e 0x1d1c4d886130a86 0x120c21742f78122 0x161215fc2bb057e)) (q (w 0x26e446c42fb8aa2 0xa7e14f82bf0622 0xaec14f84cb10d9 0x189430786190c36) (w 0x11fc30f86270c26 0xbdc31187471362 0xa7e13884830c3a 0xf3215dc26d043d)))) (q (q (q (w 0x1d1c2a18091053e 0x21ec04183b8853f 0xbde11d8342857f 0x1d92217c1e90a55) (w 0x177a14fc29f0122 0xe4c041808d1342 0xfea2bac4c704f2 0x4e413e822d12d6)) (q (w 0x110c2ba82f50602 0xd6c30786190c36 0x131c245861506ae 0x4e649e86231296) (w 0x9e41108223057d 0x252c13ec30700a6 0x2441e381391152 0xa7c13886150fce))) (q (q (w 0x202a048c6270c4a 0x20c43d4139898e 0x2574048858c84e3 0x9e41c840918c4a) (w 0x189a15fc08d053f 0x24431183fb8a16 0x160609a845c8aeb 0x1444306827907de)) (q (w 0x88423945858c4e 0xa6c22e8011027a 0x16142ba476587de 0x94421045858122) (w 0xb041e9480b884a 0x187c286862690db 0x189a2c2c0910b0a 0x244419860d0a22))))))))) (q (q (q (q (q (q (q (q (w 0x14bc49280b0927f 0x33c499890c924b 0x187411989250172 0x21430987e70b0a) (w 0x14c11082230772 0x24fc2ba850d0c3e 0x189c288860d078e 0x187411989b90122)) (q (w 0x184c048852f0b0a 0x24ac30a45858fce 0x16160488585121b 0x784492c1950319) (w 0x187a499c1e31257 0x145c289860d057e 0x161445480910c46 0x25ae12f86f2927f))) (q (q (w 0x189c286827d0c3d 0x24449f8575078e 0x62425f45758b0a 0x2442ba890c8b0b) (w 0x15d604081e08123 0x70421f490d826a 0x124427e493f82e2 0x239e12f88e68923)) (q (w 0x267604885490c2d 0x25ce2ef87d312e5 0x167c2ef80bf1309 0x26144b98988930b) (w 0x2686388861c9313 0x119c0e081710415 0x14b429584cd0996 0x262606d898888cf)))) (q (q (q (w 0x1d1c4d4c99d0b19 0x1d941c488d89387 0xafc30649c58c36 0x1854286861f0a22) (w 0x271e4e186270a1e 0xe9c4c2808b11c1 0x143c30a89c7130b 0x189c4e185110c1a)) (q (w 0x267431080910c2e 0xaf615e8998933b 0x188c28584db1351 0x26ba4ccc6250c4e) (w 0xf8a4d4c2230476 0x8ec03549899312 0xc1c377898d045e 0x152411186250c36))) (q (q (w 0x1852035c2e306ce 0x188423c806b1172 0x185c4ce89990a92 0x18944ae86270122) (w 0x24612f839080d7 0x1642485c3671215 0xe841e845918aa2 0x26662a2806a92bb)) (q (w 0x8b22c6c4e50b1a 0x230a4cec3ab0752 0x32c2ef859f00fe 0x254a4e1c0b90186) (w 0x254e22b845d0522 0xf4214fc089053d 0x266431089c78582 0x270c30b829f072a))))) (q (q (q (q (w 0x15b43d149998c2e 0x266430a49c384ca 0x2726273860a9333 0x188c30f847f0a86) (w 0x3fc21049999332 0x27362a286209397 0x273e11d836d068d 0x2dc1a3802b0f71)) (q (w 0x188c1fd89988f73 0x1c9618c872487f7 0x8b24ccc46d08ad 0x107a4e8c36d06c6) (w 0x10e440b49d38872 0x107c1278970902f 0xc8414586f693ab 0xe36185838c8def))) (q (q (w 0xfee1fd854700d5 0xfec31185150b19 0x275e17a873a8b1b 0xb044ecc58707a1) (w 0x27762a2862113b7 0xe5c035858d0c26 0xfee30b83fb0c4e 0xaa20d0c1a109ad)) (q (w 0x1f222c6c223044e 0xfea3e4c48308f2 0x150a1fdc06b0a8e 0xcec02949df8f92) (w 0x1c441f7824f13aa 0x10e4008821c93ab 0x87631383970a5e 0x278602982510685)))) (q (q (q (w 0x189c1cb89dd00d5 0x2774274861293bb 0xfec035821d0c3a 0x1d94117896a843b) (w 0x184c274861d0e22 0x151431082c113b2 0xfec0358397043a 0xc1c4f0421d8c4e)) (q (w 0x10e415d876492d7 0x9f613e88a88577 0x18742a282790ec9 0x185413e861309d2) (w 0xfec30b806b043a 0xb0423089a4843b 0x259c19786f2934b 0x277430985450c42))) (q (q (w 0x9840358627072e 0x87610e86170c3e 0x276a197c55d07d5 0x8b22aec8a9072a) (w 0x15744e649db8516 0x184c276860a8abb 0x1ac1fd855d13bb 0x87630b821d0c2a)) (q (w 0x87428789df00d5 0xa644ea893c8abb 0x15744a5821d07f6 0x24022aec21d0a1e) (w 0x14c480c61f0a1a 0x874035830706da 0x24f61fd855d0c2a 0xbd4136829b0141)))))) (q (q (q (q (q (w 0x18540298011043e 0x252e4cb861e8143 0x1ac12c87c90142 0xfec2ae834b043a) (w 0xca2050c93d0c26 0x144430689b90116 0xd2c10e86171276 0x1874119855d0c2a)) (q (w 0xa641fd80a113aa 0x1302050c93d0c26 0x2732194c4d30312 0x189c480806b0142) (w 0x8742a140a1843a 0x27323e4c50f0abb 0x1ac3e4890188f2 0x8cc4d047c98c4e))) (q (q (w 0xd3c2b0493b845e 0x24ec132804b0ae2 0x12a430786190886 0x9941e4804a84cb) (w 0x1572025c4a91276 0x270a132c06b1202 0x259c1a7834d057a 0xb0415d861d0466)) (q (w 0x189c30786190916 0x25ac30984271202 0x124a15dc61f0c2a 0x188416082bb0a42) (w 0x143448084270a8a 0x9c02342bb8c4e 0x177c04280b2808f 0xac1e880b90186)))) (q (q (q (w 0x240449d82c1054a 0x1444306827d0c26 0x1854313850d0c3e 0x185c3e482650576) (w 0x273403583fb0142 0x2404025427d80d6 0x22a4309839f073a 0x187c30a827d072a)) (q (w 0x99415d86270a1a 0x185c10e80a10f92 0x12f2025c3fb00d6 0xfbc40b40a18612) (w 0x99605c8210843b 0x153a13ec4eb0a85 0x12a15dc0e50aaa 0xaca025c06b0a8e))) (q (q (w 0x97c2c9406b806e 0xf2606780b2857b 0xaf41c143fb806e 0x8f420f42bd8666) (w 0x157601b80b28a43 0x90a2c9c2f90665 0x1c7a3e4c2af049e 0xbd442949018632)) (q (w 0x24ee157822f0666 0x15b63d1856d04c5 0xb2c2b084c9095d 0x157c2b1848907d2) (w 0xe0c13f82630ae2 0x98e28a860f0c32 0x1f1a13fc72b0eed 0x1dca257c61712aa))))) (q (q (q (q (w 0x161c257861d0dfe 0x151430b804b0c22 0x12be31186270a16 0xf42264c4e50fa1) (w 0x184415988ef04c6 0x132417c84e50096 0x142c4c386270886 0x23b420382f90c4e)) (q (w 0x1394313850b0a8a 0x132603d80b284c7 0x2e447780c30bbe 0xae430883d10abf) (w 0x1f42131c04b04c6 0x184c27282630dfe 0x151430b8615095e 0x167a131c6230c4e))) (q (q (w 0x157c1e882cf00d6 0x1884025861104e6 0x23b42af89550a8a 0x189c28582631392) (w 0x185c02586110a8a 0xbe415e42638c46 0x88c11b89ae857b 0x157e1908900895f)) (q (w 0x255402587c70c21 0x9a44cc45618b0e 0xfcc4aa89228ac7 0x12c30885870ac2) (w 0x145415e45618c2e 0xaf6025861109b6 0x15c613988830721 0x9cc15988ef079d)))) (q (q (q (w 0x184431182bd0c2a 0x1f9c4b286130096 0x98c31286170ac2 0x158613a8776857b) (w 0x1c822c3c4c70f3d 0x14843e384a104ae 0x13fa250c61b047a 0x189c26383350346)) (q (w 0x187c28984db05f2 0x184413a893a8347 0x68c30a84db0096 0x128430987e712ca) (w 0x189430b804b0c22 0x188c15e83f504c6 0x68c2c5861c8347 0x136c15e861f0a26))) (q (q (w 0x68e31182630c4a 0x98e0b681710aa1 0xaf630e84eb0c15 0x150a250c23700a5) (w 0x10c230cc6ff057a 0x222a2c7c56f0b1e 0x9cc3b24773850e 0x1e8e01989048f3f)) (q (w 0x143c30f879f0c29 0x27623cfc6270a1a 0x1d92480c7c70572 0x97c035476584ee) (w 0x184448089dc80d7 0x1e7c3b288ed0096 0x10c23b2c04b0c22 0x94415744318b22))))))) (q (q (q (q (q (q (w 0x1e7e13b82b28b23 0x134425e49018066 0xd0a49dc303120b 0xb6c48044a18942) (w 0xacc16a821e85b7 0x87e139803305b6 0x87c2cf82cf12f9 0x188430c850f0c2a)) (q (w 0x185c0d186270eca 0xaf44a5804b0c22 0x185c31387650dfe 0xf3c30b421f8346) (w 0xb5613482ae857b 0x8b2169c2d31071 0xc0c30d80111322 0xb6444740118942))) (q (q (w 0x187c286858a85b7 0x162e12f88b28943 0x186610f85450c49 0x186c116830300a5) (w 0x884113837680a7 0x1d9600d80b286ef 0xd2c15e4839856e 0x223e44180b2857b)) (q (w 0x185c477c0b911de 0x25940258611057a 0xb4a15ec6170696 0x24f61bd87c70606) (w 0x8dc3e5494b8c36 0x44134805292ab 0x4416c89548023 0x252c30e84dd0942)))) (q (q (q (w 0x46313804b0c22 0xf3a16cc1950315 0x1f9c025861111de 0x13c43f3896509e2) (w 0x68c30b82bd0022 0x2272008c619043e 0x60c25f41a3850e 0xe5404187a6843f)) (q (w 0xe5c30a83a10bbe 0x184430b80110c4e 0x96439040118096 0x8e44e942bd883e) (w 0x186608580fe8943 0xcd23f3c28d0459 0xbe4397489d85f2 0x23be1b789c08e5f))) (q (q (w 0x261c157494b847a 0x1ddc13487e292cb 0x16343c38897121e 0x152430d804b0c22) (w 0x25ae00885470c4a 0x1c84157826907e9 0x136c254872f0442 0x24444ca85be8e5f)) (q (w 0x24d44b586130e5e 0x18442c687870696 0x136c2a4861b0096 0x442a38625098e) (w 0x16343c389648e5f 0x186c02586110022 0x22e249ac6150a1e 0x442a3862509b6))))) (q (q (q (q (w 0x1bfc11c893492cb 0x12bc30982f912ca 0xf8c1ca83af0552 0x16343c384a90e5e) (w 0x152430d804b0c22 0x1f2a397c6150022 0x184430d858d0f0e 0x260249ac0110096)) (q (w 0x25543a389350472 0x1e1c397862305c6 0x186c02586110b1a 0x143c00885470a92) (w 0x188406d86270c2a 0x442a386250a92 0x1f8c2a384688e5f 0x442a4861f0a1a))) (q (q (w 0x242e485801088d3 0xb8c48580db07c5 0x1f8c28684690c46 0x1cbc1d385710c3e) (w 0x15242a386210c4a 0x1844008858d0f0e 0x36e313861b0096 0x177c30a839b0a55)) (q (w 0x131c06d87d30a16 0x189c00885470c4a 0xaa411c83f288d3 0x9cc1d282af12a6) (w 0x136c23488ed0ae2 0x142c2a485470c4a 0x442c687870952 0x189c30d804b0c22)))) (q (q (q (w 0xf9447b84508553 0x16fa228c9c50f9a 0xb8c06d837512e6 0x151c31282a90c46) (w 0xedc4c444698022 0x12c308858d0f0e 0x188c17182210c36 0x18942a486210552)) (q (w 0x11a406d80110a8e 0x1cbe11b86ee81b7 0x16343c384510ae1 0x18942a482210c36) (w 0x36c39786130a8e 0x188c00882e308d2 0x23b402586110552 0x11a406d872f0e8e))) (q (q (w 0x188c171804b0c22 0x442a385490552 0x18544c2857081b7 0x1444287861f0c1a) (w 0x152431080db0a1a 0x1844008858d0f0e 0x46313861b0096 0x112a025c3e50821)) (q (w 0xfbc39040db8236 0x114601784c88553 0x32c06185a10bc2 0x249c31844698172) (w 0x15c603d80890bc2 0x4ec0ca810b01e9 0x7840f1815d02b2 0x163638a873f025e)))))) (q (q (q (q (q (w 0x33c2f083a10c85 0x18b41e982c30b42 0xe4400b82750166 0x18a22b8c571072a) (w 0xf3a306c1e503c2 0xe5c32145718ae2 0x182c3b581588c3f 0x1632305c15f02ce)) (q (w 0x188631b81ff0ed6 0xf3a3a3c5190c75 0x15c62b886310c3e 0x187e13a87af016d) (w 0xef4318862f0112 0xf1c42f882d0776 0x217e49883908f5f 0x1dac01e84870c59))) (q (q (w 0x23de099845a91db 0x7822b8c7af0ae1 0x1ebc1e7490b825e 0x178404486310732) (w 0x275c1c2492780f6 0x19043c9835f0b82 0x18b4160863d0a8a 0xd2c1e882b91106)) (q (w 0x18c428e8399124e 0x21c04485e10c52 0x1ebc1e3807500f6 0x118422d863a870b) (w 0x1c34306492788be 0x594321860d841e 0x125a498c4690c42 0x18f443b82c5124e)))) (q (q (q (w 0x24c431985490c86 0xf400b80150c5a 0x10c009876b11da 0xe5c1c886308ed7) (w 0xbc2d048ed872a 0x70c320476b8ed6 0x11a447683d09263 0x24d602f85c091db)) (q (w 0x14b24b2c13103c5 0xd7c49a4927924e 0x1e4e1e386410f26 0x11721c2c4690709) (w 0xe6c493446987de 0x152432187cf0c7a 0x18c428e83850c66 0x6c04486290bc2))) (q (q (w 0xe16043807b0032 0x83a43ec47510f9 0x5cc109492782e6 0x78a109c1f30386) (w 0x84c2e04935826a 0x190431e85a10bc2 0x35c06880d50c86 0x2cc05c85470a92)) (q (w 0x1832109c76b070a 0x151431e86430c16 0x163400e85710f26 0x2cc05c80b70c6e) (w 0x84c319876b070a 0x16822c6c76b0566 0x26fc319460b924e 0x1dac1c280b30426))))) (q (q (q (q (w 0xe5c3d386308c1b 0x84c3198385072a 0xe1405980b907a2 0xae410986330ed6) (w 0x1ebc319458d8b1a 0x163432147af8426 0x143440c458d8f5e 0x2dc3c985709033)) (q (w 0x18cc3b580b30172 0x182a2b8c3850426 0x18341d085e1019e 0x2cc05c86210f5e) (w 0x18f4160876b070a 0x163431685710a8a 0x15c632182130c66 0x168400e82c311d9))) (q (q (w 0x178431480cf03c2 0x79432181f303d2 0x1ebc2c6862d0ae2 0xe1405982130c66) (w 0x7d407a42138ed6 0x59c10741f583ee 0x6f40f7820c8ae3 0x8340c8852a8b1b)) (q (w 0x58c2a7460b83de 0xeb4116454f82c2 0x138c4de460d875e 0x1c2e134870a8c43) (w 0x7843b5c19503c5 0x1ebe31b80f48f27 0x12f20aac1550c31 0x7a191c3230632)))) (q (q (q (w 0x5ec0ac46198266 0x25ae09881e091db 0xc8a4b9c1650e19 0xc64184432387de) (w 0x2164080815c9303 0x261e1908884930b 0x1f44c4c0d10165 0x265602082b49323)) (q (w 0x266614d83ef1359 0x26860c484d3097d 0x22724d6c0fd02ad 0x1dc101489d89ca) (w 0x26e61308386935f 0x112a4dec5410419 0xf9422649c1823e 0x271614588829387))) (q (q (w 0x23c2226c11f0899 0x204a4e4c0b902be 0x6dc10649cd8112 0x6540fc49d38a82) (w 0x274a4ebc13f13ab 0x6dc0d549d983ce 0x1644eec5390a82 0x17c2e6882d13bf)) (q (w 0x210c01d89cd016e 0xe54217883093c3 0xc1c260838f098a 0x27840c181870d6a) (w 0x2734409882d0a66 0x7944e949e19086 0x19343db89e383c2 0x2e441685cd13c2)))))))) (q (q (q (q (q (q (q (w 0x273405b80b300be 0x278601d81491086 0x1be414784a505e5 0x9d43ed8783111a) (w 0xa640a480d30f6e 0x2e44e9428f8116 0x2784326828f0b9a 0x1732147c2130076)) (q (w 0x2e402f863313a6 0x279604380b68f07 0xec14787450f06 0x2794326428f8c9a) (w 0x29c3db81e08f07 0x193401d81490f06 0x1932147c28f03ca 0xec147878392ea))) (q (q (w 0xe4418d89da851f 0x279612689db8726 0x9d404488b7111a 0x1fc24f0c9e10d5a) (w 0x6640c547f1894a 0x26124f3c4c3097a 0x27240ac49e98032 0x2dc05a828f0032)) (q (w 0x1052147c5ed0076 0x1ec14749eb87ce 0xd1a147c03b016e 0x22b2392c2b50e4a) (w 0x57c00c80b30172 0x17342a0815b02ba 0x27843a2863300be 0x20724f6c03b051e)))) (q (q (q (w 0x173402c85390a82 0x27843a2863300be 0xa3e4f680f7051e 0x6445b823d1309) (w 0x204a4f0c0b30036 0x27be01d89ed9142 0xc1c25e81990985 0x6640c584c28333)) (q (w 0x4bc4994199860e 0x17c4ee85c693e3 0x57400c80b700b2 0xa3c1de83bf0ce6) (w 0x27ce41581870076 0x27cc323808b13e1 0x27ce409828f077e 0x21ec00b801d02b9))) (q (q (w 0xefc339881313e6 0x1c324f9c28f077a 0x203c41549f582e6 0x274443581ac93ef) (w 0x14e42a0833d1136 0xef41df86730cf6 0x27cc07b8813051e 0x273401d80b700b2)) (q (w 0x1bbc20e83f090d7 0x150443589f70332 0x27cc07b88130a72 0x273401d80b700b2) (w 0xefc32383bd0ce6 0x27642f3486b851e 0xa24f9c0b9019e 0x7c14881410132))))) (q (q (q (q (w 0x4cc22d81590722 0x191c4f9886b04f2 0x17c2e389ef1026 0x19cc4e6803b016e) (w 0xa614783bf077a 0x171c014812f13c5 0x273401d80b700be 0xa3c1de83bf0ce6)) (q (w 0xa641689ef0172 0x832435c68f13b5 0xe4a4edc541104e 0x22dc02080b70682) (w 0x2234126886b04ea 0xa3c1de8275116e 0x192a435c0890052 0x1ec2f580871392))) (q (q (w 0x56414783bb10d6 0x10405a80b70032 0x8f445b49c98052 0x564086801d0202) (w 0x26124f7c04102b6 0xad4159823d003a 0x172c2a088ac93e7 0x1a244e4863100be)) (q (w 0xa3c1de83bb10d6 0x1a9a4fbc15f0172 0x3ac0c584c3101e 0x8f41a0810107e2) (w 0x3dc099801d116e 0x1f6c0ad81590c96 0x10429c854113ee 0x1a244e4863100b2)))) (q (q (q (w 0xa3c1dd886b077a 0x21ac34489e10052 0xef41dd80290082 0xf441c4029851e) (w 0x109408880fe8203 0x1df405a428f883e 0x6dc2e5805f1073 0x27642f5486b8e8a)) (q (w 0x21c2e5807b0c96 0x1fe405a80b300be 0x272606485ca8ff3 0x21ac41c805f0ff2) (w 0x1fe6318869d0e8a 0x1ec2f680bb13b1 0x1e0c02f85cd0c66 0x1d143be80b50166))) (q (q (w 0x23c23bec7f90776 0xc7c0384783817e 0x20e606288728ff3 0x21ae0b280c511a9) (w 0x235605982990efd 0x235646a80890ef9 0x21ec415883b13b9 0x20b42e68017002a)) (q (w 0x2734058805900be 0x1df446a884313da 0x235614884729077 0x60c0c381e30c8d) (w 0x27664e680b091e3 0x21ec41588f113b9 0x84c2e38017002a 0x27344ec805900be)))))) (q (q (q (q (q (w 0xefc1de877d0ce6 0x8f4212483b9076 0x20ee01e883a884b 0x150404588490f69) (w 0xadc4f282b29093 0x20ec450877c91e3 0x20ee11d822c8efb 0x27aa4ecc23d051d)) (q (w 0x277607d85390a7a 0x18544ee845d0d45 0xfcc31880290776 0xadc1178751047a) (w 0xeec00d8019065a 0x1e324eec4a90112 0x185403a86a30406 0x1aa2101c0290776))) (q (q (w 0xc0c214834506c6 0xa34352822d123a 0xae422d845f0936 0xadc3a882030eae) (w 0x643c5832d1106 0x192c03d85eb0036 0x1df40538089010e 0xeec4ee86a70776)) (q (w 0x59c30b42038112 0x2e43b747518052 0x7b43a887578efa 0x193403d85ed0f1a) (w 0x80c3598089010e 0x6424d845a8f17 0x1e3224dc8830036 0x1e2c24d86b1135e)))) (q (q (q (w 0x185c34e85ed0c9a 0x22403d80870406 0x6e442542038052 0x1e2e10180b68937) (w 0x22b248ec4270929 0x1df405c854102e6 0x27760b388ac935f 0x279605c89e18a82)) (q (w 0x167c06787d313a5 0x2e401489af13ca 0x60c46b459f8efa 0x7940f485c303be) (w 0x167c2df85410ae2 0x1643be80b90052 0x167e10180b700be 0x150431389dd0bb5))) (q (q (w 0x17c3be80b90052 0x84c2cf8203016e 0x16b41dd85aa8b3f 0x17341dd85ca8c4f) (w 0x185c1dd86148fa7 0x100429086bc935f 0x9d443f49d387fe 0x18744f2863893d7)) (q (w 0xa44f5805f0ba2 0x80c3be859f016e 0x278e05c89e28c3b 0x14f44f1844d10c5) (w 0x252c3e9825f0a66 0x1df44e982b5050a 0x9dc43383e5003a 0xa411e8203051e))))) (q (q (q (q (w 0x167c30e886510fe 0x18cc1dd86308b3f 0x219e01489ae90cb 0x167e30e88650b3e) (w 0x8f443f87251229 0x1acc1dd86a48c3b 0x245607d84128e4b 0x22b24a5c23d0845)) (q (w 0x1504170862702ca 0x189e433877d0172 0x7940f481e110c5 0x189c159801d13b6) (w 0x17c3e985450f1a 0x2e443287250f16 0x167e2cf82030efa 0x167a313c099003d))) (q (q (w 0x1c32101c2030c3e 0x34c2e6459f82be 0x187e0b281c30b5a 0x1c9610189cd016d) (w 0x14cc29e89c30331 0x239408f81cd04be 0xe4c13c88e30052 0x204c392877d014e)) (q (w 0xefc2e6478b8406 0x17c4ef878d8b8e 0x1c94416882b030e 0x21823c5c78b0406) (w 0xe4c00e878b13c6 0x20b43be80a71026 0x80c392805f0f1a 0x235c14788688f17)))) (q (q (q (w 0x6540f0813507ea 0xa44728183031a 0x20b43be80a700b2 0x1e2c18387250682) (w 0x20c23e9c2031026 0xe540f2882f0b0e 0x66c21e8508905f 0x151414781f901d6)) (q (w 0x6841dc8221105e 0x4ac1fa83910136 0x78c0ef8135003a 0x1df405380290fa6) (w 0xc043928341067a 0x204c3c583071056 0x51c00f41a18406 0x1d74418478b827a))) (q (q (w 0x684430877d0172 0x1c9402f878d105a 0x51423941a18406 0x16b41df85a68407) (w 0x1c340f088608e4b 0x2e42a0820f03ca 0x59400a877d0152 0xa4472802f0e4a)) (q (w 0x68401e81a11062 0x2a401487848153 0x1df405c89728053 0x2a43da869b0052) (w 0x46c00f41a1877a 0xc6c1dc8293029e 0x260c0308391019a 0x1df429e854104ea))))))) (q (q (q (q (q (q (w 0x22c05b80291086 0x5a40d080a90e8a 0x2a4421803d0052 0x17244f0862e82d3) (w 0x2e40b485a901a6 0xef401480a90efa 0x68613a88f082d3 0xef4421808b0d1e)) (q (w 0x2a43a281690056 0x1d5c0f4869a82d3 0xef40b381690f6a 0x1ae40b4c0290152) (w 0x1d443b7472583d2 0x1c943be80b902d2 0xc2e18d830a8e4b 0x2a43a8c7810efd))) (q (q (w 0x206435c475782d2 0x1dfe04581a08ebb 0x1d5c0b486ad1086 0x2a43a287250f6a) (w 0x1a541de86b282d3 0x1d120b4c1690152 0x1ab405488430342 0x2a41de8751077a)) (q (w 0x212430f870c8343 0x1ed4014877d0172 0x1d1403f85ed0116 0x1ae435b81a10152) (w 0x6860b48545077a 0x2e406986fb0b91 0x17a230fc5450d32 0x1a6c067861f03e6)))) (q (q (q (w 0x33438b85c88c3f 0x1a6c05c81f30bd2 0x16a40b285450d32 0x6842a0877d0c3e) (w 0x83c01480a902d2 0x68430f85a902ca 0xa43be80b90a82 0x206a014c0a902d2)) (q (w 0x59410740a980b6 0x1a9c26386aa82d3 0x35c3fd85aa8343 0x1aa230fc0290782) (w 0x236c30f81c30a8e 0x187e01483c101aa 0xaca38bc5490051 0x1d94464802905be))) (q (q (w 0x27d2392c8c9007a 0x126c4694745817e 0x1aa404380bf0f12 0xa401e85470166) (w 0xf0439285ab1192 0x13242f5449b8c3e 0x232401e861f0936 0x1d14469449b8782)) (q (w 0x1aac03d80870bd6 0xb7416f88df0b56 0x1de405988c90052 0x220c24d877b0782) (w 0x1dec1e087790166 0x1aaa24dc8c90936 0x187e1e085410fea 0x1aa2392c5410fe9))))) (q (q (q (q (w 0xa42a3861f0386 0x3442f580b90782 0x126c06a88db0782 0xa2422e449b8052) (w 0x245c359461f88b2 0x22023a2c6e70d4a 0x11bc22c475184da 0x1d5e23d897888df)) (q (w 0x1de631884ed0d11 0x187c22c820303c1 0x95412b85088407 0x1df636380f48ef7) (w 0x78a3c0c65101e9 0x131c1b947858116 0x1e3600981588f13 0x7823dac08703c1))) (q (q (w 0xbe425947d38f1a 0xe2c18d830c8967 0x204e162887c8ff7 0x7cc40dc39b1031) (w 0x20b61cb88189057 0x1c52417c2c307a1 0xfbc21048318076 0x44c08681569087)) (q (w 0x218642d87ba9093 0x782431c31b0611 0x1a02092c1250276 0x17ea432c2c3059e) (w 0x2d2433c3970732 0xd7c2e5486981aa 0x15fc1f548818d52 0x22c0f048d38aa2)))) (q (q (q (w 0x185c102863291af 0x17ac1d086aa91b7 0x21bc34148df90ce 0x16ec26385b690df) (w 0x23961a584fe91c7 0x21c059801503c1 0x18bc102861292e7 0x270e01682a4935f)) (q (w 0x25d24e6c2330c71 0x1f43d448319062 0x24a6167892892eb 0x2c24e6c9cd115d) (w 0x7f42f049df80c2 0x278e0fe863093c3 0x27961108223076d 0x1aca3f6c8df0fd9))) (q (q (w 0x1a923aec6b10eba 0xc40ac49eb9032 0x8b24fbc12f13db 0x1e32172c2e505d2) (w 0xba60ee81e3027e 0x12624fcc12908dd 0x88417849fb88f6 0x540ad42ef85de)) (q (w 0xbc6089810d1092 0x212624281671161 0x268a4fec3c31369 0x2141c749a38a3a) (w 0x964127871093ff 0x280e23d85429403 0x80a502c4411395 0x5241474a078a8a)))))) (q (q (q (q (q (w 0x282e13982b29413 0x283616f80390565 0x1732507c2570881 0x1ada508c35106aa) (w 0x284650885d906a6 0x284e345835f0b91 0x2856111822705d9 0x28465088a130d31)) (q (w 0x1b82509c3991345 0x9440334a1784c2 0xd4c35a4a198686 0x540ab4a1b8bae) (w 0x287601d80b482af 0x1d6a4f9c03f13e5 0x55c0ad475b8266 0x454088815a82af))) (q (q (w 0x642528158822b 0x5cc24b44a59106 0x1f6601d87d8892f 0x18ba457c233115d) (w 0x4c44894a1f83fa 0x18f4160862c9227 0xa36146845a9443 0x1d32511c4810a85)) (q (w 0xd9c4c3474d8902 0x8841138378930f 0x126e196849a86f3 0x1fda512c33d1301) (w 0xf0444e47f787ae 0x15e61ff8578913b 0x164a4b0c50f12c1 0x146c4e044e589ca)))) (q (q (q (w 0x26363eb898c8b27 0x4e246ec51111b9 0xff42c741398a26 0x15b610b856c87fb) (w 0x24e22c7c1fd13b9 0x7f445649c18186 0xfe61fc842a915b 0x22d2215c47f13f9)) (q (w 0x7fc39a48b588ea 0x27f61dd83ce93bb 0x12ba1e0c3c109c9 0xefc4e344af86da) (w 0x164e240859289cb 0x26c2436c3bf10d9 0xf0c2cb43bf877e 0x1bee06486fa8b2f))) (q (q (w 0xef411982c31385 0x1c7426c84be877b 0x26c61398a0c89b3 0x1c424a3c477128d) (w 0x9cc47849c3847e 0x1a1c16185ba938f 0x28a60998158944f 0x28ae34382330db1)) (q (w 0x1102516c0190f19 0x1bb2517c4211016 0x1322518c6d90852 0xec4444a338076) (w 0x28d625d83f29113 0x28de03f8231123d 0x48a51cc0130161 0x3402442fb85f6))))) (q (q (q (w 0x16b41628676801b 0x116430f84729477 0x1b5421486e8947b 0x290636580f4947f) (w 0x1a6a398c2770e61 0x2da521c697098e 0xfdc15a4a4580b2 0xebc44b43f782b6)) (q (w 0x1b1c26386ce948f 0x292e07a8a498d96 0x1b8a526c3ff01e9 0x1aa2527c6e7098e) (w 0x1642528c5f90736 0x1f4a2c8c43d04ae 0x10741584a538262 0xc1c25e42b18fde))) (w 0x295e0f9881894ab 0x222a52cc2791305 0x222e1a28349049e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1842008533760098310),(6,7674566195825435852936),(8,95663820357678),(20,1835103),(35,53199119357155448965939336),(37,8375353294700285845542),(40,6855756539071442077305746848661588),(41,73450914479689449346547758),(51,8486475169637500305608),(53,114363102011467),(72,120960977158219),(79,66498742218954119836795020),(80,9003105606939157643476),(84,36574359866791184122036249),(86,84672664223889),(109,6309335972843594014818),(110,12470512451469747757074),(113,1342130966965354539),(114,194621209395299),(115,14905419600110310195234),(128,13893157024),(138,128104850071694),(139,534850549165912247018506551433),(144,1342130966160048171),(145,13282196222757367775272),(146,842269349196808334),(156,4612231017211802509404),(157,103915594293390),(170,11879637135),(171,11812593830),(180,279256165400182801),(201,12483764403),(204,1094498968963571898),(207,66498742421617752537251992),(208,1089990964712218714),(209,1026942225236975816),(212,35667554709024130099240998),(237,8670983144970466771151),(245,563016481123033141),(250,1026924631440031901),(256,4353697344013394558998),(257,8855495625550381531290),(265,54),(270,9187573052624927908041),(271,134156727894067),(280,120960977158287),(282,6612337908430164117279736798462024),(289,8486466158589753508040),(305,15089945614031377539106),(306,88514847244336),(312,1094495120404332701),(318,4501501006575298920503),(319,1040449725382910150),(326,1058460825156141226),(327,127008761233582),(333,1094504467595583690),(335,15772385499),(340,614091710584585833374241325254),(344,4868365158278864008908126553432206),(349,282282369181081190045405478946),(350,74962256293719262833090758),(351,129207382007995),(361,1085492868750647503),(362,1058460275534569670),(364,12685099187),(365,1085485721589465289),(369,1094498417932353582),(370,1026944424327389329),(371,1085492869623087313),(372,842270998598623402),(375,1080987069898670224),(376,12416573609),(379,1040450275608510665),(381,2434149150677748454006948261855266),(382,1085496717980950733),(383,120960977551517),(389,133055739773139),(401,1094503917571219669),(404,1121529911972421813),(405,133606502392039),(407,282281160255261593010564563010),(439,1026940026482163865),(441,4612208499212188868637),(443,1117015867454570701),(444,1008925627905581208),(445,1040450275608510671),(447,15839617250),(450,1269814),(454,8929215044004330766538),(473,123160135155868),(474,12550668438),(478,33249260505578484384784401),(479,4501537040870077489214),(480,517963990832963654),(484,86321998733454),(500,194620672491619),(501,194621209362531),(502,15772016806),(504,15705358563),(505,16242229475),(506,16242262243),(507,74961997935707891241967758),(508,2454431560583041301546289728946210),(509,113809990828177),(510,297140974714950986839901093940),(519,8375353294700285845574),(525,136355885326525),(530,1040455773166624934),(533,4464630038624838737982),(535,563017031415988283),(536,2434178864865468816020628893401122),(542,1080992019110232232),(543,68723436617776),(544,1117024664621220008),(548,563012083009732682),(550,36876296263881447094837295),(552,10738704529),(563,170161456641856318416019719584051129450530),(564,1094503917571096746),(565,563003285842771994),(567,1085496717980573866),(568,131957302050988),(569,131957301805228),(580,118478862892864009660907566),(584,36574359997423614486315057),(587,508967238280806417),(589,14630510679),(592,1121523315976560841),(594,1085481321395085454),(599,9187568539678377894089),(601,36876591452328370083913778),(612,10738704526),(615,508960089509019662),(618,4612235510914348630090),(619,134706416484532),(620,1117026313418735794),(626,508960090381475872),(631,123314861355260900778098742),(656,1044962122311327951),(678,1823994135250616326),(679,14315123789751940145186),(680,15089887040847405711394),(681,14499591248083033849922),(682,3187043),(683,113811198918822),(684,3350827),(685,66524144877606),(686,113810192154769),(687,1058466323519676623),(688,1040451924875935951),(689,1085496717980852429),(690,1310870),(691,15052993570294320398402),(694,32040223946947669793529928),(695,14942313105852063088706),(696,508940846780244000),(697,3187027),(698,103366643761309),(700,133056746512539),(701,4243165518152532975642),(702,123709487784078),(704,129207784521915),(706,1099011914909311157),(707,563016481593065532),(708,2271899778577775247328590166507564),(709,7489941095562720534610),(710,563016478035976224),(711,508936997617008665),(712,8855486620551492485288),(713,486447590205251631),(714,133605831188693),(715,531483586009358398),(716,36876185524866912287866959),(719,97315168149536),(773,4612235508163623165984),(774,1026944424931295389),(780,8670879537985821458572),(782,8523422700980246069390),(783,129207784546474),(784,4243246589543365197883),(787,66800604784014498437742734),(887,1094495120471548102),(888,95667176218673),(889,508960089509019718),(890,126457662546031),(891,125359158403281),(892,113813011112078),(893,544988885387018265),(894,463043376393134016744292761661),(895,131956831797359),(896,279253966376927249),(897,35667370426252419142180911),(898,9150621011629736509529),(899,9150666047626010296409),(900,1062978718636040394),(901,1058459725644292241),(902,68723436552224),(903,508940846511685649),(904,1094503917638443206),(905,544999334170386520),(906,1425471),(907,1974367),(908,4353927049037618855995),(909,4501537040870480265278),(910,133605831123122),(911,1058466873409683663),(912,74962256293719262832951494),(913,1094495670428688586),(914,563002183981989917),(915,8412692695292820635790),(916,1026937277166215368),(917,114363102486726),(918,1026937277300465809),(919,8966104026902922125513),(920,1058472370632253582),(921,1058448728514674830),(922,508940846511808544),(923,1080949679992578107),(924,4464643554371925893176),(925,118761685926041),(926,128657491705979),(927,1523775),(928,136354878636151),(929,131956831281259),(930,8855446081551400108064),(931,128651115585590),(932,16644751479),(933,16644882551),(934,3947882487389555646478),(935,12483674175),(936,1058469622188712090),(937,123705125642382),(938,4169459590705384341542),(939,37783285803518647477977135),(940,4464621029226829250616),(941,129758144102575),(942,8855491120845134987324),(943,7490080713748104462364),(944,118208238657678),(945,118208238665881),(946,13624410254),(947,720660613042978870),(948,113811198836890),(949,851283146058317978),(950,9597583406),(951,32989308649504),(952,119859250683962),(953,1026942225639629000),(954,8412728729038447321295),(955,1040449725382910154),(956,119861129699418),(957,1121530461661241528),(958,1089970077414260850),(959,1026941125456781454),(960,837768498281513018),(961,32438814482449),(962,120409074057386),(963,1026944424327389391),(964,4612231017210325721117),(965,1067464173972308110),(966,96768768688283),(967,136353803845689),(968,8322474071),(969,102816485294234),(970,136354475016249),(971,13892845722),(972,13893066912),(973,113811266068650),(974,102815075254326),(975,129206576603278),(976,963869287847886934),(977,120410483581073),(978,98967590600828),(979,120960977592474),(980,11745362074),(981,16309330098),(982,968389932254576791),(983,98967590600758),(984,12617998514),(985,120409073827982),(986,12617998506),(987,1008909132344590382),(988,534855082416361340200658010191),(989,11745312918),(990,1062978718233223343),(991,15033172031),(992,113811198787734),(993,136354475204704),(994,1094504467595583658),(995,127008023118031),(996,8486479672687237652682),(997,13960339654),(998,8855495625552529318092),(999,10469482555),(1000,4612217506412718964798),(1001,846779546095444138),(1002,1035945575864721494),(1003,16309330130),(1004,12550799535),(1005,113812004274351),(1006,131957099716711),(1007,133055269232743),(1008,72543814295617704243101838),(1009,131957100232815),(1010,120960977576090),(1011,1067478470241165512),(1012,1053965465556877359),(1013,1053965469784858720),(1014,123159933321309),(1015,131957301846188),(1016,1008923428546551952),(1017,4612231018861204013112),(1018,562984042040131613),(1019,15101305039),(1020,65289853522526062886723734),(1021,133055739748507),(1022,36876480528639309231087642),(1023,123709420740759),(1024,37783396483988588099002448),(1025,86321998798998),(1026,118208037339289),(1027,16644513965),(1028,1035947767102824487),(1029,127008761258150),(1030,36876591452328370553446455),(1031,35667554709024130031992854),(1032,120409073909902),(1033,4612194984014454849553),(1034,1117021357562339383),(1035,1121523315976626377),(1036,563012083009683516),(1037,4612194984015260254237),(1038,4353710854811471257622),(1039,9150548878163356123168),(1040,1008927826727501980),(1041,97310940299296),(1042,6604465837232668205078),(1043,136349642858551),(1044,4464621024824554364945),(1045,563012083009675293),(1046,4612194984015663161404),(1047,3579091739247462580241),(1048,12550668351),(1049,120960977617083),(1050,4464643554371321651225),(1051,4612235521360111566877),(1052,508958988453486609),(1053,8523422700980582056135),(1054,15772434587),(1055,1067421839351578684),(1056,15772434575),(1057,1094503917638443174),(1058,544969643463671840),(1059,96216797241383),(1060,544997684567400495),(1061,427874403951575069),(1062,36876591447815424003498039),(1063,1067415241476407344),(1064,11476926618),(1065,14698561738),(1066,33249260347934903160397838),(1067,5571448169104933314598),(1068,96218677321870),(1069,96218408771726),(1070,103908009967648),(1071,66196141802114401211973664),(1072,96218408730766),(1073,121510666354899),(1074,1080977166776803345),(1075,85768417288283),(1076,123705327009934),(1077,427872754080096273),(1078,508960090113040416),(1079,1089984367642452046),(1080,1058466323049865370),(1081,508958988453543953),(1082,131953073455153),(1083,131951059410991),(1084,14765744330),(1085,1094495120404332698),(1086,563012083009585200),(1087,1040449725315760270),(1088,9150566928848098377817),(1089,13960339611),(1090,8412728729038447345864),(1091,1058469622188753101),(1092,11812593824),(1093,8412710711340798935190),(1094,114363102478511),(1095,114363102134414),(1096,111612242813070),(1097,14698070158),(1098,1080963428250878096),(1099,1026944424662982860),(1100,37783433413511580656353362),(1101,120410617782426),(1102,517963990832963606),(1103,1026944424931451080),(1104,14698152078),(1105,299617156988200271335037263919),(1106,123709890445454),(1107,14765744338),(1108,133605428519127),(1109,129758144315579),(1110,30239791251481),(1111,35667112144808293027143702),(1112,4464621033075992485936),(1113,4612109407376003186762),(1114,563012083009781840),(1115,113813011087535),(1116,4612217503662866128958),(1117,125908712800351),(1118,4612194984015730270287),(1119,1117012568180719711),(1120,36574175471427834958241839),(1121,10738679953),(1122,119860592631862),(1123,981897978665754648),(1124,119861130412127),(1125,125908444364895),(1126,963883579619401744),(1127,963883581632667694),(1128,1080981572138434655),(1129,282281160255261575416230772770),(1130,131957301944492),(1131,120409141239978),(1132,74962366992199753001500882),(1133,123156980039743),(1134,563009333156601885),(1135,119857237205085),(1136,15100756113),(1137,1089950282781990928),(1138,977347647512674360),(1139,7785440296906305273947),(1140,13892845718),(1141,1094495120471548054),(1142,1085463728873414798),(1143,1026938926232289433),(1144,8412701699742960402574),(1145,67623992098848),(1146,1058466322915647686),(1147,129758144315567),(1148,1013430326775750810),(1149,1080957378722119729),(1150,133056142303399),(1151,1094504467595583531),(1152,129206576603281),(1153,36876480672772091640733722),(1154,1121529913046376658),(1155,127007620407462),(1156,120409141239986),(1157,103366643802266),(1158,129205234262173),(1159,4612231017211601076286),(1160,1026944424662892697),(1161,1103511113872875695),(1162,35667370430758767548620847),(1163,563003285842886688),(1164,4501550550020094935102),(1165,84122707042446),(1166,1049400842967154736),(1167,120407261945998),(1168,563003285842837578),(1169,129207784571087),(1170,16241893555),(1171,508940846780121105),(1172,37783101264018667076845585),(1173,1089973926174736538),(1174,4464548966684787212313),(1175,4501501001627026833463),(1176,136343267491865),(1177,133053457711258),(1178,129205167079578),(1179,4612235521360850067547),(1180,4612122919274195189789),(1181,1121529913046393045),(1182,73451135912689123112706255),(1183,563016481458577449),(1184,8966203116541158547657),(1185,4612217503662865891387),(1186,10335928353),(1187,544997684231815238),(1188,13892796566),(1189,1044962121573064870),(1190,4612231017211802476632),(1191,436883252742389785),(1192,13893189830),(1193,1080993118353596618),(1194,118211460325577),(1195,36574359983911165934452806),(1196,4501550550019490693175),(1197,5719040153687721467986),(1198,4612122919273658318877),(1199,120960977207450),(1200,4612095880082298912797),(1201,436900847076179993),(1202,1058448728716075162),(1203,4169401061505434845263),(1204,279256166004138009),(1205,1058449279075868826),(1206,1022385842474016842),(1207,123617277192007761833295906),(1208,8560329705974331457736),(1209,12617998496),(1210,102816082559133),(1211,37782879889577884168896591),(1212,4612217503663067455550),(1213,4169459615997507526704),(1214,436900847076114449),(1215,581901340111485295569820836040),(1216,119861331804371),(1217,120410617757883),(1218,126455582638222),(1219,8412728729038447386839),(1220,123705595478158),(1221,8486475169637231820950),(1222,1117026313418997970),(1223,134156726722611),(1224,123707608768654),(1225,3468402267055859392541),(1226,114363102445743),(1227,4612217503663738568766),(1228,8966198612941531087050),(1229,69521536631065378811396296),(1230,1026942225773822109),(1231,427874403951550489),(1232,1121529913046163637),(1233,3468402267056396263453),(1234,4612194984016132972623),(1235,563017031415988253),(1236,8929264583050610270409),(1237,35893516906349038996672578884435828810),(1238,1040428282691272873),(1239,117659421818943),(1240,8670983144970063831185),(1241,120960977658069),(1242,4464630040274307604542),(1243,1058466873409659034),(1244,36876185524866912287842330),(1245,4501537040870748700734),(1246,52230829309984),(1247,725132872629583952),(1248,563003286044213277),(1249,73450914556265487358607560),(1250,121509928083611),(1251,8670996655768945770638),(1252,981868288160776225),(1253,1044962122310992040),(1254,569488084962018272915170443286),(1255,1121523315238314134),(1256,1121521666105204940),(1257,125908511481958),(1258,103915862720668),(1259,103915862761628),(1260,1040455773166624942),(1261,9150269659934127218720),(1262,62126165450784),(1263,117658482851992),(1264,10469498908),(1265,14630469695),(1266,121510666248348),(1267,133605831098554),(1268,126455582515342),(1269,72543592520302671315025980),(1270,96768768688273),(1271,968387731754713263),(1272,133053457752218),(1273,118211460325551),(1274,563012079787966481),(1275,102816149790865),(1276,1085496717980590253),(1277,508963937866612783),(1278,436899747497443360),(1279,990912328639144093),(1280,1094503917571219657),(1281,4501537040869876023343),(1282,74962256293718161576280232),(1283,9187537018877153460378),(1284,127008761233455),(1285,1058466322915647630),(1286,1013423729169260689),(1287,1117024664621293736),(1288,1117015867252736089),(1289,3579091738697908314141),(1290,1080981022584717456),(1291,1053910488633172043),(1292,8597218685024632193230),(1293,8929233021562488823895),(1294,11745362070),(1295,14362001471),(1296,1080977166776803382),(1297,4501537037571341140015),(1298,119861331779735),(1299,927820696397815889),(1300,129204428857486),(1301,1035941172315086919),(1302,11812593819),(1303,9150666051479267508390),(1304,1117019159747502185),(1305,11745362077),(1306,126459072635059),(1307,120960977207453),(1308,10738647183),(1309,8265069165717538734161),(1310,1080993118353195178),(1311,9150675058121249792105),(1312,1116991675178483832),(1313,1089988765688963158),(1314,10335928343),(1315,8412728729038313152669),(1316,136355684065397),(1317,9150675030637351862389),(1318,124806650757288),(1319,1090003059340124272),(1320,9150566931049000927325),(1321,1058449279075877039),(1322,1099011914909573335),(1323,563012083009683485),(1324,129207314825403)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568013,get4 s2568013 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568013 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x116252dc1e503b9 0x21ea52eca3d0282 0x175252fc019003a 0x1fdc0144a618a92) (w 0x299626389a694c7 0x1762533c3d70051 0x175c2a3853314ca 0x176c1d385bd060e)) (q (w 0xf142e48029118e 0x29a61ca8a630b8e 0x22445280170725 0xa453188c714d2) (w 0x29ae0fd81d494d3 0x29b624284810da1 0x1a723a7c74f0021 0x752537c67704c2))) (q (q (w 0x145c3fe4a718a36 0x16c1a9889c8ffb 0x145c2898654913b 0x29d627586d494e7) (w 0x104e07d84eb0825 0x29de0c384e70355 0xa4326892d0b85 0x7ec27381a8925b)) (q (w 0x6a60fd81a894f3 0x3d253dc6ad01e9 0xa42a14a7d8d7a 0x226c445838e94ff) (w 0x964377488b860e 0x954377425984a2 0x9d450c4a81849a 0x1dcc2ca86ef082e)))) (q (q (q (w 0x226c43d8259045a 0x250a3b9c307071e 0x7a440c494383f6 0x7ec0e94a198d62) (w 0x117451a81e283a7 0x28d64c1808d026a 0x2a0e358850d0d71 0x2a1634e850f0d71)) (q (w 0x1a74543c2790d61 0x532544c50f0a1a 0x3ec0544a8b8236 0x2a3e17084a6951b) (w 0x127622c849d14b9 0x4860fd812103a1 0x48a14ac29508e5 0x1a5a082c40d020a))) (q (q (w 0x19fa091c4e709da 0x164a206c4870902 0xd4476459388c2 0x8cc24182a491db) (w 0x2a4628e838694bb 0x1a5227bc4f70929 0x26bc24285450eaa 0x2a4e31780fb0292)) (q (w 0x15fc2a884cd09f9 0x13f254ac4a901ca 0x180c3468a951486 0x2a5e34d8699152b) (w 0x192454cc0871185 0xdfc22f85270a22 0x149e34983e50d36 0xe7c1e5858d07f1))))) (q (q (q (q (w 0x1fd42f443cb86ae 0xf2c29380b901b2 0x180c33084f91422 0x1a6c2a4868b0d32) (w 0x154426684fe81b3 0x36448780e50afe 0x180c346878f152e 0x1c5c34c84070e82)) (q (w 0x3660ff84850d36 0x16a21e5c02f0169 0x58c0b0816501b2 0xfdc2298a8e81b3) (w 0xb8401c81590566 0xfe638b854287ef 0x1a5c32489130b09 0x1f541fc850b0a22))) (q (q (w 0x5bc07a85a907ee 0x101c3a0868f0206 0x5be4fc815f0d36 0xaee26384cd0575) (w 0x7940f48a530c91 0x162429444f98d36 0x5ac15d852b073e 0x14c43ea83f70b52)) (q (w 0x1a6c301868d0cc2 0xd5c349815f09f2 0x1a542a4868b06b6 0x9e422e43578d32) (w 0x1a24324813106b7 0x149e34d850f0a22 0x1d040b783570a85 0x184c2938717080e)))) (q (q (q (w 0x1a541f2869301b2 0x7ec3ec864882df 0x184c0af816f06af 0x14020b7c69501b2) (w 0x101c3a0842d0382 0xaec27d45858d32 0x10241fb85a902d6 0x1d04301868d0faa)) (q (w 0x57c34d8699080e 0x1a4c06c86130b0a 0x1c5c20387410a86 0x1a4c06c86130a4e) (w 0x184c0b7835707ca 0x36634a815f01b2 0xfdc2d480cb041d 0x1a4c27c85490d16))) (q (q (w 0x5ac3ea854282d7 0x1c5c20387410a4e 0x1a4c1f2869501b2 0x1924065870c82d7) (w 0x12740bd81310b52 0x1a2c34983e502d6 0x36434a869b0a92 0x82c28f84fc82d7)) (q (w 0x10b40e083f902df 0x1a6c34c84070e82 0x184c24280d90d2a 0x7bc4b7435782d6) (w 0x1e3c2bf820b07ef 0x180c346850b01ca 0x3661ab80d90d36 0x150a1abc78f0415)))))) (q (q (q (q (q (w 0x5ac309848501b2 0x1a5438b84070e82 0x4c424e87d881b3 0x7ec0ff86490c26) (w 0x36634983e501b2 0x1924098849d0fa5 0xd5c0b5c1e503d2 0x1d9a204c69307ca)) (q (w 0x30c2f4842d80f6 0x102434d44fb8172 0x17a401a84c88813 0x2e406580c30b52) (w 0x161648685e88a4f 0x21242c4c45f06fd 0x1a6406c869307ca 0x2a52204c4090c26))) (q (q (w 0x1f5634d86990e82 0x152c06fc0df1111 0x16a43ea81c30b92 0x5c40b3861302e6) (w 0x122c214815f02da 0x102406c8699080e 0x12740a287d28813 0x1f560988459147a)) (q (w 0x7ec324848b135e 0xf9434980d90812 0xe541a583e281b3 0x222614088188813) (w 0x22242b782470eb1 0x198426684cb01ce 0x150c27e86030d1a 0x10a423e864903d2)))) (q (q (q (w 0xd440842478a1a 0x150c3ed88c901ae 0x22d4286847d048e 0x1722123c69b0852) (w 0x16a412381c301be 0x57c0b9816d02e2 0x11f42038741092a 0x1a6c23086990852)) (q (w 0x184a06fc48b0a96 0x118434c80df1092 0x25ca06fc0d90d36 0x82c10881e50172) (w 0xd5a123c43f0c92 0x91a265c69b03d2 0x1f446147598f1e 0x265c34d48118bd2))) (q (q (w 0x1d0406f86950e2e 0x287c06c847d080e 0x1a5c3ef87d081b3 0x144413e862e81bf) (w 0x1d0634a84770d36 0x1a6c2a3802901bd 0x3642a2869508ee 0x154409b8a3c81bf)) (q (w 0x2a4c0d981b50236 0x12a4072857f0c5e 0x91c301868d01be 0x19243ea86130d36) (w 0x15142a380290e82 0x37e1f2869301b2 0x29fa3a0c4eb0c5d 0x1f54324851108ee))))) (q (q (q (q (w 0x37c0b386130a8e 0x36434d85450d2a 0x4823efc3e50d26 0x15641318121831e) (w 0x1f7c27180e50afe 0x149c3248511041a 0x5b4309816b0faa 0x1a3434980df02ce)) (q (w 0x151c34583e50c06 0x3642a286950d36 0x11dc2a38a7e81bf 0x151434a869b0a1a) (w 0x1252072c0df01b2 0x118423b80e50816 0x3642a286950d36 0x6441fe40e581be))) (q (q (w 0x14a4106839f073a 0x63e230850d1032 0x63a1fec50d0e35 0x118433084930596) (w 0x63e0b386130a4e 0x1924249c12f0fa5 0x102c0c781e503d2 0x57c0b3861307fa)) (q (w 0x13c406f83e701ca 0x1a6c2a3868b0052 0x3642a2869508ee 0x131410f40d9943e) (w 0x28f400c876681bf 0x2e42a885c9026e 0x24fc0dc81c3037a 0x1a34324843f0e1a)))) (q (q (q (w 0x15fc34983e50c06 0x152434a80d907d2 0x28f2072c5470d32 0x6f42a88137026a) (w 0xf94301868d0382 0x3641f4857f0d26 0x4de2a386990a92 0x28bc07b80e30299)) (q (w 0x7bc0f885510206 0x184c23d81370416 0x1a3407281cd0faa 0x1a4c34883e50c06) (w 0x3641f4857f0ab2 0x38e2a385490d2a 0x1a52072c5890a51 0x144401485451406))) (q (q (w 0x1a640dc842c826f 0x172430985e9026e 0x2e406485270186 0x38c34582470e1a) (w 0x46c0778a3c826f 0x12fc0c181d10316 0x154408e814c831f 0x10b40d981b5034a)) (q (w 0x30c2e486130bd2 0x1c3405c80c90a4e 0x192409b8537048e 0xfa42bf86030d1a) (w 0x4de071868b01b2 0x32c06188110b51 0x7cc2c241c18172 0x70410781e5043f))))))) (q (q (q (q (q (q (w 0x1a4c071868b026e 0x1f540b3861281c7 0x48410641378d2a 0x5b413186130a4e) (w 0x1514345869502ce 0x1564301868d0a8e 0x1a52090c1e90a22 0xaec0de81eb0922)) (q (w 0x1a5449f816d04c6 0x48434c86030d1a 0x3641f4857f01c6 0x7ae293881e837b) (w 0x184c0de85490d16 0x15fc071812103d2 0x3920dec0d907d2 0x6f40b181610576))) (q (q (w 0x14440f481210d32 0x1a4c1f286030d1a 0x38c06c83e90afe 0x184c27c881e81cb) (w 0x1a640e0858d0a9e 0x4dc2a485450d16 0x180c34680e50c92 0xfa42aa869307ca)) (q (w 0x396071815f01b2 0x4dc090c5450e91 0x8340d9862e826f 0x59c13186130a4e) (w 0x151c2a2868b0d2a 0x7a43a486030d1a 0x38c07281370c92 0xf9434983e90afe)))) (q (q (q (w 0x26ec34a40e381b2 0x3962a385450052 0xa0418b84c7065d 0x206429484950492) (w 0x143423a846110fa 0x131c26688d2826f 0x11840b681710a52 0x143407241618a1a)) (q (w 0x1a34330813682c7 0x58c34c81e901b2 0x58434c413781c6 0x1a3434a813702c6) (w 0x7a407180d90c06 0x6e427d41378c92 0x184a0dec43f0e1a 0xfac2aa854f03d6))) (q (q (w 0x180c34684c7099a 0x150a0f5c69901b2 0x38c2868529088a 0x17240de81eb0e2e) (w 0x152434586990df6 0x19240f481370a8a 0x38c0b18356826f 0x180c346869502c2)) (q (w 0x38c0b1869901b2 0x6f6511861282c3 0x152434581c1103d 0x4dc071816302c2) (w 0xb2c08482fa82c3 0x1a34123887d092a 0x42623084750c06 0x7ae07181630eb1))))) (q (q (q (q (w 0x184c2d480351321 0x1a542a5816702e6 0x4dc0f985e902c6 0x9260b081eb01c6) (w 0x92438b84930379 0x5840f281eb02be 0x4de071850d026e 0x234a0b0c527041d)) (q (w 0x83429484ab0322 0x149c0b0816d02e2 0x1a343a485470d16 0x4dc28680d90c06) (w 0x5b6071869508c2 0x13ba0b8c64903d2 0x12b40d3804d0002 0x5340e88a710006))) (q (q (w 0x180c33084f10e9a 0x4dc29b850d01b2 0x38c08f816703d2 0x82c27985288007) (w 0x184c0b380030d32 0x143432481e902e2 0x38c34a8461026e 0x7bc0f881088007)) (q (w 0x151c3458161009b 0x38c34a80d909e2 0xfac273862e8213 0x5b40f782630afe) (w 0x180c34687490212 0x42634a813701b2 0x1a2c0e0804d041d 0x38c06c84f10a8e)))) (q (q (q (w 0x42430981670006 0x48409b87490d2a 0xe50f869b026e 0x149c34d816b041d) (w 0xba2026c5470d16 0x1c3434d40d9825e 0x78404085e881c7 0x42610781e503e6)) (q (w 0x149c001844b0236 0x192423084750a1a 0x149c026869301c6 0x1362a3868b0d36) (w 0x1924262818f1485 0x4de0b5820a8243 0x17a4225811b0ae9 0x192410581e503e6))) (q (q (w 0x11d42308161887e 0xc09b86930a1a 0x136026878f0d36 0x1d4042846b0d11) (w 0x1a2c22e8a0704be 0x3444b941378a8e 0x19240b6c5e902d7 0x704107417183e6)) (q (w 0x184a0c7c5110c92 0x1a2c0c780291406 0x5340d28246831f 0x11ec22f84590236) (w 0x3dc5458a3c8323 0x6964e5842101d2 0x11ec2458191123a 0x63c27586910c26)))))) (q (q (q (q (q (w 0x6920c7c62f0a8e 0x3ec3d086910876 0x4b434b814d1342 0x150c09b850b0236) (w 0x151c014862f0c26 0x1924309847b0916 0x63c0f985e903d2 0x4b43d041918d26)) (q (w 0x184c0d281370876 0x13ac09186911342 0x7cc32485e90322 0x11ec245818f03d2) (w 0x4de31786930c26 0x5c20c7c085136d 0x152c105843f03ca 0x13424581370f1e))) (q (q (w 0x58c3c78160826f 0x134309847b0006 0x58e09b84610a1a 0x46c084c1c10211) (w 0xc2c9844b0c92 0x1a2c230850d08f6 0x4dc0b187490a8e 0x13634d804d0c26)) (q (w 0x155a09bc8a30d21 0x265433941638266 0x126411782b9053a 0x5c6348842912ae) (w 0x151c34585270e19 0x61c2588a430d32 0x1a6c34b85310006 0x11e40b186728323)))) (q (q (q (w 0x1a240c785e8834b 0x63e1ca83970742 0xb3c15a80390b51 0x23f40c783d10572) (w 0x19cc29e8527034a 0x11dc34883ef08f2 0x794105418f809a 0x290c258818303ba)) (q (w 0x151c34c878f034b 0x1924098818f0d16 0x18bc001869b0322 0x1a441f786970a62) (w 0x184c349804d08ee 0x1a5c521880c831f 0x10fa0c8c69b0a22 0x150c01485470f1e))) (q (q (w 0x17a20dec69b0a22 0x7940f981e1010a 0x149c2878689041e 0x4c4014868b0a86) (w 0xc0d2869683bb 0x7940f9816c834b 0x6941f7817082db 0x1a6409880030a86)) (q (w 0x5c634d81dd0a8e 0xfbc348842902dd 0x1e3c0b8850b0d2e 0x19240ee85470d32) (w 0x63c026869b037a 0xa20b7c6930c26 0x644324820b02da 0x151c34c869b0006))))) (q (q (q (q (w 0xfbc09b416d8052 0x151c34c878f02da 0x11ec00185430052 0x235a09bc04d0c5e) (w 0x151c34581c110ba 0x534214811b0d32 0xfbc34880fb0822 0x144434b86890c92)) (q (w 0x18bc09b850b0a1e 0x11ec02680030d36 0x1a4209bc69302de 0x18bc275812307de) (w 0x13602681370d26 0x118423a800302c1 0x1434072878f0a1a 0x10fa072c69b009a))) (q (q (w 0x4de230847509ee 0x151c07185270d15 0x164c30981370d32 0x38e324869b0006) (w 0x1d242a381090d15 0xc230844b0236 0x38c34d852f08ea 0x842026c04d01ca)) (q (w 0xe451440e38f1e 0x16a40af84790ce6 0x1340b3861302e6 0x1a6c014894281cb) (w 0x42634980e50a8e 0x192409bc13113d9 0x184c0af810902c3 0x1340b985a902ce)))) (q (q (q (w 0x39434941098d26 0xc0c8862e81cb 0xd4059416d8d32 0x5c605c807502df) (w 0x14a40ea845f11fd 0x184c106812102e2 0x1a6c32481e90a22 0x7a4288812082e3)) (q (w 0x5c2090c69b0c92 0x5cc2d481670f1e 0x5b42458699009a 0x48427e41718c92) (w 0x5c434884290f1e 0x42434c86930916 0x3dc01a815a8243 0x57c21480030822))) (q (q (w 0x5cc2d481670c26 0x1a4c0b683ef0d22 0x1a6407286490242 0x57c09b804d0212) (w 0x5cc2d481670c26 0x28a2072c693009a 0x8430c41099082 0x17a404182790062)) (q (w 0x4861cb83a10d12 0x484296845f0eb5 0x5cc2d4815f03d2 0x1a6c072852f0d26) (w 0x59c30985470d16 0x184c0af8161009a 0x1340b985a902ce 0x39607287490d26)))))))) (q (q (q (q (q (q (q (w 0x562090c1e50925 0xc230803501b6 0x16a40b3861302be 0x146c23a804d02e6) (w 0x192206dc69b01ca 0x184c0af80db13ee 0x1340b985a902ce 0x36e099879a809b)) (q (w 0x28d2072c47306fd 0x1514265413784f2 0x38a0b0c04d0d2a 0x15140b086490382) (w 0x13434a85490d16 0xfc25281e281c7 0x5b62a2881e82c3 0x1a2c293869b03d2))) (q (q (w 0x192402686950a92 0xfbc170892282e3 0x121c34986910ce6 0x5942d48481090a) (w 0x13434a818f8c26 0x192428887170a86 0x1a5407181710d36 0x15cc2a74191809a)) (q (w 0xe742588051030a 0x1a5c5218587072e 0x7a40b886130322 0x180c34686490a22) (w 0x1a6c2a4868b0006 0x13434a85450d32 0x7040b6400381c6 0x1a542a4868b0006)))) (q (q (q (w 0x63c0908051809a 0x38c0af804d0d2a 0xfe434a41218006 0x12ec22e416d809a) (w 0x23452c827903c6 0x4d40b6850f0d12 0x484001869b0d26 0x1a5434d8717132e)) (q (w 0x1a6a090c121009a 0x14400181e5043e 0x1f6c30940518d26 0x150c23f84810ce6) (w 0x48434b850b00a2 0x1c5c071815f0006 0xe02686950d36 0x14aa028c4f30419))) (q (q (w 0xa028c0510a5e 0x13434a85450e92 0x1f44854003943e 0x38e0fd820c809b) (w 0x7ec2a1412183d2 0x130c38e830882db 0x6160dc812082e3 0x63e07b80590401)) (q (w 0x1ff20c8c1ed1035 0x5cc3b741a583f6 0x7060c381d2837b 0x7420eac1670e19) (w 0x14440fd814d034e 0x14dc0d4414d83d2 0x7ec0e8414b8296 0x6a60fd8a22834f))))) (q (q (q (q (w 0x23c20e7c1cf0ab5 0x74622e88410032 0x13920eec1fb0c41 0x131c2fd41eb872a) (w 0x7f42a141f18bee 0x1d0c3ee86d08403 0x91e0dc820c843f 0x92636e847f0d05)) (q (w 0xa06286850f0d45 0x1a9a14ec1b90bc1 0xe5c35442bb8a16 0x60c2ad42cb8dda) (w 0xbee48b86a885d3 0x13fa18bc1651089 0x1fd42fc432f9496 0x85410c833886af))) (q (q (w 0xaee28782ba873b 0xfe6286850b0db9 0x19da1fec1f30bcd 0x11d4352440b890e) (w 0x11fc23a86808823 0x169c16085b4885b 0x1454375443f90ca 0x19f215dc2bb0d56)) (q (w 0x1af2222c487090a 0x100433d89710906 0x108a248c3ff044a 0x1434321443b8876) (w 0x13b427486388927 0xe5c1618674894b 0x1702255c3cf07a6 0x2152256c8271262)))) (q (q (q (w 0x5fc07a44c3890a 0xe644fe417d82fa 0x6e439a417f8be6 0x13363eb86c68997) (w 0x1a02279c16712f5 0x168227bc48708f6 0x116a27cc5b90372 0xe5c2d544fb84f2)) (q (w 0x7cc37345278b76 0x8cc48a453d8bea 0x14dc29884b28aaf 0x156628886aa8967) (w 0x15ce2f084e10bf1 0x8322c2c11b14b5 0x1cd429e45898a4a 0xd440bf458d841a))) (q (q (w 0x1f8a0bfc6df0d46 0x195a2c9c6ff07de 0x15622d4c6e70a22 0x256435b45598a3a) (w 0x30c065859c8c07 0x1b9c28686da8c27 0x1aac28c86e08c33 0xd4428042818502)) (q (w 0x146435246218372 0x143c352462f8db6 0x118434046738dce 0xa742fc46898cfe) (w 0x1ebc0dc8a40853b 0x1a363c8869a8d17 0x129625287410d21 0x83a348c39909c9)))))) (q (q (q (q (q (w 0x1ec056471b83fe 0x1cd606185e6815b 0x1d060c382f90969 0x1d0e37083970d45) (w 0x18e203cc0790a99 0x18fa2a6c4e709c6 0x1b822a6c54d14ea 0x1d2c2a145138a26)) (q (w 0x1aa427086308c73 0x196c28d86de8e9b 0x1d9e28886548eb3 0x1dbe28d850d0cb9) (w 0x1e3e32184e10dd9 0x1dc23c8c2c110f9 0x14443d245598ab2 0x144437547718f02))) (q (q (w 0x142c32c47818a2e 0x1a123c0c7810cba 0x196a3d7c62d12b2 0x16aa3edc62909c2) (w 0x143c35047dd8a1e 0x1f763ee85ba8fbf 0x170a3fec0c90ba9 0x1b92406c5cb0a3a)) (q (w 0x1742408c63d09c2 0x3d240dc5c109d6 0x8cc369481f8d86 0x171c1af868490ab) (w 0x219628c89b890bb 0x166a444c35f0cb5 0x217416185b906be 0x1bb2451c3cf07a2)))) (q (q (q (w 0x170a45ac5db06be 0xe842fc48899112 0xf3c1cb8a2691a7 0xe842fa48ff87a6) (w 0xe5c45a49138dce 0xd4c34d49159146 0x234c376491d8bb6 0x23fe48a88fe91a7)) (q (w 0xf4442e82c10e0d 0x17a248ac3c7079e 0x16aa491c5f909be 0x1a1a498c675005a) (w 0x1a24296493f8d12 0xc9c02a49578d0e 0x1d9a02ac09d0146 0x146c32b40a38ede))) (q (q (w 0x144c37547678db6 0x28c37043f987f2 0xb3c43e40a38ede 0x1aac44084aa8a27) (w 0x12ae45188ff0a4e 0x149e32984dd0cb5 0x1dbe26d84dd0da9 0xa5a271c4e30dd1)) (q (w 0x47c370496f808a 0xcc15a49718cba 0x283c2b089a88067 0x274c29082bd0e42) (w 0x1b5a2b0c407047a 0x107a271c76f09c6 0x8f41a347218802 0x25ee11e87268edf))))) (q (q (q (q (w 0xfe415f830b14b1 0x142c3d249918576 0x17541a98694932f 0x167416785f48d2b) (w 0xae415a843e9353 0x1e5e03d8796935f 0x1e7a4dbc07b0161 0xbc450479f807a)) (q (w 0x1d9601787649143 0x222a496c92d0cb5 0x26e618380890fae 0xa524ddc2f51345) (w 0x10043b94147828e 0x75e0fd81d6852b 0x29723b9c1fb12c1 0xeec5094961878a))) (q (q (w 0x1146067845093db 0x24a21dec4870779 0x7fc38043bb8776 0x188627086208e03) (w 0x6a2054c4e10151 0x14dc0a641a98a36 0x13ce24384f2829b 0x130a18bc1ff062d)) (q (w 0x120c2ab44c3840a 0x132e10284ca8aaf 0x53a28ac5150e81 0x7fc105414f890e) (w 0x21160fe88448e83 0x29da494c3ef0979 0x11dc45849f783f6 0x21961e188649163)))) (q (q (q (w 0x155a4c8c9910f01 0x13b428a455789d2 0x14629d80508a2b 0x3d2458c8b10d49) (w 0x10fc1e6413d827a 0x280e23086b093f3 0x281e32982330c8d 0x284e2dd850d0b65)) (q (w 0x170a50fc5170b45 0x16aa511c5d70a2e 0x258251ac5a30a3a 0x1dc2fd4a3d805a) (w 0x192c1cd85e29487 0xbc172800c94b7 0xb144b0400d91c2 0x28c42638a3e94bb))) (q (q (w 0x19241a8864c9463 0x1b4c24186808c93 0x28fe2a186f58dea 0x1b62538c4c70bb5) (w 0x1a6a53ac6e108fa 0x194a53bc6b906a2 0x29f253fc65508fa 0x207c52584fd0852)) (q (w 0xeec2d144e389c6 0x74c4c789a2903f 0x221c44b8066931f 0x4442b049a3860e) (w 0x16b2088c521084a 0xbdc11645619026 0x204e2ca898c85ef 0x29ea458c8b10d51))))))) (q (q (q (q (q (q (w 0x29063d08a4106a2 0x1aa253dc6490cb5 0xb40a74a8b8732 0x11dc36b4a8f8b5a) (w 0xc45144a938dca 0x28a606485c28063 0x116c15981410fdd 0x4cc13b803f02b2)) (q (w 0xd601a891a8283 0x59c2a184f513f5 0xd6e099835a9237 0x150c1e9848f0421) (w 0x27ee0ea86ec891f 0x1bb20cbc1970149 0x14443764a958a1e 0x5d407a4a978cb6))) (q (q (w 0x223424f845a82eb 0x36e099827701b6 0x426099849d0211 0x90224ec9170cb9) (w 0x120c323425384a6 0xb4c157449f8ca6 0x28ac2888a06855f 0x28ae2888686940f)) (q (w 0x2a6e06580c90b35 0x5b254ec5950761 0xb843d14a9f8ab2 0x1b0c52487128f47) (w 0x225c3658aa18d7a 0x1a841e1867c9547 0x1a941e18680954b 0x2aa61e185aa954f)))) (q (q (q (w 0x68643783c30341 0x2632555c0891291 0x2ab61b48361144a 0x1122557c3e10051) (w 0x4e43654ab187ce 0x1b0c36386bf0d9e 0x25364a686c69567 0x1b3a55ac5330a51)) (q (w 0x200636186bf1002 0xe323d3c0890f4d 0x1a12144c2270512 0x2da1c6c699078a) (w 0x1c6a118c0890462 0x2243f2469983ca 0x2ade04683908fcb 0x2ae632383c30c95))) (q (q (w 0x2aee35583c30d0d 0x233215ec7210579 0x35406b85c71052 0xf1446880290172) (w 0x2af6044895e8e43 0x184630883c30c29 0x17aa554caa90b4d 0x1fd455fc5e70786)) (q (w 0x6860d0852a9583 0x1e1c44b830306f5 0x2392561c40713a6 0x2e44de48e58a72) (w 0xa40f488e507c6 0x1dda472c1b9098e 0x1b2c1164ac584ee 0x13f2563c36906ce))))) (q (q (q (q (w 0x254a564c4290a72 0x2b2e2ca898d0346 0x832566c3d50051 0x34405c85410a7a) (w 0x25cc32e4acf8052 0x2b460f287cf03e6 0x2a82569c0bf0b35 0x225c453833b057a)) (q (w 0xfd41a580290fca 0x26f605d89bc9543 0xa41b087e5158d 0x2b544548aa095ab) (w 0x2a862288abe9153 0x2aa20cfc07b033d 0x2a9c1b588c71072 0x25a256ac0290a92))) (q (q (w 0x231c4b4c54103e6 0x2a840148abb06d6 0x84c41388a915aa 0x22a6014836b0a92) (w 0x10140788a55065d 0x225c07983ff01da 0x12b41a585390fca 0x17e2197c02906d6)) (q (w 0x22c03f865b133e 0xcbc56385d90ea2 0xa41b0836b095a 0x6ec4b4432f9152) (w 0xa41b588c71153 0x267e55d88bf118a 0xf7c4cf819f157d 0xdac19788bb112e)))) (q (q (q (w 0x1a8a0cfc02906c2 0x25a455f432f8786 0x67e566819e8787 0x84a197c32f0cfd) (w 0x2e439249698372 0x2b1e41c85ba933f 0xa406b8acf133e 0x7cc2638ab4933f)) (q (w 0x176c2ea85d708c2 0xa406a899f0ba6 0x167441c85bc933f 0x29c1c74ab58bea) (w 0x267c18388eb159b 0x34406a80d7156a 0x25a401483e30a92 0xe2c058499f833e))) (q (q (w 0x7cc524852a8717 0x1b3c2f78a551493 0xe9c11683ff080a 0x267c1ca83a50746) (w 0x22124cfc0290a66 0x35403883e3064e 0xa40d884ad00be 0x3441ab40718d96)) (q (w 0xa42a083e30172 0x1b2c3768071113e 0x67c014899f00e3 0xd5e5668344864f) (w 0xf8c05c89690e49 0x178a442c19f0052 0x8b447287510116 0x84c44285ef0bee)))))) (q (q (q (q (q (w 0xf8c1ab830101a2 0x22160cf83270052 0x1d44045884b0cb9 0x221436785fb045a) (w 0xc0406880b912d2 0xc9c01483e306ae 0xf8c1ab8307033e 0x17ba180c19f0052)) (q (w 0x8b429986cf1492 0x1f5c46c806686af 0xe8c1d38357060e 0xa41808395074a) (w 0xa4038819f064e 0x3445604071833e 0x15041f183018172 0x22fc46281b90052))) (q (q (w 0xc9e038819f1576 0x2a9a01ac05f0069 0xe5419785491032 0xc9c3068abf03e6) (w 0x1c445d8abb0052 0xb8c14888f6865f 0xc0c0d188c1045a 0xf941f78067154a)) (q (w 0x23142a48acb154e 0x22ec193819f117e 0x67e197802900e2 0x17c39d87fb0161) (w 0x7cc0cf81a08347 0xc9c1ca860d157e 0x1c445d88bf1576 0x8b2038c0290a66)))) (q (q (q (w 0x2324465889f0fca 0x1a1a0cfc0710052 0x229a0d0c003078a 0x1c840cf83e30632) (w 0x232444f85490006 0x1c41c680291196 0x2ec062859c80e3 0xfc455688e8833f)) (q (w 0x16ea193c0290eee 0xa405c80d710e6 0x1fd2197c6430372 0x2e406a8357895a) (w 0x1a9a390c0290a82 0x131c52786dd1056 0x2b242f8475183e2 0x1d4429581f30a7a))) (q (q (w 0x20a42d7453d8a66 0x2e406a80d70b9e 0x1c8437347e58052 0xa406885490bea) (w 0x1b6441585f08ff7 0x27cc171484b8d42 0x27743fd42e38052 0x84c06a88270172)) (q (w 0xb8e03882e30052 0x1a9429ec39b0a79 0x13f23fdc5f50dce 0x176a27ec5390ea2) (w 0x212c21484fd158e 0x13f601485490ff6 0x17cc370853d0d45 0x13f6014854909fa))))) (q (q (q (q (w 0x1b7c2fc882b0dc9 0x13f429ec6a90dda 0x35c41387c705c6 0x152403880d101aa) (w 0xf8a171c0290426 0xc9a3a8c0290fee 0x1c43a8889704d6 0x13f2193c2e30052)) (q (w 0xdc29e82130372 0xf8c30681a3111e 0x1524038811105c6 0x68e19383f50052) (w 0x293a27ecad30b79 0x14e427f85011462 0x1c9a280c0290a92 0xa41b080b5067e))) (q (q (w 0x152408885008a73 0xa4109882707ea 0x16e443586248a03 0x14e401b85010bb2) (w 0xd2c1b589f3104e 0x84c03883270346 0x1f5a0d1c2e30052 0x2532193c7510676)) (q (w 0x1f2c1938ab30812 0x1b2c36789d30d86 0xa42a482e30346 0x269c2ce41a380e2) (w 0xb8e29988e30b76 0x68e038879f0345 0x68c193c89f0f4d 0x138a204c0710052)))) (q (q (q (w 0x1b2c3458a550a42 0x3b420280f10802 0x152420480f307fe 0x68e03880290346) (w 0xa2204c061016d 0xc24d8071064e 0x9d444644e38346 0xc24d80711396)) (q (w 0x100407683ff0346 0x9d412144e389c6 0x68c001849b09c6 0x314463407180e2) (w 0x2c4308805f13ba 0x132403d8aa90076 0x23241ed89e508a2 0x68e0148549154e))) (q (q (w 0x90e01485410601 0x2aec12181a307c5 0x23241b388bf12d2 0xa0d1c02900e2) (w 0x68c24d807112aa 0x90e05c88728347 0x842171c2e30b71 0x2ac1c8801d11f6)) (q (w 0x35c05c8541014e 0xf6c2a480d5095a 0xa41ed82310052 0x2ec10842318346) (w 0x228401d8ab510ea 0x12b45348089114a 0xe9c2a4854100be 0xe2c1a243018052))))))))) (q (q (q (q (q (q (q (q (w 0xd9c11883e30602 0x8c60d180710052 0x12b406b82431199 0x179a121c02901aa) (w 0x1c84180c5e9078a 0xa411881a101a2 0xf1441c85c68717 0x138c00688cc89c7)) (q (w 0x23441ba825b0372 0x138e0dc872486eb 0x2fc46680070019 0x6e44de8a6909c6) (w 0xe9c1808ad10426 0x1c411282230052 0x8c40d0838b071a 0xdd4109400d8346))) (q (q (w 0x342a483e30006 0x1c411282230052 0x361c58231071a 0x842038c7211569) (w 0x298c0064231895a 0x68c3d3800c86eb 0x20ec377400d86ea 0x171c1e285c88347)) (q (w 0x195c52b865c86eb 0x321c5c5e30caa 0x269a006c0290a8e 0x299c00644e38a66) (w 0x2aa441388388a03 0xa406a80d7118e 0x22a44624533918a 0x6ec41c8aa91542)))) (q (q (q (w 0x1c5c55388bf118a 0x17c51c857c8a73 0xa429c88c70a7b 0x2a9c55d85331192) (w 0x6ec41c45338e2e 0x151c2994539918a 0x1fec37245338052 0x34014853305ba)) (q (w 0x172438782e28b93 0xb7c2a084ad033e 0x18c00680290a66 0x341688ac28a83) (w 0x12b443946118052 0x2abc006462580c6 0x2cc04389e68e4b 0xc0c1a182ad0e4a))) (q (q (w 0x341688787112e 0x14cc30883f10052 0x1b2c40089d28e4b 0x14cc16e82b90e4a) (w 0x1672392c00d0052 0x18942d585bb0736 0x2e406885c90a82 0x34014853305be)) (q (w 0x17222a0c063095a 0x18922e4c5330f2e 0xe045584625818a 0x16dc2d881398272) (w 0x16e42d985ab0b76 0xfd408882df0c4a 0xa429982dd0e4a 0x12b42a085c9001a))))) (q (q (q (q (w 0xb7439283f50222 0x18c00680290a66 0xb441a58aa28703 0xa416e83f50222) (w 0x20ac2ea4541801a 0x16f42ed85cb0ba6 0x14cc16e80d101aa 0x1722312c00d0052)) (q (w 0x14cc16e86e50372 0x175a2e4c00d0052 0x17442e585d30272 0xfd408885d90bb6) (w 0xe04006802905ba 0x15f209cc5330e4a 0x172409c88ef055a 0xb741fa811105a2))) (q (q (w 0xe043128213001a 0x44601485330e4a 0x72c004805f00e5 0x44407980ed0b9e) (w 0x1c942a083810c4a 0x3401482d705be 0x31441440098a66 0x126c00480028223)) (q (w 0x4e609789848013 0x2601485470011 0x341ec89b305cd 0x17d20e5c0290012) (w 0xa406881cb0e42 0x72c39085ee8397 0x229a0e5c02901a2 0xa45408307113e)))) (q (q (q (w 0x17d2156c009001a 0xa41ca83a709c6 0x1c5c3728a4f157a 0x72e0e58009055a) (w 0x72c1c0c5490d85 0x1c5c37341cb8052 0x12b403841cb8396 0xa406b80d501a2)) (q (w 0xb8a038c1cb0916 0x23bc53484ad1072 0xe9c44f82e5049a 0xa41ca828b0746) (w 0xab40e58009001a 0xb8e55e8008855b 0x276a038c071055a 0x16ec05f8ad111de))) (q (q (w 0x227c17285fb049a 0xf6414583a3074e 0x190c004800d0052 0x1c4376832f05c6) (w 0x35c45040718396 0x89411482ed0052 0x340e5848b00e2 0x27a405941cb8012)) (q (w 0x1f94460861b0082 0x1df429086bd07ce 0x18dc35f86c314aa 0x101407884010d96) (w 0x1c407983ff01da 0x3401481cb05ba 0x1c601485470012 0x2344280824305c5)))))) (q (q (q (q (q (w 0x27da038c0710e2e 0x90e0dd81cb80b6 0x140400487a700e1 0x22fa004c0290a8e) (w 0xf0c55d40718a72 0x6f2126c8c50376 0x2a9c4638aa9018a 0x93422880290a92)) (q (w 0x231c45f8abb03d2 0x6f601485471572 0x24126c2790e45 0xa41f08abc855b) (w 0x14040de82e3801a 0xbb604388e0837b 0x152455380711552 0x1c60de8029118e))) (q (q (w 0xb9446881111199 0xdd41c6830505ce 0x1404156838f1196 0x3401480710116) (w 0x249449a4111837a 0xa41ec89730012 0x1c4171808b001a 0x1d02038c1bd0222)) (q (w 0x151c038411183ca 0x67c45640718052 0x174446085d4837b 0x20f41f281bd0bb2) (w 0x2cc264805310ea 0x84c1f0803d0282 0xb5c16f82dd05a2 0x1844004800d0052)))) (q (q (q (w 0x14e014854700e2 0xffc4bf830503b5 0x126c13987cd1332 0xb4400480530006) (w 0xa403882d705ba 0xfcc41e4053801a 0xf413b80b310fe 0x3401483e10012)) (q (w 0x14c038849b0006 0x1f341ff832680a7 0xb74168800900a6 0x34014807105ae) (w 0x35451c886880a7 0x1c6029802900be 0xe9c18080bf0e35 0xe4437888cd119e))) (q (q (w 0x22445082790f52 0x24014805301aa 0x1c5c299807111a2 0xf1432381a103d2) (w 0x15a029c0710006 0x15e0378073033a 0x14cc02983d7057d 0x14e0148009001a)) (q (w 0x1e9a038c0710005 0x126c3e683ff0eea 0x14c16882dd00e2 0x26004800d0052) (w 0x82a006c19f09f9 0x2ec2f140298f9e 0x138431d40538b86 0x686004854280e3))))) (q (q (q (q (w 0x1b8434388650d55 0x76e52186aa837b 0x1b6a156c28704f5 0x82216bc42d08f2) (w 0x27ac35142098f9e 0x53e08f814e85c7 0x8320dec1db0379 0x242cc41db895a)) (q (w 0x217406383ce85cb 0x2433b85a70b8e 0xb9e3a68542818f 0x26fa180c4eb0b2d) (w 0x25f435c43278012 0x180c319432f8012 0xe360f4895686eb 0x169a1e1c9f50b59))) (q (q (w 0x1aca1e2c6770196 0x32c2d543d99432 0xfce06585b287cf 0x264a24dc07510c9) (w 0x244a144e38012 0x140602f89b689fb 0x32440d45338172 0x150600483ce8a73)) (q (w 0x1b7a2e4c1e905c5 0x2b42d1407180e2 0x2b651480cb00be 0x22e2301c9bb00cd) (w 0xeda308c00903f6 0xcac1f782910b2a 0x189625681208c37 0x1bc611082230761)))) (q (q (q (w 0x1ac238bc0cd0a01 0x1c8622883f387e6 0x1892392c009105d 0x14041d94741819a) (w 0xecc3a086250ea3 0xecc06687508e83 0x15142a487408ea3 0x173406285ac8e83)) (q (w 0x1df622887759536 0x114405c85010ee9 0x15241d987410a03 0x1a1c18086d88e83) (w 0x289c19785ba8fcb 0xecc1ca84510d72 0x2a72197c7410a92 0x1d0619583ef0522))) (q (q (w 0x2a7a3fdc00902d9 0x204a400c009039a 0x13ac318481387ca 0x1a14270862c9053) (w 0xbde3eb82f6905f 0x20ea41cc00912ed 0x1f5c1a183ad075e 0x20e446e82f50ae6)) (q (w 0xe54408807108c2 0x1f5e1978611105e 0x37e0e980df0a55 0x1f5c417c74b0ff5) (w 0xe542e481cd0ab2 0xb5c33f47d7865e 0x1f5c2a542d7885a 0x162a216c32f05ae))))))) (q (q (q (q (q (q (w 0x26344a9858b85ea 0xe5437a83ef0b2a 0x239c4cc47d78012 0x17c241dc00911b2) (w 0x279430d80671376 0x1f5c40084dd072a 0x212e004832f085a 0x23642c5c58b1331)) (q (w 0x241ca86c30da6 0xe542c582f690d3 0x7ec233458b8012 0x91430286670d76) (w 0xe542c586bd0c1a 0xebc43481cd0ab2 0x200426e884b075a 0x7a4197842d0fae))) (q (q (w 0x186c30185f8848b 0x914216839513ca 0x162c3a542458012 0x200412283ad075e) (w 0x916216832f0fae 0x9143a086f5105d 0x10b419781cd0ab2 0x19d423c816c848b)) (q (w 0x20fc195416d8012 0x7a40b684dd0d42 0x1a940e68559072a 0xcbc21682450d52) (w 0xcbc16b861082db 0x1d04201860c848b 0x914195821d0c36 0x15640fd8a3f02da)))) (q (q (q (w 0x916004832f039a 0xcae0e685590719 0x1392216c54702d9 0x219436d86b10e42) (w 0x182c083843088cf 0x150418a81210e1a 0x14b4295846503f6 0x2e43b187fc820f)) (q (w 0x1acc30386c1020e 0xf22083c4a91032 0x1d3c2d983158076 0xf26004816702e6) (w 0x1c3406485330ba5 0x41c36d86b10792 0x7342ac846700ea 0x13c40f481078656))) (q (q (w 0xe5421683b30e82 0x18b2195c16d065e 0x18ea1e4c67d09d6 0x16c2218c6d109d6) (w 0x2e4067870d02e6 0x119c4ad885088cf 0x84c22d84eb0da6 0x7342ac8395020e)) (q (w 0xbd40b684f1065e 0xc6c1d882870522 0x10b41d986f100ce 0x7a400482450656) (w 0x1b4c275863c820f 0x91627585a082db 0xe5421687410b91 0xf42195c107065e))))) (q (q (q (q (w 0x17c4c543d18012 0xcac1ca83d11392 0x10b434e82c10de2 0xcbc08386a50cea) (w 0xe5430d81bc820f 0x20ec37041bd820e 0xcae3c786cf0b2e 0x6f41d683af0a8e)) (q (w 0x7342ac81fb072a 0xcbc08386ab0d0e 0x98400489aa837b 0x6f435c87410dc2) (w 0x1a1c0e68559072a 0xcbc08386e70d56 0x1b6413e8642837b 0x15640fd827d8012))) (q (q (w 0x1b9c3438479039a 0x41e0de832f020e 0x41a0dec8390d7d 0x1d441be432f87aa) (w 0x41c19786f10642 0x119e50186b2885b 0x119c4b183bf0ba9 0x1ac2295c0090a5a)) (q (w 0x20643fe45339032 0x259c36d458b8a82 0xe340f483d90b16 0x1d0421683710a8a) (w 0xd2c0e68559072a 0xe36004832f020e 0x334004895b0161 0x172626e86d28b17)))) (q (q (q (w 0x162e0e685590b15 0x1d4057c02f015d 0xf3c05c83e701be 0x28942c5869d03d2) (w 0x15641f8898d05ea 0x241be834b039a 0x116c00a80b481bf 0xdf406f805f019a)) (q (w 0xa4437883b3072a 0x41c19083b1050e 0x171a06fc38d065e 0xdf6004867712c6) (w 0x7a42958539079d 0xdc41a581fb072a 0xdf42a283d90012 0xcbc06f8371071a))) (q (q (w 0x7342ac81070696 0x7543a743d9872a 0x1df400481cd11ee 0xf9e1b885450d66) (w 0x15143fe8539077d 0xd2c0fd83950a82 0xdf41d983e706e2 0xe542ac834b06e2)) (q (w 0xa1c1c680df07b2 0xc8419783b10522 0x1a8206fc1cd020e 0x258c2ed437d9052) (w 0xd2c1ca842d06e2 0x41c19780df0d72 0x13ac32140df8012 0x6842cc8070820f)))))) (q (q (q (q (q (w 0x3b420089ca80e3 0x2448a432f87fe 0x19dc23f86b0871b 0xf9e2e486e487b3) (w 0x18ca071c1e701c5 0x1d341df442d89d6 0x162e11d828e8a57 0x1dc4c7459987de)) (q (w 0x18e22e4c0090a3a 0x15241d946038e2a 0x2fc176859a8c0b 0x23840cf42ed8176) (w 0xbb617685bd010e 0x20c40ed81e512e5 0xff61fe86868c17 0x37c302860b0715))) (q (q (w 0xbb41d983db072a 0x37c302838b0766 0x17c1da42ed872a 0xe541c582ed01aa) (w 0xbb630283b301be 0x195432e88bd0cad 0x1cfc2a1438b8c8e 0x1564302c009076b)) (q (w 0x18e618d899a8c17 0x1bd406f85270c15 0xecc176861b0a92 0x1d2c41885428c17) (w 0x22ac30546bb8012 0x18e41db8291050e 0xbb44f283b30c36 0x15c60ff857085db)))) (q (q (q (w 0x182e37087e50c85 0x186e2d880fb0b41 0xbb61d9854705d9 0x24b231cc03b003d) (w 0x1c862a28639025e 0x191c2d187250c99 0x1f5e39285b88ea3 0x31c2a187c309c2)) (q (w 0x84c38a8011081a 0x33c00487210a8a 0xa0406f8395019a 0x26404980b9055a) (w 0x168a049c2ed0a92 0x19341ca872508a2 0xd42d140998a92 0x193404c8a290196))) (q (q (w 0x37c17685490c8e 0x12ae00484aa8133 0x2621bac00906e9 0x266176809312ea) (w 0x1c861ca85490ea1 0x1e3c3e180510fad 0x4420680c70a86 0x25cc02f81e50e2a)) (q (w 0x1514004807d0162 0x37c1ca87210a92 0x264049828105da 0x1932028c2ed08a2) (w 0x17c3ba4099815a 0x152403e84510162 0x264176809300a2 0xbb402880df0a92))))) (q (q (q (q (w 0x25d404d804c80a3 0x2b638a81a08127 0x1ac435783010c65 0xe0e0048382818f) (w 0x1aba390c07d1009 0x291c17b442d885a 0x22f23a8c3ad075e 0x195c41c82f51026)) (q (w 0xe5432386550cba 0x2437e89568faf 0xb5c1ca84bb00e2 0x1eba038c00905ea) (w 0x13237ec00905ae 0x183440580fd03ea 0x1bf419581bd03eb 0x20c417b82f500e2))) (q (q (w 0xeb41ca83db07aa 0x1c5403842f7875e 0x1c617b83ff0ea2 0x1c417b858b0c19) (w 0x1c5437e832b037a 0xbd417b83af072a 0x152c1d68071131a 0xbb414080510fae)) (q (w 0xb0436d407181be 0x15fc131887c837b 0xb040f7844907d6 0x195c32682611032) (w 0x191c32a864f0cba 0x255a0f7c4070bfe 0x22f4359426383ca 0x7ba17bc6b90d62)))) (q (q (q (w 0xe5425485470126 0x7be03e86388127 0x1a1c33f86890895 0x3f421d432b85ae) (w 0x14406f809281fb 0xcaa049c2ed00e2 0x842195c1e10236 0x15422880b910ee)) (q (w 0x12e428481b1038e 0x293404087b1001e 0x2438a80110652 0xd0c20b85750256) (w 0xbb404983e50716 0xf5603880df00a2 0x18b42e380c90b1d 0xbda21dc6770d02))) (q (q (w 0x20402a80b9079e 0x156004834b07ca 0xa9c15282610379 0x15421d41bd8012) (w 0x151c1ca87150022 0x274414983710652 0xe2c1ea800907fe 0xbb4038809307ca)) (q (w 0x256a02ac0df00a2 0x77e0ef8009072a 0x77a153c4670d71 0xa0402a82f50976) (w 0x37c02883e50716 0xd0c11781bc80ab 0xac00a81e30976 0xf9417b82d70166)))))))) (q (q (q (q (q (q (q (w 0xa0406f838b12ae 0x27e20dec39507ca 0x10ec17b800908a2 0x7940de834b06e2) (w 0x1c54008809b012a 0xbb42a383e500aa 0x24c038839500a2 0x59c3c840558012)) (q (w 0x195c326874f012b 0x2432386550cba 0x3d408183f6837b 0xcac1f5812b0afe) (w 0x101c254808103c2 0x206434386010cf2 0x1a0433f86871342 0xc9a040c39504c6))) (q (q (w 0x21dc08d8a8f087e 0x1f44b980cf03c2 0x6f404080090022 0x1c5411483950a8e) (w 0x10fc3ba83d08103 0x79439084510eba 0xe542a381bd0102 0x24c02a85950762)) (q (w 0xbb406f80710a8e 0xb8a02ac0510502 0xf9425d844b0b0a 0x1184140839503ea) (w 0x1d4435286ab0d46 0x2417340718d3e 0x1c614080710e2a 0x1c434e89e30a55)))) (q (q (q (w 0x1c6352864b0502 0x134040c1e505c5 0x24c27986148127 0x118403885470d3a) (w 0x1aac32586a30d4a 0x37c1ca80550cea 0x15602882d705da 0x191c32a88390cb9)) (q (w 0x8043164071872a 0x13404d86ba8127 0x263417a807105ae 0x37c176828100a2) (w 0x180c02a83f10b2a 0xa04028805505ae 0xe5404040718012 0x1a72040c6ab02d6))) (q (q (w 0x1a842148081134a 0x192c35186a50d52 0x37c03886750d56 0x1c602a805105da) (w 0x1954314873f0601 0x24a040c6530c8e 0x151c03840938792 0x2416b809280e3)) (q (w 0x40e09781ee8127 0x40a095c4eb077d 0x16541d88293055a 0x37c040807107e2) (w 0x10c2040c2ed00aa 0x182c0d0816d012a 0x44063828105ae 0x24c04080090e2a))))) (q (q (q (q (w 0x14402a80710502 0x278c09586308103 0x19d414080710d3a 0x20435080510d4a) (w 0x15641da405180aa 0x1443a08527093e 0x1562a4800901be 0x196c314873f12b1)) (q (w 0x1564004865708f2 0x15606f864700aa 0x8340af81e50fa5 0xbb41ed897480e3) (w 0xa4414387bc8103 0xc6c19080668127 0x1d0404983b1018f 0x15402880810de2))) (q (q (w 0xcbc2cc8aca8127 0x1d2c51f410387de 0x1c5402885490206 0x5aa081c0090126) (w 0x59c0dc820b03ca 0x143c33986430dda 0x15438a80110206 0x2417680930a92)) (q (w 0xa4414388aa8127 0x154081c0c70762 0x14404987410de2 0x1d04378810280ab) (w 0x40e2a380548127 0x4ae36980fb0c79 0x195a0b5c0c909c9 0x191c326809909ca)))) (q (q (q (w 0x151417680df072a 0x116c09a810300aa 0x31c1d88291050e 0x14408187410de2) (w 0x82c29188b080ab 0x1a9435081670a86 0x15242cc86150dea 0x144176860d0102)) (q (w 0x1d3406f864b0d3e 0x18c40dc89e30d56 0x24c00480550d52 0x15406f864b00a2) (w 0x172a040c54700a3 0x1a92049c16b0e42 0x192c1ca80930a8a 0x19d417680810d3a))) (q (q (w 0x146028805501be 0x19da02ac0710421 0x30c35940718e6a 0x14642e540818bea) (w 0x1d1c31840938ba6 0x31e06184e48133 0x1ba206fc86f0d09 0x1902081c4e109ce)) (q (w 0x5ae081863f09b6 0x6f6342847f0dbd 0x77e343847f0dc1 0xf4a0f7c0090665) (w 0x241c341f58012 0x98e00483cc8403 0xce2156c009066d 0x2419a42e38012)))))) (q (q (q (q (q (w 0xa8e00482a285cf 0xa82152c0090549 0x243e842a18012 0xbde00488b285db) (w 0x24ba180c009121d 0x2411a43218012 0xc9e00489b4846b 0x2572194c0090f71)) (q (w 0x240ee432b8012 0x46004801083bb 0x1d3a199c0091381 0x2454843358012) (w 0xce600488b8866f 0xe720d4c0090351 0x2445143878012 0xe7600488fe8717))) (q (q (w 0x240a1d8c0091231 0x2449c43b58012 0xf26004848e877f 0x1c621e6c0091235) (w 0x2442f43cf8012 0xf4e23e81a08013 0xab21cdc39b09c5 0x9841cd43d580b6)) (q (w 0x17c40f6865287d7 0x112e015896083db 0x562233c2670eed 0x7429b849902be) (w 0x1484213828f002e 0x40c2a286e307ea 0x8f413b87cb0572 0x21fa247c54d0246)))) (q (q (q (w 0x48c247849f807a 0xcac2fb448f8a9a 0x1bac16080cd0973 0x151c2a286b50dc6) (w 0x123c34181030172 0x136e2a286e28977 0x15c228cc5470d69 0x17c2b2452383ca)) (q (w 0x48e25d81230a4f 0x8d225dc1210cb1 0x1a9c2b4807f0122 0xe7c1cb85530bee) (w 0xd641ae83950742 0x19b436281f509ca 0x175c27684eb0a6e 0x123c34182c10246))) (q (q (w 0x24608185190dd6 0x40c04880c90a31 0x40c26d81230bae 0x40e13082a28123) (w 0x188a091c70d0dd5 0x314380435993ba 0x246048863e86bb 0x1baa1cfc5490dc5)) (q (w 0xae41e8448f872e 0x150e43e86dc8a57 0x1ba22a6c0cb0421 0xf340fa45658a8a) (w 0xf3629785370a76 0x1b8c2b4c47b0341 0x15fe04881a08aeb 0x32c2fb84510b6d))))) (q (q (q (q (w 0x11ec31145858186 0x121c2bf458b8342 0x7ec41886588b33 0x682300c1a10bff) (w 0x21c49a460388f2 0x183623a81a08c17 0x196404884fd0dd5 0xaec048860089fb)) (q (w 0x2e405f85f7074e 0x1a0c23c85850d6a 0x16dc2a486e30fee 0x180230ac5850d6a) (w 0x185404888a10576 0x1a0a300c4790172 0x161435a86010fee 0x18062c286b5073e))) (q (q (w 0x244414b80b90ec9 0x1b1c30080b907c6 0x244401185850d6a 0x1b1c05c860107c6) (w 0x2d2011c5850d6a 0x51c017804900da 0x152405c83e30046 0x8e2c286b50c02)) (q (w 0x150a036c84f0dc5 0x6c2bc801908ba 0xae4375806d11c2 0x8c16f868308f2) (w 0x161435a85490dc6 0x440af8a2c8047 0x1ad42a486e302ce 0x5bc01182070b0a)))) (q (q (q (w 0x8c10381670022 0x1ad405c85490dc6 0xec2c540238b0a 0x2cc37189910bfe) (w 0x2e40488549100a 0x2fc2fb85850d6a 0x17dc03d80230b6e 0x8e01185b7017e)) (q (w 0x16dc05d84510bed 0x8e01185d7018a 0x149a036c1ff0341 0x7cc2b8414781a6) (w 0xb7e1c48952840f 0x1b22a1cac50d2d 0x93c47a458588f6 0xbe41c1424f84aa))) (q (q (w 0x216409280f484ab 0xd4c436458b825e 0xbce02282f28bff 0x1642300c9d702b1) (w 0x574008461584be 0x19b60f381a48c73 0x4233cc47d0d61 0x145c0d046898e2a)) (q (w 0x1f7c36c469783f6 0x15609880548d77 0x27a362c7490341 0x13b431d46f1942a) (w 0x5420446938d26 0x1c6628681a08dfb 0x55415a473588ea 0x1d0624081a082ab))))))) (q (q (q (q (w 0x111c10047478a1a 0x12140d042018a5a 0xd341a78566888f 0x636183818c8acf) (w 0x1e0a3a7c1e914d5 0xe64271475182e6 0x1e0e10f81a08ebb 0x15823c8c1b90cb5)) (q (w 0x20640f985ed08a2 0xe542a286b302ce 0x1ac433b850d06ea 0x1edc3f588db11e2) (w 0x784485801d026a 0x1e5410643758d5a 0x2cc3df81e50172 0x14ce30585328ac3))) (q (q (w 0x50c00f8819150d 0x1acc29981d913aa 0x79404d85610a8a 0x2cc35c839506ea) (w 0xc276806c8287 0x6542c5818d0c2e 0x741ec81e303c2 0x2adc15f87a71512)) (q (w 0x1ae435681431066 0x128c44841438c66 0xec4f9852110fe 0x182c09a892a83b3) (w 0xf6627387fa86eb 0x15021aac35507a9 0x4cc22e43d586a2 0x9cc0e8453384ee)))) (q (q (w 0x1586213862083a3 0x4c40ac810b0e65 0x1ebe09a87b48217 0xe4a209c4290825) (w 0x6823d8c3911042 0xa1414647b78dfe 0xad41ee87e0851b 0x1a5634a86b287bb)) (w 0x10fe21f8a3b0d65 0xfd23dcc47b0d65 0x1ef6212887f04ee 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1842008533760098310),(1,1753174),(4,8080583716078418067488),(6,85772108693537),(8,11677450286),(17,16241279009),(20,702595630690140208),(24,129204428857489),(25,114363102445713),(26,118209245290641),(35,53199119357155448965939336),(37,8375353294700285845542),(38,103366643802269),(40,1094496220117393614),(41,837755302798901281),(42,8670811983985236181024),(43,65289816399338940839149704),(51,8486475169637500305608),(53,114363102011467),(54,67078129041455),(56,1008919576698273825),(60,122407096840672632358789126),(64,1080987066341130273),(72,16241320050),(73,1053962169773678616),(74,4612194984015663063087),(76,128657491189814),(79,66498742218954119836795020),(80,9003105606939157643476),(81,15704998011),(84,4464503913093844484121),(86,95665699864686),(87,87971266216081),(99,508960090381475869),(108,102816284008621),(109,132506923425967),(110,12470512451469747757074),(111,1117025762320228430),(113,32439351377949),(114,1080993118353457324),(115,14905419600110310195234),(126,1121523314097250473),(128,13893157024),(129,4058765631409378418702),(130,13282196230454150496295),(131,8322474087),(132,15772434607),(133,1058448728514699406),(136,103907607314479),(138,128104850071694),(139,534850549165912247018506551433),(144,68723436617760),(145,1089933785946259488),(146,842269349196808334),(149,1080990361922691111),(155,129208053096635),(156,126456387985550),(157,103915594293390),(158,1067478468093370536),(160,131957167612079),(161,8265127736154946388064),(163,14429659281),(165,34760712756848120325087279),(166,37783322453789322389086250),(167,32341680539510592244146190),(170,936862535235543207),(171,11812593830),(176,8892262991467153580202),(177,129206509232294),(180,279256165400182801),(181,16644980855),(182,131956831346800),(183,96218006110353),(184,1094498968896454834),(186,8892357563210970554536),(190,1085492866602901649),(191,614088989689479108116546773024),(194,563016477834666016),(198,986406530055569587),(199,6161892629037869097010),(200,4612194984015260246045),(201,12483764403),(203,66497856869826268782346380),(204,1094498968963571898),(207,85771570913305),(208,67078129041470),(209,601708682971479263127449272524),(210,517946946456313882),(211,549472143847866410),(212,64878367170607),(222,1117021364273741935),(224,4501523500931586908186),(229,4243142982560129671193),(231,4538444011226526048294),(232,1058471271926030543),(233,549472143847866394),(234,563012079788089376),(235,549471593488007194),(236,8892371099301170503855),(237,1116976274632835104),(238,63229301415995),(239,128656685891695),(245,995357646566055968),(246,8486340029207381065789),(247,531473140380483654),(248,1089956879851757596),(250,53332220182560),(256,309521886154502435021900972058),(257,8855495625550381531290),(259,563012078982660125),(260,5755663406613628583968),(265,54),(270,9187573052624927908041),(271,131957100691567),(280,1116976274632736800),(282,807170154837630486127003123784),(289,4464630027627574779929),(290,79172823998480),(291,544969643799273504),(292,1089999766509469807),(294,1094503916833038551),(295,1058466323519627465),(297,126457663250569),(298,4501523518525920698442),(300,1094502817254269129),(305,53332488683600),(306,88514847244336),(312,1094495120404332701),(318,1035896092204318782),(319,1040449725382910150),(320,15705260155),(324,8929291605748087439565),(326,129206643695786),(327,127008761233582),(330,1094502817254269082),(333,1094504467595583690),(334,136349911293980),(335,15772385499),(336,495439944778072134),(337,495439944778072078),(338,495439944778039310),(339,1080992568462647392),(340,614091710584585833374241325254),(342,531473140380385302),(343,8892357580805170086086),(344,4868365158278864008908126553432206),(349,16242131067),(350,9150666051479267909830),(351,129207382007995),(357,1117012562409168989),(361,1085492868750647503),(362,1058460275534569670),(363,131957100494959),(364,12685099187),(365,1085485721589465289),(367,8855495625552663634131),(369,531472590289027094),(370,4501487489728901693519),(371,531473140380483606),(372,98414411309094),(374,563014832325771326),(375,1080987069898670224),(376,12416573609),(377,72543814259587258091184289),(379,563000537063768138),(381,74961444159539076825546784),(382,1085496717980950733),(383,120960977551517),(384,563016481593212990),(389,133055739773139),(394,96217804783761),(395,544965794635972625),(400,549499633517707319),(401,1094503917571219669),(403,544998784213147710),(404,65289927052778483911098447),(405,563003285104230429),(407,15504023726),(409,68725987016733),(410,12483674158),(411,414381198463688730),(412,563014831990071358),(426,4464643538427195088921),(427,9150269676426935664669),(428,8929007820690331992096),(429,129207784661167),(430,30789479899153),(439,1026940026482163865),(441,4612208499212188868637),(442,133056679075994),(443,1117015867454570701),(444,1008925627905581208),(445,1040450275608510671),(446,126458467901530),(447,15839617250),(448,15369773168),(449,549489738181656650),(450,1269814),(451,64877025058838),(453,74961001559291691874877472),(454,74962256181087482048905248),(461,562999986166915101),(462,74961001559291691874869280),(463,133056007389296),(472,549505682375499838),(473,123160135155868),(474,4501523518525920698394),(477,4612194978517701885969),(478,3800466176182080364561),(479,563003285641101341),(480,517963990832963654),(481,67705159123724544405626912),(482,1008919575892967457),(484,302093037066712476840926576672),(485,10738647185),(486,36574396877392164984053792),(487,531485235276660795),(488,53332488618016),(489,549504032906731582),(490,544988887400505376),(492,549502383840256055),(494,72543555996159725750321294),(499,1117024664419229808),(500,194620672491619),(501,4612167953620597694493),(502,15772016806),(504,15705358563),(505,1053965467771551777),(506,16242262243),(507,15089999657227509891106),(508,16242262139),(509,113809990828177),(510,113260167282749),(516,117658080182414),(517,1008919573678522415),(518,128656685785135),(519,8375353294700285845574),(520,1080983764786307162),(521,36574175502955779451183151),(525,136355885326525),(530,1040455773166624934),(533,4464630038624838737982),(534,126458870554720),(535,563017031415988283),(536,128658296463466),(541,8855446074957014614063),(542,1080992019110232232),(543,1080987069696835665),(544,1117024664621220008),(546,126457662529583),(547,549504032637960239),(548,563012083009732682),(549,644071377401937999),(550,36876296263881447094837295),(552,1286289),(563,8523382168583667310797),(564,1094503917571096746),(565,563003285842771994),(567,1085496717980573866),(568,131957302050988),(569,131957301805228),(580,118478862892864009660907566),(583,1089933788496765019),(584,125908444364911),(585,8255266870),(587,508967238280806417),(589,698116772289273935),(590,6862625694617493258272),(591,127008023109834),(592,1121523315976560841),(594,15436791927),(597,74961444524348241982791712),(598,16644243513),(599,9187568539678377894089),(601,4280162600086766542898),(604,73145768033848694544138272),(605,8929061869933241499680),(609,463901001410535438),(612,10738704526),(613,544997681010171936),(614,15369650290),(615,508960089509019662),(618,4612235510914348630090),(619,134706416484532),(620,1117026313418735794),(621,136905438937200),(625,414381198463688733),(626,508960090381475872),(631,123314861355260900778098742),(633,508966138030972975),(635,131955220668463),(636,136349105987600),(637,129758144454826),(638,133053390143598),(640,123159732002849),(649,4612194984015662809105),(650,4243192539750297198647),(652,136905438937184),(656,1044962122311327951),(657,103911432511520),(659,14429716633),(661,114905475416096),(665,129207784562863),(668,1035911485165674529),(670,123709487841433),(672,53332488683552),(673,73148683096845585583325270),(678,436883252473888785),(679,14315123789751940145186),(680,15089887040847405711394),(681,14499591248083033849922),(682,3187043),(683,3837386685927263756335),(684,14631256187),(685,66524144877606),(686,113810192154769),(687,1058466323519676623),(688,1049405240141078583),(689,1085496717980852429),(690,133057081180274),(691,123314123386405015691821122),(692,549504033309048879),(694,32040223946947669793529928),(695,14942313105852063088706),(696,62126433886240),(697,136349911801884),(698,73148867073344479030657071),(700,133056746512539),(701,4243165518152532975642),(702,123709487784078),(703,1089938187684266046),(704,129207784521915),(706,67078129066031),(707,563016481593065532),(708,4612240012313006374944),(709,8412557569709665632398),(710,8855139751011073515552),(711,508936997617008665),(712,8855486620551492485288),(713,1094506666081501295),(714,133605831188693),(715,531483586009358398),(716,8928773633507427074095),(719,97315168149536),(724,131953878589552),(740,73753440528493400023326749),(767,4169401057656271274009),(768,6973675500414187045006),(769,549504033309188158),(770,102262769631342),(773,15772115122),(774,549504033309417534),(776,563014831990071355),(777,85771571437601),(778,8855486620551492206667),(780,131957099815024),(781,1035907082286850064),(782,8523422700980246069390),(783,129207784546474),(784,544992736026746935),(786,1116976278860685344),(787,66800604784014498437742734),(791,1080992568060108912),(796,765703205648056366),(804,8265105217604838694970),(822,517946396431851546),(825,131956026073200),(828,1053965465556934752),(836,1425454),(837,1116991675178483769),(838,14362312823),(840,4169401059855294529565),(841,128657222721642),(842,8855446079355061403737),(843,64878904459323),(844,103907070435360),(861,126458467934310),(866,1117010363520237630),(887,1094495120471548102),(888,39881302521181481559271841915175305356),(889,508960089509019718),(890,131956832059503),(891,125359158403281),(892,113813011112078),(893,544988885387018265),(894,117659221049496),(895,131956831797359),(896,30789479956497),(897,35667370426252419142180911),(898,9150621011629736509529),(899,9150666047626010296409),(900,1062978718636040394),(901,1058459725644292241),(902,68723436552224),(903,508940846511685649),(904,1094503917638443206),(905,544999334170386520),(906,1425471),(907,14429692057),(908,563014831990202430),(909,32988570443808),(910,133605831123122),(911,1058466873409683663),(912,118210050629785),(913,1094495670428688586),(914,436899746691678225),(915,8412692695292820635790),(916,1026937277166215368),(917,114363102486726),(918,1026937277300465809),(919,8966104026902922125513),(920,1058472370632253582),(921,1058448728514674830),(922,563014832191529022),(923,1080949679992578107),(924,4464643554371925893176),(925,118761685926041),(926,128657491705979),(927,1523775),(928,549504032906395695),(929,1053962166686457949),(930,8855446081551400108064),(931,563014831788507183),(932,16644751479),(933,16644882551),(934,136354072551514),(935,563017027590373402),(936,62126366629905),(937,123705125642382),(938,4169459590705384341542),(939,37783285803518647477977135),(940,1117021362931589240),(941,129758144102575),(942,436899196600541213),(943,7490080713748104462364),(944,118208238657678),(945,118208238665881),(946,13624410257),(947,1080992565912625264),(948,113811198836890),(949,851283146058317978),(950,9597583406),(951,1040450275608486038),(952,837768498281513083),(953,562999985160208413),(954,123155504037921),(955,1040449725382910154),(956,119861129699418),(957,1121530461661241528),(958,123155839647777),(959,1026941125456781454),(960,16241868923),(961,8855491124145414914110),(962,120409074057386),(963,1026944424327389391),(964,4612231017210325721117),(965,1067464173972308110),(966,96768768688283),(967,16644014199),(968,1116994966062047287),(969,102816485294234),(970,136354475016249),(971,13892845725),(972,13893066912),(973,113811266068650),(974,102815075254326),(975,15772287183),(976,963869287847886934),(977,132505849684113),(978,98967590600828),(979,14765744335),(980,11745362074),(981,16309330098),(982,968389932254576791),(983,15772123323),(984,8265127745504016564378),(985,120409073827982),(986,12617998506),(987,8855473078960579854398),(988,1080987063321100335),(989,11745312918),(990,8929264581400738447502),(992,113811198787734),(993,136354475204704),(994,1094504467595583658),(995,127008023118031),(996,8486479672687237652682),(997,13960339654),(998,8855495625552529318092),(999,10469482555),(1002,1080993118353318063),(1004,12550799535),(1005,136351925067834),(1006,119856432111632),(1009,131957100232815),(1011,1067478470241165512),(1012,1053965465556877359),(1013,1053965469784858720),(1014,123159933321309),(1015,131957301846188),(1016,1008923428546551952),(1017,4612231018861204013112),(1018,562984042040131613),(1020,65289853522526062886723734),(1021,67078129041467),(1022,1080947480969617441),(1023,123709420740759),(1025,86321998798998),(1026,118208037339289),(1027,16644513965),(1028,1035947767102824487),(1030,981886983549706264),(1031,35667554709024130031992854),(1032,136355548946544),(1034,1117021357562339383),(1035,1121523315976626377),(1037,126454038716440),(1038,4353710854811471257622),(1039,460557220555862567430465732640),(1041,97310940299296),(1042,6604465837232668205078),(1043,136349642858551),(1045,563012083009675293),(1046,4612194984015663161404),(1048,12550668351),(1049,120960977617083),(1050,4464643554371321651225),(1051,4612235521360111566877),(1052,4612167954171159003215),(1054,15772434587),(1056,15772434575),(1057,1094503917638443174),(1058,66524144861216),(1059,96216797241383),(1060,544997684567400495),(1062,36876591447815424003498039),(1065,14698561738),(1066,8855473044873370263623),(1067,5571448169104933314598),(1068,96218677321870),(1069,96218408771726),(1070,9150512885652569923662),(1072,96218408730766),(1073,121510666354899),(1075,85768417288283),(1078,508960090113040416),(1080,1058466323049865370),(1082,131953073455153),(1083,131951059410991),(1084,14765744330),(1085,1094495120404332698),(1086,563012083009585200),(1087,1040449725315760270),(1088,9150566928848098377817),(1089,13960339611),(1091,1058469622188753101),(1092,9150422813660022513722),(1093,8966144560948835467414),(1094,114363102478511),(1097,14698070158),(1098,1080963428250878096),(1099,1026944424662982860),(1100,37783433413511580656353362),(1101,120410617782426),(1102,4243188036150669795353),(1103,1026944424931451080),(1104,14698152081),(1107,14765744338),(1110,30239791251481),(1111,35667112144808293027143702),(1114,1116976278793887833),(1115,113813011087535),(1121,10738679953),(1129,1116978477548707933),(1130,131957301944492),(1131,120409141239978),(1132,74962366992199753001500882),(1134,563009333156601885),(1135,119857237205085),(1136,15100756113),(1140,13892845718),(1141,1094495120471548054),(1142,132502896590993),(1143,1026938926232289433),(1144,8412701699742960402574),(1145,67623992098848),(1146,1058466322915647686),(1147,129758144315567),(1148,1013430326775750810),(1150,133056142303399),(1152,129206576603281),(1154,1121529913046376658),(1155,127007620407462),(1156,120409141239986),(1157,103366643802266),(1158,129205234262173),(1161,1080949679992873053),(1163,563003285842886688),(1166,963853891463290969),(1167,120407261945998),(1168,563003285842837578),(1169,1117010365802012700),(1170,16241893555),(1171,508940846780121105),(1172,1099011915513651410),(1176,8043708236831480209423),(1177,133053457711258),(1179,4612235521360850067547),(1181,1121529913046393045),(1182,73451135912689123112706255),(1183,1080992567254687822),(1184,8966203116541158547657),(1186,10335928353),(1187,544997684231815238),(1188,13892796566),(1189,1044962121573064870),(1191,436883252742389785),(1192,13893189830),(1193,1080993118353596618),(1195,72544183180912846174797884),(1199,120960977207450),(1200,463918595744325646),(1202,1058448728716075162),(1205,1058449279075868826),(1206,1022385842474016842),(1207,584374197026853189020225249420),(1208,1053944575707963435),(1209,12617998496),(1212,4612217503663067455550),(1213,69823878775441777262977166),(1216,119861331804371),(1217,120410617757883),(1218,126455582638222),(1219,8412728729038447386839),(1220,123705595478158),(1222,1117026313418997970),(1224,16242098299),(1226,114363102445743),(1227,810742502201974899),(1228,8966198612941531087050),(1230,1026942225773822109),(1233,4929207435027467398317500863725768),(1236,8855139796093801996316),(1238,1040428282691272873),(1239,8855328947281171587153),(1240,8670983144970063831185),(1244,133605361377430),(1249,73450914556265487358607560),(1250,121509928083611),(1251,8670996655768945770638),(1253,1044962122310992040),(1254,569488084962018272915170443286),(1255,1121523315238314134),(1256,1121521666105204940),(1257,125908511481958),(1258,103915862720668),(1260,1040455773166624942),(1262,62126165450784),(1263,117658482851992),(1264,10469498908),(1267,133605831098554),(1270,436899197137412125),(1271,968387731754713263),(1272,133053457752218),(1273,118211460325551),(1274,563012079787966481),(1275,517946396499173398),(1277,9150125554641588838432),(1278,436899747497443360),(1279,990912328639144093),(1280,1094503917571219657),(1282,74962256293718161576280232),(1283,8486430117692468551751),(1284,127008761233455),(1285,1058466322915647630),(1286,1013423729169260689),(1287,1117024664621293736),(1288,1117015867252736089),(1289,128652525133840),(1291,1053910488633172043),(1293,8929233021562488823895),(1294,11745362070),(1295,837748703783444496),(1296,1080977166776803382),(1297,1089973374606598168),(1299,927820696397815889),(1300,837753100084658209),(1301,113257952690235),(1302,11812593819),(1303,9150666051479267508390),(1305,11745362077),(1306,981886983012835344),(1307,120960977207453),(1309,8265069165717538734161),(1310,3800421136337515962385),(1312,74961665921321318558793817),(1314,10335928343),(1315,8412728729038313152669),(1317,9150675030637351862389),(1318,124806650757288),(1319,1090003059340124272),(1320,9150566931049000927325),(1321,1058449279075877039),(1322,1099011914909573335),(1323,563012083009683485),(1324,129207314825403),(1325,8043618171438351753274),(1326,4169428079254035374094),(1327,133605361377451),(1328,123705259589656),(1330,4612235524110098858013),(1333,549472143847800858),(1334,128658296397871),(1335,8265123242997524987979),(1336,684613671666475032),(1337,128655343706227),(1338,128658296504431),(1339,1008923972597653593),(1340,517946396499173414),(1341,9150593984536695742522),(1342,1035926881885814886),(1343,1053968769125048378),(1344,1094495120404390089),(1345,128657893843040),(1346,123159933050976),(1349,9150566911255912357917),(1350,299617156619161784526542594073),(1353,1117024664419237999),(1354,136347697217627),(1355,136351925100664),(1356,12550668433),(1365,14698537110),(1371,120960977551547)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568013 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11623dfc40d00d9 0x144436c44598262 0x1bd40d047d18ca6 0x197440f864a8fa7) (w 0x147434e47d78cae 0x1f863f683d08fbf 0x84a3f2c87d0d0d 0x1ec3e047f783fa)) (q (w 0x202e3f685409003 0xad2409c7f70341 0x22142c2b7050a 0x744784009803a) (w 0xba607d82e89033 0x17ca09ec4030279 0x16ca40fc5e30a36 0x22842dd48219142))) (q (q (w 0x247a414c0b9017e 0x20be04281e3002a 0x28c05c88290bf6 0x2e441748298502) (w 0x2082417c2810146 0x143441785f3017e 0x208614080b91052 0xa22096c12d08dd)) (q (w 0x7fc3aa42898522 0x53e0fd814e88df 0x16322c5c0870b15 0x7ec014458d83fe) (w 0x11be23d846e8053 0x18ea2c5c03b0b15 0x4bc05144938926 0x20a652f83f88eab)))) (q (q (q (w 0x28c140808b03c6 0x13943f2867e905f 0x50c30c8877135e 0x1ec4110823f0a8a) (w 0x34c066877f072a 0x74059839101aa 0x14d43aa8011002a 0xfe43d5882f1042)) (q (w 0x28c140808b03c6 0x22c0f1882f0dfa 0x2ca0a1c0a30502 0x78c00a86fd01aa) (w 0x20bc05182810116 0x1b7c28686ec847f 0x78c41080088dfb 0xd4405182810116))) (q (q (w 0x20bc00181430dfa 0x200a004c23f1506 0x1e6c008414380fe 0x8444ee823f82be) (w 0x19a428d86448eab 0x1be43f382b28eff 0x1f9e03b85ec8fcb 0x2972401c5110341)) (q (w 0x184434e4821805a 0x1932308c6b90c9a 0x1302417c6b90a22 0xe5c2e5483b8326) (w 0x7d41e88353123a 0x28a4326483f865a 0x213e28786429097 0x16c2428c4e50bcd))))) (q (q (q (q (w 0x285c3554245848a 0x41e08386d890bf 0x1b923c8c7910c51 0x194a432c63d0372) (w 0x28ea434c62909d6 0xa92151c2a3099e 0xe5c343486b8582 0x18b42c785c690df)) (q (w 0x22163fa857290e7 0x1f3c2f181f30cb9 0x3ec42788088f9f 0x21bc33a48098d76) (w 0x5d60bc8174909f 0x126424a82c1127d 0xe44185839282f3 0x115c09e845c8617))) (q (q (w 0x1f040348768827b 0x125642a868080d3 0x184c2f680bf0b59 0xb7e16f84bc8933) (w 0x12f62ed85110b85 0x14bc298840f05bd 0x281c3e884270a8a 0x944051825711ea)) (q (w 0x15643c082590006 0x12f2128c5030872 0xdb437742598192 0x8bc3888a070006) (w 0xb7e05185590f02 0x191a138c27904e1 0x21ac373440f9456 0x195a309c82f0a62)))) (q (q (q (w 0x14c4309851110d6 0x2e448f4613905e 0x195c388c4e50ab2 0x1b9a42ac02b072a) (w 0xe5442a85110e22 0x20bc1dc86130056 0x88c11085450a8e 0xb7e207825105be)) (q (w 0x142425b808310e1 0xee416f824f0f9a 0x88411182510a8e 0x28c2ac85450f02) (w 0x11cc00c845a8107 0xc94284843d01d2 0x26741f7822d0f62 0x93e139895307fe))) (q (q (w 0x93c148828b0e11 0x220c43d424f84e6 0xfbc12786f70f92 0x1e04139895307fe) (w 0x20c05185590a8a 0x267406385fa84a3 0x15641ca85110d9e 0x20bc2a285a90106)) (q (w 0x16a2063c251081e 0x30c207882f09ca 0x31c328899d0bc6 0x15141ca882f04a2) (w 0x832063c0830ab2 0x17ec29a80c30f9e 0x31c0d8882f133a 0x14443678559113e)))))) (q (q (q (q (q (w 0x196032814284a3 0x59c03281110139 0x1fc013816f0022 0x71c0e285bb0f4a) (w 0x14d405c82590196 0x20bc0d885a90ab2 0x14442d484e50223 0x15141ca83b9105e)) (q (w 0x94404182230442 0x16ea145c547081e 0x84400881730072 0x6c4288853513ba) (w 0x1be42a383b90222 0x88c041828b04e6 0x156428882510442 0xe62a285a90146))) (q (q (w 0xf4041c4e5081d 0x14ac50541118b52 0x20bc0518559072a 0x16a41ca81110106) (w 0x11a041c82f0a8a 0x9c04e813f005e 0x168c3b8800700ca 0x96406581c7038a)) (q (w 0x30c2f1899d00fe 0x19442ac80830172 0x151c063882f0072 0x3b40788770800f) (w 0x14442dd402781e6 0x9e405140398b46 0x14442fd40478ab2 0x21e42ac40658bc6)))) (q (q (q (w 0x1b4a003c047000e 0x7d2023c68112c2 0x33448f4083887e 0xb4c39582da813b) (w 0x1e1c13f40c7846e 0x44611e837b0636 0x4fe2d889610b4d 0x19520e2c4290aad)) (q (w 0x1ba0e3c65708ea 0xcda128c073033a 0x6dc2e5425984c2 0xa2e162849684ff) (w 0x16e216fc87b00a1 0x16e221ec6b70196 0x2222dc5f9019e 0x41224bc3f90312))) (q (q (w 0xd941a2410589ea 0x209c4a744f58606 0x1764320853b03ca 0x89c115874906de) (w 0x47c0a681a08a6b 0x16f406185cc823f 0x184e05d85ec8aaf 0x1b4e0b7801911d9)) (q (w 0x105237cc3ef1081 0x22da20ac0fb090a 0x1dc611e871184ee 0x1f2626381870965) (w 0xaf620f85070579 0xc8e1918a010459 0x7ba037c31900dd 0x5243db41ef86a2))))) (q (q (q (q (w 0x6a60d486be8a0f 0x193435981d50d71 0x1be18f806e90ab 0x176a3efc7df0c99) (w 0x23da435c5cb0a1e 0x9dc384486f84ee 0x1cc601e87308e13 0x1b209cc03f0271)) (q (w 0x248c0d0488f890e 0x1a6634c81e09123 0x1d7a44fc23d0be1 0x17d23afc50f0a1a) (w 0x228e2fd85450e6a 0x13b4275889f0005 0x240401985f31146 0x17b42a282b91352))) (q (q (w 0x227e2f089e10a8e 0x278413b88a30be5 0x22a64f088a2914b 0x151c05c855d0931) (w 0x22dc20e81629157 0x11dc00885f10212 0x27842a285f508f6 0x22c645485f3114a)) (q (w 0x17ac09a8469026d 0x142c28780650bee 0x22c40d088b38bf6 0x278445288a90be6) (w 0x13ac24f85f0914b 0x178445284ed0006 0x9d445587e0893f 0x17b444f849f0036)))) (q (q (q (w 0x37411a449f8a8e 0x13c000856b0aee 0x1bba000c46b0706 0x2027c26f13a2) (w 0x1402785eb0fda 0x17bc15084cf045e 0x11e42fd85e50bba 0x97c2fb85ed0582)) (q (w 0x179c2a285f50a8e 0xc275852f093e 0x62f084e709da 0x12642ab802f0ec1) (w 0x17ca002c0b90192 0x127c428404f88d2 0xc00285450bea 0x151c2f685e109da))) (q (q (w 0xe5439188de81bb 0xc2fb800101ba 0x151c2f684ed09ce 0x22cc2f940018bc2) (w 0x68406ec5fb0a1a 0x9be13c85ea846b 0x228c0d085f30a1e 0x179c23c89e10bf6)) (q (w 0x42a285f5093e 0x179c23c89e1046a 0x42a285f5093e 0x167405c89f48003) (w 0x122c2a588e10166 0x42fd80170036 0x212451785f0846b 0x2784074801101fe))))))) (q (q (q (q (q (q (w 0x7840c481f90276 0x7c425f82350bc6 0x112429483e5098a 0x97c24580010bf2) (w 0x143400b801d0036 0x15ca09dc5fb08c2 0x8d60d081f18002 0x17ac28789e108f2)) (q (w 0x17ec09d85f304f2 0x9be13785f28277 0x11e409d80dd0469 0x8d607588948277) (w 0x21c2c587d911c2 0x7ec0ff85e30bbe 0x42f7854b0276 0x1e4c2c5413b8916))) (q (q (w 0x1b20ffc12f010e 0x9bc06e4383879a 0x15cc036850f0a1a 0x9be23c80010bf6) (w 0x9bc2ef81ff0f9d 0x37209dc5ef0276 0x9be09d85fb0ebe 0x17c40b1841d0a65)) (q (w 0x11d423b85df0be6 0x58e09d85e708f6 0x42fc83b10be1 0xadc0b1826f0fee) (w 0x22421d8c13b0bce 0xadc0b183b110fe 0xf42f341638002 0x179c13781630276)))) (q (q (q (w 0x204a0b1c13b0fee 0x9dc2f9847504de 0x15cc09d85e702c6 0x1d042f9413b8002) (w 0x7409a801101ba 0x1f3c4f081f1025e 0x8340f287cf0f6a 0x58e4f08001053a)) (q (w 0x1214240804f0be1 0x178c2bd85f70342 0x4403a8019010e 0x1b4c05985eb0fda) (w 0xbc45085e901ba 0x2e424c80050eca 0x17b40f889e102c6 0x1609d85f50a92))) (q (q (w 0x13e12e81190881 0x14b206ec51d0bd5 0x14ec0ed4119891a 0x2cc05c81e500be) (w 0x297c0f08393002e 0xc18389b90112 0x4ee273809109da 0x196c02f86250f1d)) (q (w 0x5c05980b90276 0x26e418380890726 0x13b400184e70122 0x1ec057413b89c2) (w 0x196c12c86de82c7 0xa3c1a089e683b7 0x139c37c809083e3 0x20f405b42598e96))))) (q (q (q (q (w 0x7c2137c3ef04bb 0xfbc12c826f0212 0xc27380910e96 0x1c9422d426f89da) (w 0x7e43e1808f0596 0x51405c86850a92 0x2cc0ca82770406 0x160409a837f0f5e)) (q (w 0x4ec27080870c16 0x1d2c273809107de 0x1d720cac26f04b2 0x13840ca86df04c2) (w 0x38a0fcc13b0e9a 0x7e43e1857d095a 0x21c32d807b0ae6 0x1a1405b80b50172))) (q (q (w 0x1d2c27680030c3a 0x1f0a12cc4e10d96 0x17e406880cf073a 0x2e402f813b0e9a) (w 0x13b4001829909c2 0x9bc1ab878e84df 0x13b4001805f0a76 0x283a12cc2590172)) (q (w 0x27644f9811503b2 0x4bc3b541158a42 0x1a120ecc90b0b16 0xc3a5811504b2) (w 0x1e3a12cc4e109da 0x1d3436f86e50322 0x646270865b0ae6 0x6442a4875d0f85)))) (q (q (q (w 0x2cc2b980870cb6 0x1a1413082590992 0x1d2c2768003022a 0x65436f813b0e9a) (w 0x76c342411589c2 0x1ec00d8a5110fe 0x1d340598075010e 0x1e3c27081950276)) (q (w 0x64627680030e96 0x17e406680cf0715 0x2e4270868503f2 0x8f429582b483b7) (w 0xb2c0c880b903b6 0x4ec27680030e96 0x14d40f041db89c2 0x29c00e82d3127a))) (q (q (w 0x8f430e887f056a 0x13b4001874b0d96 0x13840ed865b0322 0x116a053c4e70122) (w 0x17c25687250fea 0x2e427680030a76 0x2da0edc4e10d0a 0x29c34281db0936)) (q (w 0x1b7c09d874d0596 0x6443c784e1032a 0x3442568884814f 0x2e405387c30afa) (w 0xc29d878f0322 0x20ac3c740a789da 0x4ec3a680d10ae6 0x29c37281950dbe)))))) (q (q (q (q (q (w 0x14ac019419189c2 0xe64070838d047a 0x1d2c2768003011e 0x2e4053813b0e9a) (w 0x116a047c1910f86 0x14ec256808f0e1e 0x138405c80a70dca 0x15cc3488684811f)) (q (w 0xc02f80cd0c3a 0x1d34365874b09da 0x138405386e50276 0x23c0c887c30172) (w 0x984224878e811f 0x2cc00d887f0d0a 0xf9405386e5011e 0x1d2c2768003022a))) (q (q (w 0x65436f813b0e9a 0xb14081408f89c2 0xb2c39240a78b72 0x3842a487c281c3) (w 0x1384047803d0d0a 0x32c3e140e18276 0x16e2070c0e10a92 0x138404780e1005e)) (q (w 0x29c017808e81c3 0xf434280e10dca 0x65436f808f0056 0x138429b813b0e9a) (w 0x4562828928814f 0x55209dc54501c1 0x8f429084250946 0x646142822c82ab)))) (q (q (q (w 0x2f440d83710e75 0x2f63a584ed0006 0x19a0cac39705c9 0x76e11183630606) (w 0x9b4391839504c5 0xb0435e834b13a2 0x4ec0b684eb0cfa 0x1d2c18389e707e2)) (q (w 0xc2738091039a 0x9c41dc41f989da 0x7e412680670442 0xc1c0e689e707e2) (w 0x139c04884ed0006 0x21c2033c4eb0d5e 0xfc4116871f138a 0xc1c35e89e70e5e))) (q (q (w 0x17c405e83be83f3 0x99c36c8723133a 0x7e41a5836d13a2 0x1af43a581cd00ce) (w 0x2442768003060e 0x19e27586af09ce 0xfc40c9824f0e3d 0x13440ed893b0982)) (q (w 0x734033822306c6 0xc183874b0276 0x151c273809109da 0x151c3a540678e96) (w 0xe5c297842e817b 0x1b64262806706fa 0x7e627580bd0d5e 0x13ac2f881ed0b91))))) (q (q (q (q (w 0xe5c0e684e70122 0x16c20f6c06706fa 0x14e4065805f02c6 0x1abc0fc81ed0172) (w 0x13b400186d9017a 0x1abc1cb84e509d6 0x4ec0b686d9017a 0x19c275867d06fa)) (q (w 0xda429c86ae83db 0xc3a5837109d6 0x1ec4a441f989da 0x3ac30a8508849f) (w 0xbd40c5819305ee 0xe5c1f889e7097e 0x4ec0f685470d5e 0x244033837d039a))) (q (q (w 0x13ac36c874b09ce 0x3ac2c8850884b3 0x93a133c18b0326 0x13042e485f10f5a) (w 0x1abc1be839704ce 0x4ec03381ed0a8e 0xc2738091039a 0x1b643a581e909da)) (q (w 0x7b412c827709d6 0xd2c0fc8540849f 0x151c3578397049e 0x1b64033837d0e96) (w 0x24dc35741f989d6 0x1314033837d017a 0x14bc27586d903f2 0x11843848430817b)))) (q (q (q (w 0x4ec0b680bd08be 0x2f627586d903da 0x1e1c35783970a55 0x1d2c0fc84d1017a) (w 0x7b435e84e70122 0x13ac36c806706fa 0x1cb435782450196 0x13ac35e80bd0f0e)) (q (w 0x1d2c0fc84d103da 0x202a033c4e70122 0xc05383690696 0xf44bd40bd89da) (w 0x22444d41ed87fe 0xb640cb41f9860e 0x114404141978316 0xda41a5824f8276))) (q (q (w 0xffc4e881f9017a 0x19c053836303da 0x139c04884ed0006 0x58e0678162817b) (w 0x9664e9804112f5 0x45608a833b0579 0x66412c824f1015 0x734273809109d6)) (q (w 0xd8c1b4834b00ce 0x2f42768003014e 0xd2c228880a849f 0x13b400180a706d2) (w 0x2440e680bd0332 0x20c276800309ce 0x4ec05e824f13b2 0x29c1b4834b00ce)))))))) (q (q (q (q (q (q (q (w 0xf0a041c4ed0006 0x23742f680bd88a2 0x66434e86b9054e 0x1acc0e684e70122) (w 0xc05383690276 0x1aca127c08309da 0x7b4537813b12da 0x93c0fc86b106c6)) (q (w 0x19c35c86ad13a2 0x29c1b484e70122 0x20e04184ed0006 0xc04183ef0229) (w 0x4ec273809109da 0x422041c0a700ce 0x2f43f6411587de 0x1a7435986771072))) (q (q (w 0x2f411e8284817b 0x1ab435c86b1045a 0x8f44e98190817b 0x17ac22885aa8323) (w 0xb0441689f50656 0x213c4ab424f83d2 0x19c08a852f049e 0x7a427380910276)) (q (w 0x1a940ca8680849f 0x65609d852f049e 0x12fc1a08503083d 0x9403d8197016e) (w 0x1aac1168691000a 0x65434386e70d9e 0x151c4f382f5017a 0x644028813b022a)))) (q (q (q (w 0x29c40b893b0076 0x734033819909d6 0x139c04884ed0006 0x1b6c3a184e4832b) (w 0x2f40c881950cfe 0x4ec08a84eb0076 0x151c0338199102e 0x279c17a80a71276)) (q (w 0x13b400184e70122 0xc0c0c840bd839a 0x20ec284419586f6 0xa5c0bb82ee832f) (w 0x1344269822d01ea 0x3c0288471032e 0x57452f8127003a 0x8ec20e841702ae))) (q (q (w 0x5de1ff834306f6 0xec20e834110c1 0x2940718000849f 0x7400789ef05be) (w 0x108c0d881530032 0x17c0e4819d0336 0x1424178824f068e 0xec2a38177096e)) (q (w 0x2f40e6813b022a 0x13b40018067014e 0x604184e70122 0x57c0c084510411) (w 0x724077800102b2 0x14ec28481b105e2 0x93c1a3805f096e 0x45401d854702ee))))) (q (q (q (q (w 0x29c05e81cd0276 0x139c048808300ce 0x2ca000c4ed0006 0x3c238818112de) (w 0x1440938019003a 0x654116815702ba 0x407e84390832 0x5dc1838303049e)) (q (w 0x2f41ff803b0a8e 0x4ec0e684eb022a 0x2440418067014e 0x6276800309ce) (w 0x2612007c0d702dd 0x1d643fd40a58266 0x2f632d86df08ea 0x11ec07ec7f70afd))) (q (q (w 0x1fdc2cc41158c46 0x3241ac41538c46 0x1e8c37141778386 0x147c375417782ee) (w 0x121c07e84ff0df6 0x70c1af81770d06 0x175c31187f70122 0x1394480868282ef)) (q (w 0xf4415c85450dc6 0x1ba42eb80c907f2 0x45426d419b82ee 0x4560bb86e90336) (w 0x2442ba81770ac9 0x1baa0cdc6230fee 0x59c064871b0a4a 0x4540cd84db0c46)))) (q (q (q (w 0x4562eb81770dd2 0x5de08a82bb01f9 0x15041e38a1b0a85 0x120424286dd0daa) (w 0x54c34182e102ee 0x2442b486e3091e 0x175c06486230fee 0x45608a86a70576)) (q (w 0x32438081b70c7d 0x4542db86230bae 0x4542a486b4822b 0x54c4ee86e282a7) (w 0x14620a9c0230c46 0x54c0e186e9022a 0x11ec1cf41158bae 0x81c2fb41538c46))) (q (q (w 0xafc1fc4177874e 0x54c07e87810576 0x152437586e302ee 0x54c07e82bb0046) (w 0x34c45041538c46 0x25ca0cdc11502ef 0x7cc32c85f7019a 0x67608a81e503d2)) (q (w 0x16dc0b281b1841e 0x121c371868305c2 0x8c31187f708f6 0x1c844c842098dd6) (w 0x59438681a10cb2 0x1fdc04884510b6e 0x1bac08a80230c46 0x8c35a84b90412)))))) (q (q (q (q (q (w 0x54e37582b902a6 0x6c601187f70361 0x11440b4c1690b6d 0x67401186230fee) (w 0x1fdc0cd81688413 0x5a60ce80230c46 0x121c341806b0735 0x34c54c86590342)) (q (w 0x1a9c0d881650b6e 0x8242fb81690576 0x45431187f70122 0x25aa035c6eb02a6) (w 0x3345194115811a 0x7620b2c06b02a7 0x5a603580870d8e 0x1d3a0cdc7f7041d))) (q (q (w 0xa920cec6eb0a22 0x15425d41b18662 0x156011806b0fee 0x4c43c6892512c9) (w 0x3f41fc84fd14a6 0x8c0cd413180d6 0x4540f2813102be 0x3f415d83f900d6)) (q (w 0x117207ec0fd0f02 0x48a08ac8b711fa 0x5a432c815f0046 0x48e3ec806a8047) (w 0x67403a8a451039 0x3dc31f81230cb2 0x1e6c020811b02b6 0x8c03587f70122)))) (q (q (q (w 0x15437540918bae 0x24412485d7036e 0x67202ac63f01fa 0x1ac124879b0236) (w 0x5a432c802301fa 0x8c516806a8123 0x1ac01d81588247 0x4c6011806b0266)) (q (w 0x10403b88190d4d 0x4c412480910f36 0x17dc0b486590246 0x1b1c011805502ca) (w 0xb52011c0fd00d6 0x11e42ea405585a2 0x29c4389406b8b8e 0x176c26e83388123))) (q (q (w 0xcec2e888870b96 0x225c13482d50eee 0x1fdc1b485d90b9e 0x1c642ed40fd8b8e) (w 0x13742e9847d0fee 0x48e1b485d90ba2 0x225c091826b0eed 0xd842e785c70f0e)) (q (w 0x175423b80fc8247 0x9a43bb85d10a92 0x225c2e387870246 0x68207ec3610b9e) (w 0x244011412390d6 0x1fdc09140918bb2 0xd2c04889a30247 0x120c14c85cf06ce))))) (q (q (q (q (w 0x17642e884dd01fa 0x8a048ca6106d2 0x11e41b485d90602 0x4c607e85490baa) (w 0x4c4154833b11b1 0xd841b383690b9e 0x2462ed85490122 0x7ec2e183df1061)) (q (w 0x1702048c0910263 0x11fc2ec81a109c2 0x3f41b485d30a1a 0x24604885db0262) (w 0x1702063c223018d 0x173c0ff40fd83fa 0x56627381a08263 0x5962e084c30ba1))) (q (q (w 0xa020b4c547014d 0x66e499887b08d2 0x17040b281690342 0x2cc0158017002a) (w 0x16fc0b3847b01fa 0x21c2a485d50262 0xb1423d832882cb 0x21c055803d0b8e)) (q (w 0x17540b386988157 0x40c2e5419d8a92 0x171c43d82c5005a 0x206c273887f0046) (w 0xa02081c5c108f6 0x174c08181a11052 0x2ac0ce801d026a 0x23842cd81650172)))) (q (q (q (w 0x4c42df847b010e 0x3f42a485d50122 0x17540ea85da8123 0x2ae04885c30a92) (w 0x26242cd87510b79 0x170c2a485d5001e 0x2ac2df400f8122 0xe8c0d1400f801e)) (q (w 0x3a055c11100a2 0x1dc42e3400f928a 0x11e42e985d10022 0x40e23a847708f6) (w 0x22440681690ff5 0x2442e185c1001e 0x15242ea80fd0206 0x288c43d880c801f))) (q (q (w 0x11a40ac80228223 0x130c2e8814f0ba6 0x16fc43a85c10222 0xec00980150b8e) (w 0xac00b802f007a 0x15242ea8103001e 0x3e04885c301fa 0xcda009c8270359)) (q (w 0x1840b14091872e 0x1dd4228855681fb 0x8b411b80328207 0x28f433b40338e5a) (w 0x10fc30b86af0b5a 0x175402d863c8223 0x16d401680468263 0x227435540478532))))))) (q (q (q (q (q (q (w 0x11e0238680829f 0x176a0b2c0890f51 0x19fa0cec5d30a1a 0x1b420eac6870a1a) (w 0x7a40d241fb8a1a 0x8263e28022834b 0x8a107c3070045 0x12fc01141898312)) (q (w 0x93e1f780228493 0xfd212cc4a909ad 0x12dc01142678952 0xa96254830c84df) (w 0x8a153c3030045 0x12a418742a9860a 0xaf62688022856f 0x8a15fc4a90af1))) (q (q (w 0x263401142c590f6 0xb4646c80228597 0x8a169c9410045 0x1c7401142d58b2a) (w 0xb7e49d802285b3 0x8a10ec21d0045 0x1bbc011429b8536 0x286050802285cb)) (q (w 0x8a178c4a9095d 0x266401141998332 0xc1625489f08607 0x8a183c4d90045) (w 0x2954011430d9386 0xca62548a4e861f 0x8a195c4a91495 0x297c011433193ce)))) (q (q (q (w 0xcee4758022866f 0x8a14ac2950045 0x222c01143439502 0x5c60b8802286af) (w 0x8a1acc4690045 0x12a43c043678b26 0xe2e4dc802286db 0x5aa144c4a90511)) (q (w 0x144011416b8952 0x68e0d1802280a3 0x8a06fc4a901bd 0x12a41ba438d9086) (w 0xe66254893286eb 0xfe215dc4a90575 0x12a43de439b8952 0xe7e3d58022873b))) (q (q (w 0xc2a1d8c9050045 0x934011430b8952 0x9c61388022849b 0x8a191c3230045) (w 0x65c01141f183e2 0x6560ca8022832f 0x8a1dfc4f50045 0x7e401141db83b6)) (q (w 0x456254811483f3 0x195a011c0ab0045 0x10430e40ab8e6e 0x1acc23c86108787) (w 0xfbe54586b687bf 0x1ae21fac1fd0341 0x13340ec43f9916a 0x10660438305041e))))) (q (q (q (q (w 0x42c0928a4d0211 0x42e09787930076 0x8a40c0815504f5 0x1f644c2885907fe) (w 0x1144085841903fe 0x78404b801f03ee 0x4bc01d80870f52 0x7840f1803b0c02)) (q (w 0xe4204bc087025e 0x292085c2790c4e 0x1ec3dd40a58076 0x5560078556824b) (w 0x5bc516815f0051 0x14c0aa819f036e 0x28cc02f80b9012e 0xa605c8a1d0172))) (q (q (w 0x10443f801d0f35 0x191c23f865482ab 0x28b442b87ba82df 0x139c0fe821102be) (w 0x29e4029419f81ee 0x2e405a8a3300be 0x3dc01d8097033e 0x6413287a880a7)) (q (w 0x14c0ab815d02be 0x208a029c1fd0076 0x55e03d8a2d0f9e 0x18120cfc16b0341) (w 0x25c2568007012e 0x175423c87bb00be 0x171c3dd805f036e 0x1eec02f8053036e)))) (q (q (q (w 0x17c40785c283ef 0x7fe27381fd00b2 0x2dc05a80b902ad 0x10840db80f703fe) (w 0x25c0fe803b00a6 0x109400c81f682af 0x10cc0d780f702ba 0x170c01d8157030e)) (q (w 0x17c02c81b7095a 0x14c27380970e7e 0x14fc24080108033 0x55e20886a280a7) (w 0x272a0fbc0c90205 0x93c3ea41ff8faa 0x1f7c0658a3484cb 0x178c061864c84f7))) (q (q (w 0x49e093879a8823 0x1a7220cc0770cd9 0x1dc35444238fce 0x8140d044258bf2) (w 0x10ce029806c885f 0x10e608180c90c25 0x116e04482790589 0x19da22ec4790cad)) (q (w 0x3041e843df87be 0x30635c85bb144e 0x117e32386030cad 0x17d2182c0870609) (w 0x1b3a234c65713da 0xffc050446b83d2 0x42246c22b080a 0x11f424286bf08b2)))))) (q (q (q (q (q (w 0x684247c40307fe 0xe0623b83808937 0x3b407985470d15 0x143c367449f81e2) (w 0x138440944a98d3e 0x18dc2a386cb095f 0xe0421086bc896f 0x68225cc40107fe)) (q (w 0xdac39d44bb8952 0x13843fb84ba897f 0x12ee31b85470d96 0x1af44e580290c6d) (w 0x3b41ff84010702 0x11ac0e040298976 0xc143b4865100ea 0x2e4014848d0922))) (q (q (w 0x1af44e584a90c6e 0x3b41ff84010702 0x29e432840298976 0x127c31b848d060a) (w 0x1af44e584b901ee 0x3b41ff84010702 0x11ac12341c18976 0xa40e080970ca2)) (q (w 0x12ec1c086bd1396 0xffc31b85470d96 0xa63fb80ed0802 0x11d433d87cd0d7d) (w 0x8a41ff86c308f2 0xc1601485490383 0x19ec18681c514f9 0x442a486c30f9a)))) (q (q (q (w 0x18dc2a384590d96 0x143418786bf0f42 0xc1425b8997004e 0x8941ff80290f4a) (w 0x100c2008229080a 0x1fdc07880f301da 0x6bc02c87b28053 0x29f44b080fb0056)) (q (w 0x60c31b80110582 0x116433d830d0f42 0x9c3e6830f073e 0x101411283ff132e) (w 0x3b420184010452 0x1ab43fb80f101e6 0x716361852f0052 0x100c1ff827308ad))) (q (q (w 0x3ec2ad86ca860b 0x7160e284a88703 0x71435f850d0d9d 0x1afc1ad89ca838b) (w 0x1e94287850d0d3e 0x100407880ed01e6 0x3cc4cb435b87fe 0xe02235c0f101da)) (q (w 0x18dc22c80110a8a 0x1e94013850d0d7e 0x29f4235839f0306 0x100c1ff81c506b6) (w 0x1fdc07880f301da 0x272c2238a7c804f 0x3b420083ff0022 0x9c3fb80f101e6))))) (q (q (q (q (w 0x16c0a185ce838b 0xccc2f781ab00b2 0x1fdc2a2868b1482 0xe7c0c180290d5a) (w 0x3c418787a109da 0x101431b80ed01e6 0x9c409414387fe 0x1afc182867a86b7)) (q (w 0x13fa182c053090e 0x1af433d85211482 0x1afc1ad848f08fe 0x100c20083ff08b2) (w 0x18dc27380290fee 0x1e940a1832b0d96 0x3c407680f30d16 0x4418281a08703))) (q (q (w 0x139c01387f70702 0x3b43d281430c6e 0x50e2a280f301e2 0x57c0bd854d0b5d) (w 0xc1601486ad0fee 0x13fc24789d31481 0x8a411282eb0342 0x1fdc07880f301da)) (q (w 0x89636580270052 0x894170842b0cf5 0x129c2a286cb0656 0x1a7c3fb8401060a) (w 0x3cc07880ed0286 0x100c1ff84590d7e 0x1514345422589ce 0x3c407980ed044a)))) (q (q (q (w 0x1fdc19342258c6e 0x29041e042298d96 0x121c33d89d30f42 0x1af420f822f0452) (w 0x3c407683ff01e6 0x1fdc00880290802 0x8a424283008453 0x50c34f85450d96)) (q (w 0x3cc07880ed0f4a 0x8963fb82250022 0x165c33d849b13a5 0x13840e284590d7e) (w 0x28431b85450d96 0xffc0a1869f044a 0x1fdc201822b080a 0x3343b44143804e))) (q (q (w 0x1bec03a85ef0b9e 0x1a7c1cb809109c6 0x19ec09e825f04e6 0xffc23e84830d7e) (w 0x7a401486ad0fee 0x1fdc0d080f301da 0x1e940a18651004e 0x137407980f101da)) (q (w 0x6a2048c5450d96 0x1374048801106fe 0x19443fb840307fe 0x2462a286cb0286) (w 0x4f6079818b073d 0x3dc31b868b14f2 0x151404886bd0842 0x50c328840107fe))))))))) (q (q (q (q (q (q (q (q (w 0x24607980f101da 0x50e0dc83510791 0x7720d4c4e70c6d 0x2443618a7d08ee) (w 0x194407880f301da 0x4423d8802838b 0x1e9404886c30fee 0x194407880f301da)) (q (w 0x16440085ee83bb 0x1a7c33d81af0ee6 0x61c1ad81c108f2 0x108407b81dd0c6e) (w 0x1b0c3fb840107fe 0x3b43d286510122 0x7160e280f301e2 0x4f20eec60d0d7d))) (q (q (w 0x6a409e41c5838a 0xcbc35e413d838a 0x17ba0e2c63709d6 0x20b40f281f3009a) (w 0x1a3c187869f0f4a 0x6a435f863709da 0x10141ff81c508b2 0x3c407980ed0806)) (q (w 0x24436180290d5a 0x7040d0404d827a 0x13404880270fee 0x11643ab801081db) (w 0x1ab43fb840307fe 0x4f404886c30052 0x774076869f009a 0x24436180270fee)))) (q (q (q (w 0xaba013c6cf009a 0xa601380c70e52 0x652026c27714d9 0x246203839d120e) (w 0xb9a063c6790d5d 0x1bb2076c0031422 0x1fdc3c140f194ee 0x19e033886881e7)) (q (w 0x40209ec7a7056d 0x13b417141a987c2 0x1640d48213045e 0x1e1c153800305ea) (w 0x17c09e41a9804e 0x1841a08100827b 0x6a41f0813d0383 0x4f601387870636))) (q (q (w 0xad405983410ffd 0x4f609e803d1106 0x1820d4c38910c5 0x1fdc3aa41c5865a) (w 0x1ac41e986ae83bb 0xa3a0f9c63309ce 0xa9c13381f30032 0xa040ee86b30052)) (q (w 0xd0413a8277003a 0x17340db81c50006 0x71609e87f70c66 0x3b20eec01913b1) (w 0x3b609e82f500b2 0x6b402680f70c71 0x1fdc155801d0342 0x99c0ee872b01c2))))) (q (q (q (q (w 0x384076834100b2 0x774153802883bb 0xa607080ed0682 0x386008804d0341) (w 0x22014c5450051 0x1fdc014852f104a 0x1c0411f402980b2 0xad417085a10422)) (q (w 0x1fdc1a0803d003a 0x12b2014c02900c2 0xa613b80290a8a 0x1ea2076c28101e5) (w 0x276412b815505e6 0x1dec00941dd8a42 0x216411a82130392 0x4e01e87f702aa))) (q (q (w 0xcc00983670341 0x99c13782a7032a 0x1f1c04880f703ba 0x1643fb80ed080e) (w 0xa0401e833d027a 0xf343204013804e 0x4343bd80a71022 0x4615c801101fe)) (q (w 0x84c0e4877b011d 0x440aa8859046a 0x9bc15381950066 0x1f1c04881dd04ce) (w 0x9c01e87f7080e 0x9141dd81068023 0x219c17b81068067 0x5b4019837d08a2)))) (q (q (q (w 0x74009801106fa 0x9d413b801b04d6 0x97c09e82f5067a 0x176a008c029038a) (w 0x440304013915a 0xa605382128023 0x1fdc252898501c1 0x84a019c01d007a)) (q (w 0x922047c00309da 0x3dc20e81af0306 0x2443f887ca8123 0x1fdc0ae879b0426) (w 0x24600e803d063a 0x1fac029854502fd 0x23c40980910fc6 0x34c06682810066))) (q (q (w 0xc09e80590166 0x6c01e8309056e 0x9d413b801100be 0xf401388f10023) (w 0xd0417180028067 0x23e17a8059045e 0xaca019c0890065 0x190c1cb803d0a56)) (q (w 0x23c3bc84ed0c66 0x4409e83410006 0x4600889510066 0xce00880b90381) (w 0x13b404780b90201 0x84c019805f0006 0x144c08340118022 0x10b40b68431048a)))))) (q (q (q (q (q (w 0xcfc1b287268067 0xa94028408f804e 0x3861b681a08123 0x8b2076c4970145) (w 0x9c1b740ff804e 0x4f60138786820f 0xb420aec027112d 0x9c07a417f804e)) (q (w 0x65601389d081eb 0x26720e0c0270ded 0x9c47741c5804e 0x7ce013861c83bb) (w 0xaba112c02706ad 0x9c0be4229804e 0x68e01381a282fb 0x742115c027148d))) (q (q (w 0x9c3f241d1804e 0x5d60138174845b 0xc8a11fc027138d 0x9c0ec4245804e) (w 0x8e013802283b3 0x261a124c0270785 0x86c44c4027804e 0x9ae33882578432)) (q (w 0x85c19a80530899 0x1914221877f0436 0x19bc0f7866484df 0xdec008876e854b) (w 0x13842a2866e8557 0xad62868670855f 0x197c157847f07e9 0x7bc33042b7856a)))) (q (q (q (w 0xb46219868883df 0xb440ba812f1359 0xb460c482b5055e 0x1d1a093c175024d) (w 0x49c34481fd055e 0x62433882d101ea 0x6541554127856e 0xad415780ac82eb)) (q (w 0x58415b40ad80a6 0x2b609380ad025e 0xad42a2826b0cdd 0x198a056c0ad055e) (w 0x2242f2866513da 0x2d42e280cd01aa 0x86402c805b0f82 0x2b413780410c8a))) (q (q (w 0x49e1578387056e 0xb743ba88ad0b89 0x26540af817b00be 0x198411e81550492) (w 0xadc056826f024e 0x49e2858256815b 0x58612785630489 0x21320bdc55f0451)) (q (w 0x8a610c821b0a2e 0x93212bc5110ce1 0xbf418780ff064a 0x5ea135c24f05a6) (w 0x5ee13982ab047a 0x8542a285490549 0xa9633084ed0432 0x121c32f81610555))))) (q (q (q (q (w 0x1524338866512f2 0xabc38a860f0cc6 0x19a4152809704d6 0x24843384161815a) (w 0x86410b85490cca 0x19a412781990cc6 0x2b61528161015a 0x151433781270ce1)) (q (w 0x49a056c0ad09ce 0x36c32f412789d6 0x25e424284830c1e 0x19c402f833b0cc6) (w 0x19941af85c50696 0x36e2a2866f0a92 0x58610c821709a9 0x98c0be82c30b49))) (q (q (w 0x113c32f8793094e 0x21c41a182cb08aa 0x7141d48295058a 0x83c4ff8085072a) (w 0x2144018644810b 0xccc2f289790cc6 0xb6c0e240858ce2 0x5f610782730e3e)) (q (w 0x32c0fb80350b49 0x5f433183970a82 0x1214241860f0cbe 0x36c19985e5010a) (w 0x19c42a486650a8a 0xb2c16a88a6810b 0x11f44bc8663041e 0x199c042866907e2)))) (q (q (q (w 0x19c42a486650a8a 0x1994338812703de 0x15142a481fd0cde 0x199c2758219042a) (w 0x10543074085815a 0x86c10a8414815b 0x49e33384eb01b7 0x2b610d82150159)) (q (w 0x19920bec9470cdd 0x85c22441ef8a8e 0x19c4042866b0436 0x9ae23d842e84c7) (w 0x11ec10282ed0ce1 0x9ce27380850cd6 0x183a152c50b0ce1 0x36c333427384e6))) (q (q (w 0x2b629780ac81b7 0x198c04581350405 0x199c12786710a1e 0x19a41398085015a) (w 0x9ac30740ad84c6 0x187a135c0850cd6 0x87416f80ff026a 0x1384276866f0cc2)) (q (w 0x49c334824f04d6 0x183c1318273015a 0x49e2248668815b 0x19c2131c6f30cc9) (w 0x191423d8205023e 0x19ac3078167015a 0x46c30f4273810a 0x19c416f814d01fe))))))) (q (q (q (q (q (q (w 0x9cc334821d049e 0x139c270866f02ce 0x214335852f00ce 0x53605686450c1e) (w 0x87623d83cf0cc5 0x8740cc824f01b5 0x214335860f040a 0x53413786690c8a)) (q (w 0x19140a68229015a 0x13b413540db815a 0x191412b80db0cc2 0x200c33840ad815a) (w 0x11dc09c86450fee 0x2b4042866b0cce 0x8542a3817c81b7 0x199c042866b0436))) (q (q (w 0x19ac10b821504c6 0x36e06d865f010a 0x21413282570c89 0xad4334414d815a) (w 0x53606d82a5029a 0x2b40bec24f0a65 0x19a406d84790cbe 0x8a4042866b08ea)) (q (w 0x8160fe814d0342 0x14cc13b82b10e65 0x60c01f80d910de 0x8143228265096a) (w 0x11d423c86690cbe 0x19ac10c821b0342 0x2b406d81fd010a 0x1540ae403f829a)))) (q (q (q (w 0x14bc0b0867080ab 0x9940cc40d9807e 0x198c3388127049e 0x19ac10d821701b2) (w 0x13b433084e7010a 0x2b401f84eb0cce 0xfc270866f03de 0xc240bf403f8c56)) (q (w 0x42414740858446 0x151c0bf40ad849e 0x187c07f823b0612 0xc32056c0ad049e) (w 0x11cc074844104ee 0xd6410482a70a92 0x93c05682230c3e 0x7fc19840d98a8e))) (q (q (w 0x152423980e90882 0x2b4111861f0412 0x2b606c8547049e 0x36611c826901fd) (w 0x36e056801d0535 0x89c093c5490605 0x53605680db08a6 0x62c12780eb1395)) (q (w 0x686075818a82c3 0x28120b0c1610882 0x4d40b0830701d6 0x3fc23685470212) (w 0x53405680db049e 0x114c1108126829b 0x2b60a680ad01b6 0xe6206dc3b9114d))))) (q (q (q (q (w 0x4d415d836d011a 0xc1a093c39b06da 0x237c060414d849e 0x17ea060c5fb078e) (w 0xbc3ee41618176 0x2e403e80b3018a 0x16ea0b0c1610ab2 0x2ec06285fb01fa)) (q (w 0x1fc47c406380c6 0x7be10780bb0bf6 0x49c0f780c90d71 0xa02031c16100c6) (w 0x210412e4161815a 0x1d2c03641ef849e 0xce20fec1490dfe 0x1fdc0d541ff8fee))) (q (q (w 0xd8c0f689d88357 0x93c00d8202840b 0x204a09ac13506b2 0x1fdc3e94203890a) (w 0x85619486e48413 0xd7210bc43f07a1 0x1a5448b4219836e 0x8763fb8a8c8437)) (q (w 0x2042110c6731025 0x1fdc12342298a8e 0x1bd405682d6848f 0x9763fb832084af) (w 0x18f2131c7f70f6d 0x1fdc0a8426584ba 0x8463fb821082a3 0x6b2105c7f70415)))) (q (q (q (w 0x1fdc10641ad8fee 0x6be3fb81ae841b 0x154a135c03f0add 0x1fdc37d426f807e) (w 0xa3e3fb894e84e7 0x1e2054c7f70151 0x1fdc1e44079807e 0x8c63fb82308537)) (q (w 0x159a152c7f70e69 0x1fdc3a3403f807e 0xabe3fb8926854f 0x162208fc7f7023d) (w 0x1fdc0cf42b18fee 0x50e3fb8142833f 0x38215ac7f708bd 0x1fdc0ac40e18fee))) (q (q (w 0xade3fb86c482b3 0x141a13ec7f704f9 0x21c0ec42cb8fee 0xb4648b86e683b3) (w 0x4e60b6813904c5 0x98a104c16d0411 0xb5c409426382da 0xb56046822485a7)) (q (w 0x142216dc1830355 0x275419280e90392 0x1b9413181950346 0x26c0db827311e6) (w 0x1e4c2ea87fd03ca 0x17c059878511ae 0xa5444d86b3012e 0xe3c1c9801705aa)))))) (q (q (q (q (q (w 0x23419b863d041e 0x8c30c820881d3 0x226c0138a5904ea 0x83c04388331306) (w 0x50412b402381d2 0xf9c40980230dfe 0xda4011867303de 0x95c09e89f281d3)) (q (w 0x204a09ec0230fc6 0x8c339813d1022 0x3a6074836906c2 0x4f601186730411) (w 0x50601186730272 0xaac12b82291025 0x3a401186730282 0x506155813881d3))) (q (q (w 0x1ff20cac0bf0be9 0x72635980810e42 0x50601186730281 0x1acc33984d50dcd) (w 0x9040f786db04c2 0xd1417a81410d02 0x8c35280e9068e 0x82411d813c8413)) (q (w 0x1a9209ec3470282 0x724359802305a2 0x3a609e834b01d2 0x4e601186730271) (w 0xd9c40982051021 0xaac011867313b2 0x88209cc0970272 0x4e434084870046)))) (q (q (q (w 0x4f604b86891022 0x1c942da84510b19 0xe5c02f85d5036e 0x1b9c2a386b30392) (w 0x18f404b8689027a 0x4e434080e90d4a 0x11e414540238046 0x246048886281d3)) (q (w 0x1ce209cc4df06a9 0x137410e413d89be 0x72623b84128283 0x22ba102c2990545) (w 0x137c0a1420989d2 0x2aac00883928287 0x204a10ec2750112 0x45c037422994da))) (q (q (w 0x204a037c319063e 0x11d42f9411788ea 0x90628688128477 0x1b7a12bc39b1025) (w 0x18ec32a8261830a 0x28c40942638dc2 0xa2e003881284eb 0x82214ac20f071d)) (q (w 0x176c02d869b123a 0x22442f42098d36 0xef434480b3014a 0xb0c4b082a10056) (w 0x1a6c1198483080e 0x10c14c80c08547 0x4bc00f4043819a 0x22c55b87b10526))))) (q (q (q (q (w 0x3c4003827c803f 0x7d42418407078e 0xa8412f8043003e 0x3342418233078e) (w 0x8241518a3d0d12 0xb0c225869b0586 0x160a00fc6430d36 0x11e4373404384d6)) (q (w 0x30605c87968117 0x1262078c1530931 0x121c2d380c18182 0x32408180f10d12) (w 0x179a078c0cb078e 0x1b4c344848708a2 0x4be07880c30172 0x1c6040847900e1))) (q (q (w 0x1c2104c24f0661 0x4bc27b86891466 0x1322038c3c70172 0x30c00280b9006e) (w 0x13ea038c07101e2 0x1e2c46a412f8266 0x4bc13c80890076 0x11e410a426b853e)) (q (w 0x11e435240df81be 0x11e434342158cea 0x22c427427d8dce 0x75a045c215072e) (w 0x170a0ebc55b108e 0xa4e32d8889106a 0xa860d680f71295 0x734151c4e701c1)))) (q (q (q (w 0xb462168812839b 0x56216ac4f71025 0x29c40942dd8a1e 0xd84115809e85bf) (w 0x8ae4178812813f 0x204a171c24f1395 0x49c40942e78502 0xbae23d8696824f)) (q (w 0x23e0f9808f0555 0x7ce2dd80cb0d71 0xbb62d880cb0d5d 0x32179c0671025) (w 0xbd605c87631142 0x22417a83a712bd 0x139c44742f58172 0x8940b18213078a))) (q (q (w 0x28cc344821d00be 0x32420542258172 0x28cc3448103039a 0x12217bc21d0172) (w 0xfc41a181a304b6 0x9c41d483ab038a 0x84c17b82950332 0x1dd4425802f0042)) (q (w 0x8617a80b9044a 0x10e424c805f015d 0x22417a80b90042 0x17c1e584988043) (w 0x1404024c0b90872 0x8dc03780fe815f 0x17c05c81dd068a 0x12fc006406f820e)))))))) (q (q (q (q (q (q (q (w 0x168a083c3b70636 0x161c02841c5818a 0x16e42dd81e90f2e 0x71405c8395018a) (w 0x12fc037809080a3 0x41c1d68051001e 0x2e40ae854707c6 0x1ec012809e80a3)) (q (w 0x2e41d783e306d6 0x3629e800c804b 0x94028406f8172 0x1524378402580de) (w 0x132400583d7100a 0x9405c807b0f2e 0x2bc01080b9001a 0x3c05d8004801b))) (q (q (w 0x86057800d08a2 0x2bc010805f0ea5 0x11c2006c00d005e 0xbd42ac4021828a) (w 0x18a028c00d004b 0x144081884b0a22 0x3742084051801a 0x1f7c061827b02c6)) (q (w 0x14402f800d0716 0x34012800d06da 0x186c0cd8812801b 0xac04b868902a2) (w 0x9605c800d0166 0x92028c1690425 0x17c0078051018a 0x2c443b8017002a)))) (q (q (q (w 0x2e404388e10166 0x3404b868909ee 0x2e400687990a92 0x1df2024c049004b) (w 0x3401280490e42 0x960db81ac801b 0xfcc06184510be5 0xb6c0044049878e)) (q (w 0x1be02d81aa80a3 0x139c04181f90345 0x25e0dd80508123 0x4f204fc1ff0d71) (w 0x204c0e182730a3e 0x14440940af89be 0xaa41d840518376 0x37607b81ac818b))) (q (q (w 0x1a72083c1b70241 0x584409409f813e 0x5460a186a4828b 0x5763258a7b0939) (w 0x5a636b847d0dbd 0x204a0cdc5130b41 0x8ec2fa41bb838e 0x5760ae864c8387)) (q (w 0x71637384750dc1 0x29920eec25d0005 0x13dc1c141f994b6 0x8de10a8812844b) (w 0x8ee1a582ab14f5 0xd2c1a882ab0005 0xc4406c425b8536 0x1e4414d864c81b3))))) (q (q (q (q (w 0x5cc10842718476 0xaac11e805484f7 0xa6e0e2881280ab 0x1ac201fc551007d) (w 0xdb40cf4117822e 0xbd64fd86e4833f 0x195a158c2b107a9 0x1f3c12342f78b0a)) (q (w 0x254c0d4817e8603 0x8220bfc24f0746 0x9c432b41a98552 0xa0c232803e84e3) (w 0x197201fc3d10a5a 0x11d437242838fe6 0x61435c42a98dbe 0xc162c286e48607))) (q (q (w 0xe8c1d280270345 0x21940dc80bc804f 0xaa40c281c48347 0x7e00f85ba8553) (w 0x91a183c74b1025 0x482188c4ff0a3e 0xb7431443198f2a 0x196a16ec64b0cba)) (q (w 0xd8c0c8431b895e 0x1aca0c8c4070556 0x191a18ec67708f2 0x131c354431f88ba) (w 0x1a22190c4b10d56 0xddc12243238e22 0xc960088208848b 0x1a12193c00d03b9)))) (q (q (q (w 0x1faa195c6e508f2 0x1ac2029c0530092 0xbf407f40498092 0xb420d4c24f0352) (w 0x12c0e842fd890a 0x87c179404b8ab2 0xcc60ff8642865f 0x1a22135c26b0d11)) (q (w 0x9e4185416582ca 0x1454190430b8112 0xc860c382bb09ce 0xcd61a582ab0e09) (w 0x1a22178c2f10321 0x4243444339911a 0x8ce11981388213 0x176a0bec17d0d11))) (q (q (w 0x90c376414f829e 0x16c04b42438bb6 0xcee05182f2812f 0x2ca19ac3351421) (w 0x4cc344433d8056 0x4a609486888267 0x1bfa0adc15b0d11 0xec344433f8292)) (q (w 0x10602086888077 0x1a221a0c1490fc5 0xfb43444343916e 0xd560a489ca868b) (w 0x1a221abc70b0d11 0x5244ec435993e6 0xd76506868886b7 0x1a221afc7c10d11)))))) (q (q (q (q (q (w 0x1d6c3444361932a 0xd964d8868886c7 0x1a221b3c7bb0d11 0x1e6c34440318062) (w 0xdae3b4868886d3 0x1a2201ac0350d11 0x21bc344406980d2 0x7c60a481f086df)) (q (w 0x1a22000c0010d11 0x76434443778da6 0xdee519868883b3 0x1a22088c1490221) (w 0x54c3444115822a 0x926124868882a7 0x1a2200cc0190d11 0x49434440a5814a))) (q (q (w 0xdf642d8688824b 0x1a220aac1550d11 0x4bc3444315862a 0xb8e0a482e2825f) (w 0x1a22029c14900a5 0x34001414983ae 0xe0605c816483af 0xe0e00680b913bd)) (q (w 0x1e5a03cc07901cd 0x1d41af40e7819a 0x5264fb814900b2 0x17e2165c0670595) (w 0x1641a4438781c6 0x27742d44349845e 0x6e407185fa8713 0x226044823e81c7)))) (q (q (q (w 0x8fe03382030db1 0x8fc0c282030ca5 0xc4211fc067014a 0x1c0a1c7c1b90c92) (w 0x29407d81ad0692 0xe3c0cc820f07ca 0x14c40dc80670cba 0x8fc2ac87d106da)) (q (w 0x3ec0e782468693 0x8fc3e88349014a 0xdc02682b2839f 0x204c078844505c2) (w 0x152c0e780a500ce 0x6b402c8162806f 0x19401c80fb0372 0x32c05280370fa2))) (q (q (w 0xde0e780670186 0x20bc026c2030149 0xde03380370d5e 0x1b5a032c1210dd9) (w 0x19c01b8a97009a 0x13606a8164806f 0xbcc2a4833f0149 0x9ec01c40c3806e)) (q (w 0x93201cc55906ca 0x8cc001816507b6 0x13425e8039081e 0x6e42ac836d0b52) (w 0x132c2d440398a92 0x30c3e880390a92 0xb2c0524039806e 0x12c50381c88187))))) (q (q (q (q (w 0x1f442d480fb0852 0x75c033833f0186 0xdc2a480a50072 0xe454982f28073) (w 0xda01cc039152e 0x72a01bc0390a92 0x4643864039836e 0x168c03d83148097)) (q (w 0x29632684110196 0x30e01b80070185 0x53c07389ed0bf5 0x197435c86ab05f2) (w 0xdc2a280c28197 0x30e0698376806f 0xaea08cc1b70419 0x22613880410112))) (q (q (w 0xb7a0a7c23d0645 0x54435441638a2e 0x39c030812482a3 0x5460a8869c824b) (w 0x11a44f681430bf1 0xc28b815105f2 0x17b4211866c8287 0x22410e81250286)) (q (w 0xdc0a78037014e 0x5cc0188a1e8113 0x195c15a821102be 0x22434b80318f22) (w 0x11e43834143814e 0x54c0fa831d10ba 0x54618e8451087e 0x8540a884190009)))) (q (q (q (w 0x224018826b0286 0x3441bd4031814e 0xcac3c4827c8113 0x2240028813042a) (w 0x15413582bb056a 0x1560188037014e 0x19720a1c0d10f2d 0x50c2f1821d03f2)) (q (w 0xc40538813063e 0x38a0a8c36d0cb6 0x22604483870242 0x39c14e87730dd9) (w 0x209c0dc86a90656 0x61c34b830b0112 0x15401880a702a2 0x4cc08a83448063))) (q (q (w 0xc7200dc36b0036 0x2940e6805580e2 0x22601880b90036 0x6c18f836d0635) (w 0x58c071c0310172 0x13405d806a822b 0x13605c801b000a 0x37c13e83730009)) (q (w 0x4541bd804d042a 0x2e400d808901c6 0x1c5c149401b8062 0xa018c64d014e) (w 0x196c3268031027a 0x20dc2f140318f22 0x131c018836d0f9e 0xc6326865b0cba))))))) (q (q (q (q (w 0x42a026c4c50279 0x1fc3b681650266 0x12aa044c1b90242 0xc0c0a98089029e) (w 0x54c121408988a2 0x22400181b90242 0x22601880370602 0x1960328153104d)) (q (w 0x2ee35484250769 0xce41b080d904dd 0xb0c16686850912 0x16e41e882b90592) (w 0x234c09088270186 0x1b2435b80650dda 0x110c01886970112 0x122c01b80a7080e))) (q (q (w 0x2e41bd40658036 0x126406184388113 0x19600d80650112 0x6e03285490035) (w 0x1962fd80bf0b75 0x6c32d84cb0cad 0x8440a583d88113 0x36600d81b90a2e)) (q (w 0x6c05383050112 0x1ee2044c0890a2e 0x11ec18d40df80e2 0x742071c01b0cae) (w 0x12c4352810b87ca 0x11ec27b83290966 0xdb407181870d2e 0x2240eb801b014e)))) (q (q (w 0x196c17586e48113 0x22600d80a70112 0x1e44323823b0505 0xd2c17d40e38cb6) (w 0x121c34282ab02f6 0x15542a7870c822b 0x4cc1f483208267 0xc10e81210366)) (q (w 0x1adc34286ed022a 0x38c06c86090d92 0xdc05384070886 0x6c0cf84870112) (w 0x6cc0890a92 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,535960794941472800),(1,1753174),(2,1277980),(3,16711630971),(4,15704932475),(6,1761313),(7,123709487775768),(8,14161666199),(9,684615316772618272),(12,69823804979423092287135790),(13,9150643508734669021230),(15,64682844570178874350624800),(16,131957302051005),(17,1080982120619196528),(18,531454995149824022),(19,8523409193480704680050),(20,2031735),(24,9150593969138767970359),(25,72544183289055315814703152),(26,118207768829998),(27,129208052826167),(28,517961789863288857),(29,1171502),(31,11419342032762259776208434668396253442521178587168),(32,13892706350),(33,1625854446699905096),(35,594280739692317511422292131887),(36,128657893703713),(37,309521886228307425713168277536),(38,1103448435669524536),(39,136355549880457),(40,70726625091006877292240918),(41,1053965465556475937),(42,1080987069696565281),(43,65289816399338940839149704),(49,68177975582745),(50,85771571658785),(51,126456320417847),(52,977394928928890926),(53,1080977170468036632),(54,67078129041455),(55,4353823445353052389401),(56,7449878561),(60,2028466283285891480484579008274438),(64,1080987066341130273),(65,977346544041123872),(66,74962071826273027373998194),(68,9150666053675605975095),(69,8855419053356499083357),(71,1040449725315358862),(72,571994494771524368191722020896),(73,1053962169773678616),(74,4612194984015663063087),(75,70726698891498371206799385),(76,128657491189814),(78,120407060586638),(79,1008926171218165856),(80,9003029041347177382002),(81,15704998011),(82,1008908575005065249),(83,16643973175),(84,544983387358937113),(85,1080966175620202557),(86,1058472921126355058),(87,4612231014461949534233),(93,5030577370715351201958480659013691),(94,9150639005135377711217),(96,123159195025441),(97,132501419991086),(98,1121520566727778418),(99,1053968771675185248),(101,554663031694809144668713574455),(108,9150643508734669021216),(109,8265127749902600339612),(110,752166012715458582),(111,1080987063320698913),(112,102262501171310),(114,1080993118353457324),(115,13892821145),(116,62129655373841),(118,15704957051),(120,79172287078433),(121,1080992568865407094),(122,12081004712),(126,117658281509009),(127,14228750536),(128,13893157024),(129,123155503128600),(130,13282191719156867989543),(131,562982392705581081),(132,15772434478),(133,129207314800739),(136,594280740356679538845523042351),(139,8634085099890730213472),(140,32989040082969),(143,309521886117608928730123993135),(144,68723436617760),(145,981868289570226200),(146,117661636993070),(147,7919788142),(148,129204227498030),(149,1080990361922691111),(150,1085496717980688557),(151,129758144454702),(152,1080947480969535511),(154,1080993118688862322),(155,129208053096635),(156,544983388365709337),(157,16174211127),(158,544999333096513592),(159,69520835334965726346870798),(160,4464575984431777832985),(161,15101190301),(162,8523409191824658415726),(163,14429659281),(164,34396654795192360583279217923586408494),(166,9150643533478043730034),(169,10537345070),(170,1040449725315547182),(171,1080992568060010586),(172,67077927714871),(173,96768164479022),(174,74961665939354409704570912),(176,1040455223611449458),(177,1116955936888938551),(180,1117021365884354671),(181,16643973235),(182,131956831346800),(183,1053955574985515066),(184,1017933376915914866),(186,1121523315238363340),(187,14698094737),(188,594281948617997513364647714864),(190,1058472919917543470),(191,5030631863957386559223814617219186),(194,563016477834666016),(196,102816485367922),(198,986406530055569587),(199,6161892629037869097010),(200,9187518998432672448654),(201,12483764403),(202,1080949679992348689),(203,75264635327072511286788210),(204,1017933926738903154),(205,43525941701110665952280624),(206,128653062004760),(208,12483715241),(209,74962256307206964721950775),(210,563013179299782682),(211,549472143847866410),(212,72846451641947975134429298),(213,531455546046693398),(214,531455546046595094),(215,531454995955236886),(216,33248743951704575952740366),(221,8855491099956159103034),(222,1117021364273741935),(224,14832836817),(225,1080992563899260956),(226,131957099823215),(227,1080992565912526906),(230,63229301055543),(232,129207784661199),(233,549472143847866394),(234,128656685883470),(235,704545),(236,1531950),(237,9187514494833447780466),(238,117655932354615),(239,128656685891695),(245,995357646566055968),(246,8523418198480667705551),(247,129208119640178),(248,69823804979442336157024303),(249,123154967003169),(251,123155503652897),(253,1053968765031506022),(254,1117024664419254319),(255,68727396483163),(256,309521886154502435021900972058),(257,67078128984111),(258,67705159069679698469011470),(259,563012078982660125),(260,1058472920119459954),(261,4026990640),(262,4026990624),(263,120410953375858),(265,54),(266,1080983771161682010),(267,72543814246043466947330080),(268,30239724085265),(269,4868332966697140474703096249540640),(270,1794255),(271,131957100691567),(272,1080983765256110190),(274,4868288373049288597692715863760928),(276,1053968764830138415),(277,1008908579032121440),(278,1067469673812541582),(280,136349642784800),(281,4464575984433388511257),(282,131953543487632),(283,8855419053357237452890),(285,74961924220789191112073274),(288,68727396483179),(290,74962071826276326110314610),(291,66524480462880),(292,1040449725315334190),(295,129208120270962),(296,7969808679346279465096),(297,126457663250569),(298,4501523518525920698442),(299,128650780237934),(300,134704402956403),(301,4685749162496502157164535771234336),(302,67077591982135),(304,74962034455341736399396896),(305,1117021362931449888),(306,1080930988295307351),(307,15705333875),(309,131957167710254),(313,66526963531801),(314,128655343665262),(317,62126165327889),(318,131955220775023),(319,981868287690743863),(320,15705260155),(322,113813212414094),(324,1067473522573025395),(325,136901680873582),(326,129206643695786),(327,53330340937753),(330,990912328974418034),(333,1080992561751867510),(334,136349911293980),(335,15772385499),(336,574474001627531454080950394902),(337,102262299803703),(338,68727396507755),(339,68727396458543),(340,74962256307165729076469792),(341,127008090284239),(342,531473140380385302),(343,62126433763345),(344,37783470306988181323972640),(347,136353804140654),(350,136905641074802),(351,129757607059571),(354,986406529451376754),(360,1035951067785707616),(361,1080992567254794358),(362,1080977168454828079),(363,131957100494959),(364,124259109585010),(365,806209208243904534),(366,981886981066571834),(367,136347630026807),(369,8671014676761907445807),(370,986407080079966322),(371,128657491148910),(372,806210860665462831),(374,1035951069262037025),(375,1080987069898670224),(376,75264155648675650097758323),(378,9150665990445163995168),(379,8855274891989404303407),(382,8486511147300047028271),(383,120960977551517),(384,837755300718501920),(385,8264686333357308960800),(387,136354877882478),(390,71032952232058840738758770),(391,1099002568590942322),(392,309522188754941757547914649632),(394,86321998733358),(395,544965794635972625),(396,9150593935602388262944),(398,1080987069696565344),(399,1080977172749738042),(402,8671010159969348804722),(403,67077591719969),(407,8855491124149709914167),(408,64878568759350),(409,68725987016733),(410,9150593980686123450457),(411,120410953048178),(412,114363102478382),(413,1053968769125040183),(414,10738679823),(415,131956831281199),(416,131957099716655),(417,113813011087406),(426,1044962122310942767),(427,1058459725644046382),(428,118211460325422),(429,1040455773166624815),(430,1013423729169014830),(431,113809789468718),(432,114363102445614),(433,129758144102446),(435,10335993902),(436,113811266027566),(437,113810192154670),(439,129758144356398),(442,129205166882931),(444,1008925627905581208),(445,10738704430),(446,91269868142638),(447,15839617250),(448,14697218081),(449,10336010273),(450,1269814),(452,8855274892534999277600),(453,120410952876146),(454,1058473471284396146),(473,123160135155868),(479,968391028141899890),(482,1008919575892967457),(488,53332488618016),(490,544988887400505376),(494,72543555996159725750321294),(495,72543814300120753309139040),(501,4612167953620597694493),(503,9150593986731289845789),(504,15705358563),(507,15089999657227509891106),(508,1117015863091757145),(509,113809990828177),(510,113260167282749),(516,117658080182414),(518,128656685785135),(525,136355885326525),(540,123155772538913),(541,8855446074957014614063),(542,1117015862554853409),(543,1080987069696835665),(544,1117024664621220008),(546,126457662529583),(552,1286289),(557,129207314866290),(563,8523382168583667310797),(567,62125561430054),(569,131957301805228),(585,15704481846),(586,8855473096552094556231),(588,123155772473377),(592,1121523315976560841),(594,15436791927),(597,74961444524348241982791712),(598,16644243513),(613,544997681010171936),(615,508960089509019662),(626,508960090381475872),(631,123314861355260900778098742),(633,508966138030972975),(635,131955220668463),(636,136349105987600),(657,103911432511520),(659,14429716633),(672,53332488683552),(684,14631256187),(686,113810192154769),(688,1049405240141078583),(689,1085496717980852429),(694,32040223946947669793529928),(696,62126433886240),(704,129207784521915),(706,67078129066031),(710,1080949676234367008),(711,508936997617008665),(719,97315168149536),(767,4169401057656271274009),(780,131957099815024),(784,544992736026746935),(786,1116976278860685344),(791,1080992568060108912),(825,131956026073200),(838,14362312823),(841,128657222721642),(842,8855446079355061403737),(861,126458467934310),(894,136355146326136),(902,68723436552224),(907,14429692057),(920,129208053055695),(926,128657491705979),(929,1053962166686457949),(930,8855446081551400108064),(932,16644751479),(933,16644882551),(940,1117021362931589240),(946,13624410257),(947,1080992565912625264),(953,562999985160208413),(954,123155504037921),(972,13893066912),(974,102815075254326),(975,15772287183),(983,15772123323),(991,1053955570690605103),(993,136354475204704),(996,309521584070639497802768932919),(999,12483526717),(1003,72543592795042589885022240),(1005,136351925067834),(1006,119856432111632),(1012,1053965465556877359),(1014,123159933321309),(1015,131957301846188),(1020,65289853522526062886723734),(1022,1080947480969617441),(1027,16644513965),(1028,1035947769317416999),(1033,8188248174),(1034,1117021357562339383),(1037,126454038716440),(1039,1053944577856069660),(1040,4169428079254035619857),(1043,136349642858551),(1046,4612194984015663161404),(1055,8043465016612877893664),(1058,66524144861216),(1065,14698561738),(1066,8855446063958139985952),(1076,126456320417850),(1077,119856968982552),(1078,508960090113040416),(1081,7600743167639337426976),(1083,131951059410991),(1084,14765744330),(1086,563012083009585200),(1088,9150566928848098377817),(1097,14698070158),(1101,120410617782426),(1107,14765744338),(1110,30239791251481),(1121,10738679953),(1129,1116978477548707933),(1131,120409141239978),(1136,15100756113),(1140,13892845718),(1145,67623992098848),(1156,120409141239986),(1158,129205234262173),(1161,1080949679992873053),(1163,563003285842886688),(1176,8043708236831480209423),(1188,13892796566),(1200,463918595744325646),(1208,1053944575707963435),(1209,12617998496),(1216,119861331804371),(1254,569488084962018272915170443286),(1255,1121523315238314134),(1262,62126165450784),(1270,436899197137412125),(1278,436899747497443360),(1284,127008761233455),(1288,1117015867252736089),(1289,128652525133840),(1296,1080977166776803382),(1307,120960977207453),(1323,563012083009683485),(1333,549472143847800858),(1334,128658296397871),(1337,128655343706227),(1338,128658296504431),(1343,1053968769125048378),(1345,128657893843040),(1346,123159933050976),(1354,136347697217627),(1355,136351925100664)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568013 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x386326807101c1 0x17602e80f9035d 0x1f24258810b0d39 0x1c433b86b9098e) (w 0x121c28b818703ae 0x6c05380e102c6 0x1c435b401b81b2 0x29c07081630036)) (q (w 0x6e044854901b2 0x22612781f103dd 0x164156822f1411 0x3ac22082e281b3) (w 0x5c4184818b0446 0x93c27b81d10412 0x93c08440e18112 0x6e41c4881281c7))) (q (q (w 0x29c00d80e301c2 0xbd432d40f9806e 0xdc00d80e301f2 0x3ac0c5814c81f3) (w 0x93c0d4843506aa 0x8e450440eb81c6 0x2240ae410981fe 0xd52085c0eb01c6)) (q (w 0xc31084270342 0xdc12782d90112 0xdc00d80e30036 0x4262b18108822b) (w 0x93c08a804d0141 0x38c07580890006 0xc0c0dc80370036 0xdc00d80f90216)))) (q (q (q (w 0x74c08e8078809b 0x6d40d9805d034e 0xb640c1805d8242 0x204c24386850212) (w 0x182436486ed03d2 0x156402686a90cb6 0x93c05380f901d6 0x6c07180890006)) (q (w 0x5fc14f404d806e 0x13403cc0ad01d6 0x6c01b80e30112 0xe340878354809b) (w 0x3d2027c24f009e 0x1cc1288807021a 0x15841c6407381b2 0x3241a8810300e6))) (q (q (w 0x13c0eb80b9049e 0x1dd407e8438809f 0x29c027822a80e7 0x384026800d048a) (w 0x13e01b801b01c6 0x3840278a971025 0x6c01b80e3014e 0x2860388812809f)) (q (w 0xb6410481930ff1 0xc9447440d9849e 0x28440984870cee 0x13407180b9014e) (w 0x6c02780eb0ab2 0x1340068079006e 0xa2c00dc0370036 0x1c17b404d89ce))))) (q (q (q (q (w 0x4bc10e84f6809f 0x6c2a28473009a 0x9f40d2831e80f3 0x119c1c88075009a) (w 0x4bc14487ef0522 0x1e603c826d006e 0x1e410e84f70099 0x95203cc01b0a8a)) (q (w 0x193432e864b072e 0xf42070c01b000e 0x3ae14c856d058e 0xb7207cc47306dd) (w 0x22b403540fd863e 0xd8c1b3815f00be 0x12081c37f057e 0xe43b9806b02a6))) (q (q (w 0x61c0818003000b 0x3f4026827d042a 0xe607c847300f2 0x3e401c80550099) (w 0x3e63eb864c8073 0x39c03a87cf14d5 0x964284837900d2 0x56c0c082350226)) (q (w 0x115c08d8417083a 0xd0c1ab8007051a 0x10411682f10672 0x6c07c8269044e) (w 0xdc01c835700f2 0xe601c83570182 0x1aa034c4e7046d 0x7a410b80350232)))) (q (q (q (w 0x56418e827d0116 0x564002827c806b 0x61c01a800300d2 0x1600d800701fa) (w 0xe4002805502b1 0xd603c801b000e 0xe632b847b0099 0x172026c04f0035)) (q (w 0x13e0f4818709ce 0x13c001803d05e1 0x181c36086e70d4a 0xdc01c815908f6) (w 0x56201cc01b000e 0x6c003803901be 0x1c01ec2d50073 0xd2027c4e70036))) (q (q (w 0x139c00d8007007a 0xd600d854500f2 0x3841a7834d01d5 0xd5c0ba800313fa) (w 0x197432580f9072e 0x110c32786570c9a 0xf610e801b006e 0x6c01b804105e1)) (q (w 0x167c1b44055843a 0xf402a80030196 0xd601a8129043a 0x151401a821d0071) (w 0xb5413540358036 0x6c003803509ce 0xf40278004807b 0x1600d8545006a)))))) (q (q (q (q (q (w 0x1c27382d50701 0x151410e80050036 0x1c40e640358036 0x1dcc1bd85ec807b) (w 0x61c01e86b90d3a 0xd400280b9014a 0xf42a28038807b 0x28201cc0350036)) (q (w 0x6c00383df09ce 0xe401a800509ce 0x6c2a3801b0a8a 0xd6276804c800b) (w 0x1dcc06c80cd0be9 0x4418489810306 0x1a9410d820902e2 0xd412e847b0dce))) (q (q (w 0x5f4044800310aa 0x6c1278007043a 0xda008c005006e 0x77201ac00501c6) (w 0x4401a808909ee 0xdc00d8005000e 0x392008c01b0a8e 0x62c18480ef044e)) (q (w 0x93c10e820902e2 0xe416a80348073 0x1c01b8005001a 0x440eb84ed0036) (w 0x3ca002c01b0a8a 0x1e0028a7309ce 0xb5c25080410321 0x27b40e1401184ce)))) (q (q (q (w 0x12a00dc005038e 0x39c0e180358742 0x7a423a86b10ba6 0xde16b8121036e) (w 0x39c0ab82f90035 0xdc35985d5043a 0x4400181b714e6 0xb5c0e281210346)) (q (w 0x1c15181c709ce 0x4840d18547000a 0x139c15181c5038e 0x39c3fe4007800a) (w 0x12423a86b30102 0x63c1be401185ae 0x61c020836b016a 0x2e415182d7038e))) (q (q (w 0x1e00284e7000e 0x1c00dc3411025 0x1e00284e714e6 0xde00280a30375) (w 0x10411e828502e9 0x178c03f82948073 0x20b41ca83a10c96 0x3a42d1403d89ca)) (q (w 0x191c01e87cf08a2 0x1184003864d0072 0x1432a86570cba 0x21a427680030fb6) (w 0xdc3ed8547006e 0xf60f682aa806f 0xd6a025c9170c95 0x5d4155822703da))))) (q (q (q (q (w 0x1342798646809b 0x161427688690006 0x197426584610cb6 0x1432a864d0146) (w 0x196a027c0370cae 0xdc02784cb0a8e 0x3741be40378cae 0x13b413a404f80b2)) (q (w 0x140e3803703ae 0x1410f82de806f 0x207c03f831480ab 0x9ec2d9820d03ce) (w 0x1cf40dc804913ba 0x1543ac87670a36 0xf7202ac037000a 0x5541ac8101008a))) (q (q (w 0x116020823d0556 0x11409280ab048d 0x1b9400282df05ae 0x1761b882aa808b) (w 0x45a034c011064d 0x1405180bd04b6 0x28c0d18045014e 0xb4c02a80a7000a)) (q (w 0x6c05380050146 0x11605380050146 0xec05a804f0165 0x44409403b8172) (w 0x11405380050146 0x14051832e8023 0x14051829a808b 0x1560028274809f)))) (q (q (q (w 0xb5c02e81070ba5 0xd60f4803480bb 0x17401a81250385 0x44051803708ea) (w 0x15416b804f008a 0x1dc1004035800a 0x1760f485f51226 0x55c02e80e70435)) (q (w 0xd436d8039043a 0xdc027805505ae 0x11400880050146 0xa9201ac0370002) (w 0x1acc35886b90002 0x60028037006a 0x1400083410675 0xe61a08274806b))) (q (q (w 0x412022c001000a 0x92c189846f0086 0x13cc43684e508c6 0x25c4026868702f2) (w 0xd0400886e10d9a 0x40b38035000a 0x1c3402284ed0006 0x10e000803702ce)) (q (w 0x65a022c04d0021 0xb940488417057a 0xfac3528199041e 0x1a0404184510bea) (w 0x1b42768003008a 0x1b9c36d811f10ee 0xdc00380350086 0x41a080110146))))))) (q (q (q (q (q (q (w 0x60008855000a 0x400280a300d1 0x1405182de8003 0x1401b82a9000f) (w 0x17ca008c0010a8e 0x4201ac5b3017e 0xde00280a3064e 0xd4021c76506b9)) (q (w 0xdc16b84750286 0x4405c8001000a 0x16d41bd8194808b 0x10c16b404f8172) (w 0x14022804f006e 0xe400880b90002 0x1400881d709da 0x1041be835e8003))) (q (q (w 0x6600c82488023 0x1040dc81870291 0x17e41f780ba806f 0xe653980e7043a) (w 0x5a2021c06700a9 0x1453f8a75030a 0x11600080430a8a 0x32407880c30ba1)) (q (w 0x10c02980c708fa 0x400280450092 0x10f2021c0010a92 0xec0dc88270186) (w 0x1a01dc0010276 0x1bb2003c0010a8a 0x6f201bc1df006e 0x10c09081b90032)))) (q (q (q (w 0x660028267000e 0x6e441380390379 0xdc00c80030242 0xc400380050146) (w 0x120413086e08033 0x1c00280310032 0xc6029803a8033 0x6600380050032)) (q (w 0x70403d82950095 0x10c11e82ab06c2 0x1c002816f0cba 0x8ec19985e3024a) (w 0x140b7865d0c9a 0x6600c80070086 0x554047815f0025 0x54c18040138082))) (q (q (w 0x3dc0308010806f 0xc01b85db0152 0x140ef86ed0026 0xa82008c0070086) (w 0x1641b084ad0946 0x92411e8155011e 0x6f2009c5370082 0x4e0098037830a)) (q (w 0x234c19981e9007d 0x205414e86c90c12 0x4840dc81b3036a 0x4c001862501ce) (w 0x10c00380190022 0xc6400280010146 0x4401b80190022 0x4600380050032))))) (q (q (q (q (w 0x14008848104c5 0x1c0028031000e 0x42a280010a92 0xf41ad40018426) (w 0x3441d38a36800b 0x461988630800f 0x2009c01f0db1 0x6240004019826e)) (q (w 0xc60468000803f 0x201bc0870001 0x784000403980fa 0xf60f180008077) (w 0x201fc79d0001 0x235c0004041921a 0x1164b980008087 0x2025c5810001))) (q (q (w 0x1ebc000404f86ea 0x176096800080ab 0x2033c9090001 0x1e64000406983b2) (w 0x1b609a800080d7 0x1a1a000c0230001 0x1aa2011c6b90026 0x6c0344071952a)) (q (w 0x1de273812680eb 0x178203cc7bf00d1 0xe8412f839505fe 0x18f203dc4cf09ca) (w 0x1041fe407d8b0a 0x9dc025404183ca 0x34c017840880ff 0x1dc109402f9186)))) (q (q (q (w 0x2061d08a5680ef 0x176c2ea82070b79 0x13a041c58d036e 0x1dc1a08087806e) (w 0x13c12b408980d2 0x1514044408b82d6 0x13c206408b8116 0x1032046c07700d2)) (q (w 0x21e0348077010e 0x13c133835b14d9 0x21e043807700d2 0x1b7c09e84c70dc1) (w 0x1fa431d8545102a 0x2240438003009e 0xdc03480770902 0x21e05c806a80ef))) (q (q (w 0x18ea044c0d70ab9 0x12042e985b30432 0x22402780690116 0x232027c077011a) (w 0x1dc02780d500d6 0x2774000404f806e 0x2262c7800080ef 0x22e027854500d9)) (q (w 0x23601881eb0529 0x152047c39510f1 0x4034800d0a46 0x13c0364091809e) (w 0xd4c2c789cc8143 0x166c06780828147 0x28c2e085d11042 0x20e252800300d2)))))) (q (q (q (q (q (w 0x28e2e6858f0c65 0x21b2012c12b0049 0xc16080830362 0x28c03480b909ee) (w 0x2e4449802b00d2 0x92041c0310162 0x20c31e85d50262 0x1294001806900c2)) (q (w 0x24403480a10876 0x7dc160883e804b 0x88403484f7013e 0x129421d806909ee) (w 0x244001802500da 0x1da012c069009e 0x12b4034804f001a 0x125409c86e480c3))) (q (q (w 0x34027808c80db 0x23600689dc8107 0x4427783f70ae1 0x6fc2fe86350c86) (w 0xcb403484f7036e 0x2460278001001a 0x2442ed80950ba5 0x13c40348083011a)) (q (w 0x28c203804f0002 0x13c000800d00d2 0x40068873004a 0x2ca041c069009e) (w 0x5c06d80430136 0xb1414a889b003a 0x7fa00ec031041e 0x6dc13f85db1036)))) (q (q (q (w 0x76c109801d011a 0x1a427b80010106 0x67412e401d809e 0x972041c5ff0b82) (w 0x972046c6331506 0x234041862d03aa 0x13dc30c82648107 0x13dc01280730106)) (q (w 0x7600e800300d2 0x144372406180c2 0x277431e85d50262 0x184001874900e6) (w 0x13dc012801d095a 0x962a2801d80d2 0x1540f288f31025 0x1fb2028c0a7001a))) (q (q (w 0xfe42a084ab08a2 0x147c27f4061801a 0x143c354888104e6 0x84c053886b00c2) (w 0x84c053845b1026 0x1041394061809e 0x18424385c70d0a 0x121c028404180d2)) (q (w 0x1a410980410cee 0xcdc0f280428083 0x34027828111e6 0x10e19b804280a3) (w 0x84c05380511025 0x942568041081a 0x106c453404180d2 0xa040c6830f0086))))) (q (q (q (q (w 0x12a021c00901da 0x12e027824f04f2 0x3d421b80850619 0x1740258171003e) (w 0x19a00fc04f049e 0x16c14781e505b6 0x176c18885d880a3 0x504357405180a2)) (q (w 0x17603485cd0d6e 0x12b402e81f700a1 0x7c50887490006 0x14600e80250082) (w 0x18cc32080af0c85 0x111400180510b82 0x740128041003e 0x16c0d6405180d2))) (q (q (w 0x12b4034880910d6 0x10400f87490006 0x84c028801d004a 0x7c22287491026) (w 0x1a400e80250082 0x1bf404b819c803b 0x943a480031026 0x10400e8069081a)) (q (w 0x962a3801d8426 0x106339858f10d5 0x238403488770461 0x152400e80250062) (w 0x1dc0344051803a 0x742a4805b809e 0x1b202ec025095a 0x1752030c06913ba)))) (q (q (q (w 0x1524034806113ba 0x144056805d0006 0x94256801d009e 0x176018838280a3) (w 0x143c33a82330d51 0x204c0eb80630d76 0x48c0348445014e 0x2b40348445014e)) (q (w 0x74027805100ba 0x672028c213004a 0x176206881300de 0x9e02780270529) (w 0x1efc02e81830011 0xc01284ad014e 0x1efa02ec06900a2 0x14402e87490926))) (q (q (w 0x84a02ec02500d2 0x13c02e800f0112 0xc40348383003a 0x24a007c01d0a92) (w 0x1034409862f0b1e 0x17404c807c80bb 0x144034805b0e92 0x16e01284ad001e)) (q (w 0x16c006874905cd 0x3c0348051081a 0x3e00e8549004a 0x13c00ec24f00fd) (w 0x14610e800e804b 0x7fa02dc58f00d1 0x74007405d890a 0x7602882e7009e)))))))) (q (q (q (q (q (q (w 0x1612028c6950e89 0x874028805b10d6 0xc276854500d2 0x84c034804d0a8e) (w 0x8741404051801e 0x84c053801c80b7 0x8642d9401d80a2 0xccc2f9803907f6)) (q (w 0x152437083350fd2 0x7424083410ba6 0x101c1098051004a 0x1a200ec00f00d2) (w 0x3c10e82130082 0x74034833f1026 0x206c2c7816c8083 0x1a42a282130082))) (q (q (w 0x27743394041803a 0x12b4034821d03fa 0x146007801d0082 0x164030c0371291) (w 0x1a422d8809035a 0x74020874b095a 0x74398800f009e 0x80c36b4063801e)) (q (w 0x79402a406780d2 0xbf4357406d84e6 0x1b4033406f80d2 0x152403780410e96) (w 0x14600e806300a2 0x176c2e8805d0b95 0x1d2c034845b00a2 0x1cc4027801d0082)))) (q (q (q (w 0x146109800f003a 0x176028805b001d 0x1743a580510451 0x21c034801d0082) (w 0x7ec36c400f801e 0x1060c181ae803b 0x62028c2b90f3d 0x132c03840198096)) (q (w 0x214c14383b880bb 0x13c062820f114e 0x1bf4265861880c7 0x1b60dc86fc80cf) (w 0x23a013c031004d 0xb410283d104be 0x14c4509802d859e 0x5dc037c2811506))) (q (q (w 0xa0430c805b03aa 0x22c2a2800f00d2 0x7c02f81ee80b7 0x3c02780250a96) (w 0x13c02f838a803f 0xc5c5094025801e 0x6ac02c80b101a6 0xa0437e806d0062)) (q (w 0x7c00481830926 0x3c034852f00b6 0x1a3403d803e80b7 0x2cc015881309da) (w 0x178201fc0030062 0x13b4349868d0102 0xfc066801b8036 0xc1a0800f011a))))) (q (q (q (q (w 0x13b4153403f80d2 0x1a431e86db0dce 0x16c0128003007e 0x149c00740258142) (w 0x1ce2c28068807f 0x1cc27683851185 0x1a4c0cd868c80ef 0x23403b807309da)) (q (w 0xd0402d803f0006 0xfe03480a102ce 0x5414b80210075 0x3fc05b80170016) (w 0x17c4e783bf006e 0x232005c00f009e 0xbbc00580030036 0x34c034834100b6))) (q (q (w 0x3c01f80cd0766 0x1612005c0250142 0x134001821309da 0x2e02d80690016) (w 0x77200bc037005d 0xd04005863d0002 0x16c02780690142 0x190451082248017)) (q (w 0x142c280a70f86 0x1a402f8001077e 0x2c02d800f009e 0x7c1a0805b056e) (w 0x1e2005c0690016 0xefc002801b814e 0x3c027806900be 0x6c10940058426)))) (q (q (q (w 0x8616f82128037 0x1fa436f874307a9 0x6c10e80210902 0x151400f80050006) (w 0x16034805b0016 0x1434018802f03e5 0x2e024800d0502 0x1d2006c00d002d)) (q (w 0x84c0eb84ed0016 0x6e2a280050142 0x7c029800b1025 0x75c10984ed0036) (w 0x3a002c069000a 0x5a005c017028e 0x3a00dc04f0002 0x94c02b401f82ee))) (q (q (w 0x1c5c1b881db068e 0x3c069804f00be 0x34c03580170043 0x2a141684017801e) (w 0x1c5c22d87ed07a2 0x14027833f001e 0xb42ce402580d2 0xabc09f402d8bce)) (q (w 0x11404e81e50056 0x81c007802d019a 0x258433a402b80d2 0x7fc01586a11262) (w 0xc25280230222 0x10fc034833f004a 0xa016c005002e 0xb4000c001008e)))))) (q (q (q (q (q (w 0x1400b804f087e 0x144012401780d2 0x5c0028731002e 0x1c44228010802f) (w 0x6c0fe8167003e 0x143a58069067e 0x5e00b854a8023 0x34c01080770005)) (q (w 0x7c140806b001e 0x3c069801b0022 0x1612008c005002e 0x1c5c03182810066) (w 0x861f8800f00d2 0x21f40ff802b0d45 0xc25280230222 0x1a421f833f0042))) (q (q (w 0x14027843f0002 0x1a40088877002e 0xa0401988128003 0x21dc00b8005067e) (w 0x1862010c0690022 0x40fe81d500de 0x5c0088021043a 0x34000c00500d2)) (q (w 0x258401c833c8023 0xbb424c83c5087e 0x2e40eb80870022 0x1c2000c0050002) (w 0x204c008c7dd062e 0x15143a580190426 0x1a4222800b0002 0x15140004017800a)))) (q (q (q (w 0x4c15880028043 0x2a0c021849300da 0x204c1f886fd03aa 0x111400b80210e96) (w 0x2c002804f00d2 0x3c02f80608007 0x4e00180050e62 0x8741408545060d)) (q (w 0x1a4001801314da 0xf2000c001000a 0x2cc02c80150082 0x13a401c80fb0162) (w 0x126405c81d70426 0x14005800105da 0x2084342400180d2 0x2b2001c6d70dca))) (q (q (w 0x2002c04f0096 0x174109400b8a8e 0x4e034801b003e 0x4c00c80110425) (w 0x14005806903fa 0x4600085490002 0x1d243df80670925 0x2c0088069004e)) (q (w 0xa43df40138002 0x4034801302c2 0x1524005804f0022 0xba437e400b8002) (w 0x7f400e80090926 0x4400080690a8e 0x1ac00085490016 0x26007800101aa))))) (q (q (q (w 0x2e02a81e50415 0x1c03282410069 0x514003c1d709da 0x13b40278005001a) (w 0x13dc004821303ae 0x2382002c00100d2 0x6e4001400d806e 0x75c2a3800b09f2)) (q (w 0x3443b80050426 0xe03480010012 0x13dc001800705cd 0x84c0eb84ed00d2) (w 0x15240008009001a 0x406a806b0002 0x1e 0x0))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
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
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1963 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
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
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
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
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h32 h67 h69 h79 h91 h95 h96 h126 h128 h136
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u206 := (R u136 Z3392 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u212 := (R u211 Z3830 211)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have good : Claims4 f s2568013 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),(R u63 Z1566 63),(R u98 (R u82 Z2583 82) 98),Z3993⟩,⟨(R u69 Z652 69),(R u34 Z1916 34),(R u63 Z2821 63),Z4110⟩,⟨(R (R (R Z967 u67 67) u81 81) u91 91),Z2091,(R (R Z3096 u64 64) u188 188),(R (R (R Z967 u67 67) u81 81) u91 91)⟩,⟨(R Z1234 u96 96),Z2278,Z3794,(R Z1234 u96 96)⟩⟩,⟨⟨(R u69 Z275 69),(R u98 Z1735 98),(R (R Z2642 u119 119) u123 123),Z4030⟩,⟨Z720,(R Z1979 u167 167),(R u128 Z2902 128),Z4127⟩,⟨(R Z1046 u5 5),(R u98 Z2154 98),Z3185,(R Z1046 u5 5)⟩,⟨(R u82 Z1332 82),Z2345,(R Z3901 u91 91),(R u82 Z1332 82)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z1795 u67 67) u97 97),Z2699,(R Z4048 u91 91)⟩,⟨Z792,Z2019,(R (R Z2961 u123 123) u125 125),Z4145⟩,⟨(R u82 Z1115 82),Z2211,(R u63 Z3246 63),(R u82 Z1115 82)⟩,⟨(R u32 Z1412 32),(R u63 Z2394 63),(R Z3923 u91 91),(R u32 Z1412 32)⟩⟩,⟨⟨(R (R (R Z562 u67 67) u73 73) u91 91),Z1866,Z2755,Z4081⟩,⟨(R Z829 u96 96),Z2047,(R u63 Z3025 63),(R Z4161 u126 126)⟩,⟨(R u32 Z1184 32),Z2250,Z3635,(R u32 Z1184 32)⟩,⟨(R (R Z1497 u95 95) u125 125),(R u128 Z2481 128),(R Z3944 u91 91),(R (R Z1497 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R (R u32 Z1627 32) u160 160),Z2595,Z4013⟩,⟨(R u79 (R u69 Z659 69) 79),(R u98 Z1937 98),Z2829,Z4114⟩,⟨(R u18 Z985 18),(R (R Z2112 u73 73) u97 97),(R Z3121 u123 123),(R u18 Z985 18)⟩,⟨Z1268,Z2307,Z3816,Z1268⟩⟩,⟨⟨(R Z299 u66 66),(R u98 Z1740 98),Z2652,(R Z4034 u91 91)⟩,⟨(R u79 Z752 79),Z1985,Z2912,Z4131⟩,⟨Z1053,(R u98 Z2163 98),(R (R Z3199 u64 64) u190 190),Z1053⟩,⟨(R Z1363 u155 155),Z2362,Z3907,(R Z1363 u155 155)⟩⟩,⟨⟨Z401,(R u34 Z1811 34),(R Z2721 u181 181),Z4054⟩,⟨(R u32 Z796 32),Z2026,Z2971,Z4149⟩,⟨Z1129,(R (R Z2222 u111 111) u123 123),(R u128 (R u127 Z3298 127) 128),Z1129⟩,⟨(R (R Z1441 u91 91) u96 96),Z2446,Z3929,(R (R Z1441 u91 91) u96 96)⟩⟩,⟨⟨Z598,Z1881,Z2768,Z4093⟩,⟨(R u82 Z906 82),Z2055,(R u63 Z3035 63),Z4165⟩,⟨Z1192,Z2255,Z3644,Z1192⟩,⟨(R u32 Z1504 32),Z2511,Z3950,(R u32 Z1504 32)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z227 65) 69),(R (R (R u32 Z1631 32) u64 64) u160 160),(R Z2616 u179 179),Z4022⟩,⟨Z674,(R u98 Z1948 98),Z2872,Z4118⟩,⟨(R u82 Z1000 82),Z2117,(R u63 Z3128 63),(R u82 Z1000 82)⟩,⟨(R u18 Z1303 18),(R (R Z2326 u111 111) u125 125),Z3849,(R u18 Z1303 18)⟩⟩,⟨⟨(R u69 Z329 69),Z1751,Z2671,(R Z4040 u91 91)⟩,⟨(R (R (R u79 Z773 79) u95 95) u111 111),(R Z2006 u111 111),(R Z2934 u185 185),Z4136⟩,⟨Z1064,Z2179,(R u63 Z3238 63),Z1064⟩,⟨Z1394,(R Z2376 u126 126),Z3912,Z1394⟩⟩,⟨⟨(R u1 Z426 1),(R u98 Z1828 98),Z2733,Z4058⟩,⟨(R u79 Z807 79),Z2039,Z2994,Z4153⟩,⟨(R Z1154 u151 151),Z2229,Z3328,(R Z1154 u151 151)⟩,⟨(R Z1469 u157 157),(R (R Z2459 u64 64) u176 176),Z3934,(R Z1469 u157 157)⟩⟩,⟨⟨Z614,(R u69 Z1888 69),(R Z2801 u126 126),(R Z4101 u126 126)⟩,⟨(R u82 Z912 82),Z2062,Z3071,(R u82 Z912 82)⟩,⟨(R u32 Z1200 32),Z2259,Z3665,(R u32 Z1200 32)⟩,⟨(R u32 Z1515 32),(R (R Z2537 u81 81) u97 97),Z3955,(R u32 Z1515 32)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z237 65) 69),(R u34 (R u1 Z1668 1) 34),Z2624,Z4026⟩,⟨Z712,Z1958,(R (R Z2884 u64 64) u184 184),Z4122⟩,⟨(R u82 Z1012 82),(R u98 Z2145 98),(R u63 Z3138 63),(R u82 Z1012 82)⟩,⟨(R u82 Z1323 82),Z2333,Z3868,(R u82 Z1323 82)⟩⟩,⟨⟨Z336,Z1778,Z2681,(R Z4044 u91 91)⟩,⟨Z777,Z2011,Z2947,(R Z4140 u126 126)⟩,⟨(R u18 Z1094 18),(R Z2196 u171 171),(R u63 Z3242 63),(R u18 Z1094 18)⟩,⟨(R u32 Z1401 32),(R Z2381 u126 126),Z3916,(R u32 Z1401 32)⟩⟩,⟨⟨Z512,(R u98 Z1839 98),(R (R Z2748 u119 119) u125 125),Z4062⟩,⟨Z814,Z2043,(R Z3017 u126 126),(R Z4157 u126 126)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2236,Z3525,(R (R Z1179 u95 95) u119 119)⟩,⟨Z1478,Z2476,Z3938,Z1478⟩⟩,⟨⟨Z637,(R u69 Z1898 69),(R u63 Z2814 63),Z4106⟩,⟨Z934,Z2076,Z3085,Z934⟩,⟨Z1215,Z2271,Z3756,Z1215⟩,⟨(R (R Z1552 u96 96) u126 126),(R u34 (R u18 Z2557 18) 34),Z3959,(R (R Z1552 u96 96) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R u63 Z1568 63),(R u98 (R u82 Z2586 82) 98),Z3995⟩,⟨(R u69 Z653 69),(R u34 Z1917 34),(R u63 Z2823 63),Z4111⟩,⟨Z970,Z2093,(R u128 Z3108 128),Z970⟩,⟨Z1235,(R Z2297 u173 173),Z3799,Z1235⟩⟩,⟨⟨(R u69 Z277 69),(R u98 Z1736 98),(R (R Z2645 u119 119) u123 123),Z4031⟩,⟨Z721,(R Z1982 u167 167),Z2904,Z4128⟩,⟨(R Z1048 u5 5),(R u98 Z2157 98),Z3186,(R Z1048 u5 5)⟩,⟨Z1344,Z2356,Z3902,Z1344⟩⟩,⟨⟨Z353,(R (R Z1796 u67 67) u97 97),Z2700,(R (R Z4049 u91 91) u126 126)⟩,⟨(R u32 Z793 32),Z2020,(R (R Z2964 u123 123) u125 125),Z4146⟩,⟨(R u82 Z1119 82),(R (R Z2217 u111 111) u123 123),(R (R (R u63 Z3247 63) u64 64) u191 191),(R u82 Z1119 82)⟩,⟨(R u32 Z1413 32),(R u63 Z2396 63),Z3924,(R u32 Z1413 32)⟩⟩,⟨⟨Z565,(R Z1875 u5 5),Z2756,Z4083⟩,⟨(R u18 (R u1 Z836 1) 18),Z2051,(R u63 Z3029 63),Z4162⟩,⟨(R u32 Z1187 32),Z2252,Z3637,(R u32 Z1187 32)⟩,⟨(R (R Z1499 u95 95) u125 125),(R Z2483 u111 111),Z3945,(R (R Z1499 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z221 65) 69),(R (R (R u32 Z1628 32) u64 64) u160 160),Z2596,(R Z4017 u91 91)⟩,⟨(R u79 Z660 79),(R u98 Z1942 98),Z2859,Z4115⟩,⟨(R u82 Z997 82),(R (R Z2114 u73 73) u97 97),(R u63 Z3125 63),(R u82 Z997 82)⟩,⟨(R (R (R Z1282 u73 73) u81 81) u91 91),Z2309,Z3820,(R (R (R Z1282 u73 73) u81 81) u91 91)⟩⟩,⟨⟨Z300,(R u98 Z1742 98),Z2655,(R Z4036 u91 91)⟩,⟨(R u79 Z755 79),Z1988,Z2914,(R Z4132 u126 126)⟩,⟨(R u69 Z1057 69),Z2166,(R (R Z3200 u64 64) u190 190),(R u69 Z1057 69)⟩,⟨(R Z1364 u155 155),Z2364,Z3908,(R Z1364 u155 155)⟩⟩,⟨⟨(R u1 Z421 1),(R u34 Z1813 34),(R Z2722 u181 181),Z4055⟩,⟨(R u32 Z797 32),Z2028,Z2977,Z4150⟩,⟨Z1136,Z2223,(R u128 (R (R Z3316 u96 96) u126 126) 128),Z1136⟩,⟨(R (R Z1442 u91 91) u96 96),Z2448,Z3930,(R (R Z1442 u91 91) u96 96)⟩⟩,⟨⟨Z599,(R u69 Z1882 69),Z2776,Z4095⟩,⟨(R u82 Z907 82),Z2059,(R u63 Z3036 63),(R Z4166 u126 126)⟩,⟨(R u32 Z1196 32),Z2256,Z3651,(R u32 Z1196 32)⟩,⟨Z1507,Z2512,Z3951,Z1507⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z231 65) 69),(R (R (R u32 Z1632 32) u64 64) u160 160),(R Z2619 u179 179),Z4023⟩,⟨Z701,(R u98 Z1949 98),(R (R Z2880 u64 64) u184 184),Z4119⟩,⟨(R u82 Z1007 82),(R u34 Z2128 34),(R u63 Z3135 63),(R u82 Z1007 82)⟩,⟨(R u82 Z1316 82),(R (R Z2328 u111 111) u125 125),Z3854,(R u82 Z1316 82)⟩⟩,⟨⟨(R u69 Z330 69),Z1763,Z2678,(R Z4041 u91 91)⟩,⟨(R (R (R u79 Z774 79) u95 95) u111 111),(R (R Z2008 u111 111) u119 119),(R Z2935 u185 185),Z4137⟩,⟨(R u69 Z1065 69),(R Z2191 u171 171),(R u63 Z3239 63),(R u69 Z1065 69)⟩,⟨(R u32 Z1395 32),(R Z2378 u126 126),Z3913,(R u32 Z1395 32)⟩⟩,⟨⟨Z498,(R u98 Z1829 98),Z2736,Z4059⟩,⟨(R u79 Z808 79),Z2040,Z2995,Z4154⟩,⟨Z1156,Z2230,Z3488,Z1156⟩,⟨(R Z1470 u157 157),(R (R Z2460 u64 64) u176 176),Z3935,(R Z1470 u157 157)⟩⟩,⟨⟨Z616,Z1892,(R Z2805 u126 126),Z4103⟩,⟨(R u82 Z914 82),Z2063,Z3075,(R u82 Z914 82)⟩,⟨(R u32 Z1202 32),Z2262,Z3697,(R u32 Z1202 32)⟩,⟨(R u32 Z1516 32),(R (R Z2538 u81 81) u97 97),Z3956,(R u32 Z1516 32)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z238 65) 69),(R u34 (R u1 Z1669 1) 34),Z2630,Z4027⟩,⟨Z713,Z1961,(R u128 Z2899 128),(R Z4123 u126 126)⟩,⟨Z1023,(R u98 Z2148 98),(R u63 Z3139 63),Z1023⟩,⟨(R u82 Z1325 82),Z2339,Z3895,(R u82 Z1325 82)⟩⟩,⟨⟨(R u79 (R u69 Z340 69) 79),Z1780,Z2682,(R Z4045 u91 91)⟩,⟨(R u32 Z789 32),Z2013,Z2958,Z4141⟩,⟨(R u82 Z1107 82),Z2198,(R u63 Z3243 63),(R u82 Z1107 82)⟩,⟨Z1404,(R u63 Z2385 63),(R Z3917 u126 126),Z1404⟩⟩,⟨⟨Z522,(R u98 Z1840 98),(R (R Z2750 u119 119) u125 125),Z4063⟩,⟨Z816,Z2044,(R u63 Z3019 63),Z4158⟩,⟨(R (R Z1180 u95 95) u119 119),Z2240,Z3613,(R (R Z1180 u95 95) u119 119)⟩,⟨Z1490,(R u128 Z2477 128),(R Z3939 u126 126),Z1490⟩⟩,⟨⟨(R u79 (R u69 Z646 69) 79),(R Z1899 u97 97),(R u63 Z2815 63),Z4107⟩,⟨Z935,Z2086,(R (R Z3092 u64 64) u188 188),Z935⟩,⟨Z1218,Z2274,Z3765,Z1218⟩,⟨(R u63 (R u32 Z1557 32) 63),(R u34 (R u18 Z2560 18) 34),(R Z3960 u126 126),(R u63 (R u32 Z1557 32) 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R u63 Z1571 63),(R u98 (R u82 Z2587 82) 98),Z4005⟩,⟨Z654,(R u98 Z1932 98),(R u63 Z2824 63),Z4112⟩,⟨(R u18 Z974 18),Z2096,(R u128 Z3109 128),(R u18 Z974 18)⟩,⟨Z1242,(R Z2299 u173 173),Z3800,Z1242⟩⟩,⟨⟨(R u69 Z282 69),(R u98 Z1737 98),(R (R Z2646 u119 119) u123 123),Z4032⟩,⟨Z722,(R Z1983 u167 167),(R u128 Z2905 128),Z4129⟩,⟨Z1051,(R u98 Z2160 98),Z3187,Z1051⟩,⟨Z1350,Z2357,Z3904,Z1350⟩⟩,⟨⟨Z399,Z1799,Z2701,Z4051⟩,⟨(R u32 Z794 32),Z2021,Z2965,Z4147⟩,⟨(R u82 Z1120 82),(R (R Z2219 u111 111) u123 123),(R u128 (R u127 Z3295 127) 128),(R u82 Z1120 82)⟩,⟨Z1436,(R u63 Z2399 63),Z3926,Z1436⟩⟩,⟨⟨Z594,(R Z1877 u5 5),Z2762,Z4085⟩,⟨(R u18 (R u1 Z840 1) 18),Z2052,(R u63 Z3030 63),Z4163⟩,⟨(R u32 Z1190 32),Z2253,Z3639,(R u32 Z1190 32)⟩,⟨Z1500,Z2488,Z3947,Z1500⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z225 65) 69),(R (R (R u32 Z1629 32) u64 64) u160 160),Z2603,Z4018⟩,⟨(R u69 Z664 69),(R u98 Z1943 98),Z2863,Z4116⟩,⟨(R u82 Z998 82),(R (R Z2115 u73 73) u97 97),(R u63 Z3126 63),(R u82 Z998 82)⟩,⟨(R (R (R Z1285 u73 73) u81 81) u91 91),(R (R Z2323 u111 111) u125 125),Z3823,(R (R (R Z1285 u73 73) u81 81) u91 91)⟩⟩,⟨⟨Z310,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2656,(R Z4038 u91 91)⟩,⟨(R (R u79 Z771 79) u95 95),Z1991,Z2927,Z4134⟩,⟨Z1058,Z2170,(R (R Z3201 u64 64) u190 190),Z1058⟩,⟨(R Z1366 u155 155),Z2368,Z3909,(R Z1366 u155 155)⟩⟩,⟨⟨(R u1 Z423 1),(R u98 Z1826 98),(R Z2726 u181 181),Z4056⟩,⟨(R u79 Z804 79),Z2029,Z2978,(R Z4151 u126 126)⟩,⟨(R Z1151 u151 151),Z2224,Z3325,(R Z1151 u151 151)⟩,⟨Z1447,(R (R Z2456 u64 64) u176 176),Z3931,Z1447⟩⟩,⟨⟨Z600,Z1886,Z2782,Z4097⟩,⟨(R u82 Z909 82),Z2060,(R u63 Z3037 63),(R Z4167 u126 126)⟩,⟨(R u32 Z1197 32),Z2257,Z3661,(R u32 Z1197 32)⟩,⟨Z1510,Z2513,Z3952,Z1510⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z232 65) 69),(R u34 (R u1 Z1663 1) 34),(R Z2620 u179 179),Z4024⟩,⟨Z707,(R u98 Z1950 98),(R (R Z2881 u64 64) u184 184),Z4120⟩,⟨(R u82 Z1009 82),(R u34 Z2131 34),(R u63 Z3136 63),(R u82 Z1009 82)⟩,⟨(R u82 Z1319 82),Z2329,Z3857,(R u82 Z1319 82)⟩⟩,⟨⟨(R u79 Z334 79),Z1770,Z2679,(R Z4042 u91 91)⟩,⟨(R (R (R u79 Z775 79) u95 95) u111 111),(R (R Z2009 u111 111) u119 119),(R Z2938 u185 185),Z4138⟩,⟨(R u69 Z1069 69),(R Z2193 u171 171),(R u63 Z3240 63),(R u69 Z1069 69)⟩,⟨(R u32 Z1399 32),(R Z2379 u126 126),Z3914,(R u32 Z1399 32)⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),(R u98 Z1836 98),Z2745,Z4060⟩,⟨(R u79 Z810 79),Z2041,Z3001,Z4155⟩,⟨Z1161,Z2233,Z3495,Z1161⟩,⟨(R Z1471 u157 157),(R u128 Z2473 128),Z3936,(R Z1471 u157 157)⟩⟩,⟨⟨Z618,(R u69 Z1893 69),(R u63 Z2808 63),Z4104⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),Z2064,Z3079,(R u82 (R (R Z916 u66 66) u81 81) 82)⟩,⟨Z1212,Z2267,Z3703,Z1212⟩,⟨Z1532,(R (R Z2539 u81 81) u97 97),Z3957,Z1532⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z239 65) 69),(R u34 Z1720 34),Z2636,Z4028⟩,⟨Z718,Z1963,(R u128 Z2900 128),Z4124⟩,⟨Z1025,(R u98 Z2151 98),(R u63 Z3140 63),Z1025⟩,⟨(R u82 Z1328 82),Z2341,Z3896,(R u82 Z1328 82)⟩⟩,⟨⟨(R u79 (R u69 Z341 69) 79),Z1789,Z2696,(R Z4046 u91 91)⟩,⟨Z790,Z2014,(R (R Z2959 u123 123) u125 125),Z4142⟩,⟨(R u82 Z1109 82),Z2200,(R u63 Z3244 63),(R u82 Z1109 82)⟩,⟨(R u32 Z1407 32),(R u63 Z2388 63),Z3918,(R u32 Z1407 32)⟩⟩,⟨⟨Z532,(R u98 Z1841 98),(R (R Z2752 u119 119) u125 125),(R Z4064 u126 126)⟩,⟨Z818,Z2045,(R u63 Z3023 63),Z4159⟩,⟨(R (R Z1181 u95 95) u119 119),Z2241,Z3632,(R (R Z1181 u95 95) u119 119)⟩,⟨(R (R Z1495 u95 95) u125 125),Z2479,Z3941,(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨(R u79 Z647 79),Z1905,(R u63 Z2817 63),Z4108⟩,⟨Z950,Z2088,(R (R Z3093 u64 64) u188 188),Z950⟩,⟨Z1224,Z2275,Z3769,Z1224⟩,⟨(R u63 (R u32 Z1560 32) 63),(R u34 (R u18 Z2561 18) 34),(R Z3983 u91 91),(R u63 (R u32 Z1560 32) 63)⟩⟩⟩⟩,⟨⟨⟨⟨Z185,(R u32 Z1614 32),Z2594,Z4009⟩,⟨(R u79 (R u69 Z658 69) 79),(R u98 Z1936 98),(R u63 Z2826 63),(R Z4113 u126 126)⟩,⟨(R u18 Z981 18),Z2102,(R u128 Z3114 128),(R u18 Z981 18)⟩,⟨Z1248,(R Z2300 u173 173),Z3813,Z1248⟩⟩,⟨⟨Z287,(R u98 Z1739 98),Z2647,(R Z4033 u126 126)⟩,⟨(R u79 Z751 79),(R Z1984 u167 167),(R Z2908 u119 119),Z4130⟩,⟨(R u69 Z1052 69),(R u98 Z2161 98),(R (R Z3198 u64 64) u190 190),(R u69 Z1052 69)⟩,⟨Z1356,Z2359,Z3906,Z1356⟩⟩,⟨⟨Z400,(R u34 Z1810 34),Z2703,Z4053⟩,⟨Z795,Z2025,Z2966,Z4148⟩,⟨(R u82 Z1121 82),(R (R Z2221 u111 111) u123 123),(R u128 (R u127 Z3296 127) 128),(R u82 Z1121 82)⟩,⟨Z1440,Z2435,Z3928,Z1440⟩⟩,⟨⟨Z597,Z1880,Z2767,Z4091⟩,⟨(R u18 (R Z900 u2 2) 18),Z2054,(R u63 Z3031 63),(R Z4164 u126 126)⟩,⟨(R u32 Z1191 32),Z2254,Z3641,(R u32 Z1191 32)⟩,⟨(R u32 Z1503 32),Z2499,Z3949,(R u32 Z1503 32)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z226 65) 69),(R (R (R u32 Z1630 32) u64 64) u160 160),(R Z2615 u179 179),Z4020⟩,⟨Z671,(R u98 Z1944 98),Z2869,Z4117⟩,⟨(R u82 Z999 82),(R (R Z2116 u73 73) u97 97),(R u63 Z3127 63),(R u82 Z999 82)⟩,⟨(R u18 Z1290 18),(R (R Z2325 u111 111) u125 125),Z3848,(R u18 Z1290 18)⟩⟩,⟨⟨(R u79 (R u69 Z328 69) 79),Z1746,Z2670,(R Z4039 u91 91)⟩,⟨(R (R u79 Z772 79) u111 111),(R (R Z2005 u111 111) u119 119),(R Z2933 u185 185),Z4135⟩,⟨(R u69 Z1063 69),Z2178,(R u63 Z3237 63),(R u69 Z1063 69)⟩,⟨(R Z1367 u155 155),Z2370,Z3911,(R Z1367 u155 155)⟩⟩,⟨⟨(R u1 Z424 1),(R u98 Z1827 98),Z2732,Z4057⟩,⟨(R u79 Z805 79),Z2031,Z2989,(R Z4152 u126 126)⟩,⟨(R Z1153 u151 151),Z2228,Z3327,(R Z1153 u151 151)⟩,⟨Z1454,(R (R Z2458 u64 64) u176 176),Z3933,Z1454⟩⟩,⟨⟨Z613,(R u69 Z1887 69),Z2783,Z4099⟩,⟨(R u82 Z910 82),Z2061,Z3042,(R u82 Z910 82)⟩,⟨(R u32 Z1199 32),Z2258,Z3663,(R u32 Z1199 32)⟩,⟨(R u32 Z1513 32),Z2525,Z3954,(R u32 Z1513 32)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z233 65) 69),(R u34 (R u1 Z1666 1) 34),Z2623,Z4025⟩,⟨Z711,Z1955,(R (R Z2883 u64 64) u184 184),Z4121⟩,⟨(R u82 Z1010 82),(R u34 Z2134 34),(R u63 Z3137 63),(R u82 Z1010 82)⟩,⟨(R u82 Z1322 82),Z2332,Z3866,(R u82 Z1322 82)⟩⟩,⟨⟨(R u79 Z335 79),Z1777,Z2680,(R Z4043 u91 91)⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R (R Z2010 u111 111) u119 119),Z2946,Z4139⟩,⟨Z1076,(R Z2195 u171 171),(R u63 Z3241 63),Z1076⟩,⟨(R u32 Z1400 32),(R Z2380 u126 126),Z3915,(R u32 Z1400 32)⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R u98 Z1837 98),(R (R Z2747 u119 119) u125 125),Z4061⟩,⟨(R u79 Z812 79),Z2042,(R Z3016 u126 126),Z4156⟩,⟨(R (R Z1177 u95 95) u119 119),Z2235,Z3496,(R (R Z1177 u95 95) u119 119)⟩,⟨(R Z1473 u157 157),(R u128 Z2475 128),Z3937,(R Z1473 u157 157)⟩⟩,⟨⟨Z628,(R u69 Z1894 69),(R u63 Z2811 63),Z4105⟩,⟨Z917,Z2067,Z3080,Z917⟩,⟨Z1214,Z2270,Z3706,Z1214⟩,⟨Z1534,(R u34 (R u18 Z2551 18) 34),Z3958,Z1534⟩⟩⟩,⟨⟨⟨(R u69 Z244 69),(R u34 (R Z1729 u2 2) 34),(R (R Z2641 u119 119) u123 123),Z4029⟩,⟨Z719,Z1964,Z2901,Z4126⟩,⟨Z1038,(R u98 Z2152 98),Z3184,Z1038⟩,⟨(R u82 Z1331 82),Z2343,Z3900,(R u82 Z1331 82)⟩⟩,⟨⟨(R u69 Z342 69),(R (R Z1794 u67 67) u97 97),Z2697,(R Z4047 u91 91)⟩,⟨(R u32 Z791 32),Z2016,(R (R Z2960 u123 123) u125 125),Z4144⟩,⟨(R u82 Z1113 82),Z2205,(R u63 Z3245 63),(R u82 Z1113 82)⟩,⟨(R u32 Z1411 32),(R u63 Z2390 63),Z3922,(R u32 Z1411 32)⟩⟩,⟨⟨(R u79 Z545 79),Z1852,Z2753,Z4079⟩,⟨Z821,Z2046,(R u63 Z3024 63),Z4160⟩,⟨Z1182,Z2242,Z3633,Z1182⟩,⟨(R (R Z1496 u95 95) u125 125),(R u128 Z2480 128),Z3943,(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨(R u79 Z648 79),(R u34 Z1906 34),(R u63 Z2820 63),Z4109⟩,⟨(R (R (R Z964 u67 67) u81 81) u91 91),Z2089,(R (R Z3094 u64 64) u188 188),(R (R (R Z964 u67 67) u81 81) u91 91)⟩,⟨Z1227,Z2276,Z3774,Z1227⟩,⟨(R u63 (R u32 Z1562 32) 63),(R u98 (R u82 Z2577 82) 98),Z3985,(R u63 (R u32 Z1562 32) 63)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
