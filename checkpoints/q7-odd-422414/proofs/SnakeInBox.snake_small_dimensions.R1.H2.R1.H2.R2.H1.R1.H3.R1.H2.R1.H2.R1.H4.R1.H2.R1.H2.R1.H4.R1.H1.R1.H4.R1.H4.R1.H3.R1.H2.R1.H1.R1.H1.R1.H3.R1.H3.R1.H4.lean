import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2577808 : Store4 := (node (node (node (node (node (lf 548875) (lf 1663171) (lf 8255332443) (lf 548875)) (node (lf 14429905047) (lf 114363102445710) (lf 12482723864) (lf 14429905047)) (node (lf 102816082649227) (lf 4501419935184131276826) (lf 12214337590) (lf 102816082649227)) (node (lf 279253966913945638) (lf 132507057873101) (lf 128656685744206) (lf 279253966913945638))) (node (node (lf 11208351879) (lf 113812943986823) (lf 909407) (lf 11208351879)) (node (lf 1269903) (lf 63227757748243) (lf 12214255644) (lf 1269903)) (node (lf 15906349229) (lf 6376087639) (lf 13087752250) (lf 15906349229)) (node (lf 66524279136281) (lf 4722875450107926216752) (lf 131956025983066) (lf 66524279136281))) (node (node (lf 24740957921293) (lf 58829979639883) (lf 3326245) (lf 24740957921293)) (node (lf 1482921) (lf 16443449557) (lf 12215148598) (lf 1482921)) (node (lf 62125695688721) (lf 893029) (lf 14630469696) (lf 62125695688721)) (node (lf 103916399648939) (lf 16443662547) (lf 133056611369066) (lf 103916399648939))) (node (node (lf 14161207443) (lf 15906480331) (lf 524304) (lf 14161207443)) (node (lf 3825606697) (lf 14430036119) (lf 100067235512366) (lf 3825606697)) (node (lf 102816619585683) (lf 1117020815994978472) (lf 1876163) (lf 102816619585683)) (node (lf 4362592311) (lf 1990839) (lf 4362592311) (lf 4362592311)))) (node (node (node (lf 1335431) (lf 1646787) (lf 8255135803) (lf 1335431)) (node (lf 50031738724379) (lf 44535523123217) (lf 13825064984) (lf 50031738724379)) (node (lf 6862972516324592599178) (lf 121510733373595) (lf 117659958689846) (lf 6862972516324592599178)) (node (lf 101717107957927) (lf 7584211051) (lf 13825441870) (lf 101717107957927))) (node (node (lf 13356032135) (lf 963880284776317062) (lf 8658067577) (lf 13356032135)) (node (lf 352291) (lf 133605361361107) (lf 13825064988) (lf 352291)) (node (lf 4058562945784431820814) (lf 1810649) (lf 12483076154) (lf 4058562945784431820814)) (node (lf 66524816023577) (lf 132507057856689) (lf 1876070) (lf 66524816023577))) (node (node (lf 11745222795) (lf 129207314784459) (lf 3178821) (lf 11745222795)) (node (lf 1876149) (lf 48934106587207) (lf 1335363) (lf 1876149)) (node (lf 132503030849709) (lf 1941733) (lf 16107044928) (lf 132503030849709)) (node (lf 103366643826858) (lf 16309182643) (lf 136355548954736) (lf 103366643826858))) (node (node (lf 7748434236364146507923) (lf 1695823) (lf 14630469648) (lf 7748434236364146507923)) (node (lf 12416589993) (lf 66526426882121) (lf 13087653934) (lf 12416589993)) (node (lf 8929061900174174208146) (lf 4501501009324950503466) (lf 15705071722) (lf 8929061900174174208146)) (node (lf 4228309039) (lf 66527500640313) (lf 4228309039) (lf 4228309039)))) (node (node (node (lf 1597579) (lf 1876169) (lf 4722929499900524331068) (lf 1597579)) (node (lf 14698111115) (lf 14027448521) (lf 835608) (lf 14698111115)) (node (lf 8633913991695749628042) (lf 120960977617050) (lf 12214648886) (lf 8633913991695749628042)) (node (lf 100617327796375) (lf 7449960551) (lf 128657222615126) (lf 100617327796375))) (node (node (lf 5033287691) (lf 14564270279) (lf 8658034753) (lf 5033287691)) (node (lf 1400995) (lf 133605361344659) (lf 835612) (lf 1400995)) (node (lf 96218744414351) (lf 1859683) (lf 131953878499386) (lf 96218744414351)) (node (lf 136351858475176) (lf 132506990739632) (lf 16644874360) (lf 136351858475176))) (node (node (lf 13892706439) (lf 129207314768011) (lf 3285391) (lf 13892706439)) (node (lf 56628540203047) (lf 423386199232135190) (lf 14631067738) (lf 56628540203047)) (node (lf 1466419) (lf 495453140528185382) (lf 13825065027) (lf 1466419)) (node (lf 1548349) (lf 136905641074869) (lf 16644014200) (lf 1548349))) (node (node (lf 12080816274) (lf 4058707078016750108686) (lf 16107044880) (lf 12080816274)) (node (lf 1400875) (lf 16711885015) (lf 15369355310) (lf 1400875)) (node (lf 12416622771) (lf 129758144512202) (lf 16643981379) (lf 12416622771)) (node (lf 576496490592534576) (lf 576527279736946744) (lf 576496490592534576) (lf 576496490592534576)))) (node (node (node (lf 1105927) (lf 1026937276964864194) (lf 1056831) (lf 1105927)) (node (lf 981886983751221386) (lf 16174948553) (lf 16643981336) (lf 981886983751221386)) (node (lf 12684992683) (lf 68725718605853) (lf 136351656640566) (lf 12684992683)) (node (lf 828762948696850582) (lf 7449927727) (lf 14362312790) (lf 828762948696850582))) (node (node (lf 11476885643) (lf 14027399305) (lf 3326211) (lf 11476885643)) (node (lf 1384611) (lf 14564368595) (lf 16643981340) (lf 1384611)) (node (lf 96218677297294) (lf 1089996469384528034) (lf 548928) (lf 96218677297294)) (node (lf 4501284810151336230938) (lf 67627817787443) (lf 16241279078) (lf 4501284810151336230938))) (node (node (lf 3422740499) (lf 6241755211) (lf 1335312) (lf 3422740499)) (node (lf 6715398561535624495238) (lf 14564384919) (lf 16107462768) (lf 6715398561535624495238)) (node (lf 100617462112403) (lf 136905372803273) (lf 14630469699) (lf 100617462112403)) (node (lf 68723839311925) (lf 2040051) (lf 68723839311925) (lf 68723839311925))) (node (node (lf 12282159251) (lf 113813078204559) (lf 229400) (lf 12282159251)) (node (lf 96218878664843) (lf 1794139) (lf 133052584837166) (lf 96218878664843)) (node (lf 12416622741) (lf 1941613) (lf 117661569302606) (lf 12416622741)) (node (lf 614467) (lf 8389615723) (lf 614467) (lf 614467))))) (node (node (node (node (lf 9518817198302440800262) (lf 1728707) (lf 8255332411) (lf 9518817198302440800262)) (node (lf 118209782145159) (lf 113813011087502) (lf 524312) (lf 118209782145159)) (node (lf 129205167055019) (lf 4501428942383386017818) (lf 12214362166) (lf 129205167055019)) (node (lf 279253966913945622) (lf 132507057873069) (lf 131955220676686) (lf 279253966913945622))) (node (node (lf 13355835527) (lf 118210990497927) (lf 909375) (lf 13355835527)) (node (lf 1237135) (lf 120410953392339) (lf 12482723868) (lf 1237135)) (node (lf 1433647) (lf 6376087631) (lf 113262180548666) (lf 1433647)) (node (lf 66524816023605) (lf 4722875450107926020144) (lf 133055537627226) (lf 66524816023605))) (node (node (lf 1171471) (lf 99740291233316286277107722) (lf 3162411) (lf 1171471)) (node (lf 1876137) (lf 16443482325) (lf 12482723875) (lf 1876137)) (node (lf 62126769446957) (lf 958565) (lf 1876032) (lf 62126769446957)) (node (lf 103916399583387) (lf 16443662515) (lf 136355146301546) (lf 103916399583387))) (node (node (lf 12013756563) (lf 14832771277) (lf 1597456) (lf 12013756563)) (node (lf 11879653543) (lf 972895731106496662) (lf 102266258800686) (lf 11879653543)) (node (lf 133603213631667) (lf 1925227) (lf 835651) (lf 133603213631667)) (node (lf 4362592303) (lf 1761463) (lf 4362592303) (lf 4362592303)))) (node (node (node (lf 1597575) (lf 1679555) (lf 4722929499901061333084) (lf 1597575)) (node (lf 12550627475) (lf 62127843434513) (lf 14362001432) (lf 12550627475)) (node (lf 8633913991695816810658) (lf 120410684874907) (lf 119858981978166) (lf 8633913991695816810658)) (node (lf 101717107957911) (lf 7584211047) (lf 119861129461846) (lf 101717107957911))) (node (node (lf 7305658333200028598407) (lf 963883583311200390) (lf 8658067569) (lf 7305658333200028598407)) (node (lf 417827) (lf 120410819158163) (lf 14362001436) (lf 417827)) (node (lf 4058562945234340462606) (lf 1810641) (lf 15369453626) (lf 4058562945234340462606)) (node (lf 136901614297269) (lf 132507057660081) (lf 15705350250) (lf 136901614297269))) (node (node (lf 13892706443) (lf 129207314800843) (lf 3342661) (lf 13892706443)) (node (lf 1026919682631073954) (lf 423386749323591750) (lf 1597603) (lf 1026919682631073954)) (node (lf 132503030849705) (lf 2007269) (lf 16241279040) (lf 132503030849705)) (node (lf 103366643826842) (lf 1099011914909499570) (lf 16107143280) (lf 103366643826842))) (node (node (lf 15944596496403) (lf 4058707078566841499718) (lf 1875984) (lf 15944596496403)) (node (lf 11879653513) (lf 66526426882073) (lf 113261375242286) (lf 11879653513)) (node (lf 1482805) (lf 4501501008774590709802) (lf 16107044931) (lf 1482805)) (node (lf 4722659250934311747632) (lf 576527280542384216) (lf 4722659250934311747632) (lf 4722659250934311747632)))) (node (node (node (lf 1335443) (lf 1745101) (lf 1056891) (lf 1335443)) (node (lf 14698373275) (lf 132505178595529) (lf 15704342552) (lf 14698373275)) (node (lf 7315234859) (lf 120960977551514) (lf 128655075131446) (lf 7315234859)) (node (lf 12282388647) (lf 7449960527) (lf 131955757547606) (lf 12282388647))) (node (node (lf 10403045515) (lf 15638012103) (lf 8657969217) (lf 10403045515)) (node (lf 1466531) (lf 8043744303020015894674) (lf 15704342556) (lf 1466531)) (node (lf 96768768688294) (lf 63229100089443) (lf 133053390143546) (lf 96768768688294)) (node (lf 136351858458792) (lf 132506990543024) (lf 1876092) (lf 136351858458792))) (node (node (lf 113811198697607) (lf 8043708269824413548682) (lf 3187075) (lf 113811198697607)) (node (lf 100617059377319) (lf 119311441748167) (lf 1876003) (lf 100617059377319)) (node (lf 63225878470707) (lf 495452590436827174) (lf 13826023502) (lf 63225878470707)) (node (lf 35738222026781) (lf 1117027414004498612) (lf 35738222026781) (lf 35738222026781))) (node (node (lf 14228553877) (lf 114912858300615) (lf 16241278992) (lf 14228553877)) (node (lf 58827831894059) (lf 16711885013) (lf 11677777966) (lf 58827831894059)) (node (lf 12685058227) (lf 129758144512170) (lf 16644595832) (lf 12685058227)) (node (lf 576496490458316848) (lf 16712016089) (lf 576496490458316848) (lf 576496490458316848)))) (node (node (node (lf 9597689991) (lf 1630279) (lf 1007727) (lf 9597689991)) (node (lf 414364153013288980) (lf 1728595) (lf 1015832) (lf 414364153013288980)) (node (lf 15906218155) (lf 14832853205) (lf 12214829110) (lf 15906218155)) (node (lf 1515577) (lf 7449731119) (lf 15369715802) (lf 1515577))) (node (node (lf 13624369291) (lf 15638143177) (lf 3350935) (lf 13624369291)) (node (lf 1417379) (lf 14832804051) (lf 1015836) (lf 1417379)) (node (lf 1450033) (lf 8929278099347788546210) (lf 1597504) (lf 1450033)) (node (lf 4501284810151336165402) (lf 549502933931933778) (lf 16643981414) (lf 4501284810151336165402))) (node (node (lf 10403094675) (lf 6241787981) (lf 11677319184) (lf 10403094675)) (node (lf 783718705347707014) (lf 14430134471) (lf 16241680498) (lf 783718705347707014)) (node (lf 102816485367955) (lf 136905372803241) (lf 14631329882) (lf 102816485367955)) (node (lf 68723839311901) (lf 2040023) (lf 68723839311901) (lf 68723839311901))) (node (node (lf 14429642899) (lf 114363102478534) (lf 1335320) (lf 14429642899)) (node (lf 129204361732267) (lf 4501428942933745877066) (lf 136351119769646) (lf 129204361732267)) (node (lf 16443220149) (lf 68727060930667) (lf 119860592590926) (lf 16443220149)) (node (lf 680003) (lf 8389615707) (lf 680003) (lf 680003))))) (node (node (node (node (lf 1138823) (lf 1859779) (lf 8255266907) (lf 1138823)) (node (lf 963870385950048390) (lf 1712209) (lf 548888) (lf 963870385950048390)) (node (lf 129204361715851) (lf 121510733439179) (lf 13087719478) (lf 129204361715851)) (node (lf 279253966913847318) (lf 1067481769849749676) (lf 133054732320846) (lf 279253966913847318))) (node (node (lf 11208417415) (lf 118211393151111) (lf 778303) (lf 11208417415)) (node (lf 10403111055) (lf 133605092925651) (lf 524316) (lf 10403111055)) (node (lf 4058562945784431853606) (lf 6376054863) (lf 117660227125306) (lf 4058562945784431853606)) (node (lf 35737953443865) (lf 4722875450107657584688) (lf 136354072559706) (lf 35737953443865))) (node (node (lf 43431850270731) (lf 120410416455883) (lf 3277107) (lf 43431850270731)) (node (lf 1482925) (lf 9003002018649834406036) (lf 12483584058) (lf 1482925)) (node (lf 62126769446953) (lf 1876195) (lf 835648) (lf 62126769446953)) (node (lf 102816351084699) (lf 16309313747) (lf 15704490090) (lf 102816351084699))) (node (node (lf 14161240211) (lf 15906513101) (lf 13825064976) (lf 14161240211)) (node (lf 12416524455) (lf 1777753) (lf 11677466670) (lf 12416524455)) (node (lf 133603213598867) (lf 4501501009324950700106) (lf 1597542) (lf 133603213598867)) (node (lf 4228341815) (lf 136355683942582) (lf 4228341815) (lf 4228341815)))) (node (node (node (lf 1204363) (lf 1679561) (lf 4722929499901061333052) (lf 1204363)) (node (lf 14698111123) (lf 14027448525) (lf 14630469656) (lf 14698111123)) (node (lf 8633859947400709554314) (lf 120960977617098) (lf 12214640694) (lf 8633859947400709554314)) (node (lf 12416639155) (lf 7584211023) (lf 15369683030) (lf 12416639155))) (node (node (lf 11275411590) (lf 5973352521) (lf 8658067521) (lf 11275411590)) (node (lf 811043) (lf 133605361377491) (lf 14630469660) (lf 811043)) (node (lf 97318524510351) (lf 1777873) (lf 12483084346) (lf 97318524510351)) (node (lf 136901614297257) (lf 132506789224625) (lf 16108003440) (lf 136901614297257))) (node (node (lf 113811198697611) (lf 120410416439435) (lf 3342667) (lf 113811198697611)) (node (lf 1368103) (lf 423386749323591702) (lf 13825761358) (lf 1368103)) (node (lf 97318457409704) (lf 495453140528414790) (lf 16643981376) (lf 97318457409704)) (node (lf 103366643761306) (lf 2007157) (lf 136355683172466) (lf 103366643761306))) (node (node (lf 29139004497941) (lf 4058707078566841499662) (lf 835600) (lf 29139004497941)) (node (lf 15637815465) (lf 14564384981) (lf 117659421818926) (lf 15637815465)) (node (lf 7852171315) (lf 130307900334283) (lf 16107724912) (lf 7852171315)) (node (lf 576496490592567352) (lf 576527280542384184) (lf 576496490592567352) (lf 576496490592567352)))) (node (node (node (lf 1597587) (lf 1876173) (lf 1056879) (lf 1597587)) (node (lf 120409073868947) (lf 16174948559) (lf 16107044888) (lf 120409073868947)) (node (lf 4094042157) (lf 120410617757850) (lf 131953610063926) (lf 4094042157)) (node (lf 12282388631) (lf 7449960495) (lf 133055269191766) (lf 12282388631))) (node (node (lf 11476787339) (lf 14564335817) (lf 3162371) (lf 11476787339)) (node (lf 1859747) (lf 8929188018558074372242) (lf 16107044892) (lf 1859747)) (node (lf 96768768688270) (lf 106994141370980030466244642) (lf 136351925076026) (lf 96768768688270)) (node (lf 1531963) (lf 132506722107568) (lf 15704342630) (lf 1531963))) (node (node (lf 13892968591) (lf 8634004080183119200394) (lf 196624) (lf 13892968591)) (node (lf 96218610196615) (lf 14564384979) (lf 1335398) (lf 96218610196615)) (node (lf 92487031319405306755432466) (lf 1908841) (lf 14362001475) (lf 92487031319405306755432466)) (node (lf 68723839311931) (lf 1103514964915290292) (lf 68723839311931) (lf 68723839311931))) (node (node (lf 1237015) (lf 114912858300559) (lf 16643981328) (lf 1237015)) (node (lf 90067113590792198824411146) (lf 16711885001) (lf 128654538260526) (lf 90067113590792198824411146)) (node (lf 16443154611) (lf 129758144315562) (lf 1015875) (lf 16443154611)) (node (lf 1597507) (lf 1121530463204868280) (lf 1597507) (lf 1597507)))) (node (node (node (lf 11208302727) (lf 56630687948871) (lf 1007711) (lf 11208302727)) (node (lf 414364153013288972) (lf 63227757764691) (lf 1335324) (lf 414364153013288972)) (node (lf 12685025453) (lf 14832853197) (lf 12482773050) (lf 12685025453)) (node (lf 35737953558553) (lf 1974385) (lf 14630568026) (lf 35737953558553))) (node (node (lf 13624500363) (lf 8560262142083443769480) (lf 3178789) (lf 13624500363)) (node (lf 1482915) (lf 16443416787) (lf 11678277678) (lf 1482915)) (node (lf 35737416622097) (lf 1876069) (lf 13825065024) (lf 35737416622097)) (node (lf 4501275802401721630746) (lf 549502933931933746) (lf 1015910) (lf 4501275802401721630746))) (node (node (lf 10403111059) (lf 14027432139) (lf 12214255632) (lf 10403111059)) (node (lf 819747502366670982) (lf 118211661586583) (lf 16644333688) (lf 819747502366670982)) (node (lf 133603213615283) (lf 132506789159081) (lf 827459) (lf 133603213615283)) (node (lf 12685050028) (lf 2039991) (lf 12685050028) (lf 12685050028))) (node (node (lf 12282159239) (lf 936862535504150670) (lf 11677319192) (lf 12282159239)) (node (lf 102815948431499) (lf 4501428942933745877018) (lf 11677958190) (lf 102815948431499)) (node (lf 16443154581) (lf 68727060930637) (lf 15369617486) (lf 16443154581)) (node (lf 811075) (lf 8389615675) (lf 811075) (lf 811075))))) (node (node (node (node (lf 1204359) (lf 11953940565911115726914) (lf 8255266875) (lf 1204359)) (node (lf 1269787) (lf 44535523155985) (lf 1597464) (lf 1269787)) (node (lf 129205167022219) (lf 121510733439131) (lf 113261912113206) (lf 129205167022219)) (node (lf 279253416822489110) (lf 1080994217999302828) (lf 136353267253326) (lf 279253416822489110))) (node (node (lf 13355901063) (lf 927851487757353094) (lf 576527829895462974) (lf 13355901063)) (node (lf 10335993998) (lf 118211795902611) (lf 1597468) (lf 10335993998)) (node (lf 4058562945784431853582) (lf 14832836817) (lf 119859250413626) (lf 4058562945784431853582)) (node (lf 66524816023593) (lf 132507057856721) (lf 14630748250) (lf 66524816023593))) (node (node (lf 43433863553039) (lf 129206509478091) (lf 3350935) (lf 43433863553039)) (node (lf 1876141) (lf 1761367) (lf 1335360) (lf 1876141)) (node (lf 62126769446929) (lf 1908965) (lf 15704342592) (lf 62126769446929)) (node (lf 846779546229620890) (lf 16309313715) (lf 133057014022256) (lf 846779546229620890))) (node (node (lf 14161436819) (lf 15906611405) (lf 14362001424) (lf 14161436819)) (node (lf 15637749927) (lf 66526426882133) (lf 11677491246) (lf 15637749927)) (node (lf 8929043885775664726162) (lf 4501501009324950700074) (lf 15704342595) (lf 8929043885775664726162)) (node (lf 4228341807) (lf 2039929) (lf 4228341807) (lf 4228341807)))) (node (node (node (lf 1335435) (lf 1745097) (lf 4722929499901061201980) (lf 1335435)) (node (lf 12550627467) (lf 132505178595533) (lf 1875992) (lf 12550627467)) (node (lf 8633913990596238000266) (lf 990912328639266970) (lf 15369420854) (lf 8633913990596238000266)) (node (lf 101717107859607) (lf 7584210991) (lf 14362132566) (lf 101717107859607))) (node (node (lf 13423149193) (lf 14027399367) (lf 8658034801) (lf 13423149193)) (node (lf 1368227) (lf 120410953375891) (lf 1875996) (lf 1368227)) (node (lf 97318524477583) (lf 14765719760) (lf 128655343566906) (lf 97318524477583)) (node (lf 136351858475188) (lf 132506990739664) (lf 16242221170) (lf 136351858475188))) (node (node (lf 11745222791) (lf 129206509461643) (lf 3260771) (lf 11745222791)) (node (lf 56628540153895) (lf 423386749323493398) (lf 14362632278) (lf 56628540153895)) (node (lf 131953275011240) (lf 495453140528414758) (lf 1015872) (lf 131953275011240)) (node (lf 102816283967642) (lf 68727597867123) (lf 16241361010) (lf 102816283967642))) (node (node (lf 117110136283283) (lf 4058707078566841466894) (lf 15704342544) (lf 117110136283283)) (node (lf 15637881001) (lf 14564384969) (lf 119858445107246) (lf 15637881001)) (node (lf 4094107701) (lf 130307900137643) (lf 16241942642) (lf 4094107701)) (node (lf 576496490592567344) (lf 576527280542253112) (lf 576496490592567344) (lf 576496490592567344)))) (node (node (node (lf 873787397950750854) (lf 1876181) (lf 1056863) (lf 873787397950750854)) (node (lf 120409073868939) (lf 16174948557) (lf 16241279000) (lf 120409073868939)) (node (lf 11879686315) (lf 1810525) (lf 133053121708086) (lf 11879686315)) (node (lf 12282290327) (lf 7449927759) (lf 136353804124246) (lf 12282290327))) (node (node (lf 13624270987) (lf 15638077641) (lf 3285391) (lf 13624270987)) (node (lf 10773348927599370633250) (lf 8929206034056095482002) (lf 16241279004) (lf 10773348927599370633250)) (node (lf 96768768655502) (lf 1053967672365564066) (lf 12483264570) (lf 96768768655502)) (node (lf 4501284810151336230954) (lf 1990771) (lf 16107044966) (lf 4501284810151336230954))) (node (node (lf 927837190347636870) (lf 8634058123378647646346) (lf 229392) (lf 927837190347636870)) (node (lf 100617059360903) (lf 14564384967) (lf 15704809578) (lf 100617059360903)) (node (lf 102816619602099) (lf 66528037642343) (lf 14362894422) (lf 102816619602099)) (node (lf 68723570860061) (lf 1117027413064843444) (lf 68723570860061) (lf 68723570860061))) (node (node (lf 47832447000599) (lf 114912858267791) (lf 1015824) (lf 47832447000599)) (node (lf 102816082665643) (lf 1117012018962530504) (lf 131953073193006) (lf 102816082665643)) (node (lf 12685090997) (lf 129207784521898) (lf 1597564) (lf 12685090997)) (node (lf 581699) (lf 8389615731) (lf 581699) (lf 581699)))) (node (node (node (lf 10134610055) (lf 118211393167559) (lf 1007679) (lf 10134610055)) (node (lf 1269911) (lf 63228026216531) (lf 11677319196) (lf 1269911)) (node (lf 15906250925) (lf 121510666338508) (lf 12482797626) (lf 15906250925)) (node (lf 66524816023607) (lf 4722875450107926216784) (lf 128657491050586) (lf 66524816023607))) (node (node (lf 15944059559947) (lf 1663051) (lf 3260709) (lf 15944059559947)) (node (lf 1417385) (lf 14832836821) (lf 12214255651) (lf 1417385)) (node (lf 62126769446959) (lf 827491) (lf 14362001472) (lf 62126769446959)) (node (lf 4501284809600976371738) (lf 549502383035138098) (lf 131957099724906) (lf 4501284809600976371738))) (node (node (lf 12013723795) (lf 14832738507) (lf 12482723856) (lf 12013723795)) (node (lf 819750800901554310) (lf 14430134423) (lf 1335420) (lf 819750800901554310)) (node (lf 133602810945683) (lf 1080992018976014504) (lf 1876035) (lf 133602810945683)) (node (lf 4362592315) (lf 1990871) (lf 4362592315) (lf 4362592315))) (node (node (lf 14429642887) (lf 114363102478478) (lf 12214255640) (lf 14429642887)) (node (lf 129205167038635) (lf 4501428942933745811482) (lf 102266795671606) (lf 129205167038635)) (node (lf 1499191) (lf 68727060930605) (lf 13825261646) (lf 1499191)) (node (lf 1630403) (lf 8255332459) (lf 1630403) (lf 1630403))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x174e0a0814709c9 0x174c22d813f08c1 0xe2c1c6857e8ba7 0x175e11a82188bab) (w 0x1766141822f04fd 0x13ca2edc5d30749 0x13da2eec5b7071e 0x17762ee838b0732)) (q (w 0xd4a2efc13d03e1 0x51c0f845e181a2 0x17961ab83ea8bc7 0x179e0f181e109c1) (w 0xc322f4c1a903e1 0x9742eb45eb8496 0x40c09c45ed8502 0x17c609f81f08bdf))) (q (q (w 0x95a2f9c1e709c9 0x13fa2fac0170562 0x16da2fbc1df03c2 0xa0a2fcc3890722) (w 0xd5c2ed45ed8bda 0x17ee07981268bb7 0x17f60f181df09c5 0x17fe0598165002d)) (q (w 0xd42300c081014d 0xd5c1f8460386ae 0x862303c4290c0b 0x18261178227051e) (w 0xeba305c1d503d9 0x133c00b460d852a 0x154283460f8aae 0x12400b461189c2)))) (q (q (q (w 0x184e27085050982 0x5a30ac1df03dd 0x1662268c55b09a2 0x5a30bc5a70642) (w 0x5a30cc4df0aee 0x5a30dc53b098e 0x112a262c521098a 0x10ee22082070876)) (q (w 0x110618e82910431 0x112e27780550af5 0x187619183250b15 0x86230fc2e10505) (w 0x150c29e8621851a 0x1424190850a8c47 0x1634190859a8c4b 0x23404880168c4f))) (q (q (w 0x155c267858b0c53 0xc32315c323064a 0x5a316c2010406 0x165a260c5050982) (w 0x18be29f8509033e 0x862318c055014d 0xfdc20746338636 0x55421b84448c6b)) (q (w 0x133c0654437887e 0x137c065443f8b1a 0x65c09c44cf8b66 0x18de030831089bf) (w 0x29a31cc0970399 0x12c30d463b8126 0x23c04584d08c7b 0x40c099463f8126))))) (q (q (q (q (w 0x23c02480a68c83 0x18f631e853c8c87 0x154322c1e909c9 0x1842323c53d0a02) (w 0x191e32381e303c2 0x1926047808b002d 0x1532325c10306e9 0xbf2326c42d0852)) (q (w 0xa542e5464f853e 0x7fc11446518b12 0x13411482808ca7 0x16e414f859c8cab) (w 0x7540e984ba8caf 0x196e1fb84268cb3 0x197629681d30961 0x13f232fc1010271))) (q (q (w 0x5a330c49f03b6 0x150225ec4bd09d2 0x18f429f808d0642 0xe5c2c7462b8c56) (w 0x133400b46638af2 0x40409a44cd8aa6 0x18241da4665809a 0x36e05780da8c13)) (q (w 0xecc1d8823706c1 0xe441c585be8ccf 0x8d411d83b48cd3 0x16fc1ca84f68cd7) (w 0xe3c1c484f48cdb 0x4841ba466d8cda 0x9941c3466f8232 0xf3c1f746718692)))) (q (q (q (w 0x19d603b81848ce7 0x6ba33bc1db03d9 0x177a0d7c1b10182 0x7c20d8c425082e) (w 0xe1233cc425082e 0x3bc1da83b104ca 0xd5c1cf467b8186 0xa0a33fc37b0cfb)) (q (w 0x5840e5468185b6 0x1a16074814c8d07 0xb8a343c2250055 0x102a344c1ff0406) (w 0x54c1de468b86f6 0x894141468d883a 0x1fc03d80168d1f 0x1a4e1a483848d23))) (q (q (w 0x1a561da83b1051e 0x19fe21084170cfd 0x72a34bc1d70375 0x4aa34cc17102ee) (w 0x1a6e212842101e6 0x72c0e781190219 0x12c02886490d3b 0x10d622984348d3f)) (q (w 0x1a8605b8003087a 0xd4a351c2750769 0x58434f46a5819a 0xf641ed85948d3f) (w 0x17341ef85968d4f 0xf842ca46a78d4e 0xf7c28b46a98a12 0x49a354c6a907c6)))))) (q (q (q (q (q (w 0x109421086ab827a 0x1abe0eb86348d5b 0xa0c13f822f0ca5 0x1ace002824d0d63) (w 0x1ad603e8079002d 0xa0235bc37b0821 0xf3420646b9804e 0x23431b80a68d77)) (q (w 0x10940d081848c6f 0x1afe08b810e8d7b 0x7b2360c19d0cf1 0x1ad2361c1cb03a2) (w 0x1afc09b46c58d66 0x4ec0f746bf8272 0x109420b860a8d8f 0x60a364c19d0c17))) (q (q (w 0x4ec0f846cb82a2 0x4e2367c1370d9b 0x1afc368c0af0162 0x6740cf84988d7f) (w 0x1b56199836a8da7 0x1b5e29a80f309f5 0x1b66270819f09c9 0xc5236dc0930621)) (q (w 0xa4c10c46dd807a 0x99c13d83870dbf 0xc5418982db0546 0x10740a981be8dc3) (w 0x34409546e3884a 0x1b960eb840e8257 0xce2347c0550d1d 0xdda373c0b5068a)))) (q (q (q (w 0x4da374c0390076 0x46c08486710756 0x1bb612582828dd7 0x1bae1bb86eb06e1) (w 0xddc1b8811b0dc1 0x1b861ef86e70496 0x1bbe01a803706ed 0x4da378c19f03e1)) (q (w 0x74c0f646f38052 0x1bde21284170deb 0x1a1a37cc1030269 0x1b8a075c0e301d6) (w 0xf6c28446fb81e2 0x54c1df46fd87ba 0x1c061ec83388dff 0x422381c3e10671))) (q (q (w 0x18a418a47058396 0x1c2616d82230e0f 0x1c2e18382df014d 0x1c3604a82af0629) (w 0x1c3e21284210255 0x60a388c3550479 0x34434d471382a6 0x1c5e04a83108e2b)) (q (w 0x1c6608d811f0269 0x1c6e08c811d0269 0x37238ec0e30269 0x4d409c80e3004a) (w 0x1afc01c81388e3f 0x5c36884bc8e43 0x29c16f83148e47 0x1c9e19b83ca8e4b))))) (q (q (q (q (w 0xdaa394c2930501 0xeba395c421083a 0x80c18a472d86f2 0xf341f7472f8402) (w 0x1cce1aa834c8e63 0x1cd630b808d0c31 0xcba220c31b0881 0x15425e4737852a)) (q (w 0x92c18a473980a2 0x4f409b84ee8e77 0x11a42a081f10276 0x138a39ec425082e) (w 0x7c409d813d026e 0x1cf4049845f0a3a 0x1cfe21284170142 0x105c27186c309c9))) (q (q (w 0x3040ee4741884a 0x9c1408295029e 0x5ec1fa83e48e87 0x8640ee82330d32) (w 0xcac18d831d0502 0x1d0c04286370652 0x7c428e85430396 0x4e409b813b022e)) (q (w 0x1cbc0538425082e 0x9fc19583128e87 0x117c2ef851c8e8b 0x1a723a3c425082e) (w 0x1d1c3a4c1cf0162 0x1d0c3a087450496 0x1cf639f873d0d66 0x1d0621284170bc5)))) (q (q (q (w 0x11c23a1c05509c9 0xfc23a3c4f7027a 0x4fc3a3474b85d6 0x174c3a3474d8246) (w 0x131c36285008e8f 0x181620b86048e9f 0x53c0e681370219 0x59c06080c502e6)) (q (w 0x29c3a2805f0496 0x131c39e873f0a3a 0x14f419085410d66 0xda239ec2c7064a) (w 0x153c0e7837b01e2 0x29c210841d00be 0x73a1b4c5410126 0x3041b5816701e2))) (q (q (w 0xfd42a2835f0666 0x10740cd81a10a9a 0x152c26385430842 0xc4415482bd0e7a) (w 0xa44196832b0c46 0x186c01280270502 0x8fc125854706d2 0x29c3a2874f0d8a)) (q (w 0x14ec1ce851d0126 0x15043598483098e 0xb1c192853d0642 0x6e40eb854e857b) (w 0xd7e212841d0112 0x1dc2a683db0a7d 0x10940c081870342 0x194048861a86d3))))))) (q (q (q (q (q (q (w 0xdda362c30d0626 0x19c37381dd0e0a 0xc5415880bf0182 0x12c315863d01b6) (w 0x864148827f00aa 0xa4362831b063a 0x92c26385430a76 0xc842a083250a7a)) (q (w 0x18cc36247058a7e 0x9ec0288291051a 0x14ec12587050506 0x1504192853d0a86) (w 0x9ea319c53f0642 0xc6c18e82190522 0x14f42a1853b0d8a 0x14fc1908541064a))) (q (q (w 0x49607981248e0b 0x14f438280510505 0xe8a382c53f064a 0xebc2a4473d8ba6) (w 0x1d161bc837b0e7f 0xf3c17585e50a91 0x38c2a5854d0d2a 0x36c15883dd017e)) (q (w 0x105c02a863d01be 0x8cc2a783150c66 0xc7410c84830a8a 0xa431483130636) (w 0xc842a084c70e0a 0xc9429e85430a76 0x864148827f0a7e 0x18a4189831b063a)))) (q (q (q (w 0x14f419085410052 0x14ec382853f064a 0x49234ac543098e 0x109421084e50ba6) (w 0x1c161bd854e824b 0x1d3e087814f0269 0x1aea3a8c1a10a99 0x1c42a782c503ae)) (q (w 0x354382874f018a 0xcb410c8549024a 0x105c1408291052a 0x131c2a1853b083a) (w 0x9343198547019a 0x1c192853d048a 0x1a5418583090052 0x29c049851d094a))) (q (q (w 0x9429f83210a82 0x1aee0ee81ca80e3 0x1c7c05f80c1021e 0x1e402f80df01ba) (w 0x1c43148017014e 0x93431984c70a76 0x1504192853d0d2a 0x37a038c53f0642)) (q (w 0x1c40288055098e 0x1c1629f83250a7a 0x147419980f30e55 0xf8434f854b0a8a) (w 0x151c263853b0e0a 0x1d0c02a823f0c66 0x1c434a80510c7a 0x1c629f83250a7a))))) (q (q (q (q (w 0x18ce0288025014d 0x1a5601d8065002d 0x1504382c30b014d 0xdec1d1472b8646) (w 0x14ec14886228e9f 0xc7410c46238a7a 0x1d5618e830c8ea7 0x12923abc3e300e1)) (q (w 0xd5c1f6475983ae 0x1ec31e861e8eb7 0x180c2a6461f84d2 0xb8c1ed821b0a8a) (w 0x187c03880cd0842 0x1c417682950a92 0xb8a301c2690c46 0xbb430180250052))) (q (q (w 0x180e13480710c46 0x37c30fc05504fd 0x180c3ab84c70ebb 0x84014827c8ebf) (w 0x180e301875f0ec3 0xa417183290619 0xc8c2a08707004a 0x131c29d86030a7a)) (q (w 0x14431e460380e2 0x14f4340863d8a7a 0xa8c15385410646 0x1d72340c60300e2) (w 0x131c29e86230ec2 0x1c2a340c6810eae 0x1b1430d80df0092 0x15041578757098e)))) (q (q (q (w 0x1c430186810646 0x120c0a983688e0f 0x1c943aec0930a3a 0xab42a587070042) (w 0x33434083230a82 0x180c3ab850100e2 0xf7c371854a8c07 0x29c04386490a3a)) (q (w 0x4d4078803d0d22 0x140403884c70a76 0x37407186030eae 0x1d5c263868181be) (w 0xe1c1b946e38052 0x9541ef86090dce 0x8cc098812f017e 0x37c06e820d041e))) (q (q (w 0xa401b8279044e 0x131c2a1853b0dc6 0x1b8e301875700e2 0xb8c383c3290621) (w 0xc8c2a082af011a 0x37c34880550a7a 0x131c29d8037002e 0x1b8c301875700e2)) (q (w 0x1d7e04680a681bf 0x131c3ab80df0d01 0x1a06062814e81bf 0x176c1d2813b0df1) (w 0x95c1ab80a70132 0xf6c151854d0a8a 0xa54176854905c6 0x14ec21084170c46)))))) (q (q (q (q (q (w 0x1c00286e300e2 0x9a406f80250042 0xa04301825d050a 0x180e06f80210dc6) (w 0xf7c053875d0a95 0x180c29e83230a82 0x140406f8021004a 0x1c606680710eae)) (q (w 0x34427286fb0271 0x120c28e815306d2 0x1c405380870126 0xf7c2a583e30a02) (w 0xcb414040df8a8a 0xf3c372460385c6 0xcbc28e83170a9e 0x89416b82730c92))) (q (q (w 0x14f405384a50c06 0x105c06f85410646 0x152c263853b083a 0x37e1ed854d07be) (w 0xbc07581370bb5 0x152405386950d0e 0xa041428291052a 0x14ec21084170a7a)) (q (w 0xf6c2a68071098e 0x1cac06f82db0a8a 0x3b41b0402f81be 0x1a5a06fc3af0766) (w 0x153c075c425083a 0x151c35f84e501e6 0x24c252824b0a3a 0x14f42a080870076)))) (q (q (q (w 0x14fc1928321014e 0x1502017c071005e 0x862301c53d0646 0x862343c2ed05de) (w 0x5441b4469785ea 0x34434d851d0d3a 0x131c1f185010a8a 0xeea1b4c54709ca)) (q (w 0xda4241469b879e 0xdc02182470142 0xbc02a83210a7e 0x73c078870e86d3) (w 0x14fc1f185010a8a 0x22418046e38642 0x19c25286e30a3a 0xb8c18b829b0d2a))) (q (q (w 0x13941b48687065e 0x14fc02a80510c7a 0x14ec20e85410642 0x10c11f84c70a86) (w 0xbc13a827904d2 0xda634382e28603 0x6642a581530a01 0x1cc0be81790e4e)) (q (w 0x75c0db815100d2 0x14ec212841d01e6 0x151c03884c70a86 0x1512039c4a50a9e) (w 0x10740bec36b0666 0x15220dbc23f0842 0x47409083b30d6e 0x3c40e681d103ba))))) (q (q (q (q (w 0x17fc0ad854b036e 0x105c039851d0d3a 0x9d401b84c7083a 0xc2418b824b0a8e) (w 0x1543a1831b0a9e 0xc04182863d00a2 0x1ce134802f0a76 0xc442fa817d0a95)) (q (w 0x8fc2638421083a 0x1441258547006e 0x14ec18082450142 0xc420bec02f00e6) (w 0x3cc28e81cf00ce 0x18f4050817d01e2 0x92c2a380730e86 0x1ce01782690602))) (q (q (w 0x1cfa0bec25f0621 0xde420541b786f2 0xd5c2a483af0603 0x120c1e781a107da) (w 0x8bc11983170a9e 0x8c31482270622 0x14ec20e841705b6 0xc8c2a0802f098e)) (q (w 0xf7c2a583e30a02 0x14fc2a283db0a9a 0x17d6039853d064a 0x1a5612f830506d1) (w 0x1a7634a80a10621 0x86414c85db0a91 0x186c142825d009e 0xb5415182af065e)))) (q (q (q (w 0x15142fa86950d3a 0x150429f83db0a9a 0x1cc29e8323064a 0x108420b802f006e) (w 0xaa017c5430a76 0xc4c11c86c50142 0x14ec3438219065e 0xae01780710a86)) (q (w 0x1afc27280470e29 0x28404880930a3a 0x9941b884610a8e 0x14042a286e70c46) (w 0xf8c16a832f0626 0xab415180710a76 0xc3401782a30056 0xaac31e402b805e))) (q (q (w 0x14f413d82830c46 0x14fc192830d00e7 0x9ea015c02f0056 0x18f415382398c46) (w 0xbc190853f0506 0xac2a083230a7a 0xda4146827a8beb 0xc8429e853f0bea)) (q (w 0x14ec01585410646 0xda2015c02f0a86 0x150c29d86230576 0xaec10c45f584c6) (w 0x9ec2fa802a8dc7 0x6da2fac02f0a7a 0xfb4205835506ae 0x120c0d0841d082e)))))))) (q (q (q (q (q (q (q (w 0x151419581b7879e 0xf6c2a585010a9a 0xc741b482ad07c6 0x17d419185410a9e) (w 0xac18b85430a76 0x150418d823886d3 0x14fc19283210a7a 0xae017802b06d2)) (q (w 0x1d4a075c0f301d5 0x14fc38482398636 0x14ec19183250a82 0xac01784c70a86) (w 0x15340db854e86d3 0xf6c2a285010a96 0x6de18b83e307be 0x7440eb81cb0a39))) (q (q (w 0x151c1bd85488beb 0x10441bc8371075e 0x86411986e70bea 0xc7425282b100ce) (w 0x15042a783150636 0x6dc29f862b0642 0x14ec20e84170c7a 0x9fc01183170a86)) (q (w 0xac01783690a7a 0x9fc01186c4836f 0xc94190853d0a82 0x6dc19782d70a7e) (w 0x13920dbc02b005e 0x1bac2a3872101d6 0x14740438071098e 0x129415486e70a9e)))) (q (q (q (w 0x24404986230c7a 0xb6c032853f064a 0xbc29d830d0626 0xd7a017c1b70056) (w 0x192428e84a502a6 0xf7c05385010a96 0x14fc13b822507c6 0x150419183210a7a)) (q (w 0xac263853b005e 0xae0db832b036e 0xe82017c277014d 0x34435e40eb86ae) (w 0x9de0828138836f 0xa0216dc2510629 0x6dc241435f8146 0xf8c280802b00ea))) (q (q (w 0x6de2a283db0a9a 0xe414183150c05 0x1a44024871f007a 0xb7c17084c70a76) (w 0x6dc27283e30056 0x13940688544836f 0x151c0388721024a 0x93435a85010496)) (q (w 0xac052853b098e 0xc842a080930a3a 0xc9429e82950a92 0x14f414081b70a7e) (w 0x18a401380a5064a 0x6dc29f83210a82 0x496015853b098e 0x17c2fa87450821))))) (q (q (q (q (w 0xa040138233002e 0x151c20e84170146 0x131c015824d0496 0x864311854f062e) (w 0xc9429e82450636 0xc4425285430a76 0x14fc1908541024a 0x1afc39e4125836e)) (q (w 0x15241bd82bd036a 0x105c1408285052a 0x92c2a380710842 0x18404280270c7a) (w 0x14f412686b5024a 0x14fc1908541064a 0xac0db853b098e 0x9c03940718a9e))) (q (q (w 0x1c42a086c5061a 0x6dc29f83250642 0x18f413f40738056 0xc6c311802b00c2) (w 0x14f4190854100e6 0x1c40db853f064a 0x294013827c824b 0x49418a42bd8c52)) (q (w 0x1cc18d8623057a 0x14f401584c70a76 0x14fc1908541064a 0x1882015c071036e) (w 0x29414140718522 0x17ea039c1ff062a 0xa0a052c4250842 0xa5413d412580aa)))) (q (q (q (w 0x14140688564836f 0xa0c021812907c6 0x12f40db856d0282 0xc842ab8463024a) (w 0x4400a81ff0ab6 0x4a621284210016 0xaf626883210c1d 0xda6243847b002d)) (q (w 0x1122094c2010251 0x81e1038003086a 0x16921ebc17b07ad 0x5a21ac5870646) (w 0xa6410c40b98172 0x142c19185068893 0x15ec190857888f7 0xd5c1d244c78c3a))) (q (q (w 0x1634192857c8af7 0x1334192860e8beb 0x58e0b181ce8bf7 0x154a21dc43b016d) (w 0x1192301c557064a 0x13b2232c467064a 0x160a310c4eb064a 0x149a314c593064a)) (q (w 0x4a2315c5250642 0x1ce100820300e6 0x4a6276832109dd 0x192624583210919) (w 0xdec348c3190821 0x168235ac41d082e 0x77235ec5930642 0xd1419b46c582f6)))))) (q (q (q (q (q (w 0x1b960e98614866f 0x9ea375c3d909f5 0x10dc05b46fb8496 0xc520b6c16d0772) (w 0xf7c19c417d82fa 0xc3401d82548673 0x10b433b43b98622 0x19de21881ec886f)) (q (w 0x72a1c2c2670709 0x10cc21347098126 0xe241bd83648e1f 0xd541da471587f2) (w 0x6a40f883f10276 0x1a5e17986968e4f 0xe12224c2970891 0x1cae1da83af023e))) (q (q (w 0x72239ec24106d5 0x4e20bac17502f6 0xcc13f471d8e3a 0xe6c213473f8076) (w 0x1d160d483f08e87 0xb3a3abc5dd084d 0x10a427e475d80ea 0x1d8e10e82ce8ec3)) (q (w 0x1d962798397084d 0x13da3b3c3fd084d 0xd5c1a647698bca 0x13cc27b85dd0ed7) (w 0x1dbe02580a68edb 0x1db23b8c3fb084d 0xbac23e476d8662 0x1da63b484f28ee7)))) (q (q (q (w 0x13923bac437093d 0xf8421387778bce 0x75c04481b88ef3 0x1df6142839e8ef7) (w 0x1d9e27181e50ecd 0x1dfe13f802304f5 0x1dfa3b3c0930ecd 0xfec3bc4781852a)) (q (w 0x13ac1cb878389fa 0x1e1e33086768f0b 0x13ec1f084e50db2 0xfec3bc842307b2) (w 0xf7c09484ef09fa 0x1e2418d830c8f13 0xc6c3b383108f17 0x18841cb84fd0ecf))) (q (q (w 0x1e243c5824b09d6 0x13cc1f083df09c2 0x1bae3b086ea8f13 0x1dfc11447898f12) (w 0xbc4197422984f6 0x1e3617b832e8f17 0x99413383df07b2 0x13c427487890432)) (q (w 0x1e3e10e82ca8f13 0x13923c8c09309c5 0x1dcc3c747458e8a 0x8a427586210ee7) (w 0x13cc274826104ca 0xcba3c9c4fb09da 0x86415c82bb0efa 0x13dc2ee83570f26))))) (q (q (q (q (w 0xa6c1bc84e909e2 0x1d841ef84f30f12 0x13aa3bec3d909f6 0xaec09487370ee6) (w 0xe0410c82a90572 0x13cc27684fb0efa 0x1e2414d83df07b2 0x1e423b9c4e909e2)) (q (w 0x91c114477d83ca 0x1d523c4c21900e2 0x6a40f647558492 0xd5c21783ea8f23) (w 0x1cce39983ae8f27 0xd323cac0970629 0x22417f4797843a 0xa5406f47998812))) (q (q (w 0xdc401e82528f37 0x1db63b6879d86e6 0x17aa3cfc0930bf9 0x1e8e09487a18636) (w 0x84c27482f90ed9 0x1db627984eb043a 0x13843b6876709dd 0x13f41ec84fb07c2)) (q (w 0x13b427583970ee6 0x9aa3b3c4f307be 0xc6c3b6c30d047e 0x37c142878509de) (w 0x13ac1cb821d0ece 0xf7c27684f309e2 0x1e0a3b3c77307b2 0x1e84277879b0bba)))) (q (q (q (w 0xf643b984f10ece 0x13cc1cb87708ecf 0x13bc27587838eee 0xf843c484fd0eaa) (w 0x13a43b3821907be 0x1e8c3c4476789e2 0x1d9c27484f10c42 0xf6427d876107be)) (q (w 0x1e160d486768ecf 0x176a3cdc19d03e1 0x81437345db850a 0xcde05a83368dcf) (w 0x3620b4c0b302d1 0x80c15940d9815e 0xf561a583d48567 0x8aa19dc0b50675))) (q (q (w 0x2cc0b3422b83fe 0x426058810882cf 0x43a085c0b10215 0x2c4086410f8162) (w 0x94e1008252821b 0xada15ac2030569 0x2bc06e42b78406 0x89e0ff822681bb)) (q (w 0x4421e9c34b07a5 0x80412b41118162 0x956100825484af 0xd821c3c349070d) (w 0x12c39c4361868e 0x1c0605a87008e73 0xf5a381c0b50e05 0x2d419c43d78586))))))) (q (q (q (q (q (q (w 0x1df60f4877c8673 0x552121c1f90485 0x2a407a41558156 0x2b6056833481eb) (w 0x1c7a13bc04904ed 0x12c35943358da2 0x1b4639786e08d67 0x19520b6c34302d9)) (q (w 0x7940c343438022 0x1a5610086948cab 0x196a304c1ff0c11 0x4c34f46e1885a) (w 0xe21c80028d3f 0x110a05bc43d016d 0x1144227443988a6 0xe2238002887b))) (q (q (w 0x5a057c0af002d 0x2d400b40bd817a 0x2c60588016816b 0x5a059c0b3002d) (w 0x132400b40bb8176 0x111e26a80168887 0x5a227c4db002d 0x127400b445189b2)) (q (w 0x127626e801688a7 0x5a264c4d7002d 0x24065401788b2 0x3e00780ca8013) (w 0x32a009c0130195 0x7f405640cb8996 0x81419b40ad867e 0xcee1a2833a867f)))) (q (q (q (w 0x1c0a22cc2050e01 0xd2c1eb44cb840a 0xce610283388697 0x110a05ac2050169) (w 0x158406543d783ea 0x110e2b284468197 0x1142223c56f089d 0x129c229444f8ada)) (q (w 0x114e2b9849c88a3 0x5a24ec5690991 0x2ac0b6401788c6 0x5b600283428157) (w 0x1a721a1c0550d3d 0x1ddc3ab44638402 0x13ec3ce84290e6e 0xfec1f083d9078a))) (q (q (w 0xae4277812909fa 0x86415482bb054a 0x1d9c3b984f109d2 0x9243c184ee894f) (w 0x13f431084eb0852 0xf143c484fb06e2 0x84c1f083df07b2 0x1dcc27884e9094e)) (q (w 0xdec27e44a78ece 0x13d41c88357073e 0xd841da44c9894e 0x1356349811f017e) (w 0x132427b44d781be 0x3c00480b28993 0xa1414b84c889b3 0x13760d486f689b7))))) (q (q (q (q (w 0xbea34ec391084d 0x99c1d9469f8482 0x8b6116843a8e03 0xc0a30ac1d50c29) (w 0x91411447038482 0x13cc1c887788e3f 0x13bc20283df0252 0x1d843b3c4a709ea)) (q (w 0x13223b9c3d909f6 0x13ec2798285052a 0x1dc36544c987b2 0x1b64160847d0796) (w 0x13b419b84c9065e 0xee41ec84fb07be 0xaa4188877d094e 0x13a427882190636))) (q (q (w 0x1d841f084e10ee6 0x13ea253c3d909f6 0xc743c683d909b6 0x129c10986eb0ece) (w 0x129e27983df07b2 0x109a264c66d084d 0xdc12b44db8726 0x1a4a365c28104f6)) (q (w 0x1bae1d783b5023e 0x174c3b0c66103dd 0x1a460eb86908ecf 0x1dce03e80790169) (w 0x7ba3bcc0610565 0x1b341d9477d83b6 0x4c00484bc8d9b 0x1c04c4783801e)))) (q (q (q (w 0x1e8612e830c8f3b 0x103a3d1c3330775 0xf3c20084e50cc2 0xc6c277831709fa) (w 0x13c410c84a709f2 0x10da3d2c4fb09d2 0x11f427287a7833a 0x13f41ee84e10eee)) (q (w 0x1e5a3d2c7a5093e 0x194c14047978722 0x1eae01b80050f53 0x76c20747ad84ae) (w 0x1ebe1e784010632 0x12f603e80790979 0xddc3d8c11b070d 0xd5c3a247b386e2))) (q (q (w 0x11f427984ed05d6 0x1d5a3a2c77707c6 0x13e427b87450802 0x1da23a2c4fb094e) (w 0x8405747b5879e 0x1ee620084268f6f 0x13f23dac7b509f9 0x1eee27281a90ce6)) (q (w 0x13f23dec78f09e5 0xbac3de47bf879e 0xa7c39b84eb08fa 0x1f061f187768f7b) (w 0x100439b876509d5 0x1e943de84ed0f82 0x1e3a3dec4a709f2 0x1eec23e478f853e)))))) (q (q (q (q (q (w 0x13ec3a287bd05ca 0x1ed23a2c4a709f2 0x11f41f184ed05d6 0x1ed625384f90eee) (w 0x13ea3ddc3cf0f25 0xa6c16547b58f6a 0xbac10e876d0f7b 0xa1423e83e309da)) (q (w 0x108c39b832f09d6 0xd923b6c77709e6 0x1e7c27247c18666 0x1ed43b682b90622) (w 0x1e9427484f10432 0x1db63a284ef09f6 0x1db427b876709c9 0x13f41fb87648ecf))) (q (q (w 0x129c3dac4f90f3f 0x1d9c3d2873709d6 0x196c27e47678eda 0x1e7e3cf84ea8cb7) (w 0x1f0e213839109e5 0x1e7c2f584f507fe 0x13bc3b687670572 0x13a427882190e8a)) (q (w 0x1d1625384f90f4a 0x13dc21085db065d 0x13cc19184eb0e6e 0x137427145db89de) (w 0x24c24f847d09ca 0x1d023b3c5db0622 0x116c27b876d8352 0x188439b847d09ca)))) (q (q (q (w 0x176e2ed87670546 0x127c27d84dd09c9 0xc4423e809309c6 0x176c17682b90252) (w 0x13a427882190e8a 0x9aa26ec4fb0f4a 0x1aba2edc3930482 0xdf421d46af8632)) (q (w 0xf743bb437d86fe 0x92c3d9437f89ba 0x196e2ee865a8877 0x13e41bf879f0e6e) (w 0x137417987a5094e 0xdfe27484f10432 0x1ad23a2c3db0c41 0x6743a046b583b6))) (q (q (w 0x138423e84e50ecf 0x1cdc27b845b07ba 0x1374179837f0e8a 0x13c427482190f4a) (w 0x116e13380de86ff 0x102a26ec4f10f05 0xd543964745879e 0x8cc11783ae8e5b)) (q (w 0x96c12c826a8eef 0xe04124837084b3 0x9ac01882428f07 0xf3c345403184de) (w 0x1a2e0b981668487 0x1e960e7879f839a 0x1ece18980650569 0x84c18e82490eaa))))) (q (q (q (q (w 0x1e4633087908493 0x1dd23e2c0ff070d 0x13e41f084fb0db2 0x13f43b283f709ca) (w 0xddc3e283708db3 0x1dd612a83128ecb 0xee415a800d00ca 0xfc60cd83f08f8b)) (q (w 0x1ec23e3c74703e1 0x1ec61b8837704ce 0x175a3e4c38106e1 0xeba2ebc2bf04c6) (w 0x1ecc18647cb8702 0x73403181668f67 0x10e407a47cd8392 0x5ec1ea40b7816e))) (q (q (w 0x45e08b814c81eb 0x5ee107821306fd 0x1f2a21cc2850769 0x98418647cb8892) (w 0x98c10c47cf84ce 0x1b641ec87b48fa3 0x1ec410987b28db3 0xa7c16547b58876)) (q (w 0x9ec11882288fa7 0x1f5e12287b28fab 0x4223ecc3cd0c69 0x92c3da41098236) (w 0x1f2612387c88f6b 0x9fa31ac3cf0c69 0x25418a47db849e 0x9841d747dd8562)))) (q (q (q (w 0x1a7634e84f48fbf 0x1baa36fc28f0dbd 0x1f8610c829306b2 0x1baa26ac26109a9) (w 0x135406f47e38fbe 0x1f960b281ce89ab 0xfaa371c25f0dc5 0xaac18847e7879e)) (q (w 0x36607180d88fd3 0xb323f5c2210501 0x1da427d42cd853e 0x1fb613080de8ed3) (w 0x4ec1bc83b30e8d 0x139433081ef0822 0x1b64275817b00e2 0xc641fb84e909e2))) (q (q (w 0x104624f84fd09de 0x13cc37387830d39 0x1a1c27d83cf0ed2 0xedc27484f105e2) (w 0x132234ec2e507ee 0xdfc118827b0496 0x1a5c12484c88ed3 0xfdc1db84e909e2)) (q (w 0x83417b44c989fa 0x1c4264876902f6 0x13c436c84eb02f6 0x104434e83f709d2) (w 0x1bec37544c989fa 0x1c41bf823b0462 0x1da627484f102f6 0x1da43ebc31d0fad))))))))) (q (q (q (q (q (q (q (q (w 0x13ac0bd869d0992 0x10441db84fd0db2 0x92c3e184f48993 0x1c410f827b0d3b) (w 0x13c436c84eb02f6 0x1da618e837f09d2 0xed409d876109c9 0x1dda3e1c3590ec3)) (q (w 0x1c4125827b0602 0xfdc27484f102f6 0xb241f54301879e 0xe44199834d0776) (w 0x13d439584f306aa 0x1f0c27d83cf0602 0xdfc32d876909da 0x13241978317063a))) (q (q (w 0x13ac0bd80710822 0xfdc27484f10db2 0x1e4427242c989fa 0xcbc17a84fb08fa) (w 0x13ac0bd8071063e 0x83427484f10db2 0xc0616484f9094e 0x1c413d82330ec1)) (q (w 0x1a7427484f102f6 0x13e418084a70eae 0xeee36c84eb0592 0x92c3ee873904fd) (w 0xfe41fe84f509c6 0x5ec03883010776 0x13a427886d909d6 0xb2616484f909fa)))) (q (q (q (w 0x1a5c178831d0f65 0xeee11f82fe8603 0x13f4164842d09c9 0xfae0a986548593) (w 0x732208c4190c69 0x24c28544a78202 0x13261fe83fb09fe 0x73a278c1a90a31)) (q (w 0xe243a746558206 0x6a40a381f28cb7 0x1b6608381ce8d3b 0x13fa3a7c14703dd) (w 0xfe435b475787fa 0x1b1e36381348d6f 0x17da3b0c0930629 0x5cc0e747698c76))) (q (q (w 0x5cc0044791839a 0x38c0e681cf0e36 0xa023e1c1350272 0x3c26047ef8756) (w 0x14423f8c50f0026 0x4bc06c47f3872e 0xe6430840d98042 0xe2c28847f58a22)) (q (w 0xe4428847f78a2a 0x17b23fdc5130ff3 0x8c43f985070fea 0x1fd62878505041e) (w 0x1a5a3fec3f3075d 0x143c28287fd0702 0x105420547fd8ff6 0xc6425047ff8836))))) (q (q (q (q (w 0xde428d83cf0ffe 0xb943f347ff8a2e 0xebc1aa8517082a 0x146c3fe85190ffe) (w 0x1ffe3f985068ffb 0x1fec3fe850b0df6 0xed407381328ffb 0xf2c0af87f10296)) (q (w 0x37c1c1836d06de 0x130416082b907b2 0x91c12780530432 0x143c282827b0502) (w 0x141c3fd87fd0fea 0x14441cc84e1072e 0x40c0e6415f8fee 0x57c14a87f686db))) (q (q (w 0x4d20afc7f30a0e 0x1fc6081864b0756 0xaca3f9c2cd0a2d 0x1f4c28b42b38572) (w 0x1c7406e81388fef 0xe0422c80de8ffb 0xe2c28a87c9051e 0x1f263fa850f0a22)) (q (w 0x4e2400c36f0271 0xa440048038052 0x8a406f865304f2 0x57c34b8687052a) (w 0xe64270838b0a2a 0x143c3fa87c90a22 0xafc3a9415f8a0a 0xc4c032830c84f3)))) (q (q (q (w 0x57e0af87fa8ea7 0x1f2617987cb0d2d 0xc420afc15f0ffd 0xa023e5c2bf0572) (w 0x9c32947f580aa 0x1fd43b482310ff7 0x20062f385070c8e 0x874165829b0e0d)) (q (w 0x17dc049842505ca 0x17b411a87fa8e0f 0x141c32388010ed2 0x143c28282c70e0e) (w 0x8d62fb80930f96 0xb5c18a8463014d 0x118e04982d505b2 0x118c28482350a21))) (q (q (w 0x1de211ac5f70a1e 0x1d8c28844638572 0x8c43fa87078a0e 0x109417282f7065a) (w 0x1da62f380750a12 0xb943b483d90fe5 0x142411a850b084a 0x1cf4283476980ea)) (q (w 0x194c19981250ef3 0x57c1ec85170a22 0xf2c1f247cb841e 0x95c3e587f3866e) (w 0x144c3b482130582 0x17c0e780f10206 0x107c2828007001a 0x118c28585e70bee)))))) (q (q (q (q (q (w 0x97412b4463846a 0x1f2e3fa82830ed3 0x145c3fdc78f0a21 0x201617283d91003) (w 0x1c1e08187cb0e0d 0x21400280270f86 0x1094172850f08c6 0x142411a85e70bee)) (q (w 0x1c1c09c446380ea 0x1742608025004e 0x10941728463011e 0x1d428485e70bee) (w 0x9c2231c0a3046a 0x904212815f0086 0x1fca383c2350a16 0x71415987318e62))) (q (q (w 0x6a438380a70116 0x1064172850508fe 0x201428c85f708c6 0x109411a850b0a26) (w 0x141c2848511043a 0x22c3f288008e0f 0x1094172804f0c26 0x14242f381e30bee)) (q (w 0x1c1c11a850b0a0e 0x1f0e18c851a8e0f 0x21c250880185fe 0x141c1208707014e) (w 0x8d42858425083e 0xbda383c51308c6 0x1fdc1ec83cb0582 0xa419b8139038a)))) (q (q (q (w 0xacc260821b0462 0x29c047808b0f96 0xb94282870700aa 0x142c2f385f7084a) (w 0xace2318509046a 0x1304014832d0fe9 0x29c09c808f0116 0x1302160c10300aa)) (q (w 0x94a19bc08f0116 0x1c1e1bb837304c2 0xb9416087fb0a0d 0x142411a850b084a) (w 0x17dc2f382b308c6 0x13c35281388fef 0xcc41e381cf066e 0x29a352c5110206))) (q (q (w 0xddc38380490076 0x141c10e86a50ff7 0xeea352c5110206 0xa425082830f86) (w 0x1ff40538139010e 0x1fdc28b86a500aa 0x142423182b30206 0x17dc212841f02be)) (q (w 0xace11a850b0bce 0xb0608182c10ff5 0x128428382411001 0x29c043808f0f96) (w 0xb0428982d70a16 0xeee287833905b2 0xed423f869d0a29 0x11741ed8519065a))))) (q (q (q (q (w 0x36419b81cd03a2 0xeec02780dd01ce 0x107c21285f7046a 0x36615985e70832) (w 0x6a4231c13b03e5 0x74406c847f0266 0xeec0278337039a 0x1464212841f0832)) (q (w 0x17dc2f3823507b6 0x1cf430840d98566 0x1f2c3bc43bb82be 0x36407881010776) (w 0x144416085130666 0xce416c82d70d52 0x8d428582b3058e 0x107c2fb81e30bce))) (q (q (w 0xd8206cc15f0a1e 0x8d6119822907b6 0x722159c0e701b9 0xbfa160c1cd00c6) (w 0x105c0f642d98482 0x6740d843bb884a 0x1a7607986ac8c23 0x7b2352c07b0ebd)) (q (w 0x109420b875f833a 0x1fde0b981dc8ef3 0x60a3bcc1d30ef1 0x17c0594183833a) (w 0xc4c15d87d08ff7 0x200611787d1862a 0x1e923b4c7690501 0x10940c148058202)))) (q (q (q (w 0x201e0a386148307 0x109420b86d303d9 0x2c405781389013 0x7fc10081249017) (w 0x203e09e86e4901b 0x4261bb810906e1 0x2046245807b06d1 0x204e39c81b1002d)) (q (w 0x9fa40ac62f03e1 0xdda400c2831002 0x76c35b48178496 0x206e09f879a9033) (w 0x16b21a8c0d106a1 0x20761a38349075e 0x16fa40fc121070d 0x14c423884f70d3a))) (q (q (w 0x23403080a688e3 0x1f403c860e8d3b 0xad415d83129043 0x212412c7951047) (w 0x19da413c005001a 0x884394482983b6 0x1bac11982808e53 0x1dc0c1482b8526)) (q (w 0xa4e14986528307 0xac23486110c91 0x4f40f746118642 0xf742f485a4905b) (w 0x1924417c425082e 0xc84234802b027a 0x20c430886249063 0xd9e19983668c23))))))) (q (q (q (q (q (q (w 0xaf603e80790579 0x1d2a418c41d0f45 0xd643d4474b882e 0x8cc32947a9852a) (w 0x20d611886529067 0x67441bc425086d 0x192415e86251073 0x185c19084ad0056)) (q (w 0x18fc01486ce857b 0x105c0ce87790c56 0x192401584ad084a 0xaf405384c70502) (w 0x4a430e83210896 0x13540a746cf8c22 0x3dc0cc80e907ba 0x4e409b81c50206))) (q (q (w 0x9fc31f82210052 0xed241dc0a70502 0x6a435e85a50f52 0x1b940f6813b028e) (w 0x19242348425082e 0x12b4015862b03a6 0x142c41d8099000e 0x29c31384c70d9e)) (q (w 0x1874190844b057a 0x209a15ec6110252 0xf40538139032e 0x112c13f82bd0076) (w 0x131c30881290c3a 0x105c2f442bd8642 0x20bc285444b884a 0x1af40a386490d82)))) (q (q (q (w 0x11a426382bd052a 0x1a8215ec02b0642 0xef201fc03f0082 0xd641d740418666) (w 0xdcc1308376877b 0x184610e826e8bd3 0x14021d2c28b0749 0xdca2f3c5e70c8a)) (q (w 0x10cc2e5461d8706 0x191618f832e8c57 0x17a41b9881f0399 0x1b061ee85348d43) (w 0x111a367c3e109f1 0x1ea62d7800f0012 0x14ac00780090989 0x20be1d98514903f))) (q (q (w 0x4d241dc2850516 0x1eda41ec1010092 0x1ede09a81330066 0x1eda40fc013103d) (w 0x1ada41fc1cd0582 0x722420c1db0632 0x4c30d4843831a 0x3dc0808009108b)) (q (w 0x3c42248478a86 0x186a422c5430012 0x9943494849809e 0x1cf2425c3b1076a) (w 0x124424484d8666 0x213e10e83529093 0x2146045808f0c35 0x1472429c0670629))))) (q (q (q (q (w 0x87429f45f38be6 0x5dc0e448558a8a 0x3a4072813290af 0x108c120827090b3) (w 0x108c138485b884a 0x87442d485d884a 0x5f402a825490b7 0x3ec35f485f862a)) (q (w 0x13c05348618272 0x3dc38d81cc90c7 0x5c60b8885690cb 0xbf6212841f05f9) (w 0xed22f9c5fd0be5 0x79428048578892 0x6ba433c5f70a3a 0x4c40e741af87b6))) (q (q (w 0xc540be825490d3 0x21ae03f886282fb 0x2c4157885f0d49 0x404049872f10d6) (w 0x78419b485f8206 0x21b604583e30c36 0x184a0d7c3e3035d 0x48c027884903c2)) (q (w 0x21140f184dc8c27 0x21be04981cc89bb 0x21c623b83cf08e5 0x13b21f7c41907dd) (w 0x1c1a439c50903d2 0x78428847078206 0x40c1bb48758a8a 0x834107831e90ef)))) (q (q (q (w 0x4cc081884a90f3 0x7c012813690f7 0x3ee07d861c90fb 0x3840b7825b0459) (w 0x1034205839f022a 0xcba070c42b0742 0x92c13f41158892 0x14d4175848082df)) (q (w 0x13ec17584ec845b 0x138423e83dd07c6 0x11fc1f1848a84b7 0xe861f1853e873f) (w 0xbac23f440b8a02 0xbac2a6487f8a32 0x120c0f281df0816 0xf74280440b83be))) (q (q (w 0x7940ef840b1103 0xda4175845283cb 0x220e308853c8817 0x14f2442c6af0a81) (w 0x2440574887824a 0x39c09b4889811a 0x83441540e781da 0x222e03d80a69057)) (q (w 0x223610682570bb1 0xe8a447c35b1095 0x29a1d1c433028e 0x21a603c816110d2) (w 0x2246212841f0e05 0xa7c44887070ad1 0x154c19b83e10ade 0x2d430781e1101a)))))) (q (q (q (q (q (w 0x22c428886d015e 0x21c049808f0c7e 0x2034266486d814e 0x4043fd4893815e) (w 0x14fa44ac1cb039a 0x5d244bc50903c2 0x81419d48998206 0x11661a284588677)) (q (w 0xce2265c3450995 0xb1c15e4339868a 0x3d616180f4857b 0x3621c2c3490709) (w 0x20441040d983c2 0x226e01480dc9043 0x1852371c2030dc5 0x10ac32d4615885a))) (q (q (w 0x136600984d88cb7 0x1ada31ac4290c69 0xc8416646b78856 0x184e30985e6859b) (w 0x1e3a3bdc3fb0ef5 0x7fc11a478f8646 0xe961c683a4846b 0xee21a1c0150685)) (q (w 0x10a4339489d8c5a 0x227e1ed80de8ce7 0x201a348c3fd0d21 0x1cbc3e848078866) (w 0x206e0f0881a8fa3 0x109a447c0bf111d 0x83438f48a18852 0x1ebe21487ae8e3f)))) (q (q (q (w 0xdf2451c42d081d 0xc8418143418682 0x49e0f1812686fb 0x21023cdc1e10f35) (w 0x18b43e248418866 0xc0617983008f8b 0x1b322f8c1e30be1 0x10c439346cd8862)) (q (w 0xdcc01e82528e4f 0x32c26c48a586e2 0xc8619087d289b3 0x206a3e9c00d1009) (w 0xfdc45048058866 0x22861c9873c9037 0x17c23e5c0550f95 0xf1c37344338866))) (q (q (w 0xec18482568be3 0x207e295881e914f 0x14dc454c1db1145 0x1dae1c5876a9157) (w 0x1e72456c3190c69 0x92c400479d800a 0x219e0da8866915f 0x22c600880150c35)) (q (w 0xf8c2a5878f0a7d 0x152a459c1e507c2 0x10643f3c3e10fce 0x77c2a7886703ca) (w 0xf740ef854d06aa 0x153221cc8670872 0xd542a783dd0fce 0x77c0f28419076a))))) (q (q (q (q (w 0x1bc42b47e790ce 0x1be03c801500d2 0x1294037808d1109 0x21141d3854f079e) (w 0x106406981930cce 0x132c07d87e70a86 0xf842a581b50be6 0x77c43383dd0a9a)) (q (w 0x10c02a888280df 0x108c03781370327 0x6d42f98439084a 0x219c1f1853f0a8a) (w 0x64c053406f83be 0x14fc037819380ca 0x109421183e30a8a 0x6d42f9843903be))) (q (q (w 0x64a037c86700f2 0x6d42f984250846 0xf8c29f854500f2 0x15020c9c1df10ce) (w 0x15429e817d0f1e 0x1e3c29e43a7814e 0x46c33347e780aa 0x4dc09a80d3021e)) (q (w 0xe9c04685410fce 0x15142a5853f0326 0x7941f083dd07c6 0x6d42f985430872) (w 0x1bc4338079001a 0x1d74053406f83be 0x15140f28425043a 0x186c01c86010a7e)))) (q (q (q (w 0x219c09a813701ae 0x6d42f9806f1092 0xa4c092419383be 0x64c29e42938c3e) (w 0xe401e86010526 0x4dc09a80d70c36 0x6d42f9806f1092 0xb3a037c86703be)) (q (w 0xd241d84193884a 0x8742de43a7868e 0x30406d44398b12 0x1846308853e81b7) (w 0x1f2c333c88d0ca5 0x1f9e01e86b08ebb 0x152a441c3dd10cd 0x107c0de48858f1e))) (q (q (w 0xe445880b2837b 0x212409b813501ae 0x1abc2a7406380c6 0xcb419582c5079a) (w 0xf360ef84190c46 0xf3413f823f06f9 0x152c14f841f0a7a 0xf360ef886707c2)) (q (w 0x6d42f9853f0262 0x19425281df0a82 0x4d401c861b00b6 0x15043c7853d00aa) (w 0x79406b88b11112 0x17cc1f1853f010e 0x15141f0854b036a 0x662357c1df10ce)))))))) (q (q (q (q (q (q (q (w 0x15141ab86af07e2 0x18c2a681e50832 0x17cc441806f0a92 0x18e0ef8867036a) (w 0x22c430d80390f6d 0x219c031807d00f2 0x18e0ef81b50be6 0x64c10d821d110d)) (q (w 0x186c09a803d0a8a 0x20403c853f1092 0x219c0f2807500fa 0xfc60ef81b50be6) (w 0x1842357c063014e 0x1094211854507c6 0x18c429e828b10ce 0x11840ef81b50be6))) (q (q (w 0x18c1f886af0086 0x18e03781df0a92 0x1ca2037c4250ec5 0x77c27243f180a2) (w 0x1f440541e783ce 0xf742a645f380f2 0x1d40c9853e8c23 0x1cfc10d86310c02)) (q (w 0x1184145853d0fea 0xa1443381df03ca 0xdf2357c1e70092 0x220e20f8763853e) (w 0x30407481690331 0x35c03e8861029e 0x1502443c8490c36 0x8fc043808d1106)))) (q (q (q (w 0xa2c29e861f0c62 0x14fc443807908c2 0xf841f186af0a96 0x18c43381df036a) (w 0x1abe142839d03ce 0xe1a441c0530d71 0x15321c3c3730bd2 0x221e2a2857b8af6)) (q (w 0x4ec0ef84230832 0x219c1ee86af00c6 0x22d6009880a8d5f 0x22de06b807d0331) (w 0x22e6002824f0d61 0x166245dc24d1001 0x64a45ec595079e 0x180429f821d03ca))) (q (q (w 0x64e0ef854510ce 0x14f40c98075014d 0x1abc2a481e70526 0x64e0ef88670c02) (w 0x29c2f9803d09bd 0x22c40f388670326 0xa543fa419383be 0x77c357854903ce)) (q (w 0x9cc1f1829289bf 0x79c357854910ce 0x14fa26fc4df03be 0x150425283e3079a) (w 0x202c046806500b6 0x219c29e84df0e7e 0x21c0ef88b103ce 0x79419043cd8326))))) (q (q (q (q (w 0x22fe1f0854a89bf 0x14fc2a0821d09be 0x219c40583e3011a 0x77c45881e70a8a) (w 0x137a458c3cd0326 0x22cc2a044df843a 0x151443388b10122 0x64e1e6819303be)) (q (w 0x77c04684df0a81 0xf343de8068879b 0x5e41f0821d0a96 0xf8c29e81990a7e) (w 0x154097807902b2 0x79421281931092 0x524422854510ce 0x79c35785490296))) (q (q (w 0x6f2031c1df00c6 0xfbc0cd819902a2 0x3c40f281d7079e 0x1294043854b0272) (w 0x29c0ef83dd0a9a 0x219c06b83e100fa 0x153c03181e7009e 0xeac1b8406383be)) (q (w 0x56616b827a80d3 0xe920bcc05d0395 0xbac037419386ae 0x6f61ee84fa80df) (w 0x16c42d783cf0b65 0x18641e787a883bf 0x24007801308a6 0x55c26c41e583be)))) (q (q (q (w 0x11cc145858483cf 0xefe19983be879b 0xfbe2e583cf0b8d 0x137e02986f30505) (w 0xb42357c87f0a11 0x7fc13d46f3884a 0x1f5619687bd8faa 0x214e04a88530395)) (q (w 0x1d92433c103107d 0x21fe10282010416 0x26c035806d007d 0x76c35b403f813a) (w 0x1b6128879480d7 0xdca02ec05d039d 0x19ca04dc387023e 0x7fc114409d85d6))) (q (q (w 0xfd235bc24b0df6 0x19d207ac0f50652 0x1df424146758342 0x123c3f084950282) (w 0x126c2128417090e 0x50622a805508fa 0x12041a187e507c9 0x4f409380f101e6)) (q (w 0xda422a81410906 0x10c02a805108fa 0x1d3a0a0c4930842 0x1154241874f83b6) (w 0x9340a0882b092a 0x109420b83090496 0x123c18d821908f2 0x50624d831d090e)))))) (q (q (q (q (q (w 0x115424181db1059 0x105c0a0861f08fa 0x50624d8479084a 0x12040e581d10c69) (w 0xf6c24c83cf0d1a 0x93400f87fb073e 0x9ec14086950612 0xccc163849b062e)) (q (w 0x124c24883df092e 0x8640a0821f0df6 0xc74243848f0636 0x5041ed86488283) (w 0xf3c4548478890f 0x10741ef84970906 0x192424386358932 0x50624d83170282))) (q (q (w 0x121e21284170e9d 0x18d20a0c32b0281 0x202231ac48b07b6 0x18d424d468d83b6) (w 0xc5c0a08489064a 0xb1c03f88108283 0x4c00480b08c6b 0x6ee03181ba8d2b)) (q (w 0x1d3e1cc83950b69 0x14b23cac3330f2d 0x54c29747978f1e 0x100c1ff852e9013) (w 0x4c00484429023 0x1ea2416c5a9001e 0x18c0dc47a98026 0x22c606886748373)))) (q (q (q (w 0x1d363a685d30a91 0x22ce1cd83950b01 0x230610e839704dd 0xdda461c121107d) (w 0x18bc0f648c584a2 0x18e60838638918f 0x1afa464c24b0ea5 0x92c3bf48cb80a6)) (q (w 0x233e126827e919b 0x231a468c13110d9 0x4ec30a48c787b2 0x2356125878091a7) (w 0x235e2cb862f0ced 0x754216806303d9 0x52c0a4843e91b3 0x2376031842691b7))) (q (q (w 0x122a46fc3d90c5d 0x238e46c88e1833a 0xcba472c3910b1d 0x238c29248e7862e) (w 0x2362471c53f0a12 0xa3438f48e9833e 0x1f5e10987d68e3f 0x1642475c0f10375)) (q (w 0x8406e48e591ca 0xaca476c1350266 0xd6442b48ef8042 0x6e60a981b890af) (w 0x16623adc42f0eb5 0x4fc30a48e391c6 0x235e46b853e91e3 0xecc33582670431))))) (q (q (q (q (w 0x196e142865a91e7 0xed215fc2bf11e5 0xe440048f3852a 0x122a47ac3770dde) (w 0x10b403181ed0352 0x165c29f852503aa 0x6a430548f78b32 0x238c1ee88f691f3)) (q (w 0x23ee023812691ef 0x23f625b83cf0975 0x17e62fc86690b69 0x19a61fc83fb0b3d) (w 0x212a47fc3f70b45 0x1d4166490181ee 0x73c08c81dc9207 0x14c09b49058396))) (q (q (w 0xe241bd83a2920f 0x23fe1fd88fe8747 0x24261fc83f70b81 0x40c0e687f7039d) (w 0x243602981389217 0x23fc2d384010b9d 0x243e1cc857e91ff 0x146a488c3f70a2d)) (q (w 0x1d0c487491387f2 0x13c423f4743884e 0x1d4424144f18da6 0x3fc30e46d38da6) (w 0x120c0f1847c8ea3 0x32c0078694921f 0x1ea62d787a88d2b 0x160a47dc13d11f5)))) (q (q (q (w 0x118248ac39b071e 0x13ca48bc53d008e 0x13bc27584f90f1e 0x12d40ed85ca9233) (w 0x24761fb85949237 0x49a1a8c21d06a1 0x1b5c2e1491f81e2 0x24860e984568daf)) (q (w 0x248e2e583f90b7d 0x19a42d384050b89 0x172c1fd85a08cd3 0x249e0f181ee924b) (w 0x3c0048013089d 0x24ae16685409253 0x1642103c29d040d 0x171214ec59507fe))) (q (q (w 0xff4297492d87fe 0x101c1fc8536925f 0x207c1fe84ce9263 0x100c1fe85ce903f) (w 0x14dc1fb85329267 0xfec2ce49339266 0x142c20484fe926b 0x24a62d68928926f)) (q (w 0x24ba16cc40505b1 0x92c084492f9262 0x242449685ce9273 0x24c449785c49213) (w 0xb0e16183d4925b 0x17242e5881b0b8d 0x206e083837687ab 0x171c2df83ef0081))))))) (q (q (q (q (q (q (w 0xf8c45c81088083 0x2c41bb492f8496 0x24ee1fb84ce9263 0x1d32453c25f114d) (w 0x18c0df474d8246 0x1dee031877a837f 0x176a460c3251181 0x101445045db8646)) (q (w 0x5e602f81789143 0x1c7a075c42f01d5 0x78c2ef420b8416 0x2a605480b6885f) (w 0x215a05bc08b10d1 0xe6c47d45df841e 0xd461cb83508737 0x7aa304c3a70c11))) (q (q (w 0x78437841eb83c6 0x1c7e1ff83be8de3 0x3aa389c0630e25 0xc8c16c40eb8716) (w 0x177e10485de85b3 0xafa378c4310de1 0x248c02042bf874e 0x215e01b88248083)) (q (w 0x21a603e80790161 0x1062e480410b6d 0xad415d82130ee9 0x90c223477582fa) (w 0x114c24e844f0c32 0x23ee08d86948487 0x3aa49ec00d10ad 0x8b429240eb86f6)))) (q (q (q (w 0x24fe0eb88ac845b 0x250629383190945 0x36e0b980db0331 0xb3c166821d0b39) (w 0x64e0c9857882e7 0xe1a4a1c28b1181 0xbac24949458242 0x2242ce49478b22)) (q (w 0x96c3dd49498962 0x13dc27d84fd09e6 0xdec1b3494b89f2 0x25360b080b286cf) (w 0x17542db83970b05 0x40c43f883e8bab 0x14c4075852c90ff 0x16e2075c52f0a6e))) (q (q (w 0x16f24a7c5c10722 0x16224a8c5c50722 0x13445c4953872e 0x14bc1c8852c92ab) (w 0x171c1fb85ca92af 0x256e1fb85d092b3 0x25761ba812d04fd 0x15fa070c34101c1)) (q (w 0x254c2de43418726 0x222606b88888aff 0x16ea4a9c0f70d29 0xe1a4afc5c90716) (w 0x6a421943878162 0xda630d844f06d2 0x258612680910625 0x29c4b1c195039d))))) (q (q (q (q (w 0x1e405b819892cb 0x47c33840b782c2 0x13409a837504fe 0x110a08fc105049e) (w 0x113a1bac44f0716 0x13da4b3c0b70c86 0x202a27bc54903c6 0x247c0e74969901a)) (q (w 0x72c0b080b0923f 0x22c228496b839a 0x131420484d092db 0x22fe20188be92df) (w 0x14724b8c1a9085d 0x41446248bf917e 0x25ce0b081ce918b 0x10242a049758206))) (q (q (w 0x1c0c29e44098a3a 0x1802381c5470a82 0x8bc11346018092 0x25de03c8630845f) (w 0x25e629a83fd0ba1 0x114a4bdc24b0d61 0x151a4bec08b011e 0x36a4bfc5450722)) (q (w 0x80405940db8d32 0x25d408181cf06ee 0x110c1c8849c9303 0x7c409d86089307) (w 0x83410a87ec930b 0x4ca3f6c6cb04f6 0x20924c3c14b01a6 0x21bc4b5803d001a)))) (q (q (q (w 0x129c4b549898e5e 0x85c10784d4894f 0x14b41cb85229317 0x215642a853c931b) (w 0x16621a0c3410b69 0x18b4498491d923a 0xe441cb85809263 0xcc35843418682)) (q (w 0x213429e45818076 0x21362a585410a8e 0x1b52103c2a1040d 0x91434b498f847e) (w 0x1c00287749323 0x12a437b85229327 0x265601588f7064a 0x1e12407c417101d))) (q (q (w 0x148c254848903a6 0xac47b83250b0e 0x26661ee8997884a 0xc942c389710911) (w 0x25c41cf499b882e 0xac310899b0b2e 0x11944cc863b009e 0x1f41ee817f082e)) (q (w 0x170c2258492873f 0x14d422584808c43 0x1744225849a92e3 0x105c37284b89337) (w 0x11544078478933b 0x203e4b8899d0896 0x203c27d844b08f9 0x262c17b447d8e8e)))))) (q (q (q (q (q (w 0x1e0414a88a7065e 0xf74497847d07e2 0x14405380930056 0x11f61cf84cb00fa) (w 0x1afc12587810f69 0x132c1f0847d01ae 0xe7c02880a70126 0x10ea1cfc00500fa)) (q (w 0x35c465447d8996 0x4e40748952901f 0x1bdc25d48cb826e 0x4f44ce492f8a6e) (w 0x254e23a853509f6 0xe7a4b8c7470cf1 0x1ebc30b439f87c6 0x165c01584ab0d52))) (q (q (w 0xaf41ee817f0b16 0x128a1cfc3e3073e 0x25a2455c41d1156 0x4040e7496980aa) (w 0x22ac32c88a2933b 0x1d04490845e9157 0x6a43a5492183da 0x3404b88248e97)) (q (w 0x208e4118314933f 0x22aa016c02d0479 0xb943dd48ab883a 0x7fc100827a8f77) (w 0x105c0ef85e49343 0x1dae199876a8bcb 0x17ea3f4c08d0fd1 0x268e3a988230122)))) (q (q (q (w 0x161a225c44b0911 0x111a4d2c597064a 0x113c22984430f76 0x3cc09347bb8c32) (w 0x3ac310894b01e7 0xac23885d312a6 0x18dc4bb80430686 0x5fc21087bb011a)) (q (w 0xf8437387b5073e 0x19fc221412792c2 0x18642278453093a 0x1d4c13a863688e3) (w 0x49c197828508e2 0x1b9c3da839f12c2 0x105c121412787c2 0x3cc3c34243883a))) (q (q (w 0x108421281a901d6 0x13ec052853481d7 0x1d1c1a1862101d6 0x29c021802b0282) (w 0x1ed403c808d12ee 0x29609383e10dce 0x90c048824d1045 0x1b9c3da839f014a)) (q (w 0xf8c093831707c2 0x83412e878c814b 0xc94225858681d7 0x163c0c9859681e7) (w 0xac232814701e6 0x294079c629082e 0x23da052c3dd07c6 0x29c01e8195039e))))) (q (q (w 0xaf41cf85810d62 0x247a093c04b014a 0x174c01588f702c2 0x29c4bb80430252) (w 0x1cd20c9c2bd0842 0x22c2558525127e 0x165435e858b0326 0x165c410839f0c1e)) (w 0xf8409383dd057a 0x127814a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,15089733908562725388294),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,80273610948624),(21,778304),(22,70125667467947571359842438),(23,941366134929834134),(24,6693467548053696636604553487810630),(31,136128234229114510654125435729395507666950),(32,9150675063626860986418),(46,842270998262898835),(49,516155),(52,8892389113699277291697),(53,4612194984015327404061),(54,1058466323049701515),(55,36573806464478319221088278),(56,1026937277300465858),(57,113812540940383),(77,1080993118353236138),(78,4612231017210057261081),(82,131956093673567),(84,247605539200129040543652315146),(85,37178785752499914044407826),(86,194621209395299),(87,873790146729820294),(88,873792345753075846),(89,873796743799586950),(90,124804368777350),(91,842274297670394003),(92,873791246241448070),(93,873793445264703622),(94,873797843311214726),(101,107214464712872),(108,119309225959487),(109,467997858884264306003884032134),(110,100066833784966),(111,9150670557827808493768),(112,766339072268365679193342763348224099478623042353416699938),(115,128104850071694),(117,9150575970139932041419),(121,1117024663346200671),(122,9187568547375361794232),(125,1085496717980590253),(132,8670987639222433071242),(133,1053944579064430763),(134,1053937981860438154),(135,1053944578930204810),(136,1053944579064422538),(138,8892357585203820658882),(139,97318457401512),(143,1080993117078151307),(146,113813011087535),(147,1080981572206125151),(148,981902378188660782),(149,33249260347934903093248014),(160,14831837208),(170,11289920815357093109778),(172,977399330599723210),(175,119309226336310),(177,1094477526070542490),(179,1089971177462849682),(180,1089973376486105234),(182,7896143326083057836171),(183,1058466322915647630),(184,102816753819818),(185,65890700343520992541925398),(186,134702725243050),(188,103366643605651),(189,117109666349102),(190,8634062630277010899082),(193,3505273222910215340057),(215,1761465),(216,427877702486581265),(219,132505044336838),(220,4501523500931586908186),(221,549472143847800858),(222,100616991866926),(223,549471593488007194),(239,136355684065397),(242,9150675030637351862389),(243,8412557571359201657000),(245,4722659249834531618863),(259,19109680895795185690677187267669344262),(261,120410886234317),(275,113263121064070),(276,7896143326083192258754),(277,117661570228358),(278,1117010367815032890),(279,114912791158918),(282,8597119600884155211944),(284,1026942225773822146),(292,1090000317138518221),(297,981897982156300426),(298,1053955576194228362),(299,1053962173263995018),(300,4058707085713667104838),(301,95663484747822),(315,129204361674891),(316,8412710713540291920066),(329,8892294527661272064134),(334,1089999767046414422),(345,128105319817350),(346,1089988771796639890),(347,1089990970954113170),(350,14630510679),(351,8892326058356624605360),(352,103366643761299),(353,134706416558260),(356,95663820357678),(358,517963990832963606),(364,481935743771074586),(365,1058466323049431179),(382,414381199000592410),(384,75264561522083467676434626),(400,517963990832963654),(410,819751350858604686),(411,842273196279382070),(412,1859799),(413,16242262243),(415,1917155),(416,15705161839),(417,8634008574435555172495),(421,136355885326525),(424,3837386685927263756335),(431,114363102445719),(432,136355079848104),(435,309521886302103419106020352042),(436,8855094756801476763695),(438,1058449279075868826),(442,1080944184179867759),(446,4501415429385480650778),(447,918844286824349742),(450,130307833176236),(451,594282251587687005627819835526),(461,355820107844632593),(463,12282028127),(464,12281626688),(465,4612194984014522097681),(466,4722875446807444717585),(467,16175112368),(476,70730278001252019864174786),(477,52231164887096),(478,1121528814205796553),(479,4501523526773063172146),(486,1089984367172657233),(489,136355885498548),(490,74962330121164174857584702),(491,80273610948675),(501,517946396431925270),(503,1090003059340124272),(504,132505044328583),(516,119859250683968),(517,9150242661980829327447),(520,4612231017210392862780),(535,576496490189807633),(537,62126769504303),(538,1117012568180719711),(539,562985691710423069),(540,113258019872839),(541,8855495625552529318092),(542,3285347),(543,963869287847886934),(544,8412710713539755106498),(545,80273610948710),(547,1089951383434608754),(548,1085492868750647490),(551,1080944184179867760),(552,80273610948636),(553,1116972981198831736),(556,2040035),(557,74962293173692761871327432),(561,797207507151323192),(573,981897980679020598),(574,8855495621703433289911),(579,4612194977416445403153),(590,1053922586415644778),(595,58639839069354977142194310),(606,824254399454986286),(608,819735405792378934),(610,837749804301860922),(611,119861130412127),(612,819740352722198582),(613,1859767),(614,927821796849270862),(615,98967590600828),(616,981864992377716826),(618,74962293200718207926231240),(619,74962293200718207926239432),(620,1026919683100868776),(621,4722915980854365380670),(622,810743601982406719),(623,932356185352691847),(632,136351656190009),(635,131953073193023),(701,614056949281235897731143696432),(703,13825441903),(704,963884130113773702),(746,16107815023),(747,1026942225639678146),(748,113813011112078),(749,481935193277063238),(750,16107552879),(751,1121528813668868272),(752,4058747620858488348719),(753,4722875425365827190801),(754,614091407946789084858241769560),(755,12215238719),(756,129207784546474),(757,1058466873409683663),(758,68916778559838786648817806),(759,1058448728514674830),(760,1859763),(761,7158160955548516860042),(762,125908444364895),(763,102266795728959),(764,16108044399),(765,7896134285344537362527),(766,102266258858047),(767,8965991420966902775942),(768,968374536943911051),(769,117661570195551),(770,4464621029226829250616),(771,4612231016111619637304),(772,8892375595203142484102),(773,563002184586190904),(774,132506990739663),(775,963850593868234838),(776,12281905216),(777,100065357193279),(778,68723839295536),(779,119861129740383),(780,80273610948732),(781,80273610948672),(782,1085496717980573866),(783,114363102478511),(785,116562258935872),(786,981902378725531702),(787,125908712865887),(789,131950053392449),(790,14765744323),(791,1117010367546572857),(792,113811198787734),(793,113810661916807),(794,118207634554904),(795,120960977100942),(796,1058466321573306507),(797,120409073827982),(798,80273946034240),(799,102814740168794),(800,1058448728581857446),(801,102816082477195),(802,981903480251351244),(803,100065155334207),(804,119861129502744),(805,1062978718233223343),(806,16644055165),(807,36876480672772091640733722),(808,114907287519310),(809,117661167575174),(810,1058448728716075162),(811,1089990963436904531),(812,4362575931),(813,941321049181347888),(814,102261427019837),(815,842269348726947979),(816,95661874192430),(817,117661569507414),(818,932347939015483531),(819,579421832738865784024302960774),(820,15705260155),(821,132505715417264),(822,131957100232815),(823,129206173802669),(824,131957301846188),(825,563016481593032760),(826,4464503913093844484121),(827,544971293200973880),(828,52231164854320),(829,8892384587557446713513),(830,38690090848701209583083600),(832,131953543487656),(833,846779546565034131),(834,101716705263788),(835,1026940026482163906),(836,118761685803158),(837,1089975025887764626),(838,9150148062744523759645),(839,968387732895555719),(840,4722929492202801815581),(841,130307833036972),(842,1026919682631098536),(843,1121521666105114818),(844,102816753819802),(845,4612235524110098907218),(846,120410684416142),(847,36876185524866912287866959),(848,8855495625550381531290),(849,8892375592454631850127),(850,120410952851598),(851,8053997654),(852,7651115062),(853,33247858395380902785064974),(854,3505174133821935853582),(855,1117010367546597430),(856,963884133267914886),(857,120410886234251),(858,37783101309055213106634781),(859,8670956120623587909832),(860,936862532081139847),(861,842272098311569562),(862,1080983771698561119),(863,8633913992245169733770),(864,102266863288378),(865,56523849801498870239707192),(866,16443220140),(867,52896777140706607834316860),(868,4612113896130075877401),(869,8634058125577939419334),(870,72846488431799445993537592),(871,100616991817774),(872,8670996655769483075738),(873,16643465271),(874,36876480744837932821069866),(875,9150639005139001606187),(876,1058448728715903115),(877,120960977617083),(878,986403778591932555),(879,8892357580805304344770),(880,4612203992863983804478),(881,1026942225236975816),(882,576496490391142429),(883,1982691),(884,129207784136843),(885,1085496168627699916),(886,1058466322848465038),(887,129207784038539),(888,66524816007216),(889,391858252256108566),(890,4722659250934244638749),(891,427877702687981597),(892,1058448728581857422),(893,1058466322915647686),(894,16710811702),(895,4501523521823851372599),(896,1085489020191482032),(897,579421832443335015148236046362),(898,986404330495197326),(899,71032730812578761746538634),(900,120409141239986),(901,995415928602255502),(902,986406529451647123),(903,4501514521222471753790),(904,7969930299079226622057),(905,517946396499173398),(906,563012083009732682),(907,990912328639144083),(908,130303873360014),(909,103915594293390),(910,96218677321870),(911,517972787932577842),(912,8633913992245169840270),(913,7157994304219489812526),(914,986406529451376782),(915,72845455022300008735555609),(916,1085481323139809415),(917,8892384613399460028624),(918,132505110683753),(919,14698438810),(920,337598992245403313182525045232452460281912),(921,72846488431793401230016582),(923,132505916866767),(924,113809252540462),(925,1058466323049865370),(926,36876296263881448235851818),(927,114363102093451),(928,508958989057720337),(929,7600635086197156724783),(930,38690238463192243689586780),(932,8633918497494601515146),(933,4464580492431599345689),(934,16106528815),(935,15704383535),(936,1085496717980688557),(937,120960977551507),(938,129207314825421),(939,837769594638655542),(940,68723772203067),(941,544999334170386488),(942,579421832738865770830163427462),(943,4722659250934311739417),(944,120410617757883),(945,4501523517975896342554),(946,8855495625551522644155),(947,4169392038360777957393),(948,70730204160228680669446282),(949,4464630041924447559750),(950,4464621024826768957457),(951,113809789468811),(952,4722929493302515032126),(953,124806851911818),(954,599233709255209296722970951818),(955,132506990485703),(956,3505174140419878133785),(957,562999985160208413),(958,4722929468561355571229),(959,114363102478471),(960,132505044336775),(961,1085496717980950733),(962,544971293200973849),(963,6420011908944124903470),(964,71032804581543957952528578),(965,136903963369680),(966,9150575970139932065992),(967,4243215057748501389391),(968,102816485294234),(969,544999334170386520),(970,4243233079294843084879),(971,56219293773093160262164538),(972,3468402267055859392541),(973,576496490122706969),(974,119859250946183),(975,73146911988722182323912850),(976,990912328639324365),(977,4501528034771005661266),(978,8929066404872709161106),(979,4611978786491718672409),(980,1089970077414260850),(981,7896143326083259367563),(982,579421832738870292026138124488),(983,4612231017210325770269),(984,1080993118353596618),(985,8929215044004330766538),(987,7158129430352400441490),(988,4722884457306241327166),(990,977398780843909322),(991,783692863468625966),(992,36876480744838482845556810),(993,819706265579470877),(994,599233709292125307270466224332),(995,8855220852088854003768),(996,75264524660127665212825794),(997,8634058125027579388042),(998,8929070911221921120426),(999,130306826453197),(1000,8412701700842472407194),(1001,8929066404873044705419),(1002,119311374606538),(1003,1089991520709894349),(1004,9039481125597178724412),(1005,1058460275534053515),(1006,1094495119531794579),(1007,1085495067505434827),(1008,616566985978854322080776290498),(1009,1085496168627699915),(1010,1094477525197996179),(1011,7896138802688328556678),(1012,120960977641619),(1013,936862535436583047),(1014,74962293200712710368125126),(1015,8892398110452433166478),(1016,72846451542859436610936974),(1017,614092012594585221007691661490),(1018,114363102445743),(1019,12685041836),(1020,100063008088118),(1021,873796744135131270),(1022,819751350858530950),(1023,113261912383542),(1024,68916852324294334302339214),(1025,896312544523829383),(1026,508942495712141337),(1027,563012080190840849),(1028,8633913959255793655859),(1029,7158124910807975280774),(1030,13893132463),(1031,70729798237272470224715911),(1032,128655343706227),(1033,512551307332953743276278030392),(1034,614082943732089349876755185712),(1035,1058470171944542378),(1036,38690238422652148918001693),(1037,1058470170803527819),(1038,15369633904),(1039,837768498281513083),(1040,100615448510550),(1041,8929210537655118545042),(1042,599229175598864247485581377675),(1043,117659959222411),(1044,4612230989720588845085),(1045,1085496166949920910),(1046,98967590600806),(1047,8707800051580771631158),(1048,4280162597888548659282),(1049,128107467563142),(1050,119311374540934),(1051,563002184586166301),(1052,4612113896129807228953),(1053,71333338764784021524627473),(1054,102816149790859),(1055,7158183480145401471146),(1056,4612194984015260295197),(1057,846779546699489450),(1058,98967590600768),(1059,6899893027719043416128),(1060,96217066496064),(1061,1085496168627437740),(1062,4908922545916147577619180549570602),(1063,4058747620859629396006),(1064,102814740168768),(1065,986399381686542483),(1066,117661569179712),(1067,599229175598796675348692066443),(1068,101716571013289),(1069,32342566113845914739662862),(1070,355825057190633486),(1071,986406528444915883),(1072,6862977020473640075402),(1073,96217603424391),(1074,842269349196808334),(1075,8670843516337842946223),(1076,873798944500670602),(1077,118209245298823),(1078,56523739179593322934091839),(1079,120409141239978),(1080,133049028091920),(1081,963870387493060671),(1082,12214648895),(1083,1058470170803527855),(1084,14832845001),(1085,72846340763301508094984358),(1086,96768768532615),(1087,8855495604659660652719),(1088,16710631478),(1089,936862533691826311),(1090,73143812525840199678812224),(1091,74958123691557114878623792),(1092,8080547703229552844955),(1093,118207835955342),(1094,8634058125027780444298),(1095,1121528814071316649),(1096,3948013104425213616154),(1097,6457112607209724887118),(1098,58639839069350577686372486),(1099,117659958689855),(1100,1103511113872875695),(1101,109413622153383),(1102,8634067138824709456076),(1103,8892393618398818992328),(1104,481939042305957930),(1105,4612235521359776063548),(1106,8707921672962785788108),(1107,128657693171867),(1108,4612235521359776063517),(1109,6862751809151425019969),(1110,4612231017210325729309),(1111,71032804604059206437519502),(1112,36573806464468972835561497),(1113,128656685785135),(1114,4624869764775942602002249773301894),(1115,828762948696924295),(1116,1058463574068936843),(1117,68916852324289933571375243),(1118,1089988765688963158),(1119,102266863312960),(1120,463918595744325646),(1121,71636012991137276994363562),(1122,1058470171944280203),(1123,601703543339235547127763943484),(1124,1058466873409659027),(1125,68915671633582329186009230),(1126,1058466322915647623),(1127,986402681496125579),(1128,56523739197617067829280831),(1129,97315168198715),(1130,1085496717511090311),(1131,9150548930941524885564),(1132,68723839295544),(1133,8892294512816187367510),(1134,576527829895462971),(1135,1094492369409720377),(1136,963817603619823671),(1137,117660227911766),(1138,128657222656086),(1139,14497218653),(1140,563016478237351991),(1141,770182610516664346),(1142,819751900950118568),(1143,128105319817359),(1144,563012080190840879),(1145,132506722099376),(1146,581900735574761486513669161099),(1147,14362820694),(1148,4612231006213464612889),(1149,1067478468093370536),(1150,133049028091932),(1151,16242131067),(1152,72846414752945833545949355),(1153,680106771759169623),(1154,102816418250906),(1155,932341891634348167),(1156,16242262139),(1157,1058448728514723994),(1158,932341341542989959),(1159,11677458456),(1160,1089971173771403318),(1161,100063813394486),(1162,131955220668463),(1163,113253993013263),(1164,73148055794938389090459694),(1165,131948912058429),(1166,133055269265494),(1168,56219773487522115326820408),(1169,131957099815024),(1170,131956026073200),(1171,576496490458251311),(1172,1080962878159519856),(1173,8043298378478862729238),(1174,15704998011),(1175,837737706787708984),(1176,581900130890490747562029564038),(1177,16241868923),(1178,119855157043302),(1179,981886985562972214),(1180,71032730817082911062605962),(1181,810742502201974899),(1182,73148092724462484783751307),(1184,981886981737521210),(1185,4169428079254035374094),(1186,8855504637700055998634),(1187,1053959968669909081),(1188,119853613015067),(1190,7158178974346951868550),(1191,133056611369071),(1192,15704490095),(1194,1058463574069207179),(1195,128655343607866),(1196,133057014095984),(1197,136347697217651),(1198,71335294263840300300902575),(1199,136355548954735),(1200,120960977592459),(1201,842273747041992855),(1202,842273747041992846),(1203,594267742928275589939755794544),(1204,932341339932147846),(1205,58639839069354975732777094),(1206,842258351731556380),(1207,8043618165941666365563),(1208,1080959574456410168),(1209,842273747041992851),(1210,8670811988390866796691),(1211,932345739924947091),(1212,136351925100664),(1213,8670956120623520268422),(1214,1116995522328051832),(1215,15704383552),(1216,581900129672843494267743715462),(1217,1053922586415644783),(1218,4888635182738691835888246588948536),(1219,1085468127255675049),(1220,599229175598801197092744413318),(1221,9150670556727290233035),(1222,113262180819002),(1223,61357486868970853215559722),(1224,75264044972715906979946690),(1225,73148646149317541103878279),(1226,963883582437974072),(1227,1117010369158004831),(1228,963883582438695007),(1229,1116960883684679728),(1230,842270998598467723),(1231,8929210537655118815371),(1232,13960339651),(1233,599229478014840645524080607327),(1234,1117010369157464159)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577808,get4 s2577808 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577808 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x49a0c9c65d0ced 0x105c490412787c6 0xf8c2634243884a 0x1f8a052c0a5024e) (w 0x135a093c4d5068e 0x99c225c6eb068e 0x11963f6821f01be 0x92c093823b0fc5)) (q (w 0xf3c455423b8f7a 0x111c05881cf08e3 0x135605984530c32 0x11d436b86ad09f5) (w 0x13541a188f70e96 0x20ac3fa80430142 0x112c1aa88330412 0xf84105839f0e56))) (q (q (w 0x1cdc18b81410d66 0xa541ee823b0056 0x36c0ee4343814a 0x42407f89890897) (w 0xa4c1bb80a10146 0x1496373824b12f6 0x149437583470685 0x82c14a839f0d66)) (q (w 0x19ca1a1c0a507c2 0xb94324802b0352 0x22a425545258c2e 0x149439b83170056) (w 0x10741ee8597117a 0xf8415e8595014a 0xd0e1f183430c2e 0x14961a38349075d)))) (q (q (q (w 0x12a22e9c98b0f89 0xc942c485871052 0x25d40cc88f70336 0x15c033866b025e) (w 0x1fa431b83110432 0x9442fd8079011a 0xf742fa84250ba6 0x131c1f089a30c5a)) (q (w 0xd0c052802b073e 0x4bc10980ea825f 0x131c1f0839f1346 0x3ae194834307ba) (w 0x4be00880150bf5 0x4b44ba83850765 0x29c0e7805701ee 0x24c2fd807902c2))) (q (q (w 0xcbc1cf83dd132e 0xd0c26380a501d6 0x215c01e896481d7 0x3ac00688250ba7) (w 0xf741f089970126 0x17ea075c343098e 0x24c18987e90ba6 0x17d407584490636)) (q (w 0x131c1f0839f025e 0xd0c4cc8343014a 0x3ae14d8830814b 0x4be2d383230b11) (w 0x2642052c3e30149 0x12c3ed43438402 0x174e1578716873f 0xc8e25483230959))))) (q (q (q (q (w 0xee2310c13d124d 0x91434346298f42 0x17942d642458402 0xfbc3d145e58b52) (w 0x10742db85bf0b8e 0x1a1c2f285b08c6f 0x1976126899e8bcb 0x19ae10082470d0d)) (q (w 0x86233fc3810d0d 0xbc417785b10ae6 0x12ec3bc85368d5b 0xd5c20b83ec8977) (w 0x64e0c985ba8daf 0x1cd625888290b79 0x6c423b882908ad 0x11d23a3c02b084a))) (q (q (w 0x1d1e01587470362 0x1d2e22e880709fd 0x19da3d0c5150a36 0x181401584251236) (w 0x12e437b85348f47 0x1e8436981930f46 0xac05284250126 0x12d437b85308327)) (q (w 0x4ba121c2430056 0x1b3237bc4251052 0x19fe21285250cfe 0x20da366c7a30e69) (w 0x227c0c947a18342 0xb9444e82150f9e 0x1b320c9c2d50622 0xac17284250cfe)))) (q (q (q (w 0x18b40c987550d5a 0xac27882d505da 0x1bdc1914193814a 0xac2788193086a) (w 0x20a42574193814a 0xc8a16ac4250b66 0xca40c942ed906e 0x12d43a084568327)) (q (w 0x19fe0c9832e8647 0x12bc0ed81df1145 0xac20e86ad8b66 0x13043bc86348def) (w 0x1cbc31f84c508a2 0x2c00880150d12 0xac05286f70432 0xc7418d83df05f2))) (q (q (w 0x64e0c9867f062e 0x29423d819f05d9 0x4be097802b086a 0xaa444e41938326) (w 0x8e43c642ed8426 0x64c2fa84c70c06 0x13c40498994886b 0xaa423dc02b0622)) (q (w 0x180c11c80a5086a 0x18d60c984c70bea 0x162233fc7790a45 0xae444e46f7864a) (w 0x8e419784350426 0x64c2fa84c70c06 0xcbc15c847a886b 0x92410c84c7014a)))))) (q (q (q (q (q (w 0x180c11c8635086a 0x64e0c985f5098e 0x146c0cf874108ed 0x13c421b4435814a) (w 0xac23dc0a5084a 0x1d563a085ca8c6b 0x16cc25788411039 0x12e23c6c59b0b56)) (q (w 0x168a3dac5d108f6 0xf3c1f785c11082 0x1b5c25847bb91fa 0x1eec45181db1236) (w 0x1d5423b46d7883a 0x13c418b84650dae 0x1e1a232c0a50056 0x1094093861f0e8e))) (q (q (w 0x29401584f10326 0xcbc17287350f46 0x109401584f108ca 0x11961ef8193014a) (w 0x11942e886350971 0x11943c6802a88cb 0x11ac3b6802a88cb 0xc6436b4735891e)) (q (w 0x1b5e25a85cb0b42 0x187c112836f0ff9 0x1d1e05280550fea 0x21c423b88a908ad) (w 0x1fc1714755883a 0x10bc1bf4787844a 0x105c22d80df0e8e 0x29427881930eaa)))) (q (q (q (w 0xf7c015832f062e 0x40c121437f88ca 0xac27880550ffa 0x1b8c3c38971014a) (w 0xac278837f0f62 0xf7c373832f014a 0xac3da819308ca 0x11ac3a089288487)) (q (w 0x32406180c70a4a 0x29401584f10486 0x64c33581588487 0x68430285a882b3) (w 0x143c292848f1252 0x32406180c70b62 0x29412182e502b2 0x2ec1c3415988ca))) (q (q (w 0x8e41ef86ac8487 0x1074197802b062e 0xdfe0ac81931342 0xc4c16980a104f9) (w 0x26841228279061a 0x5661bf81590326 0x123c0d082d50055 0x2940ac85b10a1e)) (q (w 0x12ac23d859882b3 0x9160158159057a 0x15cc27481b706d1 0x4400a8201101a) (w 0x9e60c9800b03fe 0x143c2d98839095d 0x50412282790472 0x9e6052832f0056))))) (q (q (q (q (w 0xb94212823b0d99 0xac278827902b2 0x8ee1228193014a 0x12e43bc86db0a69) (w 0xae411d85190932 0x268411c82f70056 0x9e40ac8193014a 0x85c17b4193848a)) (q (w 0x5660c9827902b2 0xcba0c9c2331309 0x8ee0ac82ef10f2 0x6c40944245898e) (w 0x9e643c81588253 0xcbc11887f50251 0x914233802b04f2 0x18940ac86490342))) (q (q (w 0xaf411d8597014a 0x6863aa84748253 0x19e211dc7bf09f1 0x228a122c0a509e2) (w 0x4f427e86610476 0xc5401e8335048a 0xb7c04f80a309aa 0x1d5420e807b00fe)) (q (w 0x13c26a4245814a 0x8ea13cc3170092 0xfb405284f10362 0xabc183870b04f2) (w 0x105c3aa824505c6 0x8ee05284f1062e 0xd541ef82330f6a 0x1352122c2ef0412)))) (q (q (q (w 0x27c05183350dba 0x29403d807f05be 0x88c057427d87be 0x29c17180910e42) (w 0x82431d86a50e16 0xabc0be42d385de 0xb4c050804904f2 0xf7c18b820904fa)) (q (w 0x844122872b12e2 0xcbc052802b09e2 0x9160ac812905de 0xb7c04f82db09a9) (w 0x9f61ef807b00fe 0xc1c405822305c5 0xbbc104808d0142 0xabc0c982e285a7))) (q (q (w 0xb4c0538279009e 0x8242128417118a 0x29427882ef041e 0x24418481088327) (w 0x1c4411d42798126 0x1bbc02b82230036 0xf7c19c8279014e 0xcbc18b824504fa)) (q (w 0x82409482ef0056 0x1db41f7422382b2 0x74442f81cc8477 0x9e620e88a31156) (w 0x8ec13c876d0b95 0x88c462819305a6 0x9f41ef83390eaa 0xcbc18b8141048a))))))) (q (q (q (q (q (q (w 0x82409482ef0056 0x64e01587b502b2 0x1662111c0b50485 0xc94254423b8dee) (w 0x8ec23d82438956 0x19da0c9c02b0326 0x11ec1914245884a 0x9f60d884fc84f3)) (q (w 0x28c1718305065d 0xbbc094827b0502 0x87e0ac8193043e 0x29401584f10775) (w 0x19840d8845684f7 0x20ac02a827b03b6 0x64c052802b09e2 0xac405c41b182b2))) (q (q (w 0x2841c18315029a 0x187c11987770c12 0x92c37d816f073e 0xfc4094820f0412) (w 0x11da05cc1590326 0x20ac0d8805504fa 0x13c40c981590172 0x29a05cc0a50056)) (q (w 0x13c412241b18ff6 0x246a122c0a50056 0x76c22b802b0eda 0x2e40a082450056) (w 0x172c0a3899a848b 0xac05c824508ee 0x174434684b88173 0x29401580b90a32)))) (q (q (q (w 0xc4415888128173 0x8c42f680510142 0x82405c8961065e 0x4a40ac8211041e) (w 0x29401584f10326 0x2e610f80a507ca 0x1d7a094c4f103e1 0xc94283415983b6)) (q (w 0x122a0c9c0a50a12 0x2e2104c489064a 0x5640c9421f87b2 0x5041ed82430476) (w 0xac05c8425082e 0x238c192867e82b3 0x1b0a122c193014a 0x24c18882b500ce))) (q (q (w 0x824179819d048a 0xcbc26382430326 0x109420b81590f16 0x56610f802b0172) (w 0xac21284370c2d 0x1bf40ce82bd0956 0xac05c82bd07b6 0x14943f0427b8282)) (q (w 0x43c05f889a84fb 0x5dc07a42d38d7e 0xb4c0e5886503ba 0x1ff4405863100be) (w 0x187c11082330612 0x87c05280550fea 0x2e413d83db0d66 0xaa110c1591342))))) (q (q (q (q (w 0x9f44b841838306 0x9ec18e831b1342 0xb5601580b902b2 0x144c25088190a29) (w 0x105c16a819d0a36 0x50418b802b014a 0xc7418d89a104fa 0x50605c815904f6)) (q (w 0x194c18480270c61 0x5043fa861f0442 0x2e41ed827b02b2 0x1a1407a88528283) (w 0x14942ef811b0162 0xddc1b881090466 0x10ec35b861f0f02 0x26840a0824b0df6))) (q (q (w 0xc741ed86b308b2 0x56410f80b904f6 0xaf441b84aa8237 0x19240528625033a) (w 0xac05c811b0f16 0x46c3c582bd0b32 0xdec3e041418172 0x16bc2d485ad099e)) (q (w 0x30c06385250b56 0x1ecc11f83430192 0x87c20e84210282 0xcbc179878b02b2) (w 0x1e220a0c0b90236 0x92c3d942218c4e 0xbd40a089a10442 0x46c3c5832f05e6)))) (q (q (q (w 0x2e605c821f02b2 0x2e208dc41d1151 0x1b4c3a041418656 0xf6c09741598056) (w 0x1b5c2e4421f898e 0x88605c821f052a 0x13c411085e30341 0x6860528425082e)) (q (w 0x9ee05284f10e81 0x11a423b831908ad 0x13c411081a104f6 0xb942f241a1814a) (w 0x88605c8295051a 0x9f6235876d091d 0x113a0d0c3df0341 0x1a2216ac08b011e))) (q (q (w 0x684015407380e6 0x68415e858e8343 0x105c30b837b0cfa 0x16442cb82850842) (w 0x68410f82950d7a 0x2e20d0c0b9057a 0x1ff216dc1470cb6 0xf6c0d043058202)) (q (w 0x162c35a802a8343 0x2e414a86bd0b22 0x68415e821f0956 0x68615e81a10b32) (w 0x46e18b811b095d 0xa8c22486370b91 0xcac31686290536 0x87e1ef81a10172)))))) (q (q (q (q (q (w 0x16a408d80eb0c51 0x16ac2d985af03be 0x2e41ef821f0ac2 0x14ca075c02b0342) (w 0x9e208dc473100e 0x3ac1ce80a509e2 0x10d407541df8056 0x3ae01581df0ba2)) (q (w 0xa4419380730471 0x1fa422741df8172 0x1a1c151878712c2 0xa54146856d0432) (w 0x87e0ef80b90522 0x1e1c2788741002d 0x87c05282210056 0x1fa4151896107be))) (q (q (w 0xa44146862d0432 0x68407581df0172 0x16c439a85ac802f 0x2e40758295002e) (w 0x12d43d38494802f 0x29421285cb0a2a 0x1154364845e81d7 0x5e1ed801683bf)) (q (w 0x87e2d6856d0431 0x214110c037014d 0x1fa44c988230bf6 0x5c05289970126) (w 0x11240d0814105da 0x5c05c85f50c06 0xaa079c01701e6 0x145425a84951072)))) (q (q (q (w 0x2e43288295014a 0xbb6079827984d2 0x1152183c0770e25 0x182c22f432385b6) (w 0xc9e176819f0e82 0x13c4193874108b9 0xc9e17680a50056 0xc9c28c815908e9)) (q (w 0xbb20acc2ed014a 0xac0ac847704f6 0xaa413e821882b3 0x9ec2d8821884f7) (w 0xc4401583e50552 0x29431681590126 0xa340a080170342 0xbb405c80f30522))) (q (q (w 0x566191849281e7 0x77c16d88090305 0x29400b88e302b2 0x46e052811b0e96) (w 0x46c28d84bb0935 0x148a075c0a501d6 0x64c104823b0d92 0x29400b88e3064a)) (q (w 0x3ce1ec80f28237 0x3cc05c829501d5 0x882075c02b0236 0xc4c12e8255104e) (w 0x5c05c80a50656 0x3ac13c81a10126 0xb6c21b8456802f 0x121c25940eb884a))))) (q (q (q (q (w 0x5640ce80eb08de 0x1282075c0170056 0x294075845d090e 0x126a075c0170056) (w 0x3ac28d84770ece 0x5e052802b002e 0x64a075c2450485 0x90c01589a50f42)) (q (w 0xf7c10483df0476 0x294278860a81e7 0x46c21b84a28237 0x24bc05284f1084a) (w 0x46e01580a509e2 0x3ac015415987b2 0x46c1ed820907b6 0x1a8408187c681d7))) (q (q (w 0x109420b84490672 0x5c049872f0172 0x59c35d411b8546 0x13c408d80c9018e) (w 0xabc04980a50056 0x90a08dc0930622 0x50408d823b0c6a 0x3ae07580f3025e)) (q (w 0x82411d87a70485 0x3ac01583db0326 0xc6423840eb884a 0x111c229861908a2) (w 0x47c4b840f389a2 0x2e40758295002e 0x3cc052802b09e2 0x123a079c02b02b2)))) (q (q (q (w 0x16c42d9852b11f2 0xdc406286708237 0xb8c162827307a6 0x26404f805b00ca) (w 0xaf44718295002e 0x2e4196832b014a 0x50602880a6825f 0xbc171418380fe)) (q (w 0x60c079807b054e 0x29415e88e301d6 0x4ba017c0b9065a 0x5c075802f0dd2) (w 0x46c10c402f82b2 0xac0398339005e 0x3ac148828d065a 0x29415e88e30172))) (q (q (w 0x29415e88e307b6 0x1ce373843a805f 0xa3400b8159005e 0xbe05c80eb052a) (w 0x3ce081809b0df1 0x1d9427882750f8e 0x109420b833907b6 0xac14a828d014a)) (q (w 0xbc00b80eb0172 0x1af43b384668237 0xac08d848b0a12 0x2e40758295014a) (w 0xd143e8402b857a 0xac049824b0876 0xa3414a8291005e 0x5e00b80b901d6)))))))) (q (q (q (q (q (q (q (w 0x109a015c26506e1 0x1b4c280402f802e 0x2e600b869e814b 0x1fea075c0170f31) (w 0x234c1d9411b80fe 0x56600b88dc825f 0x15120c9c2630e01 0x11b20d0c53d072e)) (q (w 0x10b42a441df828e 0x10c42a742098856 0x1502110c64d0ba2 0x14c211dc5a7085a) (w 0x34422e424380d6 0x5c17d424588da 0x824315854e84ab 0x98e08080b08413))) (q (q (w 0x74441f4279839e 0x192a13dc1ed0276 0x1d0a133c26704be 0x2ac1f6427d802e) (w 0x9ee13d81f08157 0xa4600b84050d3d 0xbfa153c0170595 0x5c16742bd802e)) (q (w 0xb3e00b82d08597 0x9b2168c0170605 0x5c137426d802e 0x9ae00b826a84df) (w 0x1b82138c01704e1 0x5c01842db802e 0xbb600b87b88063 0xb2212cc01704b1)))) (q (q (q (w 0x5c3b842c9802e 0xbfe00b84da85f7 0xf52181c0170e1d 0x5c3274323802e) (w 0x5ce00b8172864b 0x4e200bc0170e05 0x5840c880b3003e 0xda604382d0864f)) (q (w 0xdee2e7842d0a95 0xa5434b83f30fbd 0xe1e46085b886ff 0x15121ddc24104e1) (w 0xf4e20a8855069a 0xf562cc842d0a7d 0xa543de85250685 0x10b4280434385e2))) (q (q (w 0x10b424d43ed8a36 0x10b42a243ef8906 0x10b42a143f18b7a 0x10b429d44178b66) (w 0xc64075441d8aee 0x109603b82ca8843 0x10b42c4804708ed 0x10b429e4047922e)) (q (w 0xa6c16744278b12 0x10d61ec837a8863 0xb222bc42d0b89 0x6c11e402d8456) (w 0x8e4197422b8046 0xfd63e483f488b7 0x119609988ef0269 0x952234c29f059d))))) (q (q (q (q (w 0xc64148446b847e 0x11c647f802e8523 0xc0a23dc08f0db1 0x1d4165430383c6) (w 0x8fc3c0814e890f 0x71445b837d01d2 0x35c486813701ee 0x107c318808710a2)) (q (w 0x14741f1853f0a82 0x4e21bec05500c6 0x65c03e85f30fce 0x14ec1be8055032f) (w 0x15041f1853f053e 0x14f4442854086fb 0x122c17584828917 0x152c2a6854506fa))) (q (q (w 0xf8c29f83e107ba 0x874379448b89ca 0x29c0438016891f 0x5e03a82f9083e) (w 0x5c24cc04304e1 0xd8c12082690846 0x9aa00bc48f043a 0x24c189448f850a)) (q (w 0x12be4a185488627 0xe962a4874d0749 0x17225dc0d70bdd 0x1da4141405d82c2) (w 0x86e379821b098f 0x135604a806102f9 0x9ba26dc2eb0c21 0xa7c00b426f8516)))) (q (q (q (w 0x5c38385468ae7 0x18c28e82f9053e 0x6340e740178a7a 0x1d7408187fc831b) (w 0x18c28e8545002e 0x16ce2a085e7058e 0x4da2f1c3190949 0x1a6442380e501d2)) (q (w 0x179c02f808b039e 0x18c28e80790146 0x3d411987f48bcb 0x14ec2a184410472) (w 0x135436287f307b2 0x73c0e5810301ee 0x34163853b0e2e 0x179c030805f0116))) (q (q (w 0x1794031851d00f2 0x152c19d85b289ab 0x19541ec800d000e 0x18c28e85e70116) (w 0x106429d87308677 0xbac2d9c54d058e 0x120c19d854d014a 0x147404585e70caa)) (q (w 0x18405184d500c6 0x95219dc07900be 0x90420f84d5853e 0x1bc2a645e58a8e) (w 0x17942a5854507b2 0x120c2a080750bc6 0x186c01387cb0a7a 0x17962a785e70676)))))) (q (q (q (q (q (w 0x17b638e8865001d 0x150c2fac1cf02ba 0x1f4c031851d0202 0xcec30985e70bca) (w 0x1796031851d013e 0x53c06081671209 0x184c4328883052a 0x27c3e9861b10fa)) (q (w 0x1dd42f380630a3a 0x179c19d82c70fa6 0x18c28e85e5013e 0x188c15486da8bf7) (w 0x220c031851d0656 0x17ec2f285e704d2 0xb3a301c33b0c36 0xa6c03a82c710aa))) (q (q (w 0x180c2f2809f02fa 0x17b608085ec8bcb 0x17ec2f281010be9 0xcec30985e70a86) (w 0x1796031851d013e 0x2bc345815d001d 0x1954432871d004a 0x179408185ef06da)) (q (w 0x150c2f38613013e 0xcec031851d0a76 0x120a2fac3e10bcb 0x24aa26dc5e509b6) (w 0x1d416384db133e 0x179419d807d0c36 0x17d42a580630a3a 0x136c01e896289b7)))) (q (q (q (w 0xcec03e861b10a2 0xcee031851d0bca 0x73c0b088570165 0x136e04989890232) (w 0x118407f861d095d 0x1c028863d0eea 0xb1c29d84db000a 0x24c19d80a70086)) (q (w 0x1b9c2a280630a3a 0x73c0ab81dc895f 0x18c28e8093095e 0x66434c81dc8bcb) (w 0x8425785e50382 0x1474049833b014e 0x8fc13845e580c6 0x10c21183130beb))) (q (q (w 0x18c28e8093014e 0xd741d245fb8676 0xcac11c823d06aa 0x72c0f385fb0652) (w 0x215423084e50bca 0x13c011801b0c7a 0x14ec2a1800700a2 0xcec05382c70832)) (q (w 0x12bc031851d0126 0x8e42b861a8037 0x24c06d8699016d 0x6c4c4802303ba) (w 0xcec05382c7095e 0xf84031851d0126 0x8640c981148037 0x1524425835907e6))))) (q (q (q (q (w 0x10c29d85431286 0x5f415584610c8e 0x184c2f386310092 0xcec04980a70036) (w 0xac41f280630a3a 0x195407b812d02fa 0x18c40248613039e 0x6c16385450bce)) (q (w 0x18c28e8093014e 0x4843fb40238676 0x5f4081836d06e6 0x8c0b280670dce) (w 0x18c405380490c26 0x24c19d801b0bce 0x6e2a080630a3a 0x452011c42304d9))) (q (q (w 0x8c145854905ee 0xdc129820d0426 0xb1c29d8543014e 0xf9c00d82f90676) (w 0x107c1b4823f04d2 0xde11f801b053e 0xcbc172878f0a89 0x8e00d8023050a)) (q (w 0xde42a785e30e89 0x179a08ac41f0832 0x45432583710996 0x151c00d80630a3a) (w 0xdc011801b0482 0x151c43682768047 0x1b9c2b98017000a 0xcec031851d0a8a)))) (q (q (q (w 0xde13483b70036 0x8c021891709ca 0xf92011c26908c2 0xbe41db82c706fa) (w 0xc920b2c3e70036 0x36c48242778bc6 0x6a145c16112d6 0x12c1454115822a)) (q (w 0x29c194c63d00a2 0xcec031851d0a76 0x153a1aec5e70a7a 0x107c1ae808704ee) (w 0x8c29e81650036 0x5961ee85e68047 0x1b9c01b8049002d 0x14f41db801b0a8a))) (q (q (w 0xa7c17c821a802f 0x147419d86430036 0x53a01bc05500c6 0x1c7438c86970e6e) (w 0x40c1b985e90df2 0xf742808077006e 0x1b9c00b80550906 0x18c28e853b0a86)) (q (w 0x5e011854d076e 0x59201bc5e30a9d 0x5e011854d002e 0x152a011c0d710d9) (w 0x86e00b816587b2 0x140403b806f0a89 0x9de1f0854d0906 0x86e00b854b0436))))))) (q (q (q (q (q (q (w 0x16cc14d803705f9 0x153424180a505d6 0xa448681c507b2 0x2840478087098e) (w 0x14f42f380170a96 0x6c17c88510436 0x152217ec0630a3a 0xa1414a83d90af6)) (q (w 0xa409a87f50276 0x151417e85ef0206 0x214421184190bce 0x152c10d853d0142) (w 0xf84031851d002e 0x179a17ec0170a96 0xbf4318835d87c2 0x5c2a5821b0a7a))) (q (q (w 0x9a419440178676 0x29c031851d0a76 0xbe424581230676 0x4541b8421b8036) (w 0x15cc42e8547047e 0x10c10d853d10aa 0x132c053854d0a8a 0xb1c1f0854b07ba)) (q (w 0x77208ac01b0676 0xdb40ad82530cde 0x86e13387d30c36 0xdb410d80070d15) (w 0x5c00d82f90caa 0xcec31880630a3a 0x151a10dc1150bce 0x152c14f821b0172)))) (q (q (q (w 0x5c18b801b083e 0x4542f386310a7a 0x9dc29e40b98676 0x4542f386310437) (w 0x2e41ec80b90676 0x1fd41ec821a8173 0x17bc01480170656 0x2e4428808b1092)) (q (w 0x4561ae80630a3a 0x5c18b82d90035 0x4542a380b9010e 0x14f4195827e8437) (w 0x184c00b8115114e 0x18c28e83e10116 0x152a08ac21b0172 0x2e40438115064a))) (q (q (w 0x107c00d8017062e 0x8940508280802f 0x179c07982568037 0xa541f183390506) (w 0x14f4112801b051a 0x14744288093011e 0x28400b853f00c6 0x151c01b82d88037)) (q (w 0x23c04383390e0e 0x6c13480930a82 0x14fc2f380630a3a 0x5c29f83e3002e) (w 0xde00b83a08037 0x2e61b983830d41 0x1fdc05c863102f9 0x1f4c345811b055e))))) (q (q (q (q (w 0x21bc0e7833907be 0x14fc00d853b10be 0x179c031851d002e 0x178c2084115806e) (w 0x15342a581d10a9e 0xf7c08a854107b6 0x213210dc0170a7e 0x1c1c10d82c101e2)) (q (w 0x46c05386310c26 0x454211841f0a76 0x6c1ef87d30672 0xdc2f380630a3a) (w 0x46e00b853f0a8a 0x14fc03f807b0c35 0x18c4426421b802e 0x73c32a80f10436))) (q (q (w 0xf7c3e985450236 0x14fc00d8423083e 0x179c031851d002e 0x95200bc115006e) (w 0x9043b1401b862e 0x45612082d0806f 0x82420b841d06fd 0xbd417882290442)) (q (w 0x88420e8697052e 0x8ea08dc209082e 0xedc2de878f0602 0xbc41ea82e5086a) (w 0x88420e811b084e 0x1e3c11d421b882e 0x1714199873284a7 0x10e42de8435082a)))) (q (q (q (w 0x1a5c14b821b04c2 0xf541048417083a 0x86e08d822105e2 0x16f410d824904a5) (w 0x10d41db811b084e 0x1a5c17883d505ca 0x46e20b8221083a 0x15143c4878f084d)) (q (w 0x10d41db82490476 0xf5417982f505ca 0x88420e869705e2 0x86e08d842d082e) (w 0xb9416680771101 0xf5408d842d07de 0x926110843505e2 0xfaa129c69d0569))) (q (q (w 0x33406b850100ee 0x24404686bf0c36 0x10b4189851d061e 0x1f8c1aa83d284ab) (w 0x11c272825304aa 0xf5417983b70086 0x8ec11c83ef05e2 0x1a5c14b82f50492)) (q (w 0x15141998417083a 0x46c216821b0a8e 0x86e1108209086a 0xc02129c4150be9) (w 0x109c21a8253076e 0x105c20e82490476 0x88417888550436 0x8ec3eb811b085a)))))) (q (q (q (q (q (w 0x107417886970492 0x88421a83b7082e 0x3a416183f48237 0x4b408b421b8182) (w 0x92c0b7824986ee 0x11ac124827e84a7 0x8ec209829f062e 0x1cac20e821b04a6)) (q (w 0x105c39b86e711e6 0xa541108435076e 0x1352124c2090236 0x8e4114823b047e) (w 0x1cdc18b824906b2 0x105c20e8413052a 0x46c1108209086a 0x1dc1f7424987aa))) (q (q (w 0x1474216853684ab 0xfb412a82ce84cf 0xfc410e827787ba 0x8ec14f8249084e) (w 0xb0e110843507aa 0x109c1f8821d0861 0xf741f682550492 0x6fa166c3d50442)) (q (w 0x3c41668315010e 0x54c373841306ee 0xb0c1ee83ed04ce 0x6fe1108435076e) (w 0x37400e889b0479 0x17bc1b781be803b 0x86c00e814d0272 0xef42ef83dd0706)))) (q (q (q (w 0x1074161823906b2 0x10d41db8417065e 0x7611082090236 0x1e540dfc4570a8d) (w 0x109c1ea872b06aa 0x105c19783f10492 0x884104811b086a 0x8ac10d802c847b)) (q (w 0xb0c11c83590bbe 0x1074197823d003a 0x82421a83b7082e 0x76124811b0442) (w 0x109c1ea88c107e1 0x7402182850492 0x1a541e883f4805b 0x3ec09c814b075a))) (q (q (w 0x33406882c9026e 0x54c38981870336 0x107400e84490832 0x1b9c1f8802d082e) (w 0x9541048435076e 0xf5411083dd07da 0x8fc3f882c88237 0x1054460826b008e)) (q (w 0x92421383d50832 0x46c1338209050a 0xb6016801d07e2 0xf54023c21d07e1) (w 0xb60168249084e 0x2600780091169 0x9da08dc5db0475 0x88411c889d0536))))) (q (q (q (q (w 0xa6414b824907aa 0x82400e8417083a 0x924213811b005a 0xb40df801d050a) (w 0x92421383d5008e 0x1f9a00ec22107b6 0x42c0878005009a 0x11e11f8762805b)) (q (w 0x1b2a085c0c1029d 0x132c3f9411b8466 0x13c405241bf8796 0x8263a7802e814b) (w 0x12c467421b8592 0x8ae00e802e8443 0x82211dc5e70591 0x9744524209803a))) (q (q (w 0x24d42de423d86e2 0x956081827a8493 0xb22133c3e111bd 0x9de00e842f04aa) (w 0xba14bc8150a7d 0x1df42cc42c3923a 0x12ac29f813f003a 0x2aa09fc4ed10e6)) (q (w 0xd5c0f881450286 0x165402c83d90b2e 0xbc0c081850b1e 0x99c0da858f0716) (w 0x7447185090b2a 0x1422055c53f112e 0xba0a1c53f11c2 0xe2c01741458712)))) (q (q (q (w 0x164414e814484cf 0xedc0a1855704aa 0x7444b853f0156 0x1662055c8e3027e) (w 0x225c115414387f2 0x26a0a1c1430712 0x40c099839d08b2 0x2ac0a18591019a)) (q (w 0x952055c8e3027e 0x50c2c880ab0c5e 0x4fc00e88970a7e 0x212a055c55711c6) (w 0xf9209fc3b11186 0xea41fa414387ce 0x155c1b9817102ea 0xba0a2c8db0b1a))) (q (q (w 0x40c0a2417591ca 0x5162cb859302ea 0x8fc2bc866304d9 0x10c1bb828504ea) (w 0x119409a888f076a 0x9d6055859311da 0x51413a810302e9 0x2ac471801d112e)) (q (w 0x1b9c0a18597123a 0x5160cf86768287 0x21cc2c783990585 0x50e00e814309da) (w 0x10f42224275918e 0xd3c02c8155015a 0x1660688181030a 0xfe41b1801d02e9))))))))) (q (q (q (q (q (q (q (q (w 0x7413a40ad8b32 0x55644b853f03a2 0x119a056c0ad0b21 0x18bc29f801d085e) (w 0x20fc08180ac82eb 0x225c0aa88e30aae 0x6061cc802e815b 0x2b42768897003a)) (q (w 0x76402c40ad8b1e 0x164443384ed11ae 0x18bc056841b07f2 0x14242ab858f0a7e) (w 0x16640a183b7036a 0x225c0aa835511c6 0x2b61ec814280b3 0x2b40ba405980b2))) (q (q (w 0x4ec056829682ab 0x16600e889700b2 0x14fc1ec86f10b2d 0x2b609d81430a12) (w 0x1eda09fc901027d 0xf1c37741758116 0x840ba86550bfe 0x4fc0818133026a)) (q (w 0x164c2ab814300b2 0x55427680ad0156 0x10a428d405991c6 0x1c9c23f40ab8a32) (w 0x146439b82e501b2 0x1fe401740ad852a 0x2b411c882b0c8e 0x2ac287851b07f2)))) (q (q (q (w 0x14044d082690a26 0x83408d40ab852a 0x6da08dc4d7015b 0x64c12f80ed046a) (w 0x3b614a872b0236 0x2ac07682f70e6d 0x4fe109820d0a1e 0x1baa0a1c2d70fd9)) (q (w 0x1cdc0a1813f0236 0x143c14a80ab01da 0x8a412f87ac8157 0xf6c1ec877481db) (w 0x1fea08dc007000a 0x4fe2f78655004a 0x1fc03d87d30981 0x40419a414387be))) (q (q (w 0x1d741a586da82ab 0x5d602a83d9037e 0x14443588391131d 0x145c1ff81cf01e2) (w 0x1fec260806102ea 0x4fc2898143112a 0xcdc318805502aa 0xffc36a41438a0a)) (q (w 0x5d628883910a2e 0x146a055c3d90155 0x29405585150c0e 0x5d41ec85190d5e) (w 0x141409f85130a22 0x154141823f0c62 0x1284210851a8157 0x13fc35f86ed0a16))))) (q (q (q (q (w 0xa0c078823f0156 0x18cc03f8027121a 0x2ae00280550c62 0x128400e86e50a01) (w 0x4dc2f7813b09fe 0xf1c0e4417580aa 0x31438d87cd01e6 0x40c37c8295029e)) (q (w 0x5d401487f501aa 0xa4376809900aa 0x2ac003800502ea 0x201c28040f380aa) (w 0x146c14a845d0a2a 0x1afc01487f502eb 0x3cc02a800509fe 0x145403585008327))) (q (q (w 0x12843e1851b052a 0x3cc04985130a16 0xaf20dfc0ab0326 0x6fc13f823f0f86) (w 0x24c28584a1080a 0x21c07985130326 0x1ff2055c0550156 0xf416940f380aa)) (q (w 0x154140827f01e6 0x3e4170802c8327 0x3cc16980390ede 0xb6055814300aa) (w 0x43c35f80bf01b9 0xb4141803d01bb 0x1ff4055814300aa 0x13fa016c0ab00aa)))) (q (q (q (w 0x3ce055814302ea 0x564075815f11cd 0x24dc11f801d0942 0x3cc0b7827f0a16) (w 0x2ac0a184ff005a 0x29437a402d80aa 0x23ac3fe40ab803a 0x13fc49b81d30112)) (q (w 0xb2a075c50b0a02 0x3e602c80f38d5e 0x3e41ec84690a2d 0x164288821d01f3) (w 0xcdc053807500f6 0xb4283850b01d6 0x4ec41d826a81d7 0x8741cb836f0c2a))) (q (q (w 0x117427f8511066a 0x5f411f851b027e 0x1a7418a80a700b2 0x1404075808d0d4a) (w 0xb42838505001a 0x209c01e872481d7 0x43e04880a7066a 0xe5c087893702b1)) (q (w 0x130401685070a22 0x43e27f801d01d6 0x130408781550c85 0x46c07940eb81d6) (w 0x3e428540f380b2 0x4fc288821d01e6 0x1d400285070a0a 0x1b9427f40f380b2)))))) (q (q (q (q (q (w 0x74280813b01e6 0xb4053807f10fa 0xe5c0ac40f381d6 0x13fc28d84c90a22) (w 0x1284079802d0a0e 0xc6416c40f9803a 0xfa087c5130a36 0x16201fc1f3034a)) (q (w 0x1c1c1988339109e 0x3342888397021e 0x142c04380050a0e 0xc640ed803e821f) (w 0x43c09b813b0a36 0x11fc07c80930a16 0x21c22e801d0a02 0x1434075801901e6))) (q (q (w 0x128401684bf0a06 0x3ae1cb802e807f 0xba079c0a1007d 0x14441cb80630806) (w 0x145c1ec80aa81f3 0x18c280801d01f2 0x1cf428540ab8a0e 0x144c078885f0666)) (q (w 0x1aa4282827704f6 0x141c2888397058e 0x83c30440f9805a 0x51c11382330a2a) (w 0x19c0f982e30276 0x43e0e681cf03a2 0xccc28383970e79 0xb1c35485110a26)))) (q (q (q (w 0x3c442f850b0206 0xb425080ab09fe 0x130407c80d9021e 0x74051804f0092) (w 0x3cc05584ff0a02 0x294250803f08ba 0x146a07cc02d07b6 0xb1c35480f907ee)) (q (w 0x145c08187e481f3 0x43e20284010a26 0x40c3f289110a35 0x46e087850b02fa) (w 0x145c32a83ff0a25 0x142c08d82b100ce 0x1ac417410f821e 0xcac18e851b0d26))) (q (q (w 0x1f12035c513062e 0x1ac189832f04ba 0x19c0e780f7025a 0x124260817d0556) (w 0x2ac27f8501009e 0xb4250803f01e6 0xe4c136406b81f2 0x6c197411b8482)) (q (w 0xa7c120811b050a 0x141c289806b0a16 0x43c07c80590086 0x3cc25080ab09fe) (w 0xfc024804f0982 0x2e200dc3b7005a 0x19540ad81dd0be2 0x13fc00d810306da))))) (q (q (q (q (w 0x130407984a10156 0xb401f8049009e 0x1ae158817c8037 0x144c03583bb0a15) (w 0x14440818397043a 0x16402185070fca 0x3640af802e80d7 0x43c03585170036)) (q (w 0x140405584ff01f2 0x13c26080f3003a 0xb4250803f0092 0xb62fc802e8037) (w 0x34c494817712cd 0x35c16a403f81ae 0x2ae4ac802c80d7 0x136c2c1885b0b41))) (q (q (w 0x29c31885930086 0xdcc2df80ab07c6 0x7403581630dce 0x15b401f81210232) (w 0x129a01fc5b701ae 0xb5401f80d70ada 0x474494403f81ae 0x1ae0bb813310b2)) (q (w 0x2ae0bb83dd0365 0x5dc05580bf03b9 0x113c02781388157 0x2ac0cc81610382) (w 0x16fa055c643007e 0x13c2f785b7077e 0x190c0a88161089e 0x21bc2d0829f083e)))) (q (q (q (w 0x171c1f185930156 0x66205fc03f07c2 0xfc05f80d39086 0x218c22740ab8156) (w 0x2fe3218161038a 0x172417586730b95 0x6640cd83dd092a 0xf8c2c980ab017e)) (q (w 0x2ae01f83e10b8e 0x544020804f0bdd 0x113c01f83e107ba 0x34a020c64302c2) (w 0xfc020819900d6 0x40c2fc8322807f 0xf8405583dd007e 0x113c16a899c807f))) (q (q (w 0x10601f807900fa 0x64409c8049064d 0x10601f856d0082 0xfc2b6810110d1) (w 0x41c3cf403f8082 0xd2c188404188f6 0xf641e183c10396 0x2ae090838480d7)) (q (w 0x109205fc42b04cd 0x92c47a40d385d6 0x3ce1c3859481b3 0x173207cc3dd09fd) (w 0x43e0d4851707ba 0x40c09a80e30bdd 0x46e0bc80a681c7 0x136209fc5d7057d))))))) (q (q (q (q (q (q (w 0x177401741438292 0x126c1fb8496828f 0x57e0f1801682b7 0x197a0b1c01d005e) (w 0xc0c27c41758096 0xdca0d2c5c70a96 0xa7c38f41b38206 0x39434c8694837f)) (q (w 0x199443e889281cb 0x5a0e5c055026e 0xc9427641cd83c2 0x13f418c841f07c6) (w 0x13bc24f83e109f2 0x138c27080870126 0x96c48141d980c6 0x138c1db865d09de))) (q (q (w 0x12f404084ed00c6 0x78e27086cf09c2 0x29c028828b0e71 0x18c27181e30ede) (w 0x13ac0ec84e109d2 0x53a0ecc15f039a 0x6a0e3c1c70e36 0xcba0f1c1d9039a)) (q (w 0x5b4113c8790462 0x15440680810be6 0xaf2114c2f90fea 0x107c1148631010e) (w 0x53a114c61f047e 0x22dc07483dd01be 0x98409b80f7038a 0x223412b80d7121a)))) (q (q (q (w 0x154049863f0b36 0x8c6318873f0c3e 0x8c435f88890a4d 0x203403186310e7e) (w 0x884113423180aa 0x8c404085f302da 0x15440683630452 0x8842f9416d8fea)) (q (w 0x15440682310b3e 0x17bc06b863e844f 0x5bc2f985270c62 0x20340318227073e) (w 0x8c2f7422780aa 0x5b41148226846b 0x2044aa85f282db 0xb12114c055101a))) (q (q (w 0x264032805b0fb2 0x14cc08f86e70876 0xcac29583e100e2 0x8a43188235065a) (w 0x154406841900c6 0x1d7202dc295051a 0x18c4405808d07c6 0x19602a880d0be6)) (q (w 0x7140a780e9116d 0x243409b86bf01ee 0x20342f9863101ae 0x14ba032c06500aa) (w 0x6440e3411f8486 0x23c08081750e3a 0x47c0bac6430396 0xa5402d8065001a))))) (q (q (q (q (w 0x1540f1806302da 0x16e00b81db03b2 0x47e006805502e9 0x117c29783a30a61) (w 0x18c1428295023e 0x5b600b81e303b2 0x149c41a8737023d 0x1fd411882210102)) (q (w 0x78c031800502da 0x8c20b6c31703b2 0x5b42f98065052a 0x76402a880d03c6) (w 0xa5423e894082db 0x8a41138235051a 0x16c18c816d06c6 0x76402a81e300c6))) (q (q (w 0xa4c41587aa80b7 0x8a4251811f052a 0x18c03e80810be6 0x78c02d8055101a) (w 0xf74093411f83b2 0x19444682950f02 0x8d4049808b08a2 0x47c31884a30c86)) (q (w 0x78c02a806300b6 0xf7417b405b83b2 0x95c45382130e6e 0x194446880b0f02) (w 0xf8c11a80930116 0x19602a8631101a 0x14da023c0470d61 0x194a032c06300ca)))) (q (q (q (w 0xec09285d907c6 0x1543188065000a 0x15440681968077 0x258a01dc03b0102) (w 0xea032c08f0202 0xee0ec81e300b6 0x53a02dc0050b01 0x19cc2c4411f8756)) (q (w 0xf74244858705d6 0x7142c288b70336 0x202c06b813907c2 0xf8c2bc85530116) (w 0x7640f180630a46 0x24120b6c0a70076 0x58405b81758d32 0x13c266808b0323))) (q (q (w 0x18c01d852302da 0x76432181e303b2 0x5b6031803b0a46 0x133403180650a45) (w 0x78c0b6807d00f2 0xbc01dc03b03b2 0xa0c12e828082db 0x71e04b8446832f)) (q (w 0x71a0e5c3e30cb9 0x104c31041c7812a 0x78e1ad83b483b3 0x13c109c07d014d) (w 0x170a113c0930443 0x8941dc423187ba 0xd2447d424385c6 0x1474203854684b7)))))) (q (q (q (q (q (w 0x97e1f0890884bb 0x1862136c3d91211 0x25b213ac49d07f2 0x8442ef4277811e) (w 0x2b611b80ac8517 0x4fa11bc38d04dd 0x1494395413f874e 0x37e29280de84df)) (q (w 0x4aa037c06f0075 0x32c004412b8732 0x32e448803a8013 0x17b214bc0550eb9) (w 0x7ec103429d811e 0x1060068040840f 0x4aa155c01d03dd 0x4406c412b83d2))) (q (q (w 0x7a604b893c81b3 0x8aa14ec0490539 0x40c05c42bf802e 0xb0e48985128173) (w 0xf2a162c1210d25 0x1d7c2a7406b80d6 0x7b42a342c78936 0x104c36982c707f2)) (q (w 0x1c240e882c3083e 0x19a4136825f125a 0x18fc202849c858f 0x101c28f42cb8116) (w 0x10142b442cd8ace 0x25c4ce42cf8ab6 0x12040d4853485a3 0x456043811485a7)))) (q (q (q (w 0xb5600e8409005d 0x196425181db0a6d 0x50e0a5814285af 0xb662c383970b75) (w 0xdda170c3df11fd 0x186a12dc37104b6 0xafa172c091011a 0xbc61fc836312fe)) (q (w 0x15413f88830e09 0x151c178854e85e7 0x29217bc73b05e3 0x61c0c2815302ca) (w 0xcb4121853f00ee 0x27c28e853b0906 0xc240cb8281019a 0x35c2808029024a))) (q (q (w 0xbdc04980550d7e 0x11042f54077802e 0x150c29d807702de 0x14ec220407780aa) (w 0x1ddc08541258a86 0x4943fa8239120a 0x46c38b80f70156 0x14ec09c86bf026e)) (q (w 0x17c39d80550a86 0x1dc17286310c36 0x1fd4060889a8157 0x14ec38b8441120a) (w 0x186c02f89770a86 0x2ac03b82e50c62 0xc4422081928157 0xb942a1853b0e76))))) (q (q (q (q (w 0xb9430d89770156 0x1bb4178407780ee 0x1a7430d8631004e 0x1ca055c07700aa) (w 0x2354038828d0552 0xa435f85430a76 0x1dc18582f30506 0x15404982e50122)) (q (w 0x1cc45d80aa80e7 0x1ce02a85430a76 0x1b9a03bc39502b1 0xe2c2a240ab876e) (w 0xa4449410b8a92 0x1a208dc5ef0116 0x1d5c28d406984e6 0x5661fe854e824b))) (q (q (w 0x5962bb83fd0a41 0x24ca0c2c14b03c5 0x3c4450418787b2 0x65e1a1845a8327) (w 0x16a20efc38b03bd 0xe5c24441e38716 0x9ce00284c68487 0xa3600e88870a91)) (q (w 0x1daa15ec0890579 0xbac39342e5843a 0x12340ce854085e3 0xbde172844285e7) (w 0x40c102820106ed 0x24240ae82c685fb 0x1ff4014827282bb 0xdda139c0550272)))) (q (q (q (w 0xe642f043018672 0x5660ac851c8607 0x5c00e81a1005d 0xc3e2ff86548617) (w 0xafa189c2950e99 0x153a18ec5450732 0x6042a2432387ee 0xa7c14885bc8303)) (q (w 0x12c41f1858f0076 0x25d42da83e10b72 0x21d40af84f30116 0x772192c0630a5a) (w 0x167426d870902ee 0x58405383e1064a 0x159422180b70116 0x13cc321887507c6))) (q (q (w 0x5de031852d02be 0x167432b81150b69 0x89c1f08235014e 0xec20f8177009e) (w 0x57c27983e30b1e 0x45643a80630a5a 0x1da0bbc97f005d 0x147400e854704ba)) (q (w 0x1dc40782c880ef 0x1de30d82690076 0x18c212ec07d0281 0x26630d807d0132) (w 0xbc08584cb00d1 0xec04c816f0dda 0x35c09b801d04d2 0x22fc03b861b00a6)))))))) (q (q (q (q (q (q (w 0x266265893880d3 0xec164801d0301 0x1a404c840904d2 0x14c25d406980ee) (w 0xe64191802e80ef 0xf842a5801d0a8a 0x9a401d80770592 0x5da034c0690c36)) (q (w 0xec03483e11212 0x972034c01d04d2 0x242401640998126 0x9a401d801d07c2) (w 0x60647f820882ef 0x22341b080e70435 0xf8447f801d0076 0x26400283dd04d2))) (q (q (w 0x14c0c082c881cf 0x9a41f0803b01ce 0x1ebc2de40e78132 0x16e42dd81818962) (w 0x7423883990b3a 0x264002800700d2 0xec03b82c907c2 0xf74073820984d2)) (q (w 0xec03b802c81cf 0x9a41f088ff003a 0x7401d81470132 0x9a41f0809911fe) (w 0x82203bc295005b 0xebc130825707ba 0x26400280770efe 0x58a016c02d01ce)))) (q (q (q (w 0x7c35c40778bba 0x2661f08168803f 0x662073c6df0fd9 0xf8449940998132) (w 0xfec24d4147805a 0x17405a4169891a 0x184058405d86ee 0x1740e1872f062a)) (q (w 0x23fc12581470396 0x186202ec3e11212 0x51c22381c387ee 0x18e402e817907c2) (w 0xf8447f890900ba 0x2d404a897280bb 0x112c4b5417986ee 0x5e408180ff0e5e))) (q (q (w 0x23fc125805d0396 0x1761f08909028e 0x17404a81c3038d 0x51c1f088ff0396) (w 0xc1202ec3e11266 0x1a0204ac005009a 0xfa407041478182 0x1142070c1a3034e)) (q (w 0xdca0bcc07900fa 0x6c2f341a3928a 0x70e46881ce834f 0x71e2118499014d) (w 0x71a0e5c2910075 0x71e01d8241043a 0x1274223829f0395 0x1dcc410870707c2))))) (q (q (q (q (w 0x1e401d826905f2 0x196032817900fa 0x183c22381bf0939 0x5460a881610886) (w 0x1a640cc8131014d 0x1c1c0a881cf120a 0x9a417c83e10dce 0x114a098c3e30076)) (q (w 0xf8422388ad07ba 0x76c03281310116 0x118c09b4131802e 0x5c20c81990336) (w 0x4e20a8c04f01ae 0x5c0ed8151038a 0x194098804f01ae 0x194098804f014e))) (q (q (w 0x1c1c0e384b28263 0x9a417c83e10dce 0x12c41f184ab0c86 0xdc25941518076) (w 0x13c1f08235096e 0x12ac0a8808704ee 0xf8c03286430262 0x78400d803b07f6)) (q (w 0xa143964037802e 0x14cc1e786c080cb 0xdc00b85f707c2 0x10641fd840f00c6) (w 0xb5c17c80631282 0x6f201bc017006e 0x5c330849f115a 0x57c11d83e109f2)))) (q (q (q (w 0x3ac2dc4037806e 0x21fa098c933003a 0x26e08181a30136 0x242411541518dce) (w 0x68e2e0838902f3 0x78428b83e301e5 0x1542c283cd0346 0x129a079c54b0086)) (q (w 0x78428b82130ade 0x3cc05341a38a96 0x1954168851710d2 0x15bc2a581a503c2) (w 0x73c1ce8423083e 0xdc2d180630a66 0x12422340f38b9e 0x1bc24b41a5809e))) (q (q (w 0x29c1ee80750b9a 0x5842ca85b9034a 0x78427c851707c6 0x18c299854b02be) (w 0xdc2e7406f81e6 0x14cc079c0930b46 0x1be03781bf80c6 0x1a64096867b0f51)) (q (w 0x73c05b869d0232 0x1c24168817d0eea 0x9a42e780370b46 0x78428b83e30076) (w 0x195403785c70a96 0x18c299815f09f2 0x3ce031853301e6 0x50c0d181c10269)))))) (q (q (q (q (w 0x16bc0b08157034a 0x6fc07980630a66 0x152a037c06f0b8e 0x1be037851703c2) (w 0x1be037815f09f1 0x36449c40f3805e 0x55e00e80f281b3 0x10bc2a5819d021d)) (q (w 0x125c23984f9003a 0x7bc2a5410f8a96 0x3ce48480f282c3 0x1bc0dd80f10d8d) (w 0x253a0d1c10f03ae 0x21c04485a3115e 0xdec2b785af0346 0x173c29984b71266))) (q (q (w 0x2262a5810f00aa 0xba0b0c13b02c1 0x24cc1bd806f0112 0x16140378130805f) (w 0x1fbc383402f805e 0xa4373809b0366 0x23c09c8135088e 0x40c050808b0126)) (q (w 0x1bc0b04089821e 0x95446c85328263 0x67c087806f0ade 0x24cc0a8810e826b) (w 0x586125868e82a3 0x1a8a0cfc0891215 0x1be443b80210566 0x4d42e641a38c82)))) (q (q (w 0x3ce1bd80f2826b 0xcbc17782f507c9 0x43c04d802e834b 0xa640ddc0f30dce) (w 0xc7c184890a837f 0x1d440d2820f041a 0x1b9c0dd802f10ee 0x6fc08780f302fe)) (q (w 0xc44049802e834b 0x1e0c10c83e50546 0x55c47f823902a2 0x1b9c2b785af07ce) (w 0x5460d280f302fe 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,15089733908562725388294),(4,8412526041763293757582),(7,1026919682631073931),(9,1026919682631073939),(11,524351),(13,12215246902),(14,129),(15,114363102060679),(17,56524034363536645691654207),(21,1058470171273437386),(22,113812004331655),(23,16241868914),(24,817073675299505495314382028870),(27,8389353535),(29,639039),(31,1080966727188471920),(32,8929282580404407320715),(35,4340948205279532491391992439955482),(44,14362787926),(45,117661636976779),(46,13893034107),(49,516155),(50,132498466873425),(52,932345737978658880),(53,73450582456313818746601626),(54,1058466323049701515),(55,16241279039),(56,1026937277300465858),(57,120410416209984),(59,131953073274927),(68,1090000314990551154),(74,932347939418136715),(76,56221839838157080735432850),(77,1080993118353318063),(78,4612231017210057261081),(82,16644489273),(84,247605539200129040543652315146),(85,1859699),(86,1053970420540760265),(87,873790146729820294),(88,873792345753075846),(89,873796743799586950),(90,124804368777350),(91,842274297670394003),(92,8670987630975357657242),(93,873793445264703622),(94,873797843311214726),(95,563017031214751806),(101,481935193411149850),(105,544983388365709337),(108,71032804635591001771557038),(109,467997858884264306003884032134),(110,579412160151573115692255363206),(111,1117025214578426056),(112,93547250088515429206717901033897480681768018483028002),(113,1058448728514699406),(114,68915671633577930871070874),(115,5030634339535122963086118865125570),(117,576527829425578046),(118,579422739580835977735416905922),(121,133056611369070),(122,9187568547375361794232),(124,136901680382006),(125,1085496717980590253),(132,8670987639222433071242),(133,16107036736),(134,1053937981860438154),(135,16241770610),(136,1053944579064422538),(138,10067165247),(139,97318457401512),(141,581891969423525055727873900622),(143,1067468022531588264),(146,102266796204086),(147,9150670556726954647752),(148,9150404786065225793584),(149,463901001343385614),(151,8892393607397661745211),(152,1089968425193586748),(154,614091408168181545537955700791),(159,1085489020795371696),(160,113809789468807),(161,8892357563211104788655),(162,544971293200973879),(163,16107610289),(168,1089937637928452151),(170,6899902034916955766923),(171,133049095176302),(172,12483256384),(173,16241352728),(174,128655411290235),(175,516143),(176,8670956121173276352647),(177,8188182575),(178,13087752315),(179,1089971177462849682),(180,14630739992),(182,70376932360270),(183,1058466322915647630),(184,102816753819818),(185,8043298378478862852118),(186,102816753795226),(187,131957100503223),(188,133056611336254),(189,117109666349102),(190,8634062630277010899082),(192,544998783676276801),(193,118211392782471),(194,1121528812326477993),(195,16711630971),(198,842274847426166938),(200,842273747377537171),(201,770174366729855055),(203,616566985757452858600592048322),(207,8929282580403937706098),(208,13825335360),(209,596758131666316321221527339183),(210,1089981618393563191),(211,12214329398),(215,1761465),(216,7158142929604531273862),(217,1062978719843836079),(219,132505044336838),(220,4501523500931586908186),(222,100616991866926),(225,463043378348817685419123589183),(230,516151),(236,553978492321390609),(239,62129856585777),(241,15368855663),(242,9150675030637351862389),(243,8412557571359201657000),(244,8929210537654111821963),(245,4722659249834531618863),(259,2332724718724998253256490438705158),(261,120410886234317),(271,1080980472493310064),(272,100617059254407),(273,8855495607955443761286),(275,986391135013691527),(276,1058459724167897239),(277,8188182590),(278,1117010367815032890),(279,114912791158918),(280,128655142355050),(282,71031291808897980530016319),(283,508950193299922958),(284,1026942225773822146),(286,8707921672962785812686),(289,113257147588632),(290,100058712563728),(292,14630740070),(297,71032730817083462227730600),(300,495447091603677254),(301,1058470170803470504),(303,15704973435),(305,7158178969948368552070),(307,576527830096863294),(309,495439944778072134),(310,16712024187),(311,1085496168627806416),(312,495439394686681102),(313,8634058125026505646250),(314,1053922586415644795),(316,58639802135330033620893830),(317,480377258981920638682880524344),(318,927811900170289199),(325,136905372541104),(326,9150665984949015281712),(329,8892294527661272064134),(331,70730204191756075540758662),(334,1026923531458699403),(339,48384350765126),(341,35738289143856),(346,1089988771796639890),(347,1089990970954113170),(350,4501419935183594283037),(351,8188182592),(352,103366643761299),(353,128655075270710),(354,130307833036989),(355,15704932475),(356,11677450286),(357,8633918484847801712763),(358,128655343706179),(359,128657491779707),(361,1116994966531817529),(362,981886980730650686),(363,12482781245),(364,136353267253359),(365,563013182722416702),(368,14631493755),(370,36574249303445074409611343),(374,576523981604741182),(376,72845455022299458979741721),(377,119852807692343),(379,2961573514087466233984172646129743),(381,576529479162880062),(382,129205704024239),(383,576527829694013502),(384,129207046324394),(385,463924642386993199),(387,4243142982560129671193),(389,13825425472),(391,601709890642776143012215996550),(393,114912857038895),(398,8187805743),(400,517963990832963654),(411,842273196279382070),(412,1859799),(415,1917155),(416,15705161839),(417,1121528813065019599),(424,3837386685927263756335),(431,114363102445719),(432,136355079848104),(435,309521886302103419106020352042),(438,1058449279075868826),(442,1080944184179867759),(461,355820107844632593),(467,16175112368),(491,80273610948675),(506,616567892931504986278508118200),(517,9150242661980829327447),(520,4612231017210392862780),(535,576496490189807633),(537,62126769504303),(539,562985691710423069),(541,8855495625552529318092),(543,963869287847886934),(544,8412710713539755106498),(545,80273610948710),(553,1116972981198831736),(556,2040035),(562,1049438780548047018),(568,1089990965181923390),(579,83019034189894),(583,941312800562167878),(590,1053922586415644778),(595,58639839069354977142194310),(606,824254399454986286),(608,819735405792378934),(610,837749804301860922),(611,8634058125027579117706),(613,1859767),(614,927821796849270862),(615,98967590600828),(616,981864992377716826),(622,810743601982406719),(623,932356185352691847),(635,131953073193023),(703,13825441903),(745,990912328974688403),(746,16107815023),(750,16107552879),(752,4058747620858488348719),(756,129207784546474),(759,1058448728514674830),(760,1859763),(761,7158160955548516860042),(762,914291202797912078),(764,16108044399),(766,102266258858047),(767,8965991420966902775942),(768,968374536943911051),(774,132506990739663),(775,963850593868234838),(778,68723839295536),(780,80273610948732),(783,114363102478511),(792,113811198787734),(797,120409073827982),(799,102814740168794),(801,102816082477195),(802,981903480251351244),(809,117661167575174),(810,1058448728716075162),(816,95661874192430),(819,579421832738865784024302960774),(820,15705260155),(822,131957100232815),(826,4464503913093844484121),(833,846779546565034131),(840,4722929492202801815581),(843,1121521666105114818),(844,102816753819802),(845,4612235524110098907218),(846,120410684416142),(851,8053997654),(853,33247858395380902785064974),(863,8633913992245169733770),(872,8670996655769483075738),(877,120960977617083),(883,1982691),(884,129207784136843),(892,1058448728581857422),(893,1058466322915647686),(895,4501523521823851372599),(899,71032730812578761746538634),(900,120409141239986),(902,986406529451647123),(906,563012083009732682),(908,130303873360014),(909,103915594293390),(910,96218677321870),(912,8633913992245169840270),(913,7157994304219489812526),(916,1085481323139809415),(919,14698438810),(923,132505916866767),(925,1058466323049865370),(932,8633918497494601515146),(934,16106528815),(935,15704383535),(936,1085496717980688557),(937,120960977551507),(940,68723772203067),(941,544999334170386488),(944,120410617757883),(945,4501523517975896342554),(954,599233709255209296722970951818),(955,132506990485703),(957,562999985160208413),(962,544971293200973849),(967,4243215057748501389391),(968,102816485294234),(969,544999334170386520),(971,56219293773093160262164538),(973,576496490122706969),(974,119859250946183),(978,8929066404872709161106),(980,1089970077414260850),(984,1080993118353596618),(987,7158129430352400441490),(995,8855220852088854003768),(997,8634058125027579388042),(1002,119311374606538),(1006,1094495119531794579),(1009,1085496168627699915),(1010,1094477525197996179),(1013,936862535436583047),(1014,74962293200712710368125126),(1018,114363102445743),(1019,12685041836),(1022,819751350858530950),(1023,113261912383542),(1024,68916852324294334302339214),(1025,896312544523829383),(1026,508942495712141337),(1030,13893132463),(1032,128655343706227),(1035,1058470171944542378),(1037,1058470170803527819),(1039,837768498281513083),(1040,100615448510550),(1041,8929210537655118545042),(1043,117659959222411),(1045,1085496166949920910),(1046,98967590600806),(1049,128107467563142),(1050,119311374540934),(1054,102816149790859),(1058,98967590600768),(1065,986399381686542483),(1066,117661569179712),(1072,6862977020473640075402),(1074,842269349196808334),(1076,873798944500670602),(1077,118209245298823),(1079,120409141239978),(1083,1058470170803527855),(1084,14832845001),(1085,72846340763301508094984358),(1089,936862533691826311),(1093,118207835955342),(1098,58639839069350577686372486),(1100,1103511113872875695),(1104,481939042305957930),(1111,71032804604059206437519502),(1112,36573806464468972835561497),(1113,128656685785135),(1115,828762948696924295),(1116,1058463574068936843),(1122,1058470171944280203),(1124,1058466873409659027),(1125,68915671633582329186009230),(1126,1058466322915647623),(1130,1085496717511090311),(1140,563016478237351991),(1144,563012080190840879),(1147,14362820694),(1151,16242131067),(1154,102816418250906),(1155,932341891634348167),(1156,16242262139),(1157,1058448728514723994),(1158,932341341542989959),(1159,11677458456),(1162,131955220668463),(1163,113253993013263),(1164,73148055794938389090459694),(1169,131957099815024),(1170,131956026073200),(1174,15704998011),(1176,581900130890490747562029564038),(1177,16241868923),(1181,810742502201974899),(1187,1053959968669909081),(1188,119853613015067),(1190,7158178974346951868550),(1191,133056611369071),(1192,15704490095),(1195,128655343607866),(1197,136347697217651),(1198,71335294263840300300902575),(1199,136355548954735),(1201,842273747041992855),(1204,932341339932147846),(1205,58639839069354975732777094),(1207,8043618165941666365563),(1210,8670811988390866796691),(1212,136351925100664),(1214,1116995522328051832),(1215,15704383552),(1216,581900129672843494267743715462),(1217,1053922586415644783),(1219,1085468127255675049),(1222,113262180819002)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577808 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x1614197821d091d 0x17a440b823f0d2e 0x8e408188770d4e 0x15bc2d788ff030e) (w 0x43c07986e70b72 0x55c0a885cd034a 0x5461d4846481e7 0x22640b883f50269)) (q (w 0x5440d1814b0f52 0xbc08181b30ea2 0x43c2b785af0b9e 0x253c20a817f0dce) (w 0xe2c2e383970b0a 0x3ce2a585b901e6 0x195209ac2670b8d 0xe0c4c381e70112))) (q (q (w 0x24cc0d981030136 0x1b9c08785af1212 0x55c044c0f30a2e 0x152c0ed84b681e7) (w 0x67c01741578b9e 0x7409883b30706 0x161414a894f021e 0x55c2dc80f3072e)) (q (w 0x1bc00e85b9026a 0x1be1ef802f8112 0xba044c3190579 0x90c24840f387b2) (w 0x24c4298822821f 0x4d614a827e8263 0x7fc10081b70aa5 0x83c11980e682af)))) (q (q (q (w 0xedc1f240e786c2 0x67e1ec88fe82e3 0x68e2d283fb0ba1 0x14620d2c04f12f9) (w 0x114c2a681e10322 0x6460278049034a 0x1c16385ff1211 0x7a43ba41a5801a)) (q (w 0x6ee00e82fe836f 0x16ea0dfc7e5005d 0xbea0e0c5c30722 0xfe424d41c7803a) (w 0x7413e41cb8926 0x786156802e83af 0xba0f4c3e1005d 0xf1401741ef8bfe))) (q (q (w 0x7c600e81f083ff 0x59a0f9c01d03e5 0xa940174167876e 0x836154802e8413) (w 0xada109c3b70569 0xac4017421b876e 0x90e1e4802e8477 0x7b212ac01d0819)) (q (w 0x7434841ed803a 0x97600e82ec84af 0xba0bdc01d02f5 0x743cd42618fba) (w 0x7ae00e81ea84cf 0x3d20f2c3b703c9 0x7421740f5876e 0x9f61db891884ef))))) (q (q (q (q (w 0x5b213fc3b71265 0x74094416d803a 0x9ee00e827a8253 0x3aa148c3b70ee9) (w 0xedc02040eb803a 0xa661db87a48083 0x2422151c3b711fd 0xedc0ad42a5876e)) (q (w 0x1ae035802e82b7 0x11c2154c3b71045 0x1f1a156c01d076e 0xc3c017401d803a) (w 0x5e61db8178805f 0x6da098c3b70261 0x78c10c41b7876e 0x175412d8247043e))) (q (q (w 0xb8411541e38bf2 0x1411287ca843f 0x96c1a0821e84b7 0x6c0e6804f0bde) (w 0x87e435809307c6 0x6c158c1cd0455 0x24c03782a307c6 0x1c6408f42b390d6)) (q (w 0x1be438381b30fea 0x96c1a082b2823f 0x87c01480d5023e 0x21ac04980050672) (w 0x17541154029809e 0xe4c01b822a81ab 0xb2c1588336823f 0x1c1c24e84cd0726)))) (q (q (q (w 0x22c05a809312d2 0x87e1f1808f0052 0x25a426681cd0375 0x7840be41bb8052) (w 0xbf414c802e83c3 0x6ec24e825b8206 0x6ee0bf821f0052 0x2ac2ea80fb0fed)) (q (w 0x73c16086310562 0x3ee0dd807b043e 0x1ec10f86310681 0x6ec0e680fb0456) (w 0x18c41a082b081f7 0x40c10f81bb00f6 0x130207dc06f01f6 0xf8c00d41bb87c6))) (q (q (w 0x25d400d40fb81f6 0xa40dd8015034a 0x242a0ddc0fb043e 0xdb405581b30242) (w 0xa400a81a5005e 0x782090c0fb043e 0x25a412d82e1054a 0x3ec0dd817f0242)) (q (w 0x552014c21f0052 0xa430086430092 0x4143fe4029843e 0x13ba07dc0050092) (w 0x41627e82c9006e 0x48603187970075 0x5b20aac37904a9 0x6c27041a584d2)))))) (q (q (q (q (q (w 0x6ee33681788037 0x9da0f0c1a904ed 0xa8c0b1421f833a 0x9561c4822a82c7) (w 0x1d8c24e82410999 0xa94043808b0c7e 0x23404884c48483 0xb5c3ac854e84b7)) (q (w 0x78c306857c84ef 0x85c1088345072e 0x20b42b08349068e 0x78e06480c3018e) (w 0x85e49d82118456 0xac606380c30192 0x30c064821701e5 0x7342874217818e))) (q (q (w 0x85e1ee82170567 0x45e0618117074d 0x10ec16483510af9 0xfe42cd85ab0366) (w 0xd5c115881f07f6 0xac4037882d00b2 0xd2410a834502fe 0x30c26782170b62)) (q (w 0x78c1ce80c9018e 0xba4070875a842b 0x20b421f879305ce 0xf8c422893b03ca) (w 0x78c10a850f03d2 0x16c42af84d3067a 0x31c06184cf042e 0x6cc08b40e18192)))) (q (q (q (w 0x207c1fc85ab06e6 0x30c2678349068a 0x3842d680c9018e 0x77425340e18422) (w 0x166c04984dd044e 0x18c01b82b30a56 0x30c06484cf01c2 0x147201bc561018e)) (q (w 0x1672061c27705ae 0x2412063c5a10716 0x241c35f814702ce 0x21441388af004a) (w 0x1541018295013e 0xdc03082df0436 0x3860f6810a8193 0x29407081f10519))) (q (q (w 0x4ec08180f30186 0x9c4838139098e 0x8340428827004a 0xec02a80c90412) (w 0xa54142806104d2 0x9601b820300e2 0x3cc052801d0519 0xb2418982850bba)) (q (w 0xa5401282690076 0x22bc16f821a803b 0x28c00e820300c2 0xa540dd8037013e) (w 0x74134803b004a 0x960308084803b 0x7c01282dd06bd 0x84c0f4401d803a))))) (q (q (q (q (w 0x18419782bb004b 0x92042c01d0102 0x20403080850572 0x1740d24025803a) (w 0x7a4457821a810b 0x27c0bb80370406 0x20401282950146 0x8aa00ec061003a)) (q (w 0x574496402584fe 0x20601b821880c3 0x1c204fc0370da1 0xdc34b4071806e) (w 0x4e01b80128147 0x2002007c037001d 0xdc22040c9806e 0x45e01b81e681c3))) (q (q (w 0x8e20bbc0371195 0xdc00441a5806e 0x6ce01b829c8013 0x65a072c03701c9) (w 0xdc0a14197806e 0x6ee01b88ae8287 0x39a06cc03701b1 0x7f434d4037806e)) (q (w 0x1bfa073c3f703f6 0x78e0fd81fd0806 0x39e2b880e70ae9 0x3cc2b880d30909) (w 0x78c037855503ee 0x14e40fa827a83c7 0x78e0f1851f0206 0x7dc0f1830309cd)))) (q (q (q (w 0x12120f1c56303fa 0x78e0f18539033a 0x37a0f2c5e109cd 0x7340f141e78eee) (w 0x9ac032836483c7 0x7f40fc81f7069a 0x90c0be40658722 0x15640a1883d0126)) (q (w 0xb1c152840502ba 0x158c1348065059a 0x15d2032c1e30ace 0x5760f1856707f2) (w 0x5240a5816b0025 0x243409980a907ae 0xd9406680cf0226 0x5741b580f106a6))) (q (q (w 0x7e40fb81b5012a 0x5fc000855d03fa 0x158c0f185670722 0x603285510246) (w 0xe4400082cd02d9 0x1942b181e30ace 0x78c2b3839103ca 0x60fe81f70ac6)) (q (w 0x7e438a81e30acd 0x15d4000856b03fa 0x40f485028003 0x1941ee80e680cb) (w 0x14c2000c0010a06 0xac4664065807e 0xa62015c43b0496 0x153a054c2a50206))))))) (q (q (q (q (q (q (w 0xb8a066c47703b2 0x50c09f83b5045e 0x2ac1b9809b02a2 0x17c00385d3055e) (w 0x9fc32a80a90f22 0x92c1f183f70aee 0x33202fc2a50546 0x107c02f82c907ee)) (q (w 0xa8c13f809303a2 0xc04151827f10de 0x1aac23b405f854a 0xb24078841b0a9e) (w 0xfdc13f805f0206 0x1862054c41f054a 0x2a203dc07f00f6 0x24c03d80a70086))) (q (q (w 0xa8c13f805f020e 0x2202fc3f7054a 0x40c07188650f22 0x1de091807680f7) (w 0x196031806509ed 0x3e203fc09d0a69 0x32a054c1cd00c6 0x30c20840cb853e)) (q (w 0x18c01882590a6e 0xc61b1803b0846 0xc41438289040d 0x130c01d8003089a) (w 0x600080630a52 0x30c001c3170821 0x8fc18680318a6e 0xa6c000804504e2)))) (q (q (q (w 0x18c293803b0846 0xf7429a82a70542 0x96c00c80d70e42 0x149c0e684ff014e) (w 0x121c00b85fd00c6 0x117c01d852d043a 0x18c018400180c6 0x642fa87528033)) (q (w 0x12426280a90a6a 0x108c0008043009e 0x14b410e80170bfa 0x48403185270076) (w 0x18c1f184fe8003 0x18c1164019839a 0x6447b800107ba 0x7a403181cd09fe))) (q (q (w 0x60e6806309fe 0x198400140198c76 0x5c0af86db09fa 0x5ec10981050002) (w 0x7a41ee84fb07c6 0x6dc31d400382be 0x401d82690126 0x22c02b80a68063)) (q (w 0xc003800d00f2 0xe000803b04d2 0x102c018878f09a1 0x7a401d80a11302) (w 0x110c1f1860f0996 0x405b864307ba 0x662018c003009e 0xc0008139038a))))) (q (q (q (q (w 0xc40118031014e 0x5ca011c0030002 0x404410840b0522 0xec134865512c6) (w 0x400180b707c6 0xf740f4807d00ea 0x1e3a018c023032a 0x18fc41084430816)) (q (w 0x7a41ee8031011e 0xc05b802300fa 0x902001c0010076 0xec000808f04d2) (w 0x6bc4a382308047 0x21c06583210006 0x23c0558707043a 0xec13480010126))) (q (q (w 0x13c09d81368063 0x76c2d3404581ae 0x66c00b804503e6 0x8c01884ad0006) (w 0x23c13480ab0e0e 0x7a401d80010126 0x57c17581bc802f 0x13bc0f4878f121e)) (q (w 0x24c0af803b002e 0x1f408a40178002 0x22c04784428047 0x5e00b80230002) (w 0xccc01d81930271 0x8d40f485910b1e 0x20842c5804f01ae 0x22c00b84ed0c1e)))) (q (q (q (w 0x40af808f0126 0x88400bc003035e 0xc600b80a68047 0xc403c818b04f1) (w 0x8c2ab80170002 0xc0d7815f09da 0x155c4a681748063 0x8c00b80310092)) (q (w 0x6bc000815f09da 0x228426840318006 0x110c101833302fa 0xec13480b1093a) (w 0xea022c0f1002e 0x8dc01d40639142 0x28643d800080eb 0x19403a82e508dd))) (q (q (w 0xc401d821d0142 0x3bc1ee81910086 0x5c00086990026 0x11403c81150006) (w 0x40407b8023025a 0x4e0f480010206 0x5c00186990001 0xc000801302ee)) (q (w 0x7a400c827c8027 0x57c018803b04d2 0xbac279821d090e 0x57c48780310076) (w 0x6ac00740198026 0x3f400c84fb035a 0x4c001800102be 0x3c25e80a6801f)))))) (q (q (q (q (q (w 0x3e009801702be 0x6b427d809d09f9 0x243c0cd80ff09ba 0x57c00081e90006) (w 0x6dc27740198062 0xccc08c80630d06 0x6bc13484f5021a 0xd40f480f10006)) (q (w 0x4009815f001e 0x13cc00c803b002e 0x434c801302be 0x5c0c680170006) (w 0x2007c0030002 0x8c0e14013839e 0xc007818f0312 0x39200cc0170002))) (q (q (w 0x4c08287090232 0x5c00781890032 0x69c000815f0006 0xe0758001839a) (w 0x61c007c0010455 0x5e00081c68027 0x3a00cc0010559 0x406a40238732)) (q (w 0xd62fc800e8063 0x22c201dc77b0b95 0x40a240438002 0x18e00081f0808b) (w 0xb6a032c0010555 0x421b40758002 0x286000825c813b 0x19d2054c0010591)))) (q (q (q (w 0x409440b78002 0x2fe00080be8197 0xb52066c0010f09 0x40bc40cf8002) (w 0x39600082f081ab 0x92073c00103ad 0x412a40258002 0x3ae1c583668003)) (q (w 0x3a077c11b00f5 0x3415440f78e9e 0x3e60f483e3049a 0x3e607c83e300b5) (w 0x13400280390ff9 0x93400880c901f2 0x934064404d809a 0x22e2064c04b0022))) (q (q (w 0xcc01c824d0602 0x204400740338192 0xe4037805a8073 0xcc3a780c9012e) (w 0x24c2019c04d0152 0xcc05a80331192 0x4ec03140398ea6 0x16e0d080ce809b)) (q (w 0x22031c8b3001d 0x25e09b809901d2 0x218404b8147026d 0x35c02785ef000a) (w 0xeac11e4097800e 0x18542bf4099852a 0x16c00780c9931a 0x7a409b813b0546))))) (q (q (q (q (w 0x16e06b804f0bde 0x4d4394836f01bd 0x4dc055809900b6 0x4e404b81e907ba) (w 0x68202dc04f01ae 0x235413f800f0192 0x17bc04b81e900b6 0x35c02781370276)) (q (w 0xf74169807e80b7 0x1fe47b84810a6e 0x35c027804d026d 0x126c0d485d0812f) (w 0x1fc04b83dd0c2a 0x4dc09d805b0106 0x16e06b804f0bde 0x3c02d80690341))) (q (q (w 0x17bc13f8007000a 0x16e0f480d7009e 0x15b2034c1090221 0x1fe1c4839302ae) (w 0x1862041c3f7001d 0x80c3b084d1002e 0x2c410080690732 0x5e0548443016a)) (q (w 0x1a60588165001d 0xb1c16781c50629 0x80c03482fd001e 0x1a600b80b10402) (w 0x1a41ba81570161 0x25e221800300d3 0x25c4b782fd059d 0x25a04cc0b1002e)))) (q (q (q (w 0x1cba064c0b102ca 0xbf404b82c7038a 0x26400b80b10192 0x25e1a0800e802f) (w 0x3a02fc05f01cd 0x24b400740998cd2 0x33e0a480a88193 0x2a206fc8650151)) (q (w 0x1ec05440e381c6 0x15141fd800280f7 0xe2a0853d0a9e 0x2a2074c1850151) (w 0x5c1bb40f990ee 0x145200bc0150402 0x4ba000c5130002 0x3f61e781d502aa))) (q (q (w 0x2069c0d30905 0x257c0074001925a 0x41e0ef8064820b 0x11da084c10b001d) (w 0x49c09a41118736 0x12a2089c2951056 0xec25a4115872e 0xa0c40187fc8077)) (q (w 0x46e01185108233 0x8140058011002d 0x4864968034802f 0x3404882510551) (w 0x10ec132861e801b 0x24612580d906e2 0x1a2093c61f0151 0x36440b8161011a)))))))) (q (q (q (q (q (q (q (w 0x1a61348033013e 0x6e204fc1150961 0xd6413741159292 0xa541a18197065e) (w 0x40e08180a88253 0x2a206bc0d70151 0x13c054405380a6 0x15e0918056809f)) (q (w 0x2a2097c1330151 0x48c0864133826e 0x4de091814c821b 0x2a209cc1390151) (w 0x12405441018202 0x15602a80a88093 0x19b2096c12d0151 0x1c6c054413f8246))) (q (q (w 0x51638e80a88287 0x2a20a3c7cb0151 0x1edc0544149901a 0x53638380a88297) (w 0x2a20a8c8950151 0x17cc05441558c62 0x57e45b80a882bb 0x2a20b0c4df0151)) (q (w 0x220c05441658fea 0x5b614980a882d7 0x2a20b9c2970151 0x48c06c417592ba) (w 0x5de4c380a881b3 0x36a0bcc4a70151 0x231405440db8246 0x48e091874882f7)))) (q (q (q (w 0x2a2004c0090151 0x1954054418586da 0x2e605c80a88313 0x2a20c5c1b30151) (w 0x1be4054403f807e 0x63e11480a8831b 0x2a2039c0730151 0x9cc05440ef81de)) (q (w 0xbe01780a88323 0x2a204ac0950151 0x242c054409b8136 0x65613180a88327) (w 0x2a207dc0fb0151 0xa4054419992d2 0x37606e80a88053 0x2a202dc05b0151))) (q (q (w 0x12c45c40a98232 0x49408d801a8097 0x11616b80448233 0x42a069c85501a5) (w 0xde40f3410b808a 0x5942a084a504ae 0x153c0d0829500e6 0x3c08580450a3a)) (q (w 0x151447485bc80e7 0x3c03983990a5a 0x1cc022815880e7 0x1144bc8105008b) (w 0x169404484b880e7 0x154093816f047e 0x174400782d9052a 0x8c03980450a6a))))) (q (q (q (q (w 0x1144bc80450b76 0x1140c38108808b 0x4e009804480e7 0xc1a044c0f30089) (w 0x2fc29b4105833a 0x14c42968045030e 0xac3d88038817f 0x41c01d402b8496)) (q (w 0x24400780c70186 0x1cc02280ab030e 0x61c01880bf02a6 0xeca018c089008a) (w 0xe04147824702ea 0xdc41d581608073 0x92c034816f02da 0x94c145403b80aa))) (q (q (w 0x9a40ab80e9032e 0x1e740a04069852a 0xf6c3294073803e 0x1a40b2887900e6) (w 0x28c39b82950156 0x11413481570072 0xc602280f30062 0x147429b839900e9)) (q (w 0xe6408a40398a5a 0x3640618039001e 0x11401881870156 0xc2a018c04501e6) (w 0xe60188045030e 0xf6c02c8105021d 0x5fc01c8013131a 0x1140798031008a)))) (q (q (q (w 0xc604681548027 0x15a201cc0130241 0x4c064404580fe 0x254447481c080d3) (w 0x1d6009895712fe 0x644039803d01b9 0x1d40948055024e 0xa543a7804502fe)) (q (w 0xe400980690682 0xe610683108027 0x1c8a01ec0130035 0x154019815d0062) (w 0x21401e40318292 0xf8c02388f6808b 0xc402e8045018e 0x554043805500b6))) (q (q (w 0xf40f4803d031e 0x600980010063 0x402e80310069 0xc633384c68003) (w 0x191201dc03b0001 0xf8c41a8653041e 0x16c09a8165048e 0xf4000803b052a)) (q (w 0x408980550156 0x7a401e83dd00aa 0x23c428d4001807a 0x4c28084ff0a2a) (w 0x17403b403b8002 0x46a01dc0010076 0x49201ec0010026 0x201ec03d0026)))))) (q (q (q (q (q (w 0x11601e805d063a 0x16f2023c0850079 0x16ec14a81e901fa 0x402383990a5a) (w 0x11401e805d0076 0x41ee803c8003 0xee09e845c8003 0xf7400080130ffd)) (q (w 0x11600081a0807b 0x27c08781d30199 0x940228001131a 0x6012800105b2) (w 0x6000803d0049 0x7a2009c0130231 0x2d2000c0130002 0x2a413080f900a6))) (q (q (w 0x408180950496 0x92c07c80ab03d2 0x3fc00040138002 0xf60818000804b) (w 0x2022c1ef0001 0x23c00040478126 0x1a60e2800080bb 0x2039c08b0001)) (q (w 0x73c00040758392 0x216080800080ff 0x2043c2610001 0x5340004089837e) (w 0x23606f80008117 0x2047c6990001 0x45c000409182a2 0x1b603680008127)))) (q (q (q (w 0x204fc1790001 0x25ac00040a381b6 0x2fe4be80008153 0x2061c9050001) (w 0x206c00040c78246 0x3360c280008193 0x206cc1890001 0x2e400040db8db6)) (q (w 0x3760c580008173 0x201fc03f0001 0x10400040df81c6 0x38e3b080008083) (w 0x2074c18d0001 0x1ac00040f98532 0x3be077800080d7 0x2017c02f0001))) (q (q (w 0x26c0004095812a 0x3f60c980008137 0x2016c02d0001 0x4c400040ff8f22) (w 0x40e0ca80008203 0x2014c0290001 0x1c340004105929a 0x603d8000820f)) (q (w 0x2604681450011 0x40c022823b00d5 0x1ee12f803480d7 0x22032c1db00c9) (w 0x3fc03f80b300a6 0x1ba404540098112 0x22e01481708113 0x3ec017804f0001))))) (q (q (q (q (w 0x90c06e817c81ff 0x18602382c700c2 0x36402780490209 0x9c01840498002) (w 0x2540aa8001028e 0x202013c02900aa 0xe2038c0710fd6 0x14c03840398636)) (q (w 0xcfc037806b0416 0xe401980130012 0x1b40ff817a8013 0x4bc08e80fc8027) (w 0x334009802f0042 0x167a000c03d0002 0xa8c2ce85a701d6 0x19428d40138b42))) (q (q (w 0x9ba010c5010942 0x1f8a017c0ed015a 0xbc39b87d507e6 0xbdc266402f852a) (w 0x404b4039893a 0x18404580470012 0x11c04580010012 0x26c2f880748003)) (q (w 0x59414a814f0286 0xf407780df01d2 0xd2004c05504d2 0x64403482c70226) (w 0x15404a80270012 0x99c08740358002 0x99c00140538342 0x4ec029800f02d2)))) (q (q (q (w 0x6c07f80730296 0xd4000808b007a 0xd0400080988007 0x1532000c0350006) (w 0x2e407e400381a6 0x22200dc00108b2 0x116400d80470012 0x3d2004c00101f6)) (q (w 0x8cc04881dd011e 0x3840d2816502d6 0x3cc00e808d01b6 0x402a802702aa) (w 0x41368009012e 0x284009401b8012 0x3cc078802f0bf2 0x2402380290322))) (q (q (w 0x272009c01b0002 0x762d384ad05e6 0x11c0cf8013012d 0x600080090036) (w 0x14f42a0811f0a9d 0x4b41d940098a8e 0x1fc1058113058a 0xcc04f810507c6)) (q (w 0x4e14a8001005a 0xed200dc3e30001 0x6c0188833025a 0x1fb4000802d010a) (w 0x24c03f401b852a 0x5dc01b83b5019e 0xa5400080130036 0x6e06b80ae8027))))))) (q (q (q (q (q (q (w 0x9e000804900f5 0x66c099804d0011 0x97c0af804f005a 0x11c01e80690206) (w 0x9c02e80730036 0x66404440098002 0x1cc02e804700b6 0xa40168172805f)) (q (w 0x183a018c05d008e 0x1cc02e80bf0072 0xd40278138806b 0xa4055802f0062) (w 0x6c00481e9007e 0x4013805d00e6 0x2400980968013 0x26000804904be))) (q (q (w 0xbc1518031012d 0x7a40558009008e 0x600083dd0002 0xa8c12583db0551) (w 0xa9403180008013 0x6e12780c88027 0x3e2013c0a30185 0x15c0d840298162)) (q (w 0x314086402f8002 0xc606380f902ce 0x402b888b0051 0x10401440358082) (w 0x7600e850a8053 0xde15180e70001 0x92c0834039808e 0xd61f18034807b)))) (q (q (q (w 0x162201fc0570d39 0x2454041854f0222 0xdbc06081370766 0x30c19580f1004a) (w 0x38c06d802f00fe 0x340008029007e 0x15c0534025806a 0x94082807f10d2)) (q (w 0xdc0008035001a 0x414058807e801b 0xbe01e8018804b 0x16ec2a281810b39) (w 0xf41ed802f0732 0x20cc07a402f8002 0x30c0b886fb011e 0x2324033810101c2))) (q (q (w 0x64014873b0496 0x660068029005e 0x1514236821f0921 0xe64014c0010a22) (w 0x6a00cc0010032 0x1e4013401b8156 0x6c08280a9004a 0x36000800d0032)) (q (w 0x3406a40138026 0x11bc10f85128033 0x641ca85470926 0x39200dc00d0002) (w 0x16442e18025852a 0xe5409f85470926 0x6c1f183dd0032 0x36000800d0026))))) (q (q (q (q (w 0x34000818300bd 0x146c10f84768027 0x6607383f702b6 0x140448b812b0a89) (w 0x3e407880010032 0x1da00cc00d000e 0x504004801f052a 0x3400380010032)) (q (w 0x1c00280010062 0x4c0b84005801a 0x78423b4005800a 0xfdc4ad815b0a9e) (w 0xf7403e814101ce 0x16000800d000a 0x2c405e81dd00e9 0x1cc02e80b30176))) (q (q (w 0xe40024007800a 0x3602381628013 0x1522009c0cb057d 0x4e009838f0196) (w 0x1502006c13f0019 0xa41cc80a1003a 0x14023800107ba 0x11c15180128033)) (q (w 0x4111802d0e9a 0x24002807300ba 0x14000800d0032 0x8940168170800b) (w 0x6400380510502 0x160048005052a 0x3ca003c0510225 0x140f44009800a)))) (q (q (q (w 0x4e002806e801b 0x6628d809d0941 0x14037800300b1 0x140f480090a02) (w 0x11d412280b68007 0x6e0658001027a 0x11540ed813d03d5 0x16400d849b08f2)) (q (w 0xc002800100de 0x29400c8009014a 0xe00680030012 0x6ec04380510169) (w 0x11c019824b0056 0x2014491400d800a 0x16200cc2c30396 0x1534241806f016e))) (q (q (w 0x14042a280d10012 0x6e000800503d2 0x3403b84331249 0x7a400480a50002) (w 0x3600d80050006 0x14405a80b1102d 0x11c12581bb010e 0x10c0d1401d800a)) (q (w 0x12c00e824902d2 0x24000801300b2 0x76002800303d2 0x7e00080230b75) (w 0x4c02c80250019 0x2400d801d003e 0x36002800303d2 0x7400680230921)))))) (q (q (w 0xec010400d8002 0x140f48001001a 0x1c00c400d8036 0x19a41638033008a) (w 0xc0f480090002 0xe006801b000a 0x4001800d01ed 0x2001c00b0003)) (q (w 0x5400040058022 0x600b8000800f 0x14003800304ea 0xc0028983001e) (w 0x70002 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1.H4 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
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
  intro h79 h80 h95 h112 h115 h123 h125 h126 h128 h143
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u78 := (R u112 (R u80 (R u79 Z807 79) 80) 112)
  have u76 := (R u112 (R u80 (R u79 Z810 79) 80) 112)
  have u72 := (R u112 (R u80 (R u79 Z812 79) 80) 112)
  have u96 := (R u112 (R u80 (R u79 Z813 79) 80) 112)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u59 := (R u123 Z3018 123)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u210 := (R u143 Z3463 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3885 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2577808 := ⟨⟨⟨⟨⟨(R u1 Z14 1),(R u98 (R u65 Z1692 65) 98),(R u63 Z3136 63),(R u1 Z14 1)⟩,⟨(R u79 Z557 79),(R (R Z2009 u111 111) u119 119),(R Z3924 u76 76),(R u79 Z557 79)⟩,⟨Z1063,(R Z2301 u173 173),(R Z4035 u96 96),Z1063⟩,⟨(R (R Z1363 u59 59) u155 155),Z2782,Z4109,(R (R Z1363 u59 59) u155 155)⟩⟩,⟨⟨(R u65 Z126 65),Z1779,(R u63 Z3244 63),(R u65 Z126 65)⟩,⟨(R u80 (R u79 Z752 79) 80),Z2080,(R Z3944 u78 78),(R u80 (R u79 Z752 79) 80)⟩,⟨(R u82 Z1120 82),(R u63 Z2394 63),Z4052,(R u82 Z1120 82)⟩,⟨Z1404,(R Z2881 u184 184),Z4129,Z1404⟩⟩,⟨⟨Z261,Z1866,Z3496,Z261⟩,⟨(R u82 Z907 82),(R u98 Z2157 98),Z3984,(R u82 Z907 82)⟩,⟨Z1192,(R u34 (R u18 Z2560 18) 34),(R Z4069 u96 96),Z1192⟩,⟨Z1478,(R u123 Z2941 123),Z4159,Z1478⟩⟩,⟨⟨(R u65 Z447 65),(R u98 Z1937 98),(R (R Z3903 u72 72) u96 96),(R u65 Z447 65)⟩,⟨(R u18 Z981 18),(R u123 Z2216 123),Z4017,(R u18 Z981 18)⟩,⟨Z1273,(R Z2697 u115 115),Z4090,Z1273⟩,⟨(R u63 Z1560 63),(R u127 (R u123 Z3057 123) 127),(R u63 Z1560 63),(R u63 Z1560 63)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u98 Z1730 98),(R u63 Z3140 63),(R u65 Z26 65)⟩,⟨Z628,Z2018,(R Z3928 u76 76),Z628⟩,⟨Z1070,Z2311,Z4039,Z1070⟩,⟨Z1369,(R u63 Z2808 63),(R Z4113 u126 126),Z1369⟩⟩,⟨⟨(R u65 Z130 65),(R Z1796 u115 115),(R u63 Z3265 63),(R u65 Z130 65)⟩,⟨(R u18 (R u1 Z836 1) 18),Z2096,(R Z3949 u78 78),(R u18 (R u1 Z836 1) 18)⟩,⟨(R Z1154 u151 151),(R u112 (R u80 Z2474 80) 112),Z4057,(R Z1154 u151 151)⟩,⟨Z1413,Z2898,(R Z4142 u115 115),Z1413⟩⟩,⟨⟨(R u79 Z340 79),Z1886,Z3632,(R u79 Z340 79)⟩,⟨(R u82 Z914 82),Z2172,Z3991,(R u82 Z914 82)⟩,⟨Z1212,(R u98 (R u82 Z2586 82) 98),(R Z4075 u96 96),Z1212⟩,⟨(R (R Z1495 u95 95) u125 125),(R u123 Z2954 123),Z4163,(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨Z455,Z1958,(R Z3908 u72 72),Z455⟩,⟨(R u82 Z1007 82),Z2231,Z4021,(R u82 Z1007 82)⟩,⟨Z1286,(R Z2724 u181 181),Z4094,Z1286⟩,⟨(R u63 Z1571 63),Z3091,(R u63 Z1571 63),(R u63 Z1571 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u98 Z1737 98),(R Z3201 u190 190),(R u65 Z30 65)⟩,⟨(R u79 Z659 79),(R u112 Z2042 112),(R (R Z3934 u76 76) u115 115),(R u79 Z659 79)⟩,⟨Z1075,(R (R Z2325 u111 111) u125 125),(R Z4044 u115 115),Z1075⟩,⟨Z1381,(R u63 Z2817 63),Z4119,Z1381⟩⟩,⟨⟨(R u1 Z207 1),(R u98 Z1827 98),(R u63 Z3271 63),(R u1 Z207 1)⟩,⟨(R u82 (R u65 Z862 65) 82),Z2109,(R (R Z3955 u78 78) u115 115),(R u82 (R u65 Z862 65) 82)⟩,⟨Z1167,Z2488,Z4061,Z1167⟩,⟨(R (R Z1445 u76 76) u96 96),(R (R Z2907 u119 119) u128 128),Z4150,(R (R Z1445 u76 76) u96 96)⟩⟩,⟨⟨(R u79 Z344 79),Z1898,Z3823,(R u79 Z344 79)⟩,⟨Z935,(R (R Z2196 u59 59) u171 171),Z3998,Z935⟩,⟨Z1235,(R (R Z2619 u59 59) u179 179),Z4079,Z1235⟩,⟨Z1500,Z3007,(R Z4167 u126 126),Z1500⟩⟩,⟨⟨(R (R (R Z506 u66 66) u76 76) u78 78),(R Z1984 u167 167),(R Z3914 u72 72),(R (R (R Z506 u66 66) u76 76) u78 78)⟩,⟨Z1023,(R u112 Z2255 112),Z4027,Z1023⟩,⟨(R u82 Z1316 82),(R (R Z2747 u119 119) u125 125),Z4099,(R u82 Z1316 82)⟩,⟨(R (R Z1631 u16 16) u160 160),(R (R Z3096 u59 59) u188 188),(R (R Z1631 u16 16) u160 160),(R (R Z1631 u16 16) u160 160)⟩⟩⟩,⟨⟨⟨Z88,(R u98 (R Z1745 u66 66) 98),(R u63 Z3236 63),Z88⟩,⟨(R Z669 u78 78),(R u112 Z2054 112),(R Z3938 u76 76),(R Z669 u78 78)⟩,⟨(R u82 Z1107 82),Z2339,Z4048,(R u82 Z1107 82)⟩,⟨(R Z1388 u95 95),(R u63 Z2824 63),(R Z4123 u126 126),(R Z1388 u95 95)⟩⟩,⟨⟨(R u65 Z237 65),(R u98 Z1838 98),Z3327,(R u65 Z237 65)⟩,⟨(R u82 Z901 82),(R u98 Z2145 98),(R Z3959 u78 78),(R u82 Z901 82)⟩,⟨(R (R Z1181 u95 95) u119 119),(R Z2538 u115 115),(R Z4065 u96 96),(R (R Z1181 u95 95) u119 119)⟩,⟨(R Z1470 u157 157),Z2919,(R Z4155 u115 115),(R Z1470 u157 157)⟩⟩,⟨⟨(R u1 Z420 1),(R u34 Z1910 34),(R Z3899 u72 72),(R u1 Z420 1)⟩,⟨Z964,(R u123 Z2206 123),Z4010,Z964⟩,⟨Z1264,Z2690,Z4083,Z1264⟩,⟨Z1513,(R u127 (R u123 Z3045 123) 127),Z1513,Z1513⟩⟩,⟨⟨(R u79 Z550 79),Z1997,(R (R Z3918 u76 76) u78 78),(R u79 Z550 79)⟩,⟨Z1052,Z2276,Z4031,Z1052⟩,⟨(R u82 Z1328 82),Z2753,Z4103,(R u82 Z1328 82)⟩,⟨(R u34 (R u1 Z1666 1) 34),(R u63 Z3126 63),(R u34 (R u1 Z1666 1) 34),(R u34 (R u1 Z1666 1) 34)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u98 (R u65 Z1694 65) 98),(R u63 Z3137 63),(R (R u1 Z18 1) u2 2)⟩,⟨Z558,(R (R Z2010 u111 111) u119 119),(R (R Z3925 u76 76) u96 96),Z558⟩,⟨Z1064,(R Z2302 u173 173),Z4036,Z1064⟩,⟨(R (R Z1364 u59 59) u155 155),Z2783,Z4110,(R (R Z1364 u59 59) u155 155)⟩⟩,⟨⟨(R u65 Z127 65),Z1781,(R u63 Z3245 63),(R u65 Z127 65)⟩,⟨(R u80 (R u79 Z755 79) 80),Z2091,(R Z3945 u78 78),(R u80 (R u79 Z755 79) 80)⟩,⟨Z1129,(R u63 Z2396 63),Z4053,Z1129⟩,⟨Z1407,(R Z2883 u184 184),Z4130,Z1407⟩⟩,⟨⟨Z300,Z1877,Z3517,Z300⟩,⟨(R u82 Z909 82),(R u98 Z2160 98),Z3985,(R u82 Z909 82)⟩,⟨Z1197,(R u34 (R u18 Z2561 18) 34),(R Z4072 u96 96),Z1197⟩,⟨Z1481,(R u123 Z2942 123),Z4160,Z1481⟩⟩,⟨⟨(R u65 Z449 65),(R u98 Z1942 98),(R Z3905 u72 72),(R u65 Z449 65)⟩,⟨(R u82 Z997 82),(R Z2218 u111 111),Z4018,(R u82 Z997 82)⟩,⟨Z1274,Z2700,(R Z4091 u115 115),Z1274⟩,⟨(R u63 Z1562 63),(R u127 (R u123 Z3063 123) 127),(R u63 Z1562 63),(R u63 Z1562 63)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u98 Z1731 98),(R Z3198 u190 190),(R u65 Z27 65)⟩,⟨(R u79 Z656 79),Z2021,(R Z3929 u76 76),(R u79 Z656 79)⟩,⟨Z1071,Z2320,Z4040,Z1071⟩,⟨Z1370,(R u63 Z2811 63),Z4114,Z1370⟩⟩,⟨⟨Z139,(R Z1798 u115 115),(R u63 Z3266 63),Z139⟩,⟨(R u18 (R u1 Z838 1) 18),Z2097,(R Z3950 u78 78),(R u18 (R u1 Z838 1) 18)⟩,⟨(R Z1155 u151 151),(R u112 (R u80 Z2476 80) 112),Z4058,(R Z1155 u151 151)⟩,⟨Z1424,Z2901,Z4144,Z1424⟩⟩,⟨⟨(R u79 Z341 79),Z1892,Z3641,(R u79 Z341 79)⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R Z2191 u59 59) u171 171),Z3992,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1215,(R u98 (R u82 Z2587 82) 98),(R Z4076 u96 96),Z1215⟩,⟨(R (R Z1496 u95 95) u125 125),(R Z2963 u125 125),(R Z4164 u126 126),(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨Z460,(R Z1979 u167 167),(R Z3911 u72 72),Z460⟩,⟨(R u82 Z1008 82),Z2233,Z4022,(R u82 Z1008 82)⟩,⟨Z1288,(R Z2726 u181 181),Z4095,Z1288⟩,⟨(R Z1628 u160 160),(R (R Z3092 u59 59) u188 188),(R Z1628 u160 160),(R Z1628 u160 160)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u98 Z1739 98),(R u63 Z3232 63),(R u65 Z31 65)⟩,⟨(R u79 Z660 79),Z2043,(R Z3935 u76 76),(R u79 Z660 79)⟩,⟨(R u18 Z1083 18),(R (R Z2326 u111 111) u125 125),Z4045,(R u18 Z1083 18)⟩,⟨(R u123 Z1382 123),(R u63 Z2820 63),Z4120,(R u123 Z1382 123)⟩⟩,⟨⟨(R u65 Z231 65),(R u98 Z1828 98),(R u63 Z3273 63),(R u65 Z231 65)⟩,⟨(R u82 (R u65 Z864 65) 82),Z2112,(R Z3956 u78 78),(R u82 (R u65 Z864 65) 82)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2499,Z4062,(R (R Z1177 u95 95) u119 119)⟩,⟨(R (R Z1446 u76 76) u96 96),(R (R Z2909 u119 119) u128 128),(R Z4152 u126 126),(R (R Z1446 u76 76) u96 96)⟩⟩,⟨⟨Z345,Z1900,Z3866,Z345⟩,⟨Z948,Z2198,Z4002,Z948⟩,⟨Z1248,(R (R Z2620 u59 59) u179 179),Z4080,Z1248⟩,⟨Z1503,(R Z3013 u126 126),Z1503,Z1503⟩⟩,⟨⟨(R (R (R Z511 u66 66) u76 76) u78 78),Z1985,(R Z3915 u72 72),(R (R (R Z511 u66 66) u76 76) u78 78)⟩,⟨Z1038,(R u112 Z2261 112),(R Z4028 u115 115),Z1038⟩,⟨(R u82 Z1319 82),(R (R Z2748 u119 119) u125 125),Z4100,(R u82 Z1319 82)⟩,⟨(R (R Z1632 u16 16) u160 160),(R u123 Z3105 123),(R (R Z1632 u16 16) u160 160),(R (R Z1632 u16 16) u160 160)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1746,(R u63 Z3238 63),(R u65 Z115 65)⟩,⟨(R (R Z694 u16 16) u142 142),Z2064,(R (R Z3939 u76 76) u126 126),(R (R Z694 u16 16) u142 142)⟩,⟨(R u82 Z1109 82),(R u112 Z2356 112),(R Z4049 u126 126),(R u82 Z1109 82)⟩,⟨Z1394,(R u63 Z2826 63),Z4126,Z1394⟩⟩,⟨⟨(R u65 Z238 65),(R u98 Z1839 98),Z3328,(R u65 Z238 65)⟩,⟨(R u82 Z902 82),(R u98 Z2148 98),(R (R Z3960 u78 78) u126 126),(R u82 Z902 82)⟩,⟨Z1182,Z2539,(R Z4066 u96 96),Z1182⟩,⟨(R Z1471 u157 157),(R (R Z2933 u59 59) u185 185),(R Z4156 u115 115),(R Z1471 u157 157)⟩⟩,⟨⟨(R u65 Z437 65),(R u34 Z1916 34),(R Z3900 u72 72),(R u65 Z437 65)⟩,⟨(R Z966 u115 115),(R u123 Z2210 123),Z4012,(R Z966 u115 115)⟩,⟨Z1267,Z2691,Z4084,Z1267⟩,⟨Z1516,(R u127 (R u123 Z3050 123) 127),Z1516,Z1516⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z2005 u111 111) u119 119),(R Z3921 u76 76),(R u79 Z551 79)⟩,⟨Z1053,(R Z2297 u173 173),Z4032,Z1053⟩,⟨(R u82 Z1332 82),Z2755,Z4104,(R u82 Z1332 82)⟩,⟨(R u34 (R u1 Z1668 1) 34),(R u63 Z3127 63),(R u34 (R u1 Z1668 1) 34),(R u34 (R u1 Z1668 1) 34)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u98 (R u65 Z1695 65) 98),(R u63 Z3138 63),(R u65 Z24 65)⟩,⟨(R Z562 u76 76),Z2011,(R Z3926 u76 76),(R Z562 u76 76)⟩,⟨Z1065,Z2307,Z4037,Z1065⟩,⟨(R (R Z1366 u59 59) u155 155),(R Z2804 u126 126),Z4111,(R (R Z1366 u59 59) u155 155)⟩⟩,⟨⟨(R u65 Z128 65),Z1790,(R u63 Z3246 63),(R u65 Z128 65)⟩,⟨(R u79 Z761 79),Z2093,(R (R Z3946 u78 78) u96 96),(R u79 Z761 79)⟩,⟨(R Z1151 u151 151),(R u63 Z2399 63),Z4054,(R Z1151 u151 151)⟩,⟨Z1411,(R Z2884 u184 184),Z4131,Z1411⟩⟩,⟨⟨Z304,Z1880,Z3559,Z304⟩,⟨(R u82 Z910 82),Z2166,Z3986,(R u82 Z910 82)⟩,⟨Z1200,(R u98 (R u82 Z2577 82) 98),(R (R Z4073 u96 96) u115 115),Z1200⟩,⟨Z1490,(R u123 Z2952 123),(R Z4161 u126 126),Z1490⟩⟩,⟨⟨(R u65 Z450 65),(R u98 Z1943 98),(R Z3906 u72 72),(R u65 Z450 65)⟩,⟨(R u82 Z998 82),Z2223,(R Z4019 u96 96),(R u82 Z998 82)⟩,⟨Z1280,(R Z2721 u181 181),(R Z4092 u115 115),Z1280⟩,⟨(R u63 Z1566 63),(R u123 (R Z3068 u115 115) 123),(R u63 Z1566 63),(R u63 Z1566 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u98 Z1735 98),(R Z3199 u190 190),(R u65 Z28 65)⟩,⟨(R u79 Z657 79),(R u112 Z2039 112),(R Z3930 u76 76),(R u79 Z657 79)⟩,⟨Z1072,(R (R Z2323 u111 111) u125 125),Z4042,Z1072⟩,⟨(R u123 Z1371 123),(R u63 Z2814 63),Z4117,(R u123 Z1371 123)⟩⟩,⟨⟨(R (R (R Z188 u66 66) u72 72) u76 76),(R u34 Z1810 34),(R u63 Z3268 63),(R (R (R Z188 u66 66) u72 72) u76 76)⟩,⟨(R u18 (R u1 Z840 1) 18),Z2102,(R Z3951 u78 78),(R u18 (R u1 Z840 1) 18)⟩,⟨Z1158,(R u112 (R u80 Z2479 80) 112),(R Z4059 u115 115),Z1158⟩,⟨Z1429,Z2904,Z4146,Z1429⟩⟩,⟨⟨Z342,Z1893,Z3670,Z342⟩,⟨Z917,(R (R Z2193 u59 59) u171 171),Z3994,Z917⟩,⟨(R (R Z1229 u72 72) u96 96),(R (R Z2615 u59 59) u179 179),(R Z4077 u96 96),(R (R Z1229 u72 72) u96 96)⟩,⟨(R (R Z1497 u95 95) u125 125),Z2965,Z4165,(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨Z471,(R Z1982 u167 167),(R (R Z3912 u72 72) u115 115),Z471⟩,⟨(R u82 Z1009 82),(R u112 Z2250 112),Z4023,(R u82 Z1009 82)⟩,⟨(R u18 Z1297 18),Z2732,Z4096,(R u18 Z1297 18)⟩,⟨(R (R Z1629 u16 16) u160 160),(R (R Z3093 u59 59) u188 188),(R (R Z1629 u16 16) u160 160),(R (R Z1629 u16 16) u160 160)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u98 Z1740 98),(R u63 Z3234 63),(R u65 Z32 65)⟩,⟨Z663,(R u112 Z2045 112),(R Z3936 u76 76),Z663⟩,⟨(R u18 Z1087 18),(R (R Z2328 u111 111) u125 125),Z4046,(R u18 Z1087 18)⟩,⟨(R u123 Z1383 123),(R u63 Z2821 63),Z4121,(R u123 Z1383 123)⟩⟩,⟨⟨(R u65 Z232 65),(R u98 Z1836 98),Z3317,(R u65 Z232 65)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2114,(R Z3957 u78 78),(R u82 (R u65 Z866 65) 82)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2513,Z4063,(R (R Z1179 u95 95) u119 119)⟩,⟨Z1447,(R (R Z2910 u119 119) u128 128),(R Z4153 u115 115),Z1447⟩⟩,⟨⟨(R u79 Z346 79),Z1901,(R (R Z3895 u72 72) u76 76),(R u79 Z346 79)⟩,⟨Z949,(R u123 Z2199 123),(R Z4006 u115 115),Z949⟩,⟨Z1260,Z2647,Z4081,Z1260⟩,⟨Z1504,(R Z3016 u126 126),Z1504,Z1504⟩⟩,⟨⟨Z512,Z1988,(R Z3916 u72 72),Z512⟩,⟨Z1044,(R u112 Z2266 112),Z4029,Z1044⟩,⟨(R u82 Z1323 82),(R (R Z2750 u119 119) u125 125),(R Z4101 u126 126),(R u82 Z1323 82)⟩,⟨Z1659,(R Z3123 u128 128),Z1659,Z1659⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1763,(R u63 Z3239 63),(R u65 Z117 65)⟩,⟨(R (R Z695 u16 16) u142 142),Z2067,(R Z3942 u78 78),(R (R Z695 u16 16) u142 142)⟩,⟨(R u82 Z1113 82),(R u112 Z2357 112),(R Z4050 u96 96),(R u82 Z1113 82)⟩,⟨Z1400,Z2859,(R Z4127 u115 115),Z1400⟩⟩,⟨⟨(R u65 Z239 65),Z1850,Z3488,(R u65 Z239 65)⟩,⟨(R u82 Z903 82),(R u98 Z2151 98),Z3982,(R u82 Z903 82)⟩,⟨Z1190,Z2541,(R Z4067 u96 96),Z1190⟩,⟨(R Z1472 u157 157),(R (R Z2934 u59 59) u185 185),(R (R Z4157 u115 115) u126 126),(R Z1472 u157 157)⟩⟩,⟨⟨(R u65 Z443 65),(R u98 Z1932 98),(R Z3901 u72 72),(R u65 Z443 65)⟩,⟨(R Z967 u115 115),Z2211,Z4014,(R Z967 u115 115)⟩,⟨Z1268,Z2692,Z4087,Z1268⟩,⟨(R (R (R Z1552 u78 78) u96 96) u126 126),(R u127 (R u123 Z3051 123) 127),(R (R (R Z1552 u78 78) u96 96) u126 126),(R (R (R Z1552 u78 78) u96 96) u126 126)⟩⟩,⟨⟨(R u79 Z555 79),(R Z2006 u111 111),(R Z3922 u76 76),(R u79 Z555 79)⟩,⟨Z1057,(R Z2299 u173 173),(R Z4033 u126 126),Z1057⟩,⟨(R u82 Z1334 82),Z2767,Z4107,(R u82 Z1334 82)⟩,⟨(R u34 (R u1 Z1669 1) 34),(R u63 Z3128 63),(R u34 (R u1 Z1669 1) 34),(R u34 (R u1 Z1669 1) 34)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u34 (R Z1729 u2 2) 34),(R u63 Z3139 63),(R u65 Z25 65)⟩,⟨Z618,Z2015,(R Z3927 u76 76),Z618⟩,⟨Z1069,Z2309,Z4038,Z1069⟩,⟨(R (R Z1367 u59 59) u155 155),(R Z2805 u126 126),Z4112,(R (R Z1367 u59 59) u155 155)⟩⟩,⟨⟨(R u65 Z129 65),(R Z1795 u115 115),(R (R u63 (R Z3247 u59 59) 63) u191 191),(R u65 Z129 65)⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z2094,(R Z3948 u78 78),(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨(R Z1153 u151 151),(R u112 Z2472 112),Z4055,(R Z1153 u151 151)⟩,⟨Z1412,Z2897,(R Z4132 u126 126),Z1412⟩⟩,⟨⟨Z310,Z1881,Z3613,Z310⟩,⟨(R u82 Z912 82),Z2170,(R Z3988 u96 96),(R u82 Z912 82)⟩,⟨Z1202,(R u98 (R u82 Z2583 82) 98),(R Z4074 u96 96),Z1202⟩,⟨(R Z1494 u95 95),(R u123 Z2953 123),Z4162,(R Z1494 u95 95)⟩⟩,⟨⟨(R u65 Z452 65),(R u98 Z1948 98),(R Z3907 u72 72),(R u65 Z452 65)⟩,⟨(R u82 Z1000 82),Z2226,Z4020,(R u82 Z1000 82)⟩,⟨Z1285,(R Z2722 u181 181),Z4093,Z1285⟩,⟨(R u63 Z1568 63),Z3071,(R u63 Z1568 63),(R u63 Z1568 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u98 Z1736 98),(R Z3200 u190 190),(R u65 Z29 65)⟩,⟨(R u79 Z658 79),Z2040,(R Z3933 u76 76),(R u79 Z658 79)⟩,⟨Z1074,(R Z2324 u111 111),Z4043,Z1074⟩,⟨Z1375,(R u63 Z2815 63),(R Z4118 u115 115),Z1375⟩⟩,⟨⟨(R (R (R Z193 u66 66) u72 72) u76 76),(R u98 Z1826 98),(R u63 Z3269 63),(R (R (R Z193 u66 66) u72 72) u76 76)⟩,⟨(R u82 (R u65 Z859 65) 82),Z2103,(R Z3954 u78 78),(R u82 (R u65 Z859 65) 82)⟩,⟨Z1161,(R (R u112 (R Z2482 u111 111) 112) u128 128),Z4060,Z1161⟩,⟨(R (R Z1443 u76 76) u96 96),(R (R Z2906 u119 119) u128 128),Z4148,(R (R Z1443 u76 76) u96 96)⟩⟩,⟨⟨(R u79 Z343 79),Z1894,Z3771,(R u79 Z343 79)⟩,⟨Z926,(R (R Z2195 u59 59) u171 171),Z3996,Z926⟩,⟨(R (R Z1234 u72 72) u96 96),(R (R Z2616 u59 59) u179 179),(R (R Z4078 u96 96) u126 126),(R (R Z1234 u72 72) u96 96)⟩,⟨(R (R Z1499 u95 95) u125 125),Z2966,(R Z4166 u126 126),(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨Z495,(R Z1983 u167 167),(R Z3913 u72 72),Z495⟩,⟨(R u82 Z1011 82),(R u112 Z2254 112),Z4024,(R u82 Z1011 82)⟩,⟨(R u18 Z1299 18),Z2736,Z4098,(R u18 Z1299 18)⟩,⟨(R (R Z1630 u16 16) u160 160),(R (R Z3094 u59 59) u188 188),(R (R Z1630 u16 16) u160 160),(R (R Z1630 u16 16) u160 160)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u98 Z1742 98),(R u63 Z3235 63),(R (R u65 Z34 65) u66 66)⟩,⟨Z664,(R u112 Z2051 112),(R Z3937 u76 76),Z664⟩,⟨(R u82 Z1103 82),Z2329,Z4047,(R u82 Z1103 82)⟩,⟨(R u123 Z1387 123),(R u63 Z2823 63),Z4122,(R u123 Z1387 123)⟩⟩,⟨⟨(R u65 Z233 65),(R u98 Z1837 98),Z3324,(R u65 Z233 65)⟩,⟨(R u18 (R Z900 u2 2) 18),Z2116,(R Z3958 u78 78),(R u18 (R Z900 u2 2) 18)⟩,⟨(R (R Z1180 u95 95) u119 119),(R Z2537 u115 115),(R Z4064 u126 126),(R (R Z1180 u95 95) u119 119)⟩,⟨(R Z1469 u157 157),Z2912,(R Z4154 u115 115),(R Z1469 u157 157)⟩⟩,⟨⟨(R Z349 u72 72),Z1903,(R (R Z3896 u72 72) u78 78),(R Z349 u72 72)⟩,⟨Z960,(R u123 Z2204 123),Z4008,Z960⟩,⟨Z1262,Z2652,Z4082,Z1262⟩,⟨Z1510,(R Z3017 u126 126),Z1510,Z1510⟩⟩,⟨⟨Z522,Z1991,(R (R Z3917 u72 72) u126 126),Z522⟩,⟨Z1051,(R Z2273 u76 76),Z4030,Z1051⟩,⟨(R u82 Z1325 82),(R (R Z2752 u119 119) u125 125),(R Z4102 u126 126),(R u82 Z1325 82)⟩,⟨(R u34 (R u1 Z1663 1) 34),(R u63 Z3125 63),(R u34 (R u1 Z1663 1) 34),(R u34 (R u1 Z1663 1) 34)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1777,(R u63 Z3240 63),(R u65 Z125 65)⟩,⟨(R u80 (R u79 Z751 79) 80),Z2076,(R Z3943 u78 78),(R u80 (R u79 Z751 79) 80)⟩,⟨(R u82 Z1115 82),(R (R Z2380 u78 78) u126 126),Z4051,(R u82 Z1115 82)⟩,⟨Z1401,(R Z2880 u184 184),Z4128,Z1401⟩⟩,⟨⟨Z249,Z1852,Z3493,Z249⟩,⟨(R u82 Z906 82),(R u98 Z2154 98),Z3983,(R u82 Z906 82)⟩,⟨Z1191,(R u34 (R u18 Z2551 18) 34),(R Z4068 u96 96),Z1191⟩,⟨(R Z1473 u157 157),(R (R Z2938 u59 59) u185 185),Z4158,(R Z1473 u157 157)⟩⟩,⟨⟨(R u65 Z446 65),(R u98 Z1936 98),(R Z3902 u72 72),(R u65 Z446 65)⟩,⟨(R Z969 u115 115),(R u123 Z2212 123),(R Z4016 u126 126),(R Z969 u115 115)⟩,⟨Z1271,(R Z2696 u115 115),Z4088,Z1271⟩,⟨(R u63 Z1557 63),(R u127 (R u123 Z3056 123) 127),(R u63 Z1557 63),(R u63 Z1557 63)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z2008 u111 111) u119 119),(R Z3923 u76 76),(R u79 Z556 79)⟩,⟨Z1058,(R Z2300 u173 173),Z4034,Z1058⟩,⟨Z1341,Z2768,(R Z4108 u115 115),Z1341⟩,⟨(R u98 (R u65 Z1689 65) 98),(R u63 Z3135 63),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
