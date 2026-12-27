import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2076594 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 102816619585683) (lf 827491) (lf 102265050841116)) (node (lf 6493974569610265067656) (lf 68723839311925) (lf 1974385) (lf 12885639232)) (node (lf 103914386137229) (lf 1663051) (lf 1121530463204868280) (lf 138554706460786)) (node (lf 1450121) (lf 48934106587207) (lf 3277107) (lf 1450121))) (node (node (lf 13355835527) (lf 4353710855362368126998) (lf 127558852591782) (lf 737315)) (node (lf 14161436819) (lf 1581121) (lf 134706483716307) (lf 16107044931)) (node (lf 87971266216078) (lf 15906611405) (lf 4722929499901061333052) (lf 87971266216078)) (node (lf 129205167055019) (lf 136903762026649) (lf 3309923) (lf 129205167055019))) (node (node (lf 5033517067) (lf 66524816023605) (lf 1925227) (lf 136351119769646)) (node (lf 12282159251) (lf 614467) (lf 136905641320661) (lf 737366)) (node (lf 12953329809) (lf 5436465169) (lf 1007727) (lf 12953329809)) (node (lf 97318524510375) (lf 1810525) (lf 102264245534736) (lf 97318524510375))) (node (node (lf 112160656171146) (lf 4501284810151336165402) (lf 132507057873101) (lf 105565599039546)) (node (lf 50031738707979) (lf 47834058006599) (lf 7986667575) (lf 16107044965)) (node (lf 12282355879) (lf 1744981) (lf 3162371) (lf 12282355879)) (node (lf 11879702673) (lf 6241853473) (lf 102264782405656) (lf 11879702673)))) (node (node (node (lf 1204363) (lf 102266796662930) (lf 1892455) (lf 10469687324)) (node (lf 7674638256168252833928) (lf 139100906021021) (lf 132507057660081) (lf 131954281152576)) (node (lf 8117288054694580748428) (lf 99740291233316286277107722) (lf 8389615723) (lf 8117288054694580748428)) (node (lf 1908873) (lf 531473140380385302) (lf 3227973) (lf 1908873))) (node (node (lf 7305658333200028598407) (lf 101717107957911) (lf 13282160193960349040712) (lf 102266258800686)) (node (lf 116558434312338) (lf 4722659250934311747632) (lf 134156727894226) (lf 16644595832)) (node (lf 35736342732817) (lf 61028331806795) (lf 139104664527037) (lf 35736342732817)) (node (lf 128654538793098) (lf 136354006204568) (lf 3342701) (lf 128654538793098))) (node (node (lf 10403045515) (lf 136902151184567) (lf 4501501009324950503466) (lf 12214362166)) (node (lf 48932092846089) (lf 1663171) (lf 136355885498580) (lf 16107044950)) (node (lf 106113677861009) (lf 7583965201) (lf 909375) (lf 106113677861009)) (node (lf 96768768688294) (lf 6241869853) (lf 9664380944) (lf 96768768688294))) (node (node (lf 43433863536647) (lf 103916399583387) (lf 138554371817676) (lf 12482986042)) (node (lf 12550643867) (lf 126457260597442) (lf 70926621122617) (lf 131956831289446)) (node (lf 15503646887) (lf 7852499029) (lf 3326211) (lf 15503646887)) (node (lf 132503030849681) (lf 70374918914080) (lf 10201186328) (lf 132503030849681)))) (node (node (node (lf 1543626759) (lf 7852204085) (lf 4353927053985891008550) (lf 131951865233436)) (node (lf 5570256915) (lf 138551150198940) (lf 132506990543024) (lf 639043)) (node (lf 10805797007) (lf 7315497035) (lf 8255332443) (lf 10805797007)) (node (lf 58827026571307) (lf 5973401673) (lf 3211591) (lf 58827026571307))) (node (node (lf 110511187435657) (lf 101167352135830) (lf 16175145191) (lf 11677581358)) (node (lf 47832446984211) (lf 106115557171361) (lf 133605831098546) (lf 737358)) (node (lf 2214797329) (lf 495439944778072134) (lf 139104597409980) (lf 2214797329)) (node (lf 1433647) (lf 51133398278171) (lf 3342709) (lf 1433647))) (node (node (lf 13624369291) (lf 12953526425) (lf 129758144512202) (lf 12214550582)) (node (lf 7969714099905612644488) (lf 1646787) (lf 8121147495) (lf 827482)) (node (lf 811043) (lf 114912656949392) (lf 1056893) (lf 811043)) (node (lf 1450033) (lf 8389369885) (lf 131951059927056) (lf 1450033))) (node (node (lf 96216999387271) (lf 103366643761306) (lf 7584211023) (lf 131953878499386)) (node (lf 12550627467) (lf 14027399367) (lf 4722911483302723125304) (lf 131957099724906)) (node (lf 127005338427527) (lf 16443416787) (lf 3178789) (lf 127005338427527)) (node (lf 132504104607889) (lf 63229100089443) (lf 126454038577176) (lf 132504104607889)))) (node (node (node (lf 4765048839) (lf 34638441930775) (lf 127008828350631) (lf 11677319203)) (node (lf 10403111059) (lf 4362592303) (lf 4501537042520553046098) (lf 737347)) (node (lf 1319055) (lf 15906480331) (lf 8255135803) (lf 1319055)) (node (lf 58827026554891) (lf 8120901717) (lf 3293529) (lf 58827026554891))) (node (node (lf 1812062219) (lf 35737953558581) (lf 16712081641) (lf 126455514972206)) (node (lf 100615582834835) (lf 106115490054304) (lf 112434528969722038816768052) (lf 16107044942)) (node (lf 10805813393) (lf 1712209) (lf 1056887) (lf 10805813393)) (node (lf 4058562945784431853606) (lf 414381199000682522) (lf 83572547584016) (lf 4058562945784431853606))) (node (node (lf 112710479093899) (lf 1531963) (lf 1941613) (lf 131953610063926)) (node (lf 7969822190145161560200) (lf 1745097) (lf 7986896983) (lf 16241279066)) (node (lf 30239724199943) (lf 50033618214931) (lf 8658034753) (lf 30239724199943)) (node (lf 62125695688721) (lf 121510263619740) (lf 85772107743256) (lf 62125695688721))) (node (node (lf 783705509597364358) (lf 35738222026797) (lf 7449960495) (lf 12885450816)) (node (lf 103914386186389) (lf 14564335817) (lf 136904835801273) (lf 133057014022256)) (node (lf 1515687) (lf 14564368533) (lf 3162407) (lf 1515687)) (node (lf 63225878454323) (lf 133606435250403) (lf 136349643374616) (lf 63225878454323))))) (node (node (node (node (lf 1138823) (lf 133603213631667) (lf 860261) (lf 105563585773596)) (node (lf 7674566190327676371080) (lf 68723839311901) (lf 62129856946225) (lf 12885729344)) (node (lf 121508719730837) (lf 50033081294923) (lf 136904768684216) (lf 138555109113976)) (node (lf 1908913) (lf 65426915254343) (lf 3350935) (lf 1908913))) (node (node (lf 11208417415) (lf 4353710855362368028694) (lf 127008761233574) (lf 15704342563)) (node (lf 7748434236364146507923) (lf 35738222010417) (lf 134706483716275) (lf 16107724912)) (node (lf 1318945) (lf 14832738445) (lf 4722929499901061201980) (lf 1318945)) (node (lf 129204361715851) (lf 136903761928345) (lf 3342691) (lf 129204361715851))) (node (node (lf 9597722763) (lf 66524816023577) (lf 59930565173323) (lf 138550143057966)) (node (lf 12282159239) (lf 680003) (lf 139104664576213) (lf 827478)) (node (lf 88521223381137) (lf 62127843434513) (lf 1007679) (lf 88521223381137)) (node (lf 97318524510351) (lf 6241869909) (lf 105562780467216) (lf 97318524510351))) (node (node (lf 1171471) (lf 4501284809600976371738) (lf 139104127639757) (lf 13087752250)) (node (lf 10404224881745549475850) (lf 56630687948871) (lf 2039929) (lf 16241279077)) (node (lf 11745419399) (lf 6241820755) (lf 3187075) (lf 11745419399)) (node (lf 16174686383) (lf 5973352481) (lf 105563317338136) (lf 16174686383)))) (node (node (node (lf 1597579) (lf 133053390700723) (lf 4353927054535982596166) (lf 10469720092)) (node (lf 1812127763) (lf 139101174472861) (lf 132506789224625) (lf 133053792796736)) (node (lf 8117414157133615939732) (lf 129206375243915) (lf 8389615707) (lf 8117414157133615939732)) (node (lf 1044936280432230536) (lf 531472590289027094) (lf 3260741) (lf 1044936280432230536))) (node (node (lf 84122371432583) (lf 100617327796375) (lf 13282196226605860028488) (lf 105564793733166)) (node (lf 116558702747794) (lf 4722659250934311747616) (lf 134156727894194) (lf 16912449603)) (node (lf 2214830097) (lf 44535523139599) (lf 139104664395965) (lf 2214830097)) (node (lf 128655344099466) (lf 136354006106264) (lf 3285391) (lf 128655344099466))) (node (node (lf 11476787339) (lf 12416639129) (lf 4501501008774590709802) (lf 13087719478)) (node (lf 119307280507029) (lf 1728707) (lf 138554908754132) (lf 16241279062)) (node (lf 319523) (lf 132505178579089) (lf 576527830432464958) (lf 319523)) (node (lf 96768768688270) (lf 68725718605853) (lf 9664413712) (lf 96768768688270))) (node (node (lf 9731956875) (lf 102816351084699) (lf 138554573168844) (lf 12483076154)) (node (lf 102814874558611) (lf 109964519030918) (lf 4722911483303528562776) (lf 133056342933606)) (node (lf 15503515783) (lf 7852433429) (lf 3350935) (lf 15503515783)) (node (lf 12953460881) (lf 70374918848544) (lf 10201251864) (lf 12953460881)))) (node (node (node (lf 2617368583) (lf 7852236853) (lf 128108608643271) (lf 133051376877596)) (node (lf 10134659219) (lf 138551351550108) (lf 132506722107568) (lf 1597518)) (node (lf 1319067) (lf 7315529805) (lf 8255332411) (lf 1319067)) (node (lf 58827831877675) (lf 8120901719) (lf 3244363) (lf 58827831877675))) (node (node (lf 13490069641) (lf 101167352037526) (lf 136904835915977) (lf 11677646894)) (node (lf 47832446984199) (lf 106115557105825) (lf 2007157) (lf 827470)) (node (lf 4362346521) (lf 495439944778072078) (lf 139104597278908) (lf 4362346521)) (node (lf 26941189349415) (lf 67626072694859) (lf 3252619) (lf 26941189349415))) (node (node (lf 13624500363) (lf 16711688377) (lf 129758144512170) (lf 12214640694)) (node (lf 7969822190145161576596) (lf 1679555) (lf 8121147479) (lf 15435874394)) (node (lf 827437) (lf 1728595) (lf 8658067521) (lf 827437)) (node (lf 35737416622125) (lf 139103053717661) (lf 133050571571216) (lf 35737416622125))) (node (node (lf 11745239183) (lf 102816283967642) (lf 7584210991) (lf 133053390143546)) (node (lf 837755303000948874) (lf 14564270279) (lf 136905641238745) (lf 133056611369066)) (node (lf 127005875298439) (lf 14295916693) (lf 3195173) (lf 127005875298439)) (node (lf 1080969475564880016) (lf 106993846205060452603936802) (lf 128653061865496) (lf 1080969475564880016)))) (node (node (node (lf 11208302727) (lf 30239992635415) (lf 127558852821190) (lf 12482723875)) (node (lf 12013723795) (lf 4228341815) (lf 4501537042520553046066) (lf 1597530)) (node (lf 1269911) (lf 14832771277) (lf 2072701) (lf 1269911)) (node (lf 90068884478223274941366282) (lf 8120901705) (lf 3318163) (lf 90068884478223274941366282))) (node (node (lf 2885804043) (lf 35737953558553) (lf 16175145161) (lf 128654538260526)) (node (lf 10268893319) (lf 106115489988768) (lf 112434676543674628493180980) (lf 16241279054)) (node (lf 12953329821) (lf 5436465229) (lf 1056879) (lf 12953329821)) (node (lf 4058562945784431853582) (lf 549489738181656602) (lf 85771570872336) (lf 4058562945784431853582))) (node (node (lf 112710479126669) (lf 33539064422427) (lf 68727060930667) (lf 133053121708086)) (node (lf 1269787) (lf 1745101) (lf 7986896951) (lf 16643981402)) (node (lf 56628540203047) (lf 102158438020455122562727954) (lf 1056881) (lf 56628540203047)) (node (lf 62126769446957) (lf 138553297895580) (lf 10200834072) (lf 62126769446957))) (node (node (lf 1187857) (lf 35738222026781) (lf 7449927759) (lf 13087801408)) (node (lf 121506572230805) (lf 15638077641) (lf 136905574121688) (lf 136355548954736)) (node (lf 1368201) (lf 16443482325) (lf 3211559) (lf 1368201)) (node (lf 32439284424723) (lf 128658297348290) (lf 138548666662936) (lf 32439284424723))))) (node (node (node (node (lf 1204359) (lf 133602945163411) (lf 893029) (lf 13087506460)) (node (lf 7674638256168252850316) (lf 106115557187741) (lf 62129856716849) (lf 126456722931776)) (node (lf 121508719730829) (lf 58829979639883) (lf 1121530463204868280) (lf 121508719730829)) (node (lf 1515657) (lf 531473140380483654) (lf 3178821) (lf 1515657))) (node (node (lf 13355901063) (lf 4353710854812276670486) (lf 1908841) (lf 16107044899)) (node (lf 86321931657363) (lf 35738222010401) (lf 134706483585203) (lf 16241279043)) (node (lf 35736342732825) (lf 15906480269) (lf 4722929499900524331068) (lf 35736342732825)) (node (lf 129205167022219) (lf 136354006204616) (lf 3211625) (lf 129205167022219))) (node (node (lf 10403029131) (lf 12953526455) (lf 4501501009324950700106) (lf 102266795671606)) (node (lf 819738705199775878) (lf 811075) (lf 139104933028053) (lf 15435874390)) (node (lf 106113677893785) (lf 5436448785) (lf 974959) (lf 106113677893785)) (node (lf 97318524477583) (lf 6241869901) (lf 13087408144) (lf 97318524477583))) (node (node (lf 43433863553039) (lf 103916399648939) (lf 139104396091597) (lf 12482887738)) (node (lf 10537361555) (lf 47834057990151) (lf 66528440393785) (lf 16912449637)) (node (lf 15503581351) (lf 7852433491) (lf 3227907) (lf 15503581351)) (node (lf 106114751783057) (lf 70374918914128) (lf 10201096216) (lf 106114751783057)))) (node (node (node (lf 1597587) (lf 133053122240658) (lf 4353927054535982596134) (lf 126454307012636)) (node (lf 3422740499) (lf 105565801365660) (lf 132506990739664) (lf 136352327729216)) (node (lf 8117414157133615939724) (lf 112163810721930) (lf 8389615675) (lf 8117414157133615939724)) (node (lf 1400875) (lf 1777753) (lf 3293509) (lf 1400875))) (node (node (lf 10268778631) (lf 828762948696850582) (lf 136905372803303) (lf 11677491246)) (node (lf 1237015) (lf 4722659250934311682080) (lf 134156727763122) (lf 16913031292)) (node (lf 4362346525) (lf 44535523106831) (lf 139104127525053) (lf 4362346525)) (node (lf 1053944579064422538) (lf 51133398278219) (lf 3277173) (lf 1053944579064422538))) (node (node (lf 13624270987) (lf 16711622839) (lf 130307900334283) (lf 12214452278)) (node (lf 119307280507017) (lf 1859779) (lf 138555110105300) (lf 16643981398)) (node (lf 352291) (lf 132505178546321) (lf 8658067577) (lf 352291)) (node (lf 96768768655502) (lf 8389369941) (lf 126453501706256) (lf 96768768655502))) (node (node (lf 96216999387275) (lf 103366643826858) (lf 7584211051) (lf 126456320278586)) (node (lf 102814874558603) (lf 1646665) (lf 4722911483303528562744) (lf 136354877866086)) (node (lf 100617059360903) (lf 14564368595) (lf 3293463) (lf 100617059360903)) (node (lf 16174817457) (lf 70374650413088) (lf 10201284632) (lf 16174817457)))) (node (node (node (lf 2617434119) (lf 1499191) (lf 128108608643239) (lf 136349911810076)) (node (lf 10403094675) (lf 4362592315) (lf 1085497268139327664) (lf 704579)) (node (lf 10805764239) (lf 14027432139) (lf 8255266907) (lf 10805764239)) (node (lf 32438747488267) (lf 5973401625) (lf 3342667) (lf 32438747488267))) (node (node (lf 900803498022609030) (lf 100617260679318) (lf 16712016103) (lf 11677679662)) (node (lf 10256777027746147745798) (lf 869298094524989600) (lf 68727597867123) (lf 15435874382)) (node (lf 4362346513) (lf 495439944778039310) (lf 139104060407996) (lf 4362346513)) (node (lf 61026184060971) (lf 50033349713947) (lf 3187075) (lf 61026184060971))) (node (node (lf 7453250302387237781643) (lf 136902151184537) (lf 129758144315562) (lf 126456051843126)) (node (lf 7969822186296669536392) (lf 1745091) (lf 8121147447) (lf 15704342618)) (node (lf 1315106070263595042) (lf 50033618231379) (lf 8658034801) (lf 1315106070263595042)) (node (lf 35737416622097) (lf 139103053652125) (lf 136349106503696) (lf 35737416622097))) (node (node (lf 11745222795) (lf 1548349) (lf 7449960551) (lf 136351925076026)) (node (lf 1286173) (lf 15638012103) (lf 136905641238713) (lf 136355146301546)) (node (lf 1035927981531652230) (lf 14832836821) (lf 3309861) (lf 1035927981531652230)) (node (lf 1466419) (lf 106994141352965631956762658) (lf 131951596797976) (lf 1466419)))) (node (node (node (lf 10134610055) (lf 65424633258023) (lf 127558852821158) (lf 12885426211)) (node (lf 14161207443) (lf 4228341807) (lf 4501537042520552914994) (lf 15436636262)) (node (lf 1269903) (lf 15906513101) (lf 68727732084797) (lf 1269903)) (node (lf 90068884532266470469812234) (lf 8120901657) (lf 3162467) (lf 90068884532266470469812234))) (node (node (lf 5033287691) (lf 66524816023607) (lf 16712016073) (lf 131953073193006)) (node (lf 12282175639) (lf 106115221553312) (lf 112434676557187076642734132) (lf 16643981390)) (node (lf 10805780625) (lf 5436465225) (lf 1056831) (lf 10805780625)) (node (lf 4058562945784431820814) (lf 549489738181591066) (lf 95667175669776) (lf 4058562945784431820814))) (node (node (lf 85771571798154) (lf 4501284810151336230954) (lf 110016824881924623227781164) (lf 136351656640566)) (node (lf 50031738724379) (lf 116561924391106) (lf 7986798679) (lf 16912449626)) (node (lf 10846928735012479320070) (lf 133055135768770) (lf 8657969217) (lf 10846928735012479320070)) (node (lf 62126769446929) (lf 138553297830044) (lf 95667712540696) (lf 62126769446929))) (node (node (lf 2951695242168969052168) (lf 68723839311931) (lf 7449927727) (lf 12885540928)) (node (lf 121506572230797) (lf 15638143177) (lf 136905574121656) (lf 138554572243056)) (node (lf 1908903) (lf 14832803989) (lf 3162411) (lf 1908903)) (node (lf 63225878470707) (lf 133056343859394) (lf 95667980976156) (lf 63225878470707))))) (node (node (node (node (lf 1597575) (lf 133603213598867) (lf 958565) (lf 10469621788)) (node (lf 7674638256168252850312) (lf 139101174472891) (lf 132507057856721) (lf 128655746220096)) (node (lf 6936696433977169445004) (lf 50033081278475) (lf 8389615731) (lf 6936696433977169445004)) (node (lf 1908921) (lf 531473140380483606) (lf 3195205) (lf 1908921))) (node (node (lf 13356032135) (lf 101717107957927) (lf 66528037642343) (lf 100067235512366)) (node (lf 117108525703317) (lf 35738221944865) (lf 133605898215603) (lf 16241942642)) (node (lf 2214830105) (lf 44535523139655) (lf 139104664527069) (lf 2214830105)) (node (lf 102266259726474) (lf 119311240331416) (lf 3309929) (lf 102266259726474))) (node (node (lf 11476770955) (lf 106115288719513) (lf 4501501009324950700074) (lf 105565330604086)) (node (lf 1253401) (lf 1630403) (lf 138555110105330) (lf 15704342614)) (node (lf 106113677893777) (lf 5436416017) (lf 974911) (lf 106113677893777)) (node (lf 96218744414351) (lf 8389369947) (lf 9664315408) (lf 96218744414351))) (node (node (lf 43433863536651) (lf 103916399648923) (lf 131957302051020) (lf 12482953274)) (node (lf 10537361547) (lf 98531217785703672605851654) (lf 66528440164409) (lf 128658296356966)) (node (lf 12282290311) (lf 7852466261) (lf 3293443) (lf 12282290311)) (node (lf 132504104607919) (lf 50583441113120) (lf 13087473688) (lf 132504104607919)))) (node (node (node (lf 106662426919046) (lf 133053390676114) (lf 4353927054535982366758) (lf 128653330300956)) (node (lf 5570224147) (lf 138551351550138) (lf 132506990739632) (lf 138551351017536)) (node (lf 8117414155484147122316) (lf 1679437) (lf 8255332459) (lf 8117414155484147122316)) (node (lf 32438747504683) (lf 5973401685) (lf 3342661) (lf 32438747504683))) (node (node (lf 10268844169) (lf 101167352135846) (lf 132506789404873) (lf 13087653934)) (node (lf 47832447000599) (lf 4722659250934043246624) (lf 1099011914909499570) (lf 704590)) (node (lf 35736342700049) (lf 43435743043599) (lf 139104597410012) (lf 35736342700049)) (node (lf 3288703019) (lf 67626206978131) (lf 3309941) (lf 3288703019))) (node (node (lf 11476885643) (lf 136901614297241) (lf 130307900334251) (lf 12214517814)) (node (lf 6789122479188201341064) (lf 11953940565911115726914) (lf 8121147507) (lf 16912449622)) (node (lf 417827) (lf 131955422757064) (lf 8658067569) (lf 417827)) (node (lf 96218677297294) (lf 8389369933) (lf 128652524994576) (lf 96218677297294))) (node (node (lf 9731956871) (lf 103366643826842) (lf 7584211047) (lf 128655343566906)) (node (lf 12550627475) (lf 5973352521) (lf 4722911483303528431672) (lf 138553901154406)) (node (lf 127005875364007) (lf 14832804051) (lf 3244315) (lf 127005875364007)) (node (lf 16174686353) (lf 1859683) (lf 10201374744) (lf 16174686353)))) (node (node (node (lf 4764917767) (lf 31339772796967) (lf 128108608413863) (lf 138548935098396)) (node (lf 12013707411) (lf 4362592311) (lf 1990771) (lf 1597526)) (node (lf 1319063) (lf 14832738507) (lf 8255266875) (lf 1319063)) (node (lf 58827831894059) (lf 66526426882073) (lf 3342675) (lf 58827831894059))) (node (node (lf 1138699) (lf 1515577) (lf 136905372803273) (lf 11677769774)) (node (lf 10268893331) (lf 106115490054320) (lf 68727597867061) (lf 15704342606)) (node (lf 10805813401) (lf 495439394686681102) (lf 1056891) (lf 10805813401)) (node (lf 61026184060967) (lf 549489738181656650) (lf 3219847) (lf 61026184060967))) (node (node (lf 86321394720907) (lf 16711622809) (lf 129207784521898) (lf 128655075131446)) (node (lf 7969822190145161576584) (lf 1679561) (lf 7986896999) (lf 16107044954)) (node (lf 1368103) (lf 63228026216531) (lf 1056889) (lf 1368103)) (node (lf 62126769446959) (lf 138553297895628) (lf 138548129792016) (lf 62126769446959))) (node (node (lf 11745222791) (lf 35738222026805) (lf 7449960527) (lf 138550948364346)) (node (lf 3394471143134332141588) (lf 13490512009) (lf 136905641107641) (lf 138554169589866)) (node (lf 1450151) (lf 16443449557) (lf 3326245) (lf 1450151)) (node (lf 32439284441139) (lf 106994141370980030466244642) (lf 133051108442136) (lf 32439284441139)))) (node (node (node (lf 11208351879) (lf 4353710855362368127014) (lf 1044962122311188646) (lf 704547)) (node (lf 12013756563) (lf 4228309039) (lf 4501537041969656250418) (lf 15705071722)) (node (lf 1237135) (lf 14027432077) (lf 4722929499901061333084) (lf 1237135)) (node (lf 102816082649227) (lf 103972048106303450790821912) (lf 3260771) (lf 102816082649227))) (node (node (lf 2885902347) (lf 66524279136281) (lf 1117024664621465800) (lf 133052584837166)) (node (lf 100615582834823) (lf 581699) (lf 139104933028083) (lf 16912449614)) (node (lf 12953329817) (lf 7583965263) (lf 1007735) (lf 12953329817)) (node (lf 4058562945234340462606) (lf 549489187821797402) (lf 100065222246416) (lf 4058562945234340462606))) (node (node (lf 112159850864778) (lf 4501284810151336230938) (lf 139104396091627) (lf 138550679928886)) (node (lf 50031738707987) (lf 1630279) (lf 7986798647) (lf 15704342629)) (node (lf 10847144912192639614982) (lf 116562394103954) (lf 1056833) (lf 10847144912192639614982)) (node (lf 12953460911) (lf 6241853521) (lf 100065759117336) (lf 12953460911))) (node (node (lf 114910844559497) (lf 68723570860061) (lf 7449731119) (lf 12885606464)) (node (lf 121508719763613) (lf 14564270217) (lf 136905573990584) (lf 136355683172466)) (node (lf 1515697) (lf 16443416725) (lf 3326251) (lf 1515697)) (node (lf 92487031319405306755432466) (lf 133056612294850) (lf 100066027552796) (lf 92487031319405306755432466))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1c160ec81dd0c55 0x1c142de81d70b85 0x1c1e23883308e0b 0x11c435a4709867e) (w 0xbe416e470b88de 0x1c3e268840a8e1b 0x1c4637484730c71 0x1c44237847d0c79)) (q (w 0x1c4e0ea82ae8e23 0x106a38ac15b0821 0x1344275471787f2 0xa5c3134719884e) (w 0x14642a5471b8532 0x1c7e0bc82308e3b 0x11bc2a54721846a 0xa5c11e821e8e47))) (q (q (w 0xb2416684508e4b 0x1ca618a870c8e4f 0x73a395c13507d9 0x56c0dc472d8342) (w 0x1cc610182308e5f 0x1cce05f816d0465 0xaba39ac18d0371 0xf24308473783ae)) (q (w 0x2b411847398dae 0x1cf609883ec8e77 0xa74315473f8692 0x145428b86688e83) (w 0xa5414b86448e87 0x134426986c48e8b 0x11b423a86e88e8f 0x1bb426e86cc8e93)))) (q (q (q (w 0x134c319474b8e8e 0x138432e474d8c82 0x1354327474f89a6 0x19523a8c74f0d9a) (w 0x1bb23a9c4d109aa 0x1d4e3a9865d09be 0x1d5637481690cb1 0x18a23abc1970375)) (q (w 0xfb23acc299052a 0x4dc304475b8726 0xe7436085eb0792 0x48c1f683eb0726) (w 0x1d7e103800e8ebb 0x103a3b0c27d0551 0x109c2784763884e 0x1d9e22f848c8ecb))) (q (q (w 0x12b23b4c16f0839 0xa1433b476b897e 0xa24330476d8d1e 0x3a3b6c76d0516) (w 0x1d4007476f8d2e 0xab23b8c6270c96 0x7b415e4773852a 0x19a428586768eeb)) (q (w 0x1de62af86808eef 0x3a3bdc69b001d 0x19ec007477d8d5a 0x1e06331800e8eff) (w 0x7223c1c2910571 0x7d412f478582de 0x1b3c26987028f0f 0x19fc27086468f13))))) (q (q (q (q (w 0x1e36325800e8f17 0x19fc327823d0d99 0x1e46270865e8f1f 0x19723c9c16f0469) (w 0x13f23cac64f0726 0x77c31347978306 0x1e6e0ef86328f33 0xb3a3cec5070a45)) (q (w 0x134c33a479f8b0a 0x15ac2bb47a18cce 0x12fc27f456b82aa 0x1e8e0be85028aef) (w 0x9b23d2c28704dd 0x18c23d3c26f009e 0x3bc3bd47a980ea 0x6840e447ab81e2))) (q (q (w 0x1ebe14f862a8f5b 0x1ec633e82970c99 0x1a2a3d9c1a108a9 0x1a323dac68d099e) (w 0x1a2a3dbc64709aa 0xada3dcc67f09b2 0x12fc25547bb83ce 0x1efe1fc84528f7b)) (q (w 0x1bf23e0c3f90961 0xeea3e1c6ef085a 0x12fc27d47c586ae 0x1b2421686c48f8f) (w 0x1f2e23284908f93 0x1f362af85570d19 0x1f3e0b284310841 0x18f23e8c5570cb9)))) (q (q (q (w 0x2aa3e9c639085a 0x1b52081c37d0206 0x1d0e3a1866f0a32 0x73a3eac16f0841) (w 0xd5c36947d782de 0x9ec30b47d98dd6 0x141c2a547db84fa 0x18ac23f867c8fbb)) (q (w 0xb1c16684228fbf 0x1f8e317800e8fc3 0x2541be80fb0155 0x1abc23d86c481f7) (w 0x1f9e349800e8fcb 0x1bc23f4c5570dd9 0x7323f5c47508de 0x1fbe0b087ed83be))) (q (q (w 0x1fc626e84d70d95 0x1fce2ad85570df5 0x2e43fac2010461 0xbe417e84928fef) (w 0x1bc423c863c8ff3 0x11cc236863a8ff7 0xe4c32047fb8ff6 0x12d427747fd8c66)) (q (w 0x200605782228fff 0x202401c1fd04bd 0x111a023c0470096 0xc74234480588b6) (w 0x2026249848f100f 0x4b4155480b830e 0x203e00280f2901b 0x2046328815b0da5)))))) (q (q (q (q (q (w 0x1582409c45b0a3d 0x42b888158b6a 0x6440cc881782aa 0x66621284ec8323) (w 0x33a40cc3790155 0xa0c156481b8302 0x158c2b08000903b 0x158e060800e8ac3)) (q (w 0x116c292481f8186 0x208e25985209043 0xab2412c78f0555 0x7d4110482783a2) (w 0x20ae13a82aa9053 0xaba416c1570445 0x8f42fc482f83a2 0xfc422548318476))) (q (q (w 0x20d614882b69067 0x20de33a81970c81 0x20e6313823d0c55 0x115a41dc23f09dd) (w 0x6f2026c04b009a 0x8f4157483d82b6 0x210622f8452907f 0x14ba421c1fd043d)) (q (w 0x18c0dd484588be 0x19ec11e86a8908f 0xf0425985329093 0x21360bb81ca9097) (w 0x1e3c11f813f0bd5 0x10bc246484f842a 0x214e13a82ac90a3 0x14d242ac4590919)))) (q (q (q (w 0x2bc110485786f6 0x216e25a86be90b3 0x14ca42ec42509e1 0x1314299485f850e) (w 0x218e249868890c3 0x219631e81d50ba1 0x2192433c1b103ae 0x12cc27648658e0a)) (q (w 0x21ae056822490d3 0x1242436c42709d9 0xb72437c48d0306 0xb72438c37705fe) (w 0x132c27d487386de 0x8d40fa826290eb 0x21e603281ba90ef 0x21ee212815b0819))) (q (q (w 0x127243ec1f504e5 0x61c27f487f83fa 0x68c0e7488189f6 0x22162f3800e9107) (w 0x13ba443c1d10579 0x7ac04248898966 0x20542c2488b80d6 0x205a2c2c2cf0002)) (q (w 0xae240ac1f703f6 0x8d240bc2bb02fe 0x7640de488d8406 0x80c13941d98b92) (w 0x22462598522911f 0x1b12449c3770a5d 0x374304489582b6 0x14ac14948978d82))))) (q (q (q (q (w 0xce01982dc8a57 0x22662a8855f0d1d 0xf7244dc2f305d5 0xfb21edc3db05b6) (w 0xdec25443dd8692 0x227e13d8772913b 0x22862a185370555 0x14dc451c39507d1)) (q (w 0x229e2998642914b 0x1b5a454c5190dad 0x80c25848ab8a2a 0x22be267854a915b) (w 0x1612458c5510a95 0x1082181c303060e 0xaaa183c2fb05e2 0x15742a548b38ab2))) (q (q (w 0x13aa45bc71b116b 0xd5c32748b98966 0x7b424748bb8ca2 0x11c419f8332917b) (w 0x11b422d8444917f 0x10b424944458a12 0x230e0a282b89183 0x16161ac83550b09)) (q (w 0x13c2462c3050895 0x232621388c7873a 0x232e28583c70779 0x152a426c84d039d) (w 0x13442a548cd88fe 0x124c294846a919f 0x5a4104817704e2 0xd7c20e84a90962)))) (q (q (q (w 0xbac16c82f505e2 0x108a468c3f908a6 0xfe4469c41b02fa 0xf1c285851e91ab) (w 0x14446888d491af 0xfe431784570616 0x69410448d18012 0x241fc88d10962)) (q (w 0x236e057838891b3 0x189c26a88dd8bba 0x4f409048df8c66 0x16f2471c06b11c3) (w 0x1ff41f68341005e 0x2b41c448e589c6 0x189c26a88e311cf 0xaf431548e98c66))) (q (q (w 0x23a42de81350302 0xb8c46f88e50246 0x236431c86330ffa 0x237e0c284e30c62) (w 0x236a472c8290959 0x18cc17188e9872e 0x135446c86390bba 0x12241a748eb8c4e)) (q (w 0xcca476c0810106 0x29c06748ef8682 0x4ac31585fd04a2 0xd041f68123026a) (w 0x1ff447388e30b7a 0x237c475863305c6 0x138c31888d90c72 0x190a46fc62709aa))))))) (q (q (q (q (q (q (w 0x137c1c448eb88be 0x2bc2ee48f18c4e 0x18cc17188f10742 0x189c2608881071a) (w 0x18f2479c63911e3 0x15542a688eb91d6 0x23cc32088df11eb 0x23aa46fc8d90c62)) (q (w 0x23b247bc55b0aa2 0xe8446e48f9805e 0x137c2608881071a 0xfa246ec6270c72) (w 0x18d42fe88fb8792 0x23e42de48fd81ce 0x177407385fd0256 0x12402280af11f3))) (q (q (w 0x39c2fe48ff8246 0x23fc1c44901824e 0x23fe31987fd11fa 0x23fa481c50b0c85) (w 0xb6c31982e311ba 0x18c446f862709be 0x190246ec8d90c72 0x18c446e88f511e2)) (q (w 0x223a46cc8d90c72 0x10c420e48dd834a 0x11ac478c16911bf 0xb6c1fc84a90986) (w 0x24161e383e891ff 0x102a483c1eb0579 0x92427e8909884a 0x13742a587590c56)))) (q (q (q (w 0x18a428c82e308f6 0xfbc486c6351217 0x18cc31c84c10952 0x236447f863111ba) (w 0x1ac0a08120921f 0x244e1a083ec9223 0xe2405689110b7a 0x14642a587590c56)) (q (w 0xb8c23d862909ba 0x18d448ac6330c62 0x5dc11949178ffa 0x177412382bd1233) (w 0x48c48885bd0262 0x61403f82bc9223 0x17f402b88ed1116 0x177409881270b7a))) (q (q (w 0x18ac48880bd023e 0x137428c854b0eb2 0x18cc318847b0c52 0x18d4445c1230c72) (w 0x2374487891705b6 0x23b646c88ff0c72 0x2432487c28b0571 0x18e426084ad0406)) (q (w 0x1ff447e48ff91fe 0x11448088f891fb 0x23fc47e81230092 0x13c22b83ef0c62) (w 0x236416d863311da 0x9d4290404591ee 0x23b6104827111b3 0xb6c3fe888b1229))))) (q (q (q (q (w 0x237432088f50c72 0x190c47a850b11da 0x12cc26084c30c82 0x18d446884a90962) (w 0x1140298051089a 0xe22022c4590012 0x2bc318805185c6 0x18e41c683a10bba)) (q (w 0x18cc1fc888109c2 0x9ca226c4c10952 0x222e3af84b1089e 0x18c423d871d0c69) (w 0x18bc44586290536 0x222e31c864109aa 0xfa2476c3c70a3d 0x235c31a48f987a2))) (q (q (w 0x12b425984c30c86 0x1164445809f11af 0x11343178045001e 0x115c3af81a6889b) (w 0x81446b488b8962 0xfe447b844d0c4e 0x11400784591116 0x11ec2a5444d8c5e)) (q (w 0x114186844c9117 0x17f2022c2db0c5e 0xf1c1e486430512 0x229e1e388a7089b) (w 0x18d4318890b0c65 0x12a41f784ad0406 0x18e4260863111e6 0x130c476864291af)))) (q (q (q (w 0x92c11948f38966 0x23ca47fc16711fb 0x229a480c4c31206 0xa1446148a78782) (w 0x130c45383e89207 0x13442a5850b0c86 0x134438e862908f6 0x59c446490b88f6)) (q (w 0x163e2c782ce921b 0x8ca467c47b119d 0x10440ab8911848a 0xcfc475491589a2) (w 0x23ae1f483ed078e 0x23cc25483ef1229 0x146446787590c56 0x18d440f890d0c52))) (q (q (w 0x11ec00184590c5e 0x189c318863305c6 0x23ce286854a919f 0x1bc01581ef010d) (w 0xd042ee863d0b7a 0xf940578339067e 0x134448581230712 0x61415e490b85c6)) (q (w 0x16f40f8806f010e 0xce419f83410c7a 0x18ac47583e50246 0x2404453890b052e) (w 0x2404256820908b2 0x18cc00284590c6a 0x230a453c2150c62 0x229c46748c38516)))))) (q (q (q (q (q (w 0x11446b86410ffa 0x18bc18648a78c72 0x11ac0b588de919f 0x237e013841c91af) (w 0xfe425484c311ad 0x23dc45348d785b6 0x18f2022c04511ae 0x109c38747198e32)) (q (w 0x23b2387c63d0e22 0x190c28584b308b2 0x1c3e3878638914f 0x9f446bc1330555) (w 0x23b619c83ea91d7 0x152a47bc3c707c9 0x109c20549018a16 0x24360d2875e9217))) (q (q (w 0x18e248ac3ef0e1d 0xb8c19847198e32 0x9fc06e825e922f 0x247609983e89237) (w 0xfa248fc33907c9 0xe5c41d4921825a 0x24960f682b69247 0x147a493c5510c85)) (q (w 0x153c25489298966 0xe341f2492b8c86 0x24a649484ac925b 0xf92497c92d1101) (w 0x18c419f892f0ffa 0x18f42a7892b0946 0x116432183c70a16 0x11416e846308c2)))) (q (q (q (w 0x11641e389290c5e 0x142c230863d0a9e 0x11416e84630c86 0xf92022c6350c5e) (w 0x9f412e4929867e 0x24be17183849257 0x168428183f71211 0xb3c2c6859b04ae)) (q (w 0xe441ca838f0bba 0x24c618083b69213 0x24ce31c84dd0c65 0xe141c689090ff9) (w 0x18b4187863105c6 0x110424b86370c32 0x1c4431c804506a6 0x18c2484c6331266))) (q (q (w 0x220449ac7fd125e 0x242416e836d06e2 0x1141a9862f0c66 0x8ca484c9330c72) (w 0xe5448e493782fe 0x24ee2ee862b1273 0xdc449ec36d1101 0x18bc484846105ba)) (q (w 0x13741a98935008a 0x242631c80450c66 0x18c249ac47b0c61 0x25061e3893f9252) (w 0x250e1af82db08d5 0x10744a2c1790a05 0x5a420e4947886a 0xb724a5c4351293))))) (q (q (q (q (w 0x24f623184bf127a 0x229a2c4c589059d 0x229e3178045127a 0x229c25580a11285) (w 0x11449e890907f2 0xbaa453c6350c5e 0x250e20d841d004e 0xe124a6c12307d9)) (q (w 0xd4c319874d0ffa 0x229c46982df008a 0x13ea453c90907f2 0x10c44a1494f885a) (w 0x242431788a707f2 0x190449e8926914f 0x11431788a711ea 0x229e1e083e4808b))) (q (q (w 0xfa247ac4bf0a5d 0x4d42de4909824e 0x140c0c182bc924f 0x254612a813f127b) (w 0x2f44a9c7a30465 0x137445b4955849e 0x17744a8862b12aa 0xf1c494838d072a)) (q (w 0x18cc388863d0c72 0x156c45bc6310a16 0x24fa4a8c6350c7a 0x23d444083c1071a) (w 0x156c4a88643097e 0xb3a4a8c63d008a 0xf1c31a49558b1a 0x12cc1f784a892af)))) (q (q (q (w 0x256e26684a892b3 0x15541f788b90951 0x18f431c842709a2 0x257609282aa9173) (w 0x18c417188b90e1d 0x18cc32086390ffa 0xd2c248470f92a2 0x10ae215840a9173)) (q (w 0xc6c4a8c4390919 0x247c4a8495f91ea 0x190c1e3855112c3 0x11431782dd12be) (w 0x2f4127873092bf 0x10aa398c71b0eb2 0x166c2d085a707ee 0xe441c782cf0b1a))) (q (q (w 0x18cc26e82e312be 0x1864316863108f6 0x18e422084970c6e 0x1c3c2718481061e) (w 0xfaa187c62f05ba 0x155c1f2442b878e 0x8dc39d88388b1b 0x1d6409a88b30712)) (q (w 0xa2c25182750c56 0x17f429785350512 0x16341e383c90c86 0x16f431987fd05c6) (w 0xc6c1a5863108a2 0x21bc2688339062a 0x18e4022830f0c82 0xc3e387862f05ba)))))))) (q (q (q (q (q (q (q (w 0x18d22d3c38d07d1 0x1cc4315430f861e 0xe5427f85dd04aa 0x22dc2a58961071a) (w 0x137418784c1008a 0xf1c28586390c66 0xef2387c639126a 0x2202398c51901ba)) (q (w 0x1cee32188f506ea 0xc3c26080450e1e 0x13042a8873a8e1f 0x1cec38786348e77) (w 0x21ba387c30f008a 0x97239dc719123e 0x14c1864839831a 0x12a245bc45308a2))) (q (q (w 0x245631c82e3122a 0xf041e3852f0c85 0x18d449ac58d123f 0x1ff448a886f0672) (w 0x1c3c31986410c62 0xf1c39d4915808a 0x130c32187fd0c6a 0x19042ab89150966)) (q (w 0xc3e022830f0e1e 0x9ba387c3c107d5 0x24d239dc0e9050a 0x69a48ac86f0672) (w 0x14c467493584ca 0xfe422887bf05b6 0x250a467c30f008a 0x24d429a895b086a)))) (q (q (q (w 0xc5c3df84b100a6 0x114431788cf05ba 0xc3e187804507f2 0x152a467c42d0919) (w 0x8ec157495f8a9e 0x8c4011822e92c3 0x2596130862892c7 0x2aa1fec2cd07f9)) (q (w 0xb2c1af4967812e 0xba616382e886bf 0xc32175c2c705d5 0xb2c1ae430d8592) (w 0x1ca6164872886bb 0x226a432c2a110c9 0x5340cd489b858e 0x100e20184288337))) (q (q (w 0xc22214c4070975 0x5340ce43098582 0x12ee20384bc833b 0x7fa25cc4070971) (w 0x52c0ae414f829e 0x7fe202845c82bb 0x57a1adc2c306b5 0xafc173414b8296)) (q (w 0xb9e0a883f482bf 0xfda1f9c15107e5 0x1d4441415182a2 0xfde05f88fe87eb) (w 0x1d82202c55b0e7d 0x213c366445d852a 0xf762ad83dc897b 0x89239fc50b1161))))) (q (q (q (q (w 0x5340c847618536 0xc0e16083028323 0xfa2427c50b076d 0xb0c2c248838abe) (w 0x16162ad83e48587 0x1f72458c46f0815 0x155c46447dd8aa6 0x23fe1ca88da9193)) (q (w 0x23aa4b4c4e10a95 0xe4c2c648eb852a 0x159e2b380008b1b 0x22b4c5690001) (w 0x15c40aa40018aca 0x15c62b981548acb 0xb3a0aac57502a9 0x162c16745738b0e))) (q (q (w 0x15d62da859c859f 0x15f22bcc5b50af1 0x16dc2b8457d8b6a 0x15ce2db85728ae3) (w 0x1622000c5b30001 0x16ac2cf45878b66 0xb3e2d582ce8b13 0x16622b6c59b0ad9)) (q (w 0x166c2b3458b8b36 0x16662cd89548acf 0x15a22bfc5830afd 0xb1417345698b06) (w 0xfce16283f285cf 0xb9a0a8c2c502a1 0x10041f942c58802 0x546200815085cf)))) (q (q (q (w 0x3a1f9c2cd07f5 0x1a740074583859a 0x1676353800e8b37 0x3a2cfc6a3001d) (w 0x1aa400745ab8c0a 0x16d634f800e8b67 0x11722dbc5c5001d 0x1354392445d8aa6)) (q (w 0x1d762ab875c8e4b 0x2322482c5511209 0x138447f48c989a2 0x25ae050835e92ab) (w 0x245e23a8305122d 0x152a4b6c4750a95 0xc141db496f8a2a 0x25ce02781a892e3))) (q (q (w 0x1dca4bac1a904e5 0xc141df497784fa 0x25ee057838692f3 0x152a414c23f1051) (w 0xdbc44e497d8a12 0x12ac1b884b0913b 0x260623b896e92ff 0x152a4c1c4770a95)) (q (w 0x11a4246498589a6 0x262612182aa930f 0x253a4c5c0e904dd 0x3042c1498d8982) (w 0x2741af498f8186 0x264e0b982329323 0x12b24cac82f0921 0x304118499786a6)))))) (q (q (q (q (q (w 0x209c2494999840a 0xa1c29a499b885a 0x213e182884e933b 0x267e29284590921) (w 0xedc24c84430a3d 0x268606e83ba8887 0x1f8a4d1c5110a95 0x42a4d2c0c30182)) (q (w 0xa2429949a7814e 0x26ae238854a9353 0x18e24d6c4cf0c62 0x7c00749af91a6) (w 0x26ce49786389363 0x24ba4dac45f116d 0x143c2a5492f86ae 0xb7c17189ae936f))) (q (q (w 0x26b64d6863c935f 0x26aa4dcc237055d 0x152a4ddc641099e 0xc1419849bd8a26) (w 0x12d432149bf88ee 0x270e4d5863c9383 0x12624e2c9810c75 0x119c29749c786ae)) (q (w 0x250a4e5c4c51393 0x260c31d49cd885a 0x274628883b6939f 0x11424e9c4c90a5d) (w 0x1d344e149d5862e 0x249c3b949d78c62 0x123c24681d10696 0x27664e78630924f)))) (q (q (q (w 0x128422681a708a5 0x276e1e0891f0a6a 0x11432084a11229 0x276c4984915861e) (w 0x245445b84510616 0x2764022830f06a6 0x1d3431f86350c5e 0x10c4493430b8c86)) (q (w 0x113414586290c56 0xf04232853504ea 0x220a48ac3c90bfa 0xc6c42249d9825a) (w 0x11424edc4a110de 0xc2c4eb49319262 0xf0422685348617 0x275e494863c889b))) (q (q (w 0x21be228831510dd 0x2776022862f116e 0x12844ed88731089 0xc3c22689d713ba) (w 0x1454314863b008a 0x18c4317830b0a32 0xc2e31f86430c6a 0xefc01f808b0ad1)) (q (w 0x26b2250c3050892 0x12842c748738a22 0xedc17082e5078a 0x11dc1828385070e) (w 0x117c16e863b06c2 0x18dc317845908ca 0xd424d6c6190c5a 0x10c4247848d03de))))) (q (q (q (q (w 0x152c23d863913af 0x125c1e089d305b6 0x133c2888357135a 0xf924d6c6310c82) (w 0xc9e1c283b7064e 0x18cc1ab8873135a 0x144432084cf0c62 0x26b616d89d690e7)) (q (w 0x190a4ebc5111305 0xd5c193487390e6 0x18d4439830a93b7 0xf4c1ea82dc8617) (w 0x24c24eec53510e7 0x24c618783f906a6 0xe92185c7fd0615 0x7bc24849df85b6))) (q (q (w 0xf9419c83410b7a 0x224e1ba889293c3 0x2786321845f13c1 0x13ac28f842510a9) (w 0xce426789e1096a 0x133c3fe89cf07ca 0x21564dd863d0c82 0x18ea4f0c1f10575)) (q (w 0x18b422c845f0942 0xb644e944a18c32 0xb842c784a10616 0xd5c1c3838505ca) (w 0x125c31686370c66 0xf141e08641099e 0x21541e386430786 0xc2e3fe89bb0c7a)))) (q (q (q (w 0x117c4e982d91359 0x11ec23b86390c76 0xf041e386430616 0x125c4dd863d10aa) (w 0x124417d848e8617 0x21563fe89288943 0xcda4d6c3f912b5 0xc0c2b083bd0072)) (q (w 0x5441c48411002a 0xcec2cc879f0b42 0xc9c1aa835907ca 0x18e400ac47b05c6) (w 0xb6417689ad1377 0x18dc220845f008a 0xc2c31f86190c5a 0xc9c1a988550c7a))) (q (q (w 0xcda42ac7fd0c66 0x26b617283890022 0xfc19e833b0586 0xc141de844907ca) (w 0x116442a863b08ee 0x18cc19386190c6e 0xfe431c48558ffa 0xb5c17688b7002a)) (q (w 0x18dc3178441061e 0xd4c31f86190c5a 0xb8c1624015864e 0xe401f83370896) (w 0x1e7c2d089ad0ac2 0xf9419e833b0b32 0x18ec23b8305077a 0xd641aa8855002a))))))) (q (q (q (q (q (q (w 0x18b431b8633064e 0x1d343fe830b0c32 0xe638b863a802b 0x1dca2b0c3f908a1) (w 0x844214479f83a2 0x1c2242ac4eb09e2 0xe24f1c385075a 0xb8c31f86391302)) (q (w 0xb3c2d68855084a 0x18dc4f182df05c2 0xf0c1e383c50c5a 0x18ec1fc89b48073) (w 0x18e448a854b08ee 0xe431e863f0c5e 0x190418587fd0c66 0xb3e00a83c70c86))) (q (q (w 0x116422f84490c75 0x113413a89648b5b 0xb0c01d85ad0a6a 0x26b41988337067a) (w 0xb8c1c283ad0762 0xe431e82cf08f6 0x190430c86370c66 0xf1c32183c50782)) (q (w 0x1d343fe830b002a 0xf40088568802b 0xd6c2cb83350662 0xe61c28389011e) (w 0x15cc2d2840309d5 0x5600a86348077 0xf621182f50839 0xfb2167c33f0b09)))) (q (q (q (w 0xa1c13842f5867e 0x18f421d87668617 0xe121adc339067e 0x11342c643ad8a7e) (w 0x243446843c58c6a 0xf4103816b0fc6 0xc3c31783f90962 0x109c4ac88b082d7)) (q (w 0x5ac31c871905c6 0xd6c1e2845f0c7a 0xfe44d7416b861e 0xd4c1d682e30c72) (w 0x18cc29f864102d6 0x18fc28c86290ffa 0x18ec28586430a22 0x5600a86350a2a))) (q (q (w 0xfe42b08317116d 0xd6e106827282d7 0xf1617c82fd0ecd 0x9c2201c3010e11) (w 0x15a60d284eb81da 0x26ca2c2c0db0f0d 0x25cc137459786a6 0x16b638b86388b4b)) (q (w 0x261a38cc46b08a1 0x8ba3a6c2d7085e 0x24c05547878406 0xcca42ac0d701b2) (w 0xf441f548b1860a 0x234606d825e916f 0xaf248ac2370555 0x23b44cd495983e2))))) (q (q (q (q (w 0x25ce19f83ea92cb 0x18e4445c4d71115 0x266e12482b6930f 0x13fa4d7c38d07d9) (w 0xaac1f48237071a 0xf341c783e49367 0x106c1798942936b 0xe8c1d082dc93cb)) (q (w 0x27a612a82bc93cf 0x1c361ba831b0e19 0x27ae16c843710e9 0x27b6247817f0a05) (w 0x140a4f7c45f085a 0x27c10649f184aa 0x140a4f9c26d04e2 0x18f421689f584ae))) (q (q (w 0x1cfc23d84710c72 0x276c1ca85dd002a 0x144426c8643078e 0x8d24fbc63f0c6a) (w 0x27dc31949f98402 0x222e288888a93ef 0x5426c89ef1385 0x27dc31f86350a22)) (q (w 0x27de126850293df 0x27bc31949fb886a 0x117c21c89ec93df 0x27f601780d693db) (w 0x261a4ffc4250ecd 0x18fc31a851113de 0x11ec23887d2930f 0x27be05786268fa7)))) (q (q (q (w 0x18ec31f89d70c69 0x13643194987930e 0x261c500c63f13af 0x14444ed8632930f) (w 0xf1c4c3838d0c7e 0x10541194a038c6a 0x281e1c68882940b 0x275e31f89d71405)) (q (w 0x152a501c4f91409 0x18d428887d38fa6 0x124a502c0150c7e 0x9444d4a098672) (w 0x283606d81209417 0x249c3154a0f815a 0x9d414582dd0c52 0x117c29a8893089a))) (q (q (w 0x17f41e0862f078a 0x18cc4ed89c30792 0xe3431f86350a22 0x28144eb8643130e) (w 0x11341ff89e4889b 0x261c3178a01140a 0x249e26b892e889b 0x18d4226888b0c71)) (q (w 0x114498444d8c7e 0xf1c497c9331117 0x24c631a82fd0a7e 0x261e31783f913c9) (w 0x113449889c39266 0x14fc219888a9263 0x544998643078e 0xfe44a3488b889a)))))) (q (q (q (q (q (w 0x189c26f863913af 0x544458503049a 0x18d43218931089a 0x11448f892e9117) (w 0x12fc4e1853f05fa 0x1140b588f4923f 0x24cc022c62f0866 0x18d425f891f09f6)) (q (w 0x222e00a844d1116 0xb3c31e842d1265 0xb3e1e3838d002a 0x259248fc3c71251) (w 0x24742ee492f84fa 0x13f4124824f0c56 0x1d32498c3c7002a 0x8c405e83a705f2))) (q (q (w 0x24c426084f70946 0x18f44f284e10c4e 0x1134167838d123e 0x18cc26e8639002a) (w 0xb3e317888b0c86 0x1d3626e84350c71 0x1d3448fc24d09f9 0x12fc31984e10c4e)) (q (w 0xb3e00a844d059e 0xcfc49483830e0d 0xf1c182842d0c7a 0x24ea383c4dd0c72) (w 0x54281824f0492 0x13843138707078e 0x18ec00a86430c66 0x1d3625f88808e0f)))) (q (q (q (w 0x5422682cf0e0e 0x2fc4c942cf9116 0x222e101826e8e0f 0x52167c2cf0c69) (w 0x1f4e167850b0fa6 0xc3c4c382ed1375 0x186431686370882 0xc9c1a9844d092e)) (q (w 0x273c30cc2cf071a 0x142c1e386330fa6 0x18b63218635059e 0xbf40228597061d) (w 0x1862022c633071a 0x18e4171838d13c6 0xb3c3168045130e 0x165e319844d002a))) (q (q (w 0xe8c2ee820313dd 0xe241a9830f095a 0xe3428c83ad0c52 0xf04422863c875b) (w 0xb8c1d686190b2e 0xb3c02289870c72 0x11343168015097e 0xb3c4e286350c66)) (q (w 0xb3c2a540458c6a 0x275c31d42cf8a16 0xb3c23d84770c72 0x190c0228015089a) (w 0xb7c17185ac859f 0x1d341678634875b 0x5600a844d008a 0x116254896b0955))))) (q (q (q (q (w 0xb3e0a885750ac9 0xe12226c46105b9 0x4c42ee459786ae 0x186626282dc8b5b) (w 0xb72316c39512f5 0x4ac1f546379396 0x24c6287896c8fa7 0xe1c1c2801702bd)) (q (w 0xf1444983a4802f 0x12d43ce415f88be 0x15ce2b985909267 0x15aa2c8c2d907b1) (w 0x16bc25c493b83b6 0x224c16e44b98b32 0x124a1e2c45f078a 0xb5c4ef459982fe))) (q (q (w 0x25ae21888bc8b5f 0xe224b6c20704e5 0x7d424f498785be 0x26ee259849c9327) (w 0x247a4e1c43513e9 0xb6c23349c5886a 0x273e1ab83869397 0x152a00ac0150c61)) (q (w 0x1d7c13749d78e96 0x20ee25a883a93b7 0x13ea4efc3970c81 0x7b424949e38a4e) (w 0x19042af862b0872 0x27be2ad863d0aae 0xb74129837709f9 0xbe421c88bd08ca)))) (q (q (q (w 0x19042af862b0c5e 0x190c2ad863d0aae 0xada500c9ef0aa2 0x122412985050a52) (w 0x27bc5008439117a 0x155c320855f0c56 0x1544321855b0c7a 0x14bc38684fa8913)) (q (w 0x28061e483bc93df 0x882502c357076d 0x94c2814a11815a 0x14bc279848c9427) (w 0x122400a4a1588ca 0x12261a488b6802b 0x13f450bc3770995 0x286e29e894c9433))) (q (q (w 0x8bc11980c1041d 0x287e1e88522943b 0xae21d6c3ad0711 0x250431a4a218276) (w 0x250631e80150a7a 0xf72511c38d0c86 0x10322d6c0bd0b5a 0x14f449f4a2587de)) (q (w 0xd241f5493f802a 0x1ff2514c5bd144f 0x18f44ab893f127a 0x28ae29e83e8927f) (w 0x28a2516c3950c65 0x48c00a853d0282 0x190c511893f0c7a 0x1ff249fc64312ae))))))))) (q (q (q (q (q (q (q (q (w 0x190c49f894104a6 0x8c04e800e927f 0x7340b883fa9283 0xa242ff43fb8342) (w 0x255e1e383c90cbe 0x1932511c5150cad 0x220a514c65708ee 0x67c1384a2f8792)) (q (w 0x28ce072878c9463 0xfb251ac18d0375 0xf444414a37872a 0x28ee121865c9473) (w 0x9ca51ec3c907d5 0xe744824a3f8342 0x290e1fc84569483 0x1942522c12707d9))) (q (q (w 0x39c5194a47878e 0x29260d282729467 0xab2525c3950c9d 0x14343224a4d83ba) (w 0x20862848820949f 0x148a528c1d70559 0x294e14082ab0422 0x1f2a52ac3c913b1)) (q (w 0x135c4de47cb8696 0x29661a085be94af 0xe343fc81e907ca 0x196423f86270a76) (w 0x4cc4894a5b88e2 0x79c0f486470b7e 0x192c4f385df0ff2 0x196416b853b071a)))) (q (q (q (w 0x297623f862708e2 0x14ec1e783cd0075 0x1924238847b0a8a 0x296c176838d0ca6) (w 0x197c52e865d096a 0xbe423886590ece 0x11dc32b87170cb6 0xbf4179847b0caa)) (q (w 0xc9c327403b8c9a 0x14ec1e388bb0c9a 0x196c1c685450a82 0x275442242ed8ca2) (w 0x57c21684f307fa 0x197c3b3845f078a 0xbb6514864b05da 0x12a2193c47b0c99))) (q (q (w 0x19521e6c37706da 0x11fc3134327864e 0x12443df864d0382 0x108c1e682dd08c2) (w 0x192c176832707f2 0x1932176ca290076 0xbb6176865908e2 0x23da038c0710399)) (q (w 0x194419c83278a76 0x10840e0848e8c93 0x194c21683a48ca7 0xb6c18e831508aa) (w 0x11ec32a82ed0076 0x11fc31384710cb2 0x2114324865e874b 0x1964176870d071a))))) (q (q (q (q (w 0xe9416e837708e2 0x72a176c64b0076 0x68413843a583d2 0xbb6176864c8c93) (w 0x732329c3f90799 0x28a2245c4150916 0xdb41af42ed85da 0x27560d581ce91ef)) (q (w 0x732514c1ab0391 0xd043954a5b83d2 0x79c0f486470b7e 0x14ec1c684930e57) (w 0x11fc31384710cb2 0x59420e4a5d8c9a 0x73420c894294bf 0x29741a881e900e6))) (q (q (w 0x1954176803b0c96 0x189c238865908f6 0x226a01dc64d08fe 0x105c0e684198042) (w 0x14ec1c6803b0e56 0x196423d865505da 0x193423f862708e2 0x196423084908077)) (q (w 0x1cac23b865708e2 0x196423f86270a76 0x104c228441788e2 0x105c18a872b091e) (w 0x189c01d846105da 0x1954238865908fe 0x193423b865708f6 0x264201dc38d0a76)))) (q (q (q (w 0x3bc3c642ed86da 0xc64186441381e2 0xeaa20bc45708a6 0xaf21d4c3a905b2) (w 0x1cae0f583ab84a2 0xb724c8c20704dd 0xfe432989e505fa 0x29760a082bc8ca7)) (q (w 0x9b2530c1650391 0x2962531c271013e 0x2966313864d00e6 0x273a532c33f0c99) (w 0xd0c2df49cf89b2 0xc141de4a678cb2 0x29ae0cb844694d3 0x1032536c3ef0895))) (q (q (w 0x20b42114a6f884a 0x29c64c98234905b 0xaaa539c31506a1 0x8ac1394a758476) (w 0x29e604d800e94ef 0x104253dc2090961 0x67c1ad4a7d87e2 0x29fe0b7823286b7)) (q (w 0x17b2540c1570449 0x4a444f4a838266 0x2a160d384568253 0xaba543c2fd0841) (w 0xc841ec4a898f1e 0x2a3629985311517 0x21f2547c1d70ee5 0x75c4b0487d831a)))))) (q (q (q (q (q (w 0x2a4e0ad840e9523 0x97254ac0650379 0x842114a97832e 0x3043b74a99803e) (w 0x240624a9b8186 0x227c3044a9d8006 0x2a7e0c68846913f 0x8cc11780c314f1)) (q (w 0x2dc05d877a9543 0x2a960ea82ac9547 0x1232226c7f90899 0x12fc022448d886e) (w 0x12fc44083cd154f 0x114c18c84569553 0x23ce2a788f28633 0x1ac2555c3cd0089))) (q (q (w 0x2abe35f8aad920a 0x171a558c2e30669 0x1ebc3234ab3867e 0x156c17a47af8e36) (w 0x42415e8292956b 0x2ae64828680956f 0x13f2316c4e10c59 0x13843604abb82fe)) (q (w 0x2aac4404abd8ca2 0x24ae286892a9557 0x2802201c40308ad 0xa6c3284a018a86) (w 0x1d40e54abf8cd2 0x14f41f54ac1833e 0x72402489b09587 0xc1450049b18396)))) (q (q (q (w 0x2b1607882709403 0x2b1e1388a631361 0x1332564c3570939 0x1dfa565c4ab12fe) (w 0x19fa566c07500ee 0x249c3454acf8726 0x1042568c67d0d02 0x2b4e2a4854705c6)) (q (w 0x2b5607780f10efd 0x22c256bc34107d5 0x2b662a488b18682 0xffa3a0c7410cc1) (w 0x2b342118235040a 0xa6c14e86470c56 0x2b5c33e4adb8cf6 0x2b7e01e82ea95bb))) (q (q (w 0x1eba570c4230042 0xfe42114ae38496 0x1a14171867e95cb 0x2ba61fc841c95cf) (w 0x19f2575c17f0399 0x2baa576c67f05c6 0x5e40e44aef82f2 0x684579c17f15e3)) (q (w 0x191c14d866115eb 0x94457182510496 0x2bde0958a3c95c7 0x1ec257cc5430f89) (w 0x170a57dc06315b2 0x18c03987b11162 0x1a1c57787af0a92 0x94412587af15c6))))) (q (q (q (q (w 0x12b41b7835e9163 0x22c43404ae38a66 0x215c26448b184a2 0xf441e3860a90af) (w 0x1afc56c86f695df 0xf2431a4afd8dba 0x2c061e48ad695ff 0x1cc32b8ad90b7d)) (q (w 0x7240e681a100c6 0x191438d817f02f2 0xa5c328864d052a 0x72a38dc24b1162) (w 0x215c26348b182fe 0xd041a486b8898f 0xf1c1e4861690af 0x180451e86689607))) (q (q (w 0x2be61e48af8960b 0x14f41ee8ab307d9 0x17f409385dc9567 0x1b6c1ce85ec960f) (w 0x1d063ac87409613 0x244a585c3430669 0xd0445b49138a7a 0x198414d8646961b)) (q (w 0xf243004b0f8e8a 0x2c4e22f848e9623 0x16da58ac2690575 0x2c5e03b807300ea) (w 0x2b0a58cc53d11f5 0xa5c32b4ac38682 0xa5c3b84b1b8d0e 0x2c760d88077159a)))) (q (q (q (w 0x9ba58fc8fb0c05 0xa7c3284b21841a 0xf4436e4b238c6a 0x1aea592cb030c16) (w 0x14f4277485b90b6 0x14f441d4b278a8e 0x18f241dc3970a8e 0x18ca594c659053e)) (q (w 0xaea595c64f053e 0x12fc2984b2d82fe 0x2cc60328334965f 0x1952599c3f10ca9) (w 0xc7c0304b3585c6 0x17fa59bc081010e 0x5fc15d82851212 0x177c1ca87af0a7a))) (q (q (w 0xaec4ab8b2b0e36 0x255e32887af02fe 0xc7423483ad0c7d 0x5fc45e883b0926) (w 0x24fc1298641030e 0xe5405785470c86 0xeb638d829f0bba 0x18c41d682871659)) (q (w 0x255c14f8b2b0f5e 0x16fc53287d2875b 0x24fc581829f0bfe 0x1ebc14382850a7a) (w 0xaf40f681eb1652 0xae43d78b23075a 0x16fa1d6c3ad0f5e 0x33a3e9c5bd053e))))))) (q (q (q (q (q (q (w 0xb440cc0d71032 0x77c15e483b8176 0xaf2532c25112af 0x2cb60ef8b2984a6) (w 0x119a59cc02d01ad 0x28042f94b3b8642 0x1c6c2f685d90bd2 0xf245344b3d8572)) (q (w 0x180c340867d0d0e 0x6841348b3d0a86 0x58c0e74b3d81b6 0xeb414b8077167a) (w 0x7340ef85e2967b 0x2cf409080230176 0x2cf61d68077052e 0x206259fc7990579))) (q (q (w 0x2c6c0d081cf0036 0x36c38d80051402 0x17fc328864d0242 0x2cfc1d680770176) (w 0x6c459e85df0e36 0x2bec3284819875a 0x1c6c59f80730b7e 0x1e3259ec3ad0362)) (q (w 0x48405b81cb033e 0xff25a0c413075a 0x6844b6841714c2 0x1d43b88b3d1636) (w 0x104c38d8b3f1682 0x206a59ec3ad0362 0x2dc59fc273012e 0xeb40d881c30ee2)))) (q (q (q (w 0x73a3b8c4130e36 0x2dc3c6819f02ee 0x177c59e87710242 0x1dc640c83ad0826) (w 0xeb459ec19f1099 0x2d044ab877e9683 0x2dc0904b43875a 0x1c6c5a18b4581de)) (q (w 0x1c6c4ab8b1c9687 0x70c59f4b47875a 0x170c0958b00967f 0xaf430186810cfa) (w 0x2d1c07780b7167e 0x14f438d8b4300e6 0x2b642f64b43875a 0x18c13981a10be6))) (q (q (w 0x1cc2dc80ef0bd2 0xaec1328af0968f 0x22140ef82bd168e 0x2d0c2f183ad00ea) (w 0x2bc640c8771052e 0x2adc5a3c1790399 0xa1c02e83db03be 0x484049809b04de)) (q (w 0x221202ec00901de 0x1dc414b8b431682 0xaf255bcaf11032 0x1740f28b49968e) (w 0x2d0c2f18af1156e 0xeb440c8771052e 0x20660ef82ba8ee3 0x178c55bc285075a))))) (q (q (q (q (w 0x2bc63b885df052e 0x1a145a1c341122d 0x1ec433f86810b86 0x16fc09a89129697) (w 0x68458d8b4b052e 0x5ec0c481c90842 0xe3444d82bd0f62 0x29406780d3167e)) (q (w 0x3a4578871b016e 0xeb403980770ee2 0x77c14282b4967f 0x1dc41d68b3f163a) (w 0x10aa59fcaf10e36 0xa5c33d4b4b8692 0x2ec3c6800f12ae 0x3a45a281211682))) (q (q (w 0x1dc4578871b167e 0x2bb41c44771875a 0x60c2108af18d0a 0xe2259fc67f072a) (w 0xe540c18421166a 0x2cfc14b864f0c9a 0x3140128023039a 0x151c58e8121015a)) (q (w 0x3a43b880c7075a 0xaec0e18270966b 0x2ade55b8b34967f 0x16d459ac1a1082d) (w 0x1f9c2c1877b15b2 0x18c03b8075162e 0x8c3f64b41875a 0xeb45a08121018a)))) (q (q (q (w 0x1952062c771018e 0x28aa5a0c685052e 0x2d3e33f8b4d872a 0x2d3c14b8b4d0c9d) (w 0x17fc14b8602969f 0x2d4e1e48b4e96a3 0x2d4c3284b558d02 0x2d440938b55052e)) (q (w 0x2adc3b880c516a7 0x2d561ca88fa818b 0x194432381250a7a 0x2d525abc7710c9e) (w 0x19fc3408b55824e 0x14f45a88b57052e 0x115a5abcab70ee2 0x77c4d84b598342))) (q (q (w 0x183c5aec1a116b7 0x2d7436346058c0a 0x1c5ad4b5d8d2e 0x2d543d586d50342) (w 0x265a302c60516ba 0x14f43024b558966 0x31455b8771075a 0x77c5ab460596ae)) (q (w 0x2c544d84b5b875a 0x1c5ab80c516b6 0x28043494b15875a 0x16ac30280db001e) (w 0x3c458a877b156e 0x5e415e40c5818a 0x2ade14b86808c0b 0x2d241d64b158ca2)))))) (q (q (q (q (q (w 0x2d5c0f2805c96af 0x1dc45a983ad018a 0x1a3c14b865e80bb 0x2d5e0988b4e96a7) (w 0x2d6e2df82970b85 0x2ade52383c7156d 0x19fc57683950711 0x5945a08b4f0266)) (q (w 0x2d5c5ad81e1039a 0x1cec1448b53156e 0x2b404d826f00ba 0x1dc41d685470242) (w 0x2d4a02ec0c501de 0xd0458a853d0856 0x1cc5ad81310f62 0xa2451e8b50956f))) (q (q (w 0x2c5429e81a104e2 0x2d3c57d8b1a969f 0x2c541a08131156e 0x3bc3b887b116b6) (w 0xeb402e8073018a 0xc2c0e182ba956f 0x3bc59f4afb850e 0x1b5c3e786d2967f)) (q (w 0xe2441082df05c6 0x194436080af072a 0x14f436a86b10dba 0x202435c4b4f8a8e) (w 0x14f456c81871042 0x2d5c5a686c696af 0x174257ec13115fa 0xc1445f81871012)))) (q (q (q (w 0x2d3c57e85cf0b8e 0x2bec03980630ee2 0x3bc0d08b3f04ea 0x70c55b82bd018a) (w 0x2bec59283ad00ba 0x17459f828501de 0x31655b83ad018a 0x2adc1d686050391)) (q (w 0x2adc1d681df018a 0xeb61f78446818b 0x1dc62988b3b0a65 0xd3a55bc16300e1) (w 0x121e18e82fb090e 0x29e400e80230399 0x2bf6119822f15f7 0xdec439831b07b1))) (q (q (w 0x2cfe0be84fc9677 0x2cfc26583770f45 0x2d3e16d8350969b 0x2d5e0e6804b0355) (w 0x2d760bf817915e6 0xada5afc4a307f9 0x157c1574b61850e 0x2d964bf82dc96c7)) (q (w 0x2cee2988b3b0a69 0x26825b3c42d091d 0x157c2a549a18a32 0x2dae1298b6096d3) (w 0x14c246bc55f11ad 0xd5c24f4b6d88be 0x2dc62af896096df 0x22925b9c25309f9))))) (q (q (q (q (w 0xd3416e4b758266 0x2de621a841c96ef 0x7325bdc4730a95 0x8ca5bec41d0306) (w 0x14d25bfc41d030e 0x155c3814b818782 0x4cc5b84b838aa2 0x177c14d8a4a96e3)) (q (w 0xe5c2d94a4b8536 0x9242814b85910a 0xe4c1ca85f8970f 0x2e2e1ce85ea9713) (w 0xaf25c4cb890d9a 0x292c0ef8b8d848a 0x178c1ca867e971f 0x2e3e14a8b8f1723))) (q (q (w 0x129625280a1041d 0x2e42207c2e3081d 0x9245c44b91852a 0x26861e489a09727) (w 0xe543574b958c2a 0xe542f94b978bd2 0x2e6e1ca85f69733 0x2e4c5c4811712a5)) (q (w 0x2e445c78a4b071a 0x12e02581c892a7 0x1772409c3c71025 0x254e14e8953145a) (w 0x2f406b81810579 0xe343a08627027e 0x5841194a4b8e36 0x2c3c5c8c0bd171f)))) (q (q (q (w 0x4fc4ab4b938e36 0x292c5c98b9d8e36 0x254c14d829d04b2 0x12e02581cc92a7) (w 0x1132525c32500bd 0x140c40484fd06ee 0x60c0be81cc889b 0x2e7e21c88089727)) (q (w 0x28c23fac0c10fe9 0x7041384ba181e2 0xe540284ba3856e 0x4fc4428697015e) (w 0x594325805d0b36 0x151c007869302c2 0xe342818b8880bb 0x2e9e0be8a2b174b))) (q (q (w 0x2e9a5d4c16507e5 0x4ec09f8287164a 0x3bc0908ba30246 0xacc560405d80ba) (w 0x2e860788ba10242 0x1765d0817900b9 0x1c6c06989670461 0x165c1c683950bce)) (q (w 0xb2c16a88ad0d4e 0x160c3b787e705c6 0x1eac077859b001e 0x4840b780e901e2) (w 0x1e325d0c547018a 0x3433d829702c2 0x196c1718a7c9747 0x15242a3864f0c9a)))))))) (q (q (q (q (q (q (q (w 0x2bb453e868a974f 0x68458d8ba7052e 0x5dc0b281cb1682 0x55c2a485470ebe) (w 0x15242a38410974f 0xe141ef83b68823 0xc142a38543122e 0xfc434584b106a6)) (q (w 0x55c5a08aed0822 0x59458a867d0cfe 0x1fd413981a11636 0xcfc24986588823) (w 0x5f45a089170672 0xa5c327864d02ca 0x2c6c0e08b150822 0x10463fa82730342))) (q (q (w 0x10441f788c50f61 0x9cc0c681a11636 0x3c3fa8b15174e 0x1742a485431746) (w 0x2b0202ecba10226 0x25e202ec05d02ee 0x2cd434f44118a86 0x22b435383570822)) (q (w 0xa5c16586930826 0x2b5400785830ede 0x36c07887ab01de 0x1760bc805c8827) (w 0x1ec632782970cfd 0x161c2bf81530339 0xf3c18485930b2a 0x14344da83e50082)))) (q (q (q (w 0xb842a581bb0a16 0x156c19983350582 0xa1415c4041867e 0x11e43ab415384aa) (w 0xb0609682ac833b 0x2ec3c642e184f6 0xa3429a4309816e 0xe9a1e7c32500b6)) (q (w 0xffa2bfc2d705b6 0xb2c4a043ff859a 0x164e0a4872a8b0f 0x54a2cac3931715) (w 0x2f41844153828a 0x1d5e2a989768613 0x2082499c54d1265 0x2c743d748218a9e))) (q (q (w 0x246e285891a9283 0x25ca2cbc4d90b2d 0x145c53549738ab6 0x23ae2a888ea92ef) (w 0x2a4225cc4070971 0x4b451c4979852e 0x248e2708922936b 0x147a457c54d115d)) (q (w 0x156c4d5451f8a9e 0x29ae2a985229473 0x112a4c4c5571311 0x154c5294a918a2a) (w 0x2c6e2a88a1e94a7 0x258258ec2990375 0xa544954b8b852e 0x2e86236895e9257))))) (q (q (q (q (w 0x2dc25d1c55707d9 0xa6439b4b71852e 0x2eae2ac8994974f 0x102416c4d51059) (w 0xa54497404188e6 0x114c029830c925f 0x11e44bb4bad88a2 0xd6e004835a92ef)) (q (w 0x20ea4bcc55d12f1 0x141c457483b800a 0x2ebe23b88c4915f 0x262245bc551116d) (w 0x1c1fd49898266 0x2e862848ba087f7 0x2e9a498c4d71261 0xc8c1e74ba78aba))) (q (q (w 0x24be2af892e879f 0x152a4b2c55f12c9 0x13644db4bb18ab6 0xb8c1a08b309767) (w 0x286e4a98a1a9663 0x4c42ef871b12ad 0x286c4a9853d07da 0x189c03985bf161e)) (q (w 0x2ed614d8259053a 0x2c3c14d829d0f31 0x189c5878b4904b2 0x2ed414d8259053a) (w 0xc0e1aa83028f33 0x1c5c1fc88df05d5 0x203e001880e86ab 0x299a3ccca1b0f31)))) (q (q (q (w 0x1e6246fc1e503ce 0x2e4c2494a67867e 0x2c3c46f8a670cb2 0xa6c12c829d0c4e) (w 0xa6c32687990672 0xa6c14e879914b2 0x23e23cccb8d0537 0x254c51548df8a7a)) (q (w 0x6600c815c94b3 0x48c2fe8aff14b1 0x57614e87990276 0x1fbc0b080751451) (w 0xd042eb4a2988be 0xd043034a598d7e 0x296446f8a678b76 0x12440ae8a2912a6))) (q (q (w 0xa6c12c81410276 0x5763cc81230672 0x1dfa3cccb570391 0x2e4a514c00b001a) (w 0x19f41a085c300e6 0x9640ae8741052a 0x10e4249415d9412 0x2bfe2cb86809413)) (q (w 0x113c20e868515da 0x19fc3458187091e 0x7245508235040a 0x9643a0829512a6) (w 0xa6c0608009001a 0x2ed629e83e496af 0x2d5a5dbc3150619 0xa6c12c874102c2)))))) (q (q (q (q (q (w 0x2ee6493868096af 0x1d045ddc1610399 0x1a125dec29b04b2 0x18c0ae85491562) (w 0x2efe14a8bbd0cfa 0xbac10283ff0079 0x2efc0b78adb046a 0x9643a08295177a)) (q (w 0x2d5c14d80c1000a 0x48256dc2950cfe 0x25364a9853d129a 0x254c2a382e311ce) (w 0x19fc0b7868502ba 0x7340b6877f009e 0x2b6c566829b0396 0x19f414a82590e82))) (q (q (w 0x45c15e4adb852a 0x2b6c3f7829a96af 0x286e0ae8a1a977f 0xaf438d8b0707d9) (w 0x2b6c0ae89530a7a 0x2e320aeca1b053a 0x2efc0aec15d0276 0xaf250dcadb0536)) (q (w 0xb8c3774b078232 0x4541194bbf8d7e 0xa6c1228161057a 0xa6c0ae8adb1436) (w 0x74119411595b6 0x150c29e8a1e82bb 0x287e09d82909437 0x2f061248adb857a)))) (q (q (q (w 0xa3a558cab10cfd 0xa6c12c84bf1782 0x247e48f829a9783 0x61c5c989991599) (w 0x9643a08bc1123e 0x8ca48fc2950536 0xaf40be8bc3822e 0x2f0448f824909fa)) (q (w 0x2b345dd491f8536 0x81411a4bc19332 0x2f1e5668bc58182 0x9643a0824d1781) (w 0xa5414d891f1336 0x247c1268a1c923f 0x2ac25e0c29b04b2 0x5bc34282950a92))) (q (q (w 0x1cc2e1834300c6 0x1d04344829b0cfa 0x4545e0829504b2 0x2bb457f867e9563) (w 0x2ac40e6816f0d0a 0x254c12c87410d16 0x2ac648f829b052a 0x24d600487ef1269)) (q (w 0x16f431883431299 0x83c49a81cb0c7a 0x50408981170462 0x45414d829d04b2) (w 0x92415e899b123e 0xaf408c8ab10536 0x247e14d8ab10492 0xfb455988570ba1))))) (q (q (q (q (w 0x10142de49358a7a 0x49c301494d8bba 0x1a14213840e9337 0x15242a3815702de) (w 0x9643a0829b052a 0x178c0988912881f 0x19fc2078afd0e36 0x247c346829b12a6)) (q (w 0x170c566800d00ea 0x1d0433e8bbd00e6 0x45414a868904b2 0x244614d8911081f) (w 0x12c488801d0ac5 0x158e14d87e1039a 0x2f421f80350315 0x7453c82d100e6))) (q (q (w 0x12c0e68233045e 0x167c3b2859a887f 0x151c29e80770b66 0x8dc48f811512a6) (w 0x247c08a843f178a 0xa6c2b1804b039a 0x151c29e8764887f 0x103c122829a8ac7)) (q (w 0xa6c12c843f143a 0x1d962a38050887f 0x244637784270e05 0x1d40e5804f0241) (w 0xa6c0b0843e923f 0x2ac61e485ca887f 0x1d8e2a485470ec5 0x2532559c89d0089)))) (q (q (q (w 0x254c5c6813f0282 0x45431e840f0536 0x69a08ac29d087e 0x103e228805380a6) (w 0x14c2b0443f88a6 0x4ec48740538f7e 0x25364a98bb4921f 0x9140bb85ad0465)) (q (w 0x45414a862b12a6 0x16b614e85bd0536 0x16b257fc37f0151 0xa54315811503d6) (w 0x10b427e45ad853a 0x18ac0f68114971b 0x18f25dec29d052a 0xa7614e8bbd0b5a))) (q (q (w 0x16b6550816d001d 0x171a5dec2950cf9 0xd2419f8bbd03ca 0xefa5e0c29d022a) (w 0x2f2e2a18bc986ae 0x11ae229831908d5 0x108a5e6c17f0229 0x2f0448b4adf95be)) (q (w 0x25365e0894c979f 0x28a23cbc4bf0f2d 0x68c1198aa10186 0x1e5c1fe4a298382) (w 0x25341e3868f0806 0x2f3c3438a2905c6 0x45414e84090cfe 0x1a045de82950536))))))) (q (q (q (q (q (q (w 0x29b456f4403852a 0x5bc2a48543060a 0xa54343829d0536 0xfd43eb867d031a) (w 0x29fc55080c300ea 0x100c342816f0fc2 0xa7414d82950d02 0x100e5e682950d1a)) (q (w 0x100a4a6c0070edd 0x100e14e811503be 0x28a614e81df0229 0x1a140ab8aed0ec5) (w 0xa6c14a8a7f0466 0x5fc2018a29053a 0x261c3ea4403822a 0x4544a985470306))) (q (q (w 0xa6c201867f015a 0x151c5788295053a 0x100c33f80ad12a6 0xa7408a81df052a) (w 0xa6c0f186888537 0x77c14a8115053a 0x2c9a08ac115053a 0x22242994295873a)) (q (w 0xa7649386dc8537 0x100e2a3853d118d 0x9ba030c32500c1 0xe4c51547638132) (w 0x254e22f899c918f 0x2b2a4cec44f091d 0xe5c3b24a298406 0x2bc60bb878695db)))) (q (q (q (w 0xada593c3f1093d 0x2f061298bbd83be 0x2b1a5e6c0af139d 0xb4c38c4bcf8342) (w 0x20825e8c2cd0592 0xf444b94bd3878e 0x2f5e141882097ab 0x9b25ecc16907f9)) (q (w 0x941194bdb8406 0x1e1c011823097bb 0x2e241f44bdf8406 0x151c29e885c97c3) (w 0x2f8e263853090bb 0x1dc45f189cb0991 0x57600f815c9397 0x2f9617d82f90a05))) (q (q (w 0x8ba265c2030995 0x5a41194be782de 0x2fae0b48ade97d3 0x2d561dd8b550a45) (w 0x29825c3ca19170d 0xb8c01c4bed83be 0x2fbe1c983e88073 0x2fc627e8a170a05)) (q (w 0x2fb25f9c253086a 0x3142f04bf58342 0x30c4424bf7822a 0x11c42f44bf98182) (w 0x2ff61258b8e97f7 0x123c249846506a1 0x300608a826097ff 0x300e27e8529091d))))) (q (q (q (q (w 0x301623e84790dcd 0x18a600a81150c51 0x22f254bc115152d 0x249421c84fd0a52) (w 0x301e25f84fc924b 0x145c0cb84790891 0x302e28b82609813 0x303608a829f0c89)) (q (w 0x9b2401c5131005 0x94c4924c0f850e 0x55c0c681c89823 0x30561ca89ce9827) (w 0x143c3374c17815e 0x137c3754c198a26 0x7f426d82209837 0x307e2ab83ea983b))) (q (q (w 0x30862d583c90ef5 0x308e09581270b71 0x309608a84db1085 0x152a421c1151085) (w 0x4544794c278aae 0x30a60a082ba91e7 0x242a615c11504bd 0x7ec1124c2d85c6)) (q (w 0x284a045c1150116 0x3042d64c2f886a 0x21fe1ab887e9863 0x1b2a619c1150a95) (w 0x1b9a61ac4db09c2 0xcd419982e3060a 0x219c3828688986f 0x11fc23c86b68e0b)))) (q (q (q (w 0x2140c0808290cf 0xb2c16a895a810b 0x314332495b859a 0x80c2564c39822a) (w 0x30f60258aa09877 0xcd261fc0730749 0xef2620c2e308f6 0x9041544c438a32)) (q (w 0x31162a3853904ee 0x482623c1630399 0x312e03b8c498176 0xb3a626c1350559) (w 0x1b02167c51304f2 0x9dc1554c4f8a22 0x24ec2d84c518482 0x13b41cc82130852))) (q (q (w 0x1b02109c2ab09e2 0x11b42a54399878e 0x1da60c187688853 0x6e40dd80130295) (w 0x52e01e82dc8027 0x4e2b285790025 0x30d4629c3f90d89 0xfe43654c5589be)) (q (w 0x315e366874b099e 0x109c48580190819 0x9042b285790033 0x242e28586c08af3) (w 0x84a62cc1a30395 0x75c0ed8579084e 0x20841e8860883b7 0x2d92109c275050a)))))) (q (q (q (q (q (w 0x1394155457983ea 0x139429f852289cb 0x2d960e3805c89cb 0x2de262dc1151049) (w 0x31761fc8b7982ca 0x154c62fc1150555 0x20143644c6184fa 0x154c2868c32900b)) (q (w 0x11644118aaa98c7 0xaaa411c7bf07f2 0xf1c5354c658aa6 0xfe425586c10966) (w 0x19fc13e850d0fca 0xf1c4b286c894d7 0x1e3c35786c108e2 0x9f42a9811518be))) (q (q (w 0x20e461f4c5f8cfe 0x11c409a86c90b92 0x9f428681150d5e 0x1f9462f86cb03fa) (w 0x19fc32786c714d6 0x317e23b86ae94d7 0x25fc1af4a6b94d6 0x137c2a544b18962)) (q (w 0x143432781150d8a 0x199c535867f0aa6 0x2dc072812098cf 0x6341d286c898d3) (w 0x1b1c182844b088a 0x31a425883ef07f2 0xe962e4860900e6 0x4cc09a812d0bd6)))) (q (q (q (w 0x143408a8c650246 0x111636086af04fa 0x2594635c9730d91 0x31b61e3827d022a) (w 0x48c09a812d0749 0x1e3c11d85eb18da 0x319c36086af088a 0x29ac33f850d0c9e)) (q (w 0x7440e543a58cce 0x11164958757031a 0x193c61a8c630ccd 0x2b45404c678cfe) (w 0x319a540c121039e 0xe963338a6b074a 0x1b24535c4710d5d 0x1b041e387e512ca))) (q (q (w 0xeaa633c27d022a 0xdac25c4c6d828a 0x3dc291831305de 0xf441f4852507d6) (w 0xc4e0ef8c6c81ef 0xdae08a88390395 0x12e630483130bd5 0x2e8a41cc1df0749)) (q (w 0x31be3668c6d9712 0x2d2a638cb8909dd 0xa443dd4b4b8a9e 0x4ec08c81cd02f2) (w 0x2b2a639ca6b0d92 0x2bcc0c388bd089e 0x31cc15e825316ba 0xe9428d8a6b0d92))))) (q (q (q (q (w 0x9fc08c836a98e7 0x7f4286813b0c12 0x31de17882ea98eb 0x25ac249844f083e) (w 0x1b240bc8af3030e 0x1f9423b84710d8e 0xaf45a380770d5e 0x199c63986cb18ea)) (q (w 0x2d1e41c83a50c9e 0x2d52639cad70d5d 0x154428686c1112e 0x2d56304827f07a2) (w 0x152a63ac34118dd 0x94c36687510a9a 0x31e615e850d022a 0x18242a883d118e5))) (q (q (w 0x31ce0a0813b0b92 0x2d1c6398c790ccd 0x31e263dc3a51072 0x20e45a386670246) (w 0xb721d2c3a518f6 0xd2c1a689e7131a 0x294c07b48399182 0x454633882481ef)) (q (w 0x263633f827d0aa6 0xdaa529ca750bd5 0x4d42e4807303d2 0x19fc13e81f50a1a) (w 0xe944c68a6b0d92 0xd9c1cf498d8cce 0x2414199852305de 0x1b040318305078e)))) (q (q (q (w 0x162c0cd84450d5e 0x8e42b281550afa 0x6bc01f82ab047a 0x1b0c3ab8c2b1256) (w 0x14340d881150c3e 0x31c13e855303ea 0x235a01fc67f0c9e 0x45401f85eb0476)) (q (w 0xe9433f827d0c9e 0x82201fc98d0cce 0x17ac2e4807318d2 0x4b409981350c12) (w 0xfc091867f074a 0x66e3a8854a807f 0x1abc0d7cc750b91 0x26c04f812100e6))) (q (q (w 0xc4c10481df1652 0xbbe01f83a50276 0x20621b3cc73007d 0xfc28d83670522) (w 0x4ac25c42ef85de 0x48403985c90262 0x48c104809b013e 0xfe1d2803f05de)) (q (w 0x2c4a177c55f0f3d 0x45442943678862 0x5f42318798873f 0x95c4408c0713ce) (w 0x111628c86c0874b 0x1b1225cc55f0559 0x1a5c3a884df1072 0x12fc4cb457d8c9e)))))))))) (q (q (q (w 0x26365d487988b17 0x1b2458984750d8d 0x5940be86c508de 0x11bc62986c6932f) (w 0x9ec62d4b4788da 0x316e2af82e098a7 0xf72633c3650975 0x31d62e48c73871a)) (q (w 0x60c0f086c90a06 0x30d46194c7983c6 0x1b1263dc6cb0a26 0x317c3634c7d88ea) (w 0x193a640c45f18ff 0x279c2814c7b98f6 0x320e12b84650872 0x42c08781431495))) (q (q (w 0x29ec004809f012e 0x14cc29a84a3094a 0x3204364410f8416 0x23d20a1c53508e2) (w 0xe9634b84bf074a 0xab415581d10f1e 0xfc36784a5822a 0x193c0fe86cb0cfe)) (q (w 0x31544c64a4b8cce 0x1b3c32787510f7a 0x292c5294c81807e 0x19fc3278667022a) (w 0x199c252867e9497 0x252c03f0d9e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14647012050793696149510),(9,149741191130553662853720022738592449511458),(10,11677450286),(11,807172572689278726433099333704),(12,5963328040630579304911826915344430),(25,954875284208885897),(28,1315899153751596966377522700900042364508717090),(29,119309226336310),(30,127008761258150),(31,837769597994115158),(32,170160791865581814341358014203467200323598),(34,134156727894228),(35,6494024117452704669832),(37,96768768655499),(38,129207784038539),(40,4353895520541424082966),(41,8966180598543021457582),(46,56523739179593322934091839),(48,130302598029450),(56,792729752825897095),(66,936836693155233932),(69,4353697344012589162515),(98,102816552321087),(123,11693407061299867299353064285535988140144779829274),(125,14832328853),(129,121508719665298),(135,626464157735294765016619917465),(138,516155),(148,4722659249284238778385),(161,9335043396576597426255),(165,8523413692131522920614),(167,11289920815357093109778),(168,194621209395299),(169,1121502422637977753),(170,1819509228529090594),(174,101167351849095),(175,1139547061341741273),(181,8966180598543021744322),(200,264949393987766175309473398790),(204,8596759265629327753272),(205,9150404786069051392062),(206,3947882487389555646478),(215,9150269686873907126304),(236,356560887527264672317203333134),(237,6428512385377959864837309332134612997944034447855324468887584),(255,13429788193594314162220),(265,58337644507907577269280854),(330,544999330814558233),(333,626464157735033522699033575480),(334,76166901946222505878020175),(352,4722659250934311682077),(353,2028466291749516060052333485178886),(354,194621209362531),(359,2494998854764282201223629224968226),(368,4722659250934244573213),(371,194620672491619),(372,15436677319),(373,13423403142),(374,14564352151),(375,797172872199495712),(378,576522880616620064),(385,16617195862012035674642712044056494086),(387,127007620407462),(388,84122774093878),(389,1139516821147566234),(390,13691871370),(391,8966176081197418266670),(393,106114617417881),(396,129207784546474),(403,563010982424281168),(426,1094503917638443208),(429,8929066404873044705419),(430,16242082003),(431,14228807826),(435,1139543212648358064),(437,53199193063047703353057330),(460,8389369942),(463,6973445756352601653280),(466,5132066197313797683383008364798038),(468,16644776088),(469,106114684551321),(470,8375371309099063795754),(482,9335137998014409965762),(486,133605831155925),(487,9334975844786243772557),(493,16913244316),(494,62128312811537),(505,15705358563),(506,129204361674891),(507,12282175623),(509,68613440138143526198296711),(510,16242229475),(511,16242262243),(513,544992733744791577),(514,62128312754193),(519,8707921672960638042283),(520,3948013104425213616154),(521,7084391993652456505407),(523,129207784259722),(524,14564253839),(532,4722915986902954631230),(533,576529477887721504),(543,1062978719843827886),(545,21270183535852147602737922894746837074),(546,8255094843),(550,623997044324500793411344203952),(558,562985691509096496),(565,1135039063265132714),(579,15906709713),(580,4722929494947621216273),(581,72846377854976078946623630),(582,1121528814205796553),(592,132506990485680),(594,330791018311719484281221697990514428051488),(600,133605830836370),(604,292768064666468384),(605,13724936103172250435636),(606,1116981224045748279),(611,1117027414004564156),(613,9298262511619103187123),(626,2596457950851631942132952361041952),(629,846779545692643467),(655,4612235521361185701980),(661,1103503417627091100),(688,1094504467595583690),(689,4464621029226359283768),(690,1747451634491162658),(691,14942159955973048975366),(692,1058449279075721355),(693,1842027226665943074),(694,3318039),(696,1769969632628015138),(697,12064621030353373036610),(698,3187043),(699,1139547611231617208),(700,8966135545502237212723),(702,601711703588734155495815700566),(703,14564303000),(705,124804368777350),(706,6604632503404632440891),(707,116009685147786),(708,3285347),(709,1139547611231305811),(710,66526628208720),(711,15052993570294320398402),(712,121509726724252),(713,12953264273),(714,10201538649),(715,517963990832963654),(716,132506722107577),(717,1035908187906162790),(718,1089951383434608754),(719,1080944184179867760),(722,8633923006042299809963),(723,119305602301984),(725,702641815480746012),(726,7158165463547801387146),(727,16644776141),(729,1116972981198831736),(730,1053922586415644778),(731,657604719695413264),(770,106114684608672),(780,9335174032308114620610),(788,12483674158),(790,47834259185689),(795,626472924366164548418442690754),(804,1058449279075868826),(809,8966176092743431454914),(898,8855301942176215605295),(899,1040432681274515591),(900,62127709175878),(901,15435964527),(902,121510599205058),(903,121504625459232),(904,131956831797359),(905,38688024583651682209234961),(906,35667370426252419142180911),(907,1094503917638443206),(908,9298240006267967471818),(909,12416393279),(910,4722897968104921874491),(911,100617260687510),(912,12282380438),(913,4722915986902954598462),(914,544971292731129894),(915,15839617219),(916,119311240405195),(917,106113610752145),(918,1058448728514674830),(919,33249260347934903160397866),(920,414381198463688733),(921,828762948495417479),(922,6309281903255759478822),(923,38689795484596856347287584),(924,131951865233501),(925,106115422896285),(926,576509136183959569),(927,563014831990071358),(928,105565599940671),(929,15704998011),(930,102266795728959),(931,15436030071),(932,131956831281259),(933,16644882551),(934,139104933011672),(935,136351656632407),(936,16644489335),(937,136354878374007),(938,1080955727306866742),(939,562985691509030944),(940,102266258858047),(941,576527278596030496),(942,10805518416),(943,8965991420966902775942),(944,4353697344013394558998),(945,846779546229465235),(946,3800425643785434161174),(947,1139543212648366288),(948,1040455771018895535),(949,1139547611231568050),(950,851266649557827642),(951,80273610948694),(952,1139544862251368636),(953,4722659249834732945440),(954,132504104665248),(955,138550948356154),(956,12885958746),(957,80273610948698),(958,1134987379708313724),(959,864771402066083904),(960,837749804301860922),(961,9298028310144627245212),(962,1040432131049119914),(963,1094477526137757862),(964,138555109113975),(965,105565331054656),(966,819735405792378934),(967,1116998272918667321),(968,1135007169977966679),(969,1040432131183337622),(970,136351656386614),(971,1139547611231355057),(972,1053944579198673062),(973,106114751053870),(974,4722929496602459209788),(975,6530723898583639613472),(976,136351925067834),(977,136903694680231),(978,1139516821147631770),(979,103366643826827),(980,78624410157102),(981,102814740168794),(982,1058448728581857446),(983,105565331505215),(984,105565330784319),(985,1062978718233223343),(986,1117025761380720704),(987,1116998272918937664),(988,133053792837696),(989,1085473625686343855),(990,1139547611231699122),(991,1094504467595583658),(992,1094503917571162290),(993,9298280537558256320614),(994,4501523518525920698394),(995,1139547611231748312),(996,1121524407836917846),(997,1139543210634641553),(998,16644571265),(999,132506654916783),(1000,136351656714294),(1001,819750799357239312),(1002,1044962120432017583),(1003,1040432130981970062),(1004,1089997560506671187),(1005,1134992872366907451),(1006,4612217506412718727230),(1007,105564794118208),(1008,15503745190),(1009,783706608773414958),(1010,15435948118),(1011,80273610948686),(1012,136354877939814),(1013,131957099716711),(1014,106114617491598),(1015,106115154436238),(1016,16241320039),(1017,16644964481),(1018,102816686727315),(1019,842274297670213779),(1020,132505715417264),(1021,131957100232815),(1022,136351119515694),(1023,38690238458686994794610744),(1024,35666521691354353029660697),(1025,4243030393119402549274),(1026,594249002290346497887880003626),(1027,138554371817681),(1028,1135039612953886896),(1029,1135039612953501872),(1030,4722659250934311747613),(1031,102265051635847),(1032,1035927975893524519),(1033,38690238463189494776291419),(1034,2028404386284037923462672724082694),(1035,12953551008),(1036,106115489980576),(1037,6789199044230358679700),(1038,38690238206454624839532573),(1039,106664910053514),(1040,563012083009683516),(1041,5050921701201273694180298158194748),(1042,5030513005691547397458282919985184),(1043,6530723898583773839392),(1044,54103895071279337860964374),(1045,6973445756352803045408),(1046,571996609764109536384279568406),(1047,6530723898583773806624),(1048,1116976274834137143),(1049,36876480744837932821069866),(1050,9298028310144627376284),(1051,9150422825756194070571),(1052,616567590700032047328494035089),(1053,828750302836629639),(1054,33249260347934903160397838),(1055,38690090632502035633012768),(1056,1139543212648317098),(1057,4353949547791953354790),(1058,1139544862318485724),(1059,5276264235128024588330),(1060,1116999922856960055),(1061,139100838338653),(1062,11745443982),(1063,4612167954171159003215),(1064,1085497268072218825),(1065,6973445756352802979872),(1066,65289816507427531120648328),(1067,16106790929),(1068,35666521691354353029759001),(1069,1135040155125456974),(1070,1049405239536902200),(1071,1139544860908855483),(1072,1139547609688088764),(1073,8560226104488653357120),(1074,1080959577744744497),(1075,15704383535),(1076,9039481123398356893752),(1077,5571448169104866164774),(1078,38690090871222506590363704),(1079,1085497268340801741),(1080,1103501219409182857),(1081,1139532215182966941),(1082,9298280542513307254996),(1083,453136230334535883080054685722),(1084,33248374904215516744073233),(1085,70424282919606135317520431),(1086,102814672379947),(1087,302093037177474007727421743159),(1088,16712106200),(1089,50583440990240),(1090,684627416971264024),(1091,106115221422129),(1092,9039481123398356762680),(1093,1094478076094898330),(1094,1094477526070509718),(1095,1094477526070542490),(1096,9039481125597648486460),(1097,139104060383445),(1098,1035875196986581031),(1099,85767678812187),(1100,16913006721),(1101,14564253830),(1102,133605831188693),(1103,47152829718798713500336160),(1104,553978492321464352),(1105,576511335677034521),(1106,553993337540182041),(1107,121504625524816),(1108,131949650640955),(1109,131949650641003),(1110,1094498968359362743),(1111,563016481593212990),(1112,101716571013262),(1113,4464404833902378024992),(1114,4501537040870949789758),(1115,68724845707293),(1116,1085497266327126161),(1117,100063276326966),(1118,132506990739649),(1119,62127709175822),(1120,1121528813870252208),(1121,1139516820946133145),(1122,36876296263881448235851818),(1123,544986138285695008),(1124,544997684231471129),(1125,68725584248858),(1126,4722915986900672561199),(1127,1121528814205984976),(1128,5719040136093387677746),(1129,15503999174),(1130,133606435250374),(1131,292768064666533913),(1132,6973445789342178902124),(1133,4353827965996116664345),(1134,8966176068551893532811),(1135,562998336161054749),(1136,693638465322098830),(1137,693638465322098827),(1138,604188189162971132675796426774),(1139,680108420825276486),(1140,4464643538427195088921),(1141,562985691509096473),(1142,114907555790880),(1143,495439394686246926),(1144,132506655146167),(1145,563014832191553595),(1146,1139547611231781084),(1147,14564352146),(1148,576529477686001693),(1149,576510785988329501),(1150,100616455266454),(1151,531472589483597849),(1152,4722929497701635285054),(1153,869297544769020057),(1154,68725584363552),(1155,106115221422225),(1156,576511335744118809),(1157,8389615702),(1158,73450914385104509913620614),(1159,139101174431901),(1160,9298276032309361516649),(1161,396360202146021393),(1162,6825871803763126665248),(1163,3948067152569081397327),(1164,101167352127638),(1165,4612095880082298912797),(1166,576511335744413721),(1167,792729752423284875),(1168,576511335744413725),(1169,4722911482202070376473),(1170,1139547611097211064),(1171,4243215057748501389391),(1172,576522880885129295),(1173,562985691509047338),(1174,119305602302032),(1175,616566985867709920896671506464),(1176,576523981403512894),(1177,563016481593065532),(1178,1080943081312215072),(1179,100617193570454),(1180,576511335677304857),(1181,123616834470152191827386402),(1182,1121515067424571552),(1183,1135039060446134318),(1184,864791193812328511),(1185,1044962122311205058),(1186,136904768684199),(1187,136904701657304),(1188,127558852821175),(1189,136904701657271),(1190,107212182732886),(1191,1121530463808970968),(1192,136905372827856),(1193,9335137998014611202235),(1194,47833453879321),(1195,106115221545120),(1196,1085473625417711761),(1197,138555110088899),(1198,38688024583653881836445721),(1199,4612235522460697346110),(1200,38688024583651132520529945),(1201,101167352135815),(1202,616566985867561287265359986720),(1203,116560246309013),(1204,4722915982503162921015),(1205,132506990731457),(1206,1094477525197996179),(1207,4722897968105995853886),(1208,4501487489728901693519),(1209,62128581632032),(1210,8633918497494601515146),(1211,486447590205251631),(1212,4169256924873861890073),(1213,4353827965996921970713),(1214,4722929497701635416126),(1215,133605831123122),(1216,4722897966455654572094),(1217,4722915986902551748670),(1218,4722915988552020582462),(1219,896281202939060246),(1220,544971293200973849),(1221,103366643826845),(1222,1053967119858139311),(1223,124806851911818),(1224,1094478076094660755),(1225,6604483882421463040082),(1226,596758433233332586776451547168),(1227,9334845231049925845078),(1228,133603012305043),(1229,864776894657339417),(1230,8892389116999019921579),(1231,596749969572003696644192960572),(1232,50033282474013),(1233,4722897970854976249918),(1234,824254399454986286),(1235,66498779238544706291056793),(1236,1139544860908806301),(1237,4722915986902954401854),(1238,35667370358692378021806087),(1239,119305602203680),(1240,7158129430352400441490),(1241,616567888761896719053073383456),(1242,68725382848541),(1243,4722897970854976380990),(1244,6825871803763126566944),(1245,9039454100151123722290),(1246,4722897970854976012347),(1247,481935193277063238),(1248,9297942706013082640430),(1249,136904701575321),(1250,136905574113463),(1251,36876591452328370553708631),(1252,9335151511563212128460),(1253,9335169527061636006076),(1254,9187564043226314244290),(1255,517963990832963606),(1256,517964540790063178),(1257,9335169527061367455956),(1258,8633913992245169733770),(1259,9150620958851165175870),(1260,50583440990237),(1261,73449401725068866288173190),(1262,9335115460773275992221),(1263,9150368735829206351897),(1264,1085473625686147217),(1265,9335174027911947329752),(1266,1044962122311344322),(1267,1121515617918664857),(1268,1121502421899804825),(1269,9298280542513911234761),(1270,1139547611097555160),(1271,76473745668182069678317762),(1272,1121523865061171353),(1273,1089974476467519658),(1274,136904768684185),(1275,136904768684215),(1276,842273746773524627),(1277,136904701575351),(1278,7969822190145161576593),(1279,1139543212648169577),(1280,3948013102774872154138),(1281,75264229494205337832972438),(1282,4501523518525920698442),(1283,119303186161696),(1284,136905372598448),(1285,14564253847),(1286,87970997714971),(1287,87970459901975),(1288,5571448169104933314610),(1289,136904768684225),(1290,76473745654662473696542925),(1291,138554908754137),(1292,9298280542513307263160),(1293,563013729324072989),(1294,1089973376754573478),(1295,1135013221654544545),(1296,106115490054301),(1297,1053942376617959478),(1298,8375353294700285845542),(1299,576522880884670481),(1300,9298276039463032807607),(1301,50583440973856),(1302,95663484682265),(1303,409875948964675613),(1304,846779546028163211),(1305,819741454247182390),(1306,6309281903255759478798),(1307,576508586428203033),(1308,549504033309188158),(1309,9150404751430072582169),(1310,576510785451458589),(1311,1058448728716075162),(1312,563016479981961241),(1313,1094503917571096746),(1314,576509136183992345),(1315,100063947497526),(1316,1058448728715903115),(1317,36557664567297794821466953753553166368),(1318,38689795484596856615600145),(1319,837769594638655542),(1320,38689795484596856615723040),(1321,376372460742116020445633765408),(1322,50033685176349),(1323,4722884457306845069371),(1324,138548129792081),(1325,1085463728604979342),(1326,106115221553297),(1327,127558852821167),(1328,127005405601962),(1329,103366643761299),(1330,106114617442457),(1331,85771571306524),(1332,4501487489728901668890),(1333,7584211030),(1334,8375371309098996416554),(1335,8596714223584733315110),(1336,453136230334535913870138818642),(1337,114912589840528),(1338,38688024583653881769361433),(1339,6899906535768877908119),(1340,873796744135131270),(1341,8966135548799832473746),(1342,35667554925223303646330918),(1343,1040432681274695830),(1344,3549842628615114374820126641283122),(1345,83568924041249),(1346,8670987639222433071242),(1347,1040450824424702118),(1348,5030513005691547397458282919886880),(1349,130306960687260),(1350,1139544860371943580),(1351,38689795484595757036986400),(1352,4058765635258407272490),(1353,35667370430758767548620847),(1354,33248374904215516744040465),(1355,4501487472134567903279),(1356,127008760782983),(1357,100615448510550),(1358,100065759912075),(1359,6309430548432681304111),(1360,873799495061913738),(1361,84122774093914),(1362,38688024583653881232490513),(1363,1139547611231699156),(1364,139104933011682),(1365,136905574211810),(1366,68725382955040),(1367,138544371318816),(1368,79171078561808),(1369,134156727894237),(1370,62128313196576),(1371,96768768483463),(1372,864759853837975584),(1373,136905574121649),(1374,12214788186),(1375,102266795933759),(1376,102816149790859),(1377,414374600655503377),(1378,103366643761291),(1379,7158183480145401471146),(1380,36876591452328370083913778),(1381,1135043461848514738),(1382,864787345521631296),(1383,105561237168192),(1384,8929088879434633240640),(1385,3800470679781707866150),(1386,864793943195304000),(1387,576511335140163601),(1388,3948013102774872055822),(1389,9298028311794029101232),(1390,7084126235638601351185),(1391,127008760971398),(1392,127008760971407),(1393,9335151513209392218258),(1394,1094503917571063974),(1395,1035933472713662528),(1396,1094503917638443174),(1397,101716570980494),(1398,36573806464478319221088278),(1399,10470006877),(1400,1094477526137757873),(1401,12416573610),(1402,129205167136943),(1403,576510785451434001),(1404,4243161012352271491098),(1405,7158142941701373878410),(1406,58639691477384140665700490),(1407,134700376170642),(1408,4722776353868592947217),(1409,138548934844507),(1410,6862891427335936360480),(1411,106115221553295),(1412,136349643128921),(1413,4169459600052776476686),(1414,4722929476255923544081),(1415,105565600006207),(1416,837755298839748666),(1417,1139543212648366256),(1418,105565330817087),(1419,96217066496016),(1420,409875948830457885),(1421,563017031415726109),(1422,4058576456583313965070),(1423,58034195302163983754592288),(1424,8929070911221920907410),(1425,100067235807295),(1426,16912711773),(1427,36876591447820373215297586),(1428,136902151110816),(1429,100067235774527),(1430,136902151102624),(1431,1139547611231781052),(1432,4058747614811778310161),(1433,8486321992267675230262),(1434,1058470169796796554),(1435,53198639723788536736989320),(1436,7969822190145161576583),(1437,9335115465721481019580),(1438,102816082411659),(1439,136905573728423),(1440,1035933479626129471),(1441,3948067152569081389073),(1442,842261101517365390),(1443,1094499511604994134),(1444,869291496851112078),(1445,563012081935450129),(1446,1135044011536875687),(1447,117112015749264),(1448,864791194482761756),(1449,1135012671428460607),(1450,8965919346326810312763),(1451,106115221553303),(1452,1058470170803527855),(1453,864791193677455376),(1454,128655344214191),(1455,134705611301043),(1456,1139516821147680944),(1457,292768064398032928),(1458,56523739197617067829280831),(1459,1121528814205984944),(1460,549504033107746878),(1461,1139547607875936432),(1462,1139544862318485692),(1463,36876591447815424607707186),(1464,35737819283481),(1465,136905574121665),(1466,553993337540452377),(1467,8892285521561663324305),(1468,136904701657263),(1469,4722915986902954262575),(1470,1040455770481934478),(1471,1040455771018805398),(1472,139104060145757),(1473,16913465473),(1474,74959009283906837427200087),(1475,76171514204269011489194167),(1476,16644243545),(1477,4722659247085215547417),(1478,1121530463808970936),(1479,101167352111254),(1480,101167352111257),(1481,15637799054),(1482,9150287688078612643899),(1483,10201276494),(1484,1053925882802675799),(1485,1089954680358510679),(1486,106114617385023),(1487,1135044011470176432),(1488,563014832191529022),(1489,66526359715872),(1490,127555698098265),(1491,508942495779250208),(1492,128658095595687),(1493,596758433233301061579059953696),(1494,129758144512204),(1495,4501487493027436552234),(1496,549504033309442110),(1497,4722884457307113709630),(1498,50583441113151),(1499,14027415690),(1500,58032682556558299552669760),(1501,100617126535310),(1502,106115490054319),(1503,1135033558256771143),(1504,136902151209135),(1505,101167352037537),(1506,133602945056915),(1507,73449327915567977048694848),(1508,4501523517975896342554),(1509,4243161012353009967130),(1510,4243161012903638130713),(1511,8670843516337842946223),(1512,138554573152451),(1513,563012083009675324),(1514,563012081130143773),(1515,4612194984015327404061),(1516,133056142172327),(1517,1094478076094898346),(1518,896317493198766215),(1519,1094477526137757831),(1520,1116976279062282272),(1521,1139547061408858300),(1522,136903225057464),(1523,1040432681274720431),(1524,127005942538390),(1525,127008761110662),(1526,127006546452650),(1527,576527278931632160),(1528,1135044011537268920),(1529,1135044011537260737),(1530,1058472918978617519),(1531,819743103312715800),(1532,824242304827080728),(1533,83570467921944),(1534,100617059246230),(1535,9335137996364001443984),(1536,549472143847800858),(1537,76473745654669068887064752),(1538,128658296397871),(1539,1139547611231748280),(1540,486447588594638895),(1541,3947882487940049616922),(1542,102266795712559),(1543,1139516821147631786),(1544,139104932995265),(1545,96768767647783),(1546,517963990765346838),(1547,517963990765592601),(1548,128655343706227),(1549,1089997561647743031),(1550,4243030392569445408790),(1551,66526628151328),(1552,702641815480746077),(1553,83572547657757),(1554,517946396499173414),(1555,549505682912428094),(1556,106115489988753),(1557,549472143847866394),(1558,299617156988200271335037526095),(1559,136904701575361),(1560,7158165463547801428106),(1561,576527830432464955),(1562,16241319991),(1563,579425455678879381446652977166),(1564,100066296184895),(1565,1099011913835569335),(1566,7158165463547868733606),(1567,132502896590993),(1568,463918595744325646),(1569,414381198463688730),(1570,4464648029931456340016),(1571,96768768458887),(1572,720660613043437703),(1573,788217906056077447),(1574,4722659250934311682065),(1575,8255332438),(1576,38690090632502035901489184),(1577,5030513005691547397458282718429213),(1578,1058470714988478519),(1579,1117021915438833750),(1580,1058442681200525451),(1581,292768064599359517),(1582,1121529913650503855),(1583,7449960534),(1584,562985691509096480),(1585,563014831989858363),(1586,4611978786492054437920),(1587,13724936103172250427444),(1588,720662262310920334),(1589,1080914493875806240),(1590,1116976278592421920),(1591,1116976276243611680),(1592,74959009202832697212174392),(1593,119304595177489),(1594,977360291560603680),(1595,14027382918),(1596,9187307308357316689952),(1597,8929043857183731269691),(1598,126451287154774),(1599,15704383574),(1600,601695080858723474190315216982),(1601,9335174030111305908377)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2076594,get4 s2076594 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2076594 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9740c689970391 0x1b3c3608519022a 0xfc33f8a4b0f3e 0x129461a854b0cce) (w 0x199c08a86c10a32 0x199c08a8a530c9e 0x1722252c67f0c9e 0x4823cfc13503c2)) (q (w 0x283c1114997815a 0xe94640878f04c2 0x1b0428c811503ea 0x7340ab81cb031a) (w 0x4d42e480730246 0x19fc2af84a50f3e 0x199c327803f0d9e 0x4540e5818d04ba))) (q (q (w 0x172403986c10a32 0x157c252879f026a 0x17aa1d2c6670cfe 0x12941d28a0f8266) (w 0xdaa1d2c67f0abe 0x1b2c0fe86c10a32 0x1724039879f074a 0x193c33384a5026a)) (q (w 0x31e21b5c67f0abe 0x20fc36682af046e 0x157c327811503a2 0x152a1d2c6670cfe) (w 0x19fc2af81151902 0x1b043338519021e 0xdac13a83a50286 0x31ec01f86cf0d5e)))) (q (q (q (w 0xfc36786af0286 0x199c1b582750abe 0x45441743a58cfe 0x1d4463844a58abe) (w 0x14cc25984bf0d9a 0x1aba417c03f0d9e 0x9d401f86cf0286 0x144c619414386d6)) (q (w 0x1b2c61a81431497 0xe942f5823b105e 0xdac13a855f0c9e 0x2ea20a1c6670cfe) (w 0x210a1d2c4b1089e 0x55c1d286cb186a 0x31a429a81cd0396 0xfc367864f021e))) (q (q (w 0x1cc3cf8a0f0cce 0x48c09a82a50b92 0x19fc1b582750286 0x50e08a8802821f) (w 0x14ca152c5170d8d 0x157c629436b897e 0x30aa1d2c67f025a 0xa323cfc6cb03fa)) (q (w 0xdac3cf4803821e 0x225c28c83a51006 0x43c304827b0d82 0xfc367864f0cce) (w 0x209433f410f8cfe 0x157c09a82ae8f3f 0x20be51c86c89007 0x74440185c903d2))))) (q (q (q (q (w 0x117c4c186c69007 0x199c28c81150942 0x1a5c4398803105e 0x157c3338519022a) (w 0x200c1d286089007 0xfc36787510f1e 0x1b04357810f0cfe 0x4d41f543a58cce)) (q (w 0x1b2419f81e10b92 0x200e2af83c103c6 0x10dc3fc89e30941 0x21c12b8be493c7) (w 0x17242f580730062 0xfac09181350266 0x21cc4f186c9067e 0xc62af83c10d2e))) (q (q (w 0x268436581f50b15 0x146408a814304be 0xc4304889704f6 0x1abc36083a51006) (w 0x193c333867f021e 0x1b02018c03f0d9e 0x2c4c5ae410f947a 0xce463743a5830e)) (q (w 0x21143cc817d0926 0x1b3c1d282bd0246 0x2e244448031007e 0xe9415e813f097a) (w 0xc43a886cd0aae 0x162e327803f0d9e 0x21b2401c13f0755 0x2422436c4b30aaa)))) (q (q (q (w 0x182440185eb1712 0x1822484c3c10516 0x162c41749e3821e 0xc43a881df022a) (w 0x199c36085190d5e 0x11c428c8bb08b17 0x45435786c1105f 0x283e0f386c90ea2)) (q (w 0x242636685571211 0x30a4091813f035d 0x283c35789090576 0xfc36780310b16) (w 0xd2408741af8cce 0x2ca409181410b92 0x1b242ad828b0c12 0x6bc0ef8bc11822))) (q (q (w 0xc601f86cf0062 0x137c01fc47d0a95 0x75c3ab410f822a 0x6e410e825c835f) (w 0x162e08a8914843b 0x1b243e4844d16cd 0x25da484c6c50d2e 0x45410e4a0f87de)) (q (w 0x294e1828c08843b 0x1aba604c27d18c9 0x31963198c5388fe 0x3194637cc630d9d) (w 0x199c018867f0ea2 0x7ec0458c2a98e3 0x11841a588ce8117 0x1b243e4850313ce)))))) (q (q (q (q (q (w 0x148a0fdc4090d2e 0xe6413e85530a1a 0x30d462a8aab0966 0x193c3678c6518de) (w 0x9f4286821c8733 0x75c5cf86c8843b 0x65c10e81d10aa7 0x319463783990d8e)) (q (w 0x18cc327866718e2 0x87633f86cf0062 0x1b2a1ccc115043d 0x45412e4c6f9086) (w 0x300263cc1fd18e3 0x940904c7b8a1a 0x225c17580210276 0x36c1fc803d0846))) (q (q (w 0xe6e1cd83e49903 0x1434642cc530a95 0xc431981150aa2 0x1d44643c6cf0cce) (w 0x322e0f68b289913 0x1b041e388210d92 0x6f40318120991b 0x225e09d8896991f)) (q (w 0x1b1464081771651 0x1b1a640c64f09be 0x199a646c897191a 0xae2640c21d1902) (w 0x3234648c27504a6 0x87433388971902 0x32066438c890d9e 0x9fc12f81f516a9)))) (q (q (q (w 0x143408a813b0c12 0x65c41186c696ab 0x14343198c7b031a 0x193c26f86c50aa2) (w 0x321c6408b551922 0x87436780310cce 0x18c4cb48239912 0x23ca4cbc1bd044a)) (q (w 0x23ce64586c908e6 0x1b2c0a18c35112e 0x182409d88f2912f 0x208c61a889704fe) (w 0x18cc32786671912 0x87610e86cf0062 0x1114327855f021d 0x19fc01886330cce))) (q (q (w 0x208e0188c64821f 0x65c363845f0f7d 0x2d400881bf031a 0x7dc36481550ada) (w 0x1c9411181d703a6 0x208c04589890552 0x199c08a861f0d86 0x87401886330c9e)) (q (w 0x193c3338c6f0abe 0x205407086c08117 0x74c0d9825d04c2 0x187c36186950552) (w 0x5642af8667022a 0x2d601886330c9e 0x56608a81b70551 0x22a0d9c1b30551))))) (q (q (q (q (w 0x1d4422286c5016a 0x19fc3c7810f0d9a 0x2d9c364408b8cce 0x6e422c81d103ae) (w 0xfe43638197088e 0x1b14554811507de 0x1b1c23187be83ef 0x17ac54b818d13ce)) (q (w 0x8ec10b825d0aee 0x45434b80b5046e 0x1b1441181f70c9e 0x199c0188633043a) (w 0x126c633849e816b 0x15ac2ba85b105ce 0x87a0fbc2390aca 0x9740c781f70366))) (q (q (w 0x1b2c61a81fd152e 0x45430f86c3016a 0xc4319864f0cce 0x138c2af821d0a36) (w 0x63e1fc8aa8816b 0x145c28986c70d96 0x43c362808b016a 0x22e33f821d0cce)) (q (w 0x2d608a88230a95 0x199c33f87510abe 0x6ce0ad8724821f 0x43e3338445021d) (w 0x75c4f38b710bd5 0x117c21286c909f6 0x1141f783f3081a 0x2cbc1b583d307aa)))) (q (q (q (w 0x137c2048697097e 0xeea0fbc15b08fa 0x127425d86c106d2 0x96c0088567011e) (w 0x6e40de85b1032a 0x89415181550ad6 0x7dc36581fd1086 0x1a5426f847d02b6)) (q (w 0x146c08a861f0d86 0x182413b827904ea 0x1b1a008c4e304f6 0x1141f783f912ee) (w 0x2cbc1b5845907a6 0x3212047c6c5097e 0x454008808f186a 0x9ec30482750abe))) (q (q (w 0x19fc045810f088a 0xc4319864f0cce 0x2d43334011843a 0x22e36685570ea2) (w 0x12fc05ac43516e5 0xb6c44e8636821f 0x30d42a5415585b2 0x45461386cc832b)) (q (w 0x85e050820883ef 0x7dc6088bb10d91 0x199c08a84df08fa 0x87401886330c9e) (w 0x43c10e41f78022 0x7dc362808b0022 0x199c2ad8c32821f 0x1b24018863318a6))))))) (q (q (q (q (q (q (w 0x4410e808b1822 0x440878c348023 0x4633384450c9e 0x52a018c45f0921) (w 0x1b1a045c3f90986 0x9d40a1410f952e 0x7de05e8bfc8297 0x9f408a89890bd6)) (q (w 0x87600886cd0cce 0x1dba12dc55f1865 0xa8e09088e300de 0x2b2c0fa820511a2) (w 0x1b3c286811518ae 0xb9e00880bd0cce 0x81456583ef175d 0x310c06d82a306d3))) (q (q (w 0xb9c3638197060a 0x139409181350b92 0x26242f580bd18c6 0x314c35786c1078e) (w 0x4408a821d0c66 0x1b3c13e850d0abe 0x24ca10ec6cd0cce 0x9f436586c1078e)) (q (w 0x1b34367821d0cce 0xb9e1fc8ade843b 0x162a223c34b16ed 0x199c367827d0abe) (w 0x13ee2af877289cb 0x7444cf855f11d9 0x157c36083c70eae 0x199c367827d0a1a)))) (q (q (q (w 0x15b60f785c88acb 0x15d60e88b1d00ca 0xa8c07383f70edd 0x172412780bd1332) (w 0x4cc09a86090bd6 0x8742b28123025a 0x58461e45658022 0x1d5c11b81d10b17)) (q (w 0x157c08a86970556 0x1b3c008866704fa 0x1efc0d786328f7f 0x159436486cf0cce) (w 0x159607385ac835f 0x266411885850545 0x17ac2e4824f017a 0x6bc0918133026a))) (q (q (w 0x1b3c13e850d022a 0x6be008821d0cce 0x199c367827d05dd 0x1616126858a85df) (w 0x2bea3dfc7bf0c65 0x5bc53f822f0096 0x208e52b86c4902b 0x295a177c2ef0cfd)) (q (w 0xbbc272890908fa 0x874333855f022a 0x19fc3df81af0d96 0x1b3c13e855f151e) (w 0xbbe33f87bf0cce 0x1cc63485650241 0x7ec41144e5817a 0x1b2c333855f022a))))) (q (q (q (q (w 0x14340878011049e 0x8c40fa866704fa 0x43e008824f017a 0x6f412f80631419) (w 0x75c12fc11503f7 0x3194087827d0a1a 0x7d40ab84e50c66 0x93c05e82310466)) (q (w 0x4d430485eb0b92 0xbbc091812d0266 0x1a5c367821d035e 0x43e33f80110cce) (w 0x26f20d7c1e30749 0x162a10ec6cb099e 0xe9634b82ef83c6 0x129633382370949))) (q (q (w 0x43c0d783a50021 0x93400843a58d92 0x162e3f8854a8acb 0xd7a3dfc1e30d91) (w 0x15dc25483cd040a 0x2872411c4bf0956 0x11142a5484382c2 0x11163a58667022a)) (q (w 0x133c36548978abe 0x2b7c62b854a913b 0x275c0b781cd00ee 0x1abc36084710a32) (w 0x442af8667022a 0x2e43b744a5894a 0x157c08a89d691a3 0x2426333851711e7)))) (q (q (q (w 0x12945ae499f88da 0x129631983a50cfe 0x15c4167857b0031 0xabc3b9824104f2) (w 0x45430f86c304b6 0x157c00882150cce 0x314449d40198882 0x144c0ed81510b46)) (q (w 0x1b143a5801911e6 0x199c08a861f0d86 0x1b34008855f042a 0x144c12d40198882) (w 0x1da41fc8c570d96 0x1a5c5358019102a 0x146c00886330cce 0x1b1c28b8c328033))) (q (q (w 0xabc27383dc83b7 0x7440ed81e10b92 0x199c08a8697102a 0x1b1c23686cd0abe) (w 0x64363899f0022 0xe94087867f094a 0x30cc33340198c66 0x1fc42898a6b0abe)) (q (w 0x1b1433387970d96 0xdac17e887283b7 0x2bf2120c577180e 0x2eec34b804d02c2) (w 0x12fc59f8c3c859f 0x76c16783fd094b 0x76e2b280110d2e 0x76c0b78c5d1439)))))) (q (q (q (q (q (w 0x1b2a0edc0110aca 0x4543cb82cf94ae 0x139e362846d0cce 0x139c25288430021) (w 0x31d2252c0110d2e 0xbaa273c57703c2 0xffc01e8423004a 0x5bc53f881509ce)) (q (w 0x76c3638565094a 0x1a5c31983a50032 0x43c33f855f0022 0x76e0c389488033) (w 0xe962af839f0ccd 0xf0460f44a58cfe 0x1d9c19c84a50a6a 0x744087845f0306))) (q (q (w 0x17240ea84a489cf 0x211426182dd0696 0x128459d828d10e6 0x1b3434b84e70062) (w 0x64087845f0cfe 0xff42078840894b 0x117c00c81b1094a 0x21cc44f440f821e)) (q (w 0xd3442844a58d2e 0x159622f805289cf 0x133c289855f1909 0x45420785650d96) (w 0x6436681b10cce 0xe92207c67f021e 0x11cc44b43a583ae 0x6433f840f0d92)))) (q (q (q (w 0x14cc231808a8acb 0x9ec30488730a6a 0x5a401e82ad04ea 0x157c33381150d2e) (w 0x1b2400883f903ae 0x1b242398565043a 0x157c3338115081e 0x1b3400c810f0cfe)) (q (w 0x22e03286ae807b 0x1b1c10ec4791211 0x199c28b825a881f 0xc440ff456588f2) (w 0x4a2b8c9770896 0x159462284fb04f2 0x85408a861f0d86 0x199c0cb84790d9a))) (q (q (w 0x283a2b2c0110812 0x5a4247841d08b2 0xd34249457b8862 0x15ec333442f885e) (w 0x1b1c2b281d10022 0x4540094565881e 0x9e40eb819708f2 0x157c2048a8f04ee)) (q (w 0x199c00882150d92 0x103c2b286c30c3e 0x6433f803d0d8e 0x199c1cf8b2e8027) (w 0x454167845f0abe 0xf6362855f0cce 0x74413cc4391625 0xf6362847d007a))))) (q (q (q (q (w 0xe7e34b824d0481 0x9d413d86090b16 0x11f400881150ee6 0x208a207c6670a2e) (w 0x443338115122a 0xc442d481fe8acb 0x7e44bb844b0ad6 0x159436583f1152e)) (q (w 0x120428d861f0d86 0x199c0cb851708fa 0x15c20fcc40f03a6 0xe7c2d486cb07e2) (w 0x9ec13b86090ad6 0x103c0e981f904ea 0x1b1c1f98517032e 0x1b0c362847d007a))) (q (q (w 0x157c00886670c3e 0x115201ec4810a36 0x9340c685030e52 0x14d20fcc6af0aea) (w 0x13140fc41ff8e1e 0x117c3b38b1313de 0xf42168c530d2e 0x7442bd41f98022)) (q (w 0x1b1c00886670ee6 0x23c1ff894a84ef 0x9dc13a827b0c12 0x199c01e840903f2) (w 0x1b2201ec0110abe 0x19fc009803d074a 0xb3a0fcc10f0032 0x13ec13d86090482)))) (q (q (q (w 0x199c08a8697049a 0x11cc36280110abe 0x9de01e86c903ae 0x27ec188c2f30841) (w 0x14d4252843302d2 0xe9a1cfc6670022 0x13144f381690622 0x93434b84fd0a06)) (q (w 0xb7443988608623 0xe7c23183110866 0x1a5c156827b0c12 0x157c0088667022a) (w 0x1b240eb81f904ee 0x19fc0878013007a 0x45416741f98032 0x12fc0aa804484ef))) (q (q (w 0x1a5c36283f304ee 0x13ea0aac6c908e6 0x26e450e427783ae 0x182404781b902ae) (w 0x554204827704f6 0x7e43638197074a 0xf4364847303ae 0x199c08a80190026)) (q (w 0x43c33f855f0022 0x29407c82a28027 0x2f4125802f019e 0xf60f081cc8033) (w 0x484073876f02da 0x23e05e807318d2 0x14d443981ef0941 0x7e634b815588be)))))))) (q (q (q (q (q (q (q (w 0x45421f8c571471 0x14640fc86c90d5e 0x27f213bc6670d82 0x315c365865303b6) (w 0x9dc231854b099e 0x11fc00881150d2e 0x146435786cd0c66 0x157c22286670d82)) (q (w 0x18cc23f8019017a 0x9de3578011011e 0x55c09080db10ed 0x4540ce81b900c6) (w 0x18ca0cec1970a2e 0x139c4ee421d843a 0x21cc4d382dc859f 0xb3c21780db08ca))) (q (q (w 0x75c15386c91816 0x65c10e819d03a2 0x45434b82770d8e 0x11fc00c80bd0cce) (w 0x1724357808f0c66 0x182409985eb026a 0x8760088123025a 0x45436287f11761)) (q (w 0x4412782410cce 0x140a13bc6c90d2e 0xc4612784330746 0x440fc816904ed) (w 0x6720fcc6af08fe 0xc444a187c903ae 0x65c18288330d8a 0x1b2c0fc86c707fe)))) (q (q (q (w 0x146412782410466 0x18cc23f86c1043a 0x2f43578019011e 0x4d430485eb0b92) (w 0x4c091812d0266 0x19fc00886670d2e 0xf044b94013821e 0x23e13e8c7a8033)) (q (w 0x2c72087c45914a5 0x113424741f980ca 0x441228012843b 0x1b9a13bc013120e) (w 0xaaa1cfc7490fd6 0x11dc35d43a5847a 0x142c36a440f8de6 0x2ae434744338a12))) (q (q (w 0x113611e85fe888b 0xfa41c98ad70d79 0x139e5928899094b 0x1bfa27dc5070db1) (w 0x24022b2c4d309b2 0x48c273457188fe 0x15d6482865089cf 0x13aa2bdc1d5107d)) (q (w 0xb7c21044eb833e 0x139e09b84e68b17 0xe4c09189050b95 0x139e27385d70baa) (w 0x139a2d1c29304dd 0x11e45d944e7827a 0x187e21c86588b53 0x10e41cf81a10e21))))) (q (q (q (q (w 0x148a387c5031386 0x196a291c3c70a16 0x13ea3a4c4e109b2 0xb8c38a44fb8a16) (w 0x1da621c821c8e2b 0xfe437b47eb83de 0x208e23d84770dde 0x16aa07bc28301ed)) (q (w 0xa4c1384833833e 0x59439648518342 0x11fc306860f002a 0x181c2a5847b08ee) (w 0x218614b84e10232 0x21de27e84b31635 0x11cc35a89650d71 0x2e4c00a889788fa))) (q (q (w 0xa5c270854b10ee 0x2e4c43b489f8506 0x46444f847f002a 0x138414b82830a96) (w 0x226443081231132 0x21de23f889690c3 0x48c2e58ad70d61 0x2264430850b027a)) (q (w 0x139c12b813709ce 0x2c0c1e8860a90c3 0x193456b85be912f 0x225c430813d113f) (w 0x218609b88990246 0x48c09e8a5907d5 0xfaa479cb251132 0x21844794909964a)))) (q (q (q (w 0x26ec27f4861826e 0x24ee4668014922b 0x1cce3fb87331065 0x168a419c38d1229) (w 0x259437c49158406 0x136449d49498dd6 0x9c430386130e66 0x1cce44c82750506)) (q (w 0x1b644a48b4b0ba5 0x21dc2a584dd09b2 0x45c44b8bfd002a 0x245439988990246) (w 0x1cce09e824f0226 0x2ff43188ad70b79 0xa6408b813d112e 0x1cce44c81230e66))) (q (q (w 0x141c08989150db1 0x1b72399c7330a16 0x23ca44bc7010a22 0x139c09b88610e66) (w 0x1cce56e85c289cf 0x180c1e888990246 0x139c09e868f026e 0x2e34251841c89cf)) (q (w 0xfa41c985d490c3 0x11b435c44a5894a 0x299c3ad48f388ee 0x29643ad49158c2a) (w 0x129448a83d10e06 0x24ee0f687688eb7 0x215c2e3833f0ba1 0x13ee27d889690af)))))) (q (q (q (q (q (w 0x225e23f847d0d69 0x139a430c42d10c1 0x10d421044e7827e 0x25de11e82209293) (w 0x267e27084dd0ca9 0x269e00a8aa51571 0x1ac24dcc23b1141 0xd0421549bb8682)) (q (w 0xfa41a08b96937b 0xbf41d349d787d6 0x277627f84fd06ea 0x283e21c84350e21) (w 0x10e421e8bd105b9 0x29ae0f7849294af 0x2ad432c4a8f8872 0x20c451d85de954b))) (q (q (w 0x140c1bb84ca9063 0x1772265c42d171a 0x2eea51dc5e30532 0x24dc0e64ab983c2) (w 0x2cba57dc16115bb 0x1bca545c36b1516 0x152c57ec5110a2a 0x2c6e05580d49607)) (q (w 0x184c308851116f5 0x144424e4a2f945e 0x11f441e4b4b86ae 0x28d651a8270907b) (w 0x2d5637d845f0de9 0x172c36b839307b9 0x144445a4b778db6 0x2eee11e87369767)))) (q (q (q (w 0x6fa605c24b0461 0x6a45314c1f80c6 0x9b2613c20d0012 0x7bc2474c458b4a) (w 0x118c4f34c518872 0x1141f98c57859a 0x220460383a1086a 0x1ae2631c4bf04ae)) (q (w 0x11fc433847308be 0x1adc2d486ba98cb 0x319e42b83ec8b53 0x344408c83071a) (w 0x1ae2637c529041a 0x2ece35886bb1766 0x174a43cc8790b95 0x152c0dd851100ca))) (q (q (w 0x1c145d9887918eb 0x9c4613818d08be 0x21e600a8c6518de 0x1a042e18b010c05) (w 0x1d2443c8b018cfa 0x63c35a487998c6 0x2ece23f886708fa 0x1cca637c9e71101)) (q (w 0x23d413a83c11366 0x169a399c4bf165e 0x1ae44f689b38792 0x219c23986b10c0e) (w 0x143c4664c8188fe 0x2c0c643c6d90daa 0x16a63a480150b52 0xd040ea885303fd))))) (q (q (q (q (w 0x270a0ffc6b10b96 0xc5c22883fd0b4e 0x14c41e0837b07b2 0xe345174c898a6a) (w 0xff418a89c3119e 0x99422a8453061a 0x1d242d481ff1912 0x1ccc640820d0012)) (q (w 0x7fe580801510f2 0xe3427e843918cd 0x16a6294888104ae 0x23d43a683c10b4d) (w 0x26cc38745a78246 0x11fc358860704ae 0x7e60ea81f88e1f 0x1aea399c6b10b96))) (q (q (w 0x2bf446648799346 0x7e44d185d29367 0x2c0400a873310f2 0x16a42d387490e1e) (w 0x7fc1378273031a 0x4dc00a84e70246 0x25a20ffc13d0226 0xe341f345a78a22)) (q (w 0x95c21c850307cf 0x180c34483410792 0x157c2ad867d0b86 0x48c3bc8137027a) (w 0x320c62841ff83fe 0x12941e489148b53 0x19442bd85ca894b 0x1c3e00a84a50db6)))) (q (q (q (w 0x1cce23f84730d71 0x1a02387c7cd0e1d 0x1f343878915894a 0x7fc0918137027a) (w 0x171c0ea81b883ff 0xe8c5ff8c668e1f 0x5dc0be8503071a 0x1942e14a2f849e)) (q (w 0x320c2474c818cfa 0x19ec344843902ee 0x8cc517855f0ab6 0x48c1278117027a) (w 0x2dda517c1ff09ce 0x159400a870518ea 0x1fe458d4b77831a 0x2ddc58dcbff05b2))) (q (q (w 0x1c3c0bd817702fa 0x9c45f1818d18ca 0x80c3fb87cd002a 0x1c3e11981570462) (w 0x11fc23e8be90d69 0x21e643c86b096ef 0x1c1600a87050559 0x1c124d9c9b3190d)) (q (w 0x2fa41fe470588be 0x26cc382845318eb 0x9d41328b7710f2 0x8c410185650e1e) (w 0x1f3448a87cd002a 0x44c08b813d0496 0x7fc2738123026e 0x7bc1b341ff945e))))))) (q (q (q (q (q (q (w 0x11f439986b508a7 0x16d2382c47f10ce 0x1c3e2ce859b1262 0x21e63f182990efd) (w 0xe341d18bff1269 0x8cc0bb817d0a06 0x1a3248ac7af0e36 0x1ff61c987fd0532)) (q (w 0x18c431f89270c71 0x1ff449a49b38c6a 0x5ec0bb817d1636 0x45c09e8233122a) (w 0x1c6c3d787f7026e 0x7fe09184e703fe 0x2ae04a837f0155 0x139e37e83c70dad))) (q (q (w 0x1ff62eb83c70b95 0x278a48ac5070d95 0x1abc2e48341026e 0x19fa49ac1ff0246) (w 0x4f40ff89350abe 0x18cc14c867e83ff 0x11fc4808668926b 0x1914332867709c2)) (q (w 0x28be23f896893c7 0x17041a081371609 0x181a582c1230cca 0x171c09b81d505c2) (w 0x4a43054b1b88fe 0x13840ea854b0a32 0x4a438e85ca8253 0xb82094c62909c2)))) (q (q (q (w 0x4a42df85ff03aa 0x2c1458d8629026e 0x7fc31487410026 0x2a4e1718a928253) (w 0x21da094c55f0251 0x11fc35f860707a2 0x2ffe217835490ef 0x4a2641c3ef0e29)) (q (w 0x28f43404129827a 0x19f41a081370c06 0x21fc3454c878246 0x1a12644c4b3097e) (w 0x32241f3894f1662 0x4dc30187790792 0x156c344867d0682 0x14dc29d88990f9a))) (q (q (w 0x18a409185c3190e 0x1984323878b0026 0x4a609e81ff0252 0xf9e09e81ff1609) (w 0x1de62a285411591 0x9041d082cd0089 0x1dca120c577097e 0x4f458d47db8fb6)) (q (w 0x48c09b87da960b 0x152c26e85cc8fb7 0x143409b8b25125e 0x1f6c43281d50bae) (w 0x1f6e09e8b050246 0x9ec2dd8a950c0d 0x37461547738ee6 0x16ec2e5827b152b))))) (q (q (q (q (w 0x55c0fa877303aa 0x4dc08b82330462 0xf9c1278b050246 0x7fc31487410252) (w 0xd044d785768ee7 0x144c35885cb0db2 0x1f6c09187730a32 0x4c09483e7049e)) (q (w 0x4f40ff86290e82 0x1dce28686dc87cf 0x29523edc1691439 0x1d0c2a549af8726) (w 0x1844018860e960b 0x181c52a86b09637 0x295635e8393026e 0x4dc09e84a50cd1))) (q (q (w 0x26bc2e54b318246 0x18524d7c5d50b76 0x26bc1a0875d05c2 0xf9c5988a55026e) (w 0x4f40ff87410026 0x4dc25285ca85c3 0xb840ea813d0246 0xf9c0ff80130c52)) (q (w 0x4f458042e18abe 0xf9e1708123026e 0x29ca252cbd91439 0x117c22a80310942) (w 0x1d740cb86868ebb 0x6fc0de818d03a2 0x8cc2e1815700ca 0x1a2408b813d0cfa)))) (q (q (q (w 0x22643e6855b049e 0xb8433083e70a76 0x7fc3a086290252 0x55c11b82328253) (w 0x140a0ffc1bd055e 0x1e9c2c142e1885a 0xf9e1018bdf0962 0x2da23aec18d1639)) (q (w 0x5a43c349af89c2 0xfa422f8b8094ab 0x29ce3ca86590cae 0x12fc2bb88f71875) (w 0xb34163841a9603 0x15dc1d08a8a963b 0xe8c1aa8a169663 0x285e2168b8d0a06))) (q (q (w 0x181c43b82830d7d 0x20418f8a5690ef 0x13fc0c184c1010e 0x160c2584a578a06) (w 0x184a5ecc20317be 0x143c36c4c878792 0x2402644cafd0daa 0x1b3436786cb099e)) (q (w 0xde44b344cf8d82 0x1d7a646c0d7019e 0x3232648c26f0ad2 0x2fc4b182330036) (w 0x1c441fc87fa8037 0x324e482865e92c7 0x279c16e84370a05 0x325e21c8502992b)))))) (q (q (q (q (q (w 0x2a1453d88d30e1d 0xb1c005800d0592 0x1c3e16680070596 0xbc02d89e701b1) (w 0xb7264cc0a50212 0x10f430c4c9b814e 0x93c4f3850309fe 0x15dc0be8a1c8c33)) (q (w 0x5f46034c9d8a06 0x8c4119820f193f 0x3c02c81090196 0xf541278c9d07ee) (w 0x83e0bd80ce80b3 0x16405280b90466 0x14643b94059849e 0x328641b86f48ee7))) (q (q (w 0x1afc35d82570aed 0x1be2651c50b0a22 0x302a652c6fd0e9a 0x92c4fe4ca78406) (w 0x32a61668bac93fb 0x2eea655c38d139d 0xa9c51a4bbb8ab2 0x2e42584cad84ea)) (q (w 0x212c1dd4caf8462 0x2faa24ec357093a 0x5e420e4cb187f2 0x5ac29a4cb3830e) (w 0x3c400d87e2996b 0x13265bc7f701d2 0x16f456c863b18ea 0x18c0ae887900d6)))) (q (q (q (w 0x18d41018cb70242 0x2f43fb82310c62 0x54314871b0f5e 0x8e4058819082bb) (w 0x7d410f82250163 0xfcc0ad84b10372 0x1a6436886c10da6 0x3da0c8c6d50532)) (q (w 0x3a4592860b025a 0x1b7434c855f01b6 0x10a443086d681ef 0x8dc0ab86d50322) (w 0x7d41108225121a 0x9bc13880ad0176 0xa642af80f70242 0x1a6c271806908fe))) (q (q (w 0x64624b8063168a 0x157c214c12d1039 0x15a4551812090c3 0x10a43054c7581d2) (w 0x142436a8c75196f 0x18c14c855f0322 0x27944a341918dba 0x6443ee86d89973)) (q (w 0x19a455e86510dba 0x33a0c8c47f0532 0x6443584cbb805e 0x31d44be86d48323) (w 0x1b6c1c989b50c16 0x157c36086690dba 0x18c0c88cbd8ea2 0x646358847f0532))))) (q (q (q (q (w 0x63413887dd01ed 0x19a455e86dd0376 0x644358847f0532 0x3de271812902ba) (w 0x3a463a8a991921 0x182a3eec3f90d36 0x310436987dd103a 0xa642af81350682)) (q (w 0x1bc64847dd8dba 0x207634d80e918ea 0x1b543ee85cb196e 0x19a436e84fb0a12) (w 0x3dc14c855f0d82 0x4a40ae81910d62 0x32f408e827081ef 0xa640dd818d0cd2))) (q (q (w 0x64407b86b108fe 0x2c207bc12902ba 0x7d4112821f0166 0x13840dc818d04da) (w 0xa645b440b18532 0x48405d87e68323 0x8965a280e90ad2 0x894303812d10ed)) (q (w 0xa6423f88670cca 0x42b780e28fbb 0xa643ee89ae8003 0xc0c1c883e481c7) (w 0xeec46583590656 0x18c0714303878e 0x6048800081c7 0x41a048c55f1301)))) (q (q (q (w 0xd664e180570196 0x3a415182710352 0x10a4304456f968a 0x137c362856f10ef) (w 0x1abc2af86c70122 0xa8c05d876e8adf 0x15bc43b80e90ad2 0x38c35780650b92)) (q (w 0x18c5a282990abe 0x38c4b486ce81c7 0x18c3ee82990abe 0x4841ac830881c7) (w 0x10a42ff435981d2 0x2444cf83590853 0xd6632f864d0abe 0x3a42b483090241))) (q (q (w 0xd6432b84290adf 0x193432f80650b7e 0xa642af80e30c9e 0x26bc32240e380c6) (w 0xa643ee80e30026 0x18c07b812902ba 0xe4c4da860681c7 0x1abc35f86bd044a)) (q (w 0x152a1acc47f10ce 0xd645b444298532 0x2460488656935f 0xd6465bc7510321) (w 0x15c433b4cbd80c6 0x38c3a88cbd0cca 0x4a40ae82990abe 0x2ec3be40e381ee))))))))) (q (q (q (q (q (q (q (q (w 0x3a42b481210ae3 0xb0c1dc4569968a 0xfac1c8833b0656 0x95c06b432b87d2) (w 0xee601583e9071a 0x157c08d80f10efa 0x32f630b812d164a 0x9c409081a50ae1)) (q (w 0x2fbc3814571968a 0x185c0968571197a 0x1942eb8569164a 0x19dc37b8b450d7e) (w 0x38c28585150d9e 0x4a40ae855f00c6 0x142c0c840e381ee 0x32fe0748a34997b))) (q (q (w 0x157c65e84e110ee 0x2ec64848778532 0x21da660c0e90242 0x95c50b48778fba) (w 0x219c3998cc38d6a 0x6340dd847f198b 0x20f443b811d04e2 0x15bc2ff48778532)) (q (w 0x331e23f8cbc8adf 0x11fc65f4cc98c9a 0xe0c19b4ccb8c9a 0xa6466585ff136a) (w 0x290a1c1c64d08fe 0xc0418286570eba 0x33243a4899f0706 0x28d21c1c64d08fe)))) (q (q (q (w 0xe0c32749b5823a 0xd6465e438390ee 0x2a6448643598ea2 0x1ffc35d487787f2) (w 0x1af41c9823d10ee 0x1abc349864d0d6a 0x157c23f847d10ce 0x9c40c681bb0ea2)) (q (w 0xe0c1ac811d04de 0x3dc094815d0532 0x1f0c2c5435981c6 0x55c37788bf066e) (w 0xa6418280b1107a 0xe0e23f86ab0dca 0x1df41f583b914b1 0x185c08d80f1025a))) (q (q (w 0x2d142b48571164a 0x1afc1c186f70abe 0xa644da86cf0cbe 0x32b21c1c6bf08fe) (w 0x4b4154861701d2 0x11fc14c855f107e 0xe0c381823d0d7e 0x4a40ae83590cbe)) (q (w 0x1cfa071c0e301ee 0x19dc270866508fe 0x3dc07180130c8a 0x38e094815d0532) (w 0x64207bc12d16c5 0x318c597435988fe 0xee664483588707 0xff40ad8735082d))))) (q (q (q (q (w 0x15a623f82990da6 0x14d459d83230105 0x270c1d189e708c6 0x3c43d5802b0ad2) (w 0x18c03285cb0d36 0x4840d28aa28ad3 0xe0c1dc856904e2 0x28421dccabd00c6)) (q (w 0x3a4137812103ea 0x8f45b1812d0c16 0xa6455e83b90db6 0x18c358812902ba) (w 0xdac1908c6e8773 0xd6464484bf165e 0x95c41d45698d36 0x83413787ab0ae3))) (q (q (w 0x1e22c5cb4518ea 0x1404b82571976 0x9bc138820d034a 0xe0c2c5811d023e) (w 0x182a2b4cabd0ad2 0x8f45b1812d197e 0x19441dc85690db6 0x57414c86b108fe)) (q (w 0x4d42dd43b98252 0x36c24e4569825a 0x941c581210436 0x1ad42118adf05be) (w 0x2c41ab815702b6 0x1a4435986b70d76 0x2c64338afd07fe 0x183c09683c90655)))) (q (q (q (w 0xcae2af86df0c46 0xefc1de8357190d 0x36c074832b060a 0x19c0348b2115fa) (w 0x2c60318b450162 0xc1416f87090f91 0x1b143638423083a 0x56c0dd80b10d5e)) (q (w 0x219c1ff81b902ae 0x15c43f340b18532 0x25a45a2847f044a 0x3a42b8432b834a) (w 0xcaa2b8c0bb0242 0x15c43b7859d0a22 0x270a195c1a5168a 0x1ad446785350e1a))) (q (q (w 0x11f43998c650d26 0x342ce458b88fe 0x162c0dd4623800e 0x157c058832b00c6) (w 0x27cc61a818d0532 0x4a40ae83b90706 0xcae43381908163 0x1bd4307823d01ed)) (q (w 0x1a4428a832a8d23 0x10a2348c29901d2 0x25dc37a46ab90ce 0x48405686ab0a2a) (w 0x6ec14c855f00c6 0x9bc13881f5031a 0x1a4614c88670d22 0xf64016837501a1)))))) (q (q (q (q (q (w 0x14c4299832101f6 0x3c420b85830946 0x9c4531811b01d2 0x32d435a46ab84da) (w 0x11fc23e8c650d26 0x8f407b86068d67 0x166a112c6bd044a 0x1aa40fa88d30366)) (q (w 0x9bc1668007058e 0x1b7e5a280e91982 0xb41ec85af01a1 0x2ac22785830a6a) (w 0x9ac57184b10986 0x2ae35581a50236 0x24342d5884901ed 0x2ac13781210176))) (q (q (w 0x69414c8b450dbe 0x2c43a886910d56 0x1b7e094815d0772 0x14c4299844f1565) (w 0x1acc42386de8dcb 0xa6434886ab031a 0x1d44094815d0772 0x268c37f46df8162)) (q (w 0x127410d89ce8e13 0x4b430486130726 0xa642af81b9107e 0x144407b86128437) (w 0x3a4384823d0436 0x3de14c855f01b6 0x48405d89a30b39 0x2d14112847f01ee)))) (q (q (q (w 0x6940c682990abe 0x3de3a8869113e6 0x18c5f18c650375 0x1b7c4f9818d01ee) (w 0x4a40ae82990162 0x24432640b18772 0x15c43c640918e92 0x18c5a28091034a)) (q (w 0xe0c4f9818d0376 0x11fc32783b90532 0x4a40ae80b10c9a 0x193423f896e8123) (w 0x3a407780aa81ef 0x2ac42381208157 0x1aac0c681a50612 0x15ba10dc64d08fe))) (q (q (w 0x29cc0dd812d00c6 0x27cc288818d1762 0x3dc32b821b0cb6 0x193423f80910ea2) (w 0xa642af83b90162 0x31ba048c12902ba 0x2c625f8b2f08c6 0x2c1405889a30ce5)) (q (w 0x191427082990abe 0x2c1207bc47f0cd2 0x19b210dc66508fe 0x105c52183ef185a) (w 0x118c0d38671061a 0x2020d3c66508be 0x3ec07e80cf02fe 0x1e0401581a70a6a))))) (q (q (q (q (w 0x46c08e80e501ce 0x3ee33a864509c2 0x15c19f88a70219 0x157c22f81a70ce2) (w 0x3f61c9866508fe 0xf543368c831759 0x3ec07e853502d6 0xa642af870f08fe)) (q (w 0x191427086650cea 0x3ec288867281f7 0x18042e0821b06b2 0x8f45b1812d026a) (w 0x19a438780f70cea 0x4c32284e10cca 0xa642af80e30122 0x1dba048c12902ba))) (q (q (w 0x6c3d5859d0f8a 0x36c07480f1164a 0x55c0dc818d04e2 0x219c1f3823309f6) (w 0x93c3fb8299017a 0x13645f486ea81c7 0x1b1207bc0bd049e 0xf9c3f880f717d2)) (q (w 0x3de12787f7017a 0x11f439984cb0d69 0x160c20b40fb88fe 0x3a407880fd8036) (w 0x3ec0dc818d04e2 0x2f4119823102ae 0xa6412787f701c6 0x3ee1018c4481c7)))) (q (q (q (w 0x69e1388a9f0241 0x86e2b2889d0d99 0x2dda112c11d135d 0x69c1dcc0bd0496) (w 0x13ec14c8225017a 0x329c10d80bd194e 0x302a071c0e3017a 0x1dbc112c49d03ea)) (q (w 0x3c400d87ab0b3a 0x32240d380db01d2 0x93c1c180f70fee 0x219c05e80e30532) (w 0x160a00dc12902ba 0x3bc25883f302e6 0x223413787a701c7 0x32245b443d58406))) (q (q (w 0x1276433829907cf 0xf5410d80bd07aa 0x4a40ae80bd0036 0x3c413580fc8037) (w 0x2f411887f701d2 0x92c1dc81a701fb 0x57414c80bd0036 0x2f45f4401b8252)) (q (w 0x2cc2265c24f034f 0x15c6339856f8482 0x1a461278b0509b2 0x1a409080db0605) (w 0x142c23f81bd00c6 0x6f40ab88fc837b 0x186c14c855f0cee 0x199433480bd0cd6))))))) (q (q (q (q (q (q (w 0xd642888570837b 0x1992181c669049e 0xfdc3c0461b86b2 0x2c44490466b81ce) (w 0x19a42af866b0c02 0x8cc4cc8157191e 0x199423f80bd0532 0x186c28886730496)) (q (w 0x19a418186750726 0x15c2181c1bd0cca 0xc0c3d084d9049e 0x24400d8013037a) (w 0x147a00dc12902ba 0xcf41cd409188b6 0xc0e12b8c96837b 0xe21cdc4611171))) (q (q (w 0xce41a682dd06c2 0xd8627884250926 0x1ae436b84e11301 0x157c32c86f10d92) (w 0x172228fc1d70532 0x15c62708c350afa 0x147e0e88b9f0a3d 0x10cc36e85150ded)) (q (w 0x32240ca86588afb 0x1a5c2d485c8832b 0x186e433854a8b53 0x6542d487491912) (w 0xa642af851f0706 0x57443381d503ae 0x66a0cac01b0252 0x1d44195451f8abe)))) (q (q (q (w 0x1bc22d4c57d0657 0x229c299466b9156 0xb7424984c30672 0x1b4c36fc42f0862) (w 0x1f2c62281f50366 0x1a6c36d85cb0726 0x1b9a384cc890abe 0x31140fa81b30dbe)) (q (w 0x1bd42e783930f96 0x157c38485150d3e 0x288c32846df9912 0x1b0428a86c68e13) (w 0xcac33587090dbe 0x7540eb81d10b52 0x1d44582812902ba 0xa642af8867032a))) (q (q (w 0x656094815d0036 0x1cfa195c4e10e29 0x1bf436486d709c2 0x75c14c87330cb2) (w 0x9c422789428b53 0x4742168b67085e 0x1f7434985c70d6a 0x1b4a335c47f08fa)) (q (w 0x5d40c546df9526 0x10b45ff4175800e 0x1d244cf85bf0e2b 0x7540e881910ae2) (w 0x15c45b447358b52 0x16a433587350c9e 0x16a60ea81d10532 0x1cd637e850b0dad))))) (q (q (q (q (w 0xe6c3bec9e70605 0x8723d3c69b0b96 0x95c21c802f02ea 0x1e9c28585d70e2a) (w 0x7442d484fb0e6a 0x152a0bac1d503ae 0x157c39985a98e6a 0x1c563a881d70532)) (q (w 0xd663a883590d61 0x1e723eec43106a9 0x2ab425a82a7854e 0xe4c21787dd0d76) (w 0x1af42e386b5078e 0x11fc23e86af0d7e 0x74438a81d50abe 0xa641ac851f0f3b))) (q (q (w 0x182c09688f88a3f 0x1b6c2e5881d0726 0x1ffe2af86dd0d82 0x12c23eec42f0fb9) (w 0x9bc247844f01de 0x13c40fa842504da 0xe4c3ee86ef0366 0x197c2eb8703047a)) (q (w 0x13ec3ff850b0d9e 0x5d43a887150a3e 0x6c0ea81d10abe 0x5d60ca812902ba) (w 0x1b2436b85a70df1 0x9e41c1858b0cb2 0x147e39981908707 0x162e05d806f0241)))) (q (q (q (w 0x2ac4c881a50b3e 0x147c28886f90d56 0xe0c3a888650dae 0x157c14c81d103ae) (w 0x2cec18d8ca88157 0x117c17d831b8a6a 0x2ac1c1cb130062 0x744094815d02ea)) (q (w 0x2cea055c1950036 0x2c4c018845f05f6 0x15c4663867702eb 0x198c33886650cd2) (w 0x7440ca80ab0c8a 0x57400d81d503ae 0x13644c040ab8252 0x1b2437883d50df2))) (q (q (w 0x3a0cac6d70d72 0x238c090820100de 0xd5c1dd80db04de 0x6546538bd10df2) (w 0x1b2436b8735078e 0x157c33888650dfa 0x65605e81d70532 0x2e7c267856507cd)) (q (w 0x2f40e8855f07aa 0xf9e3d0854a85f7 0x219c17d8743173e 0x6540e882990abe) (w 0x4a40ae801b0156 0x55c0c68c1e85f7 0x3f411982710242 0x2f414c824f0cd6)))))) (q (q (q (q (q (w 0xe4c15383e8899f 0x1aec35e83c7096a 0x11fc35786b10d7e 0x157c2a582a78abe) (w 0x2f465384fb0532 0x75465384cf0436 0x34a267c1d1017a 0x279c64a84ff06fe)) (q (w 0x142c1f385a7849e 0x19a433b839b08fe 0x133c33185c10cca 0x157c05e819505f6) (w 0x6c0ea81d10532 0x656055812902ba 0x238c100806f0b3d 0x89406d826f0242))) (q (q (w 0x329c37c84d90a22 0x19c443286c90dae 0xa8a112c0bd03ae 0xfdc100800f01e2) (w 0x2f434b85c91816 0x127407b85648547 0x2f40ea83d50546 0x1d0c34883e681ef)) (q (w 0xa6443380f70026 0x57400d80ab032a 0x8941c181290abe 0x4a40ae80ab032a) (w 0xaa200dc01b03a2 0x21f44cb40ab847a 0x270c36940f78372 0x10944fa41959526)))) (q (q (q (w 0x69402a4195832a 0x4840428aa30e52 0x279c020805b00c6 0x172c0ca838d0742) (w 0x182c07484b9026a 0x2f44358865110c2 0xa64219850b0a12 0x1cd40ae873304ea)) (q (w 0xa642af8c4c8083 0x295c08f80d680ab 0x3a042c02f04ae 0x1ac037870d1932) (w 0xbc12b80810112 0x4220cac9e700b6 0x48404180cb0e1a 0xd543778c4100c6))) (q (q (w 0x279c02d81950306 0x3a401780850746 0xb0430b405b8d7e 0x2f4402a85d700b6) (w 0x1afc28a833f0dee 0x1cd427d80410dba 0x9d414c855f0a3e 0x2404367404182ba)) (q (w 0xa642af80410d82 0x16a2020c15d0e66 0x157c399804103ae 0x219a020c15d0532) (w 0x152c23f847d1986 0x182a041c2990abe 0x4d44d340858582 0x8741c681ef0b96))))) (q (q (q (q (w 0x157c12b84390606 0x32e13a850b0d36 0x2a3a112c0550bad 0x1ab4367805b0672) (w 0x145437b82250526 0x20c27d80cb0dba 0x16e13a815d0532 0x1ab407481950605)) (q (w 0x572065c5d70526 0x1e9c21940838106 0x75404180cb0a16 0x574020805b03a2) (w 0x16e22686148083 0x20e328823d0db5 0x32e326823d0d79 0x142c0cac0830551))) (q (q (w 0xa8e14c82258abe 0xfe423582651595 0xe4c27886f71222 0x1b743818515047a) (w 0x13ec15186cf0cbe 0x157c38a851f0e6a 0x16c15442a384ea 0x11fc06582a880b7)) (q (w 0x157c2a582990abe 0x1c0a17dc2750532 0x8921eac65f0156 0x157c17d83d504ea) (w 0x219a112c2750532 0x29c06c42fb8f3a 0xd6417d854a87ab 0x1b4a1acc2990abe)))) (q (q (q (w 0x1f741cd839306c2 0x1a6436d80830b96 0x256c35886c10c42 0x13ec28585070866) (w 0x7542af83590a82 0xbec0c8435983a2 0x3a459242fb8dba 0x25fc227858d04e6)) (q (w 0x124c19c834d05ba 0x13c40fa8425091e 0x1f741cd86ef0366 0xbec27d85150dee) (w 0x1c0c2eb823d0726 0x1b3c32f86dd0d5a 0x8940e881d506b2 0x5742af80410546))) (q (q (w 0x195a020c01b0252 0x270c1d1882106aa 0x13844cf8659086a 0xd520d9c7510e92) (w 0x1b1c21a89c30746 0x30d426f88210d8a 0x1d440d986c90c9e 0x1b3a0d9c275078e)) (q (w 0x137c32742258f22 0x222151c99f0d8a 0x285c234831d064a 0x95c628802f03de) (w 0x15b42b842fb8b7e 0x259409a82fb09c2 0x6cc151875104ea 0x10455e8225078e)))))))) (q (q (q (q (q (q (w 0x6c094815d0532 0x1044f180128083 0x4a40ae82990abe 0x2162af80848083) (w 0x4b450341b38532 0x184a17dc6071946 0x3294528812d0e9a 0x144428d82990abe)) (q (w 0x4b44948610864b 0xbec192838d1106 0x14ba17dc51f0abe 0xc9425f8aa918ae) (w 0xf041e4860f0c26 0x147c28a851105f6 0x6ce14482750366 0x157c160855f00b5))) (q (q (w 0x9d40d9805b8532 0x9d404241b38512 0x268c30940858512 0x11fc21c8257180e) (w 0xa2414c855f0c0e 0x220c1c683028583 0x214160812d0792 0x9d402d40858532)) (q (w 0x5740d980850512 0x8e42b5405b8252 0xfac19d82ab0b1e 0x19642af8391071e) (w 0x4b435086e10c4a 0xa642af83e90c22 0x1ae439c8611025a 0x2160e981d70d92)))) (q (q (q (w 0x6ce21c82571805 0x32c40641d383a2 0x203211cc55f0c0e 0xa642af860b0106) (w 0x1632160c28904ea 0x145458d82fb8672 0xb8c306432596d2 0xebc307838506ce)) (q (w 0xe4c19288cd0a2a 0x7440eb855f0c2a 0x8e614c823908fe 0x224043804300c1) (w 0x175401788ed0922 0xf241f4855f0726 0x157c1608239025a 0x9d414481d103aa))) (q (q (w 0x18243c7880c8087 0x16c04281d30086 0x57414c855f0512 0x19b2021c2750252) (w 0x2aa40c783ef0656 0x19143a185110ce6 0x157c2a5847f0cd2 0x19d202dc47f0532)) (q (w 0xa642af805b0156 0x16e332864504ea 0x1863008b1113b1 0x2da43a182fb0061) (w 0xe14171866c810b 0x23343a183af06ce 0x6cc33a8393010a 0x16c0e881d70ce2))))) (q (q (q (q (w 0x4c332866908fe 0x57414c855f0086 0x10e020801b0252 0x12fc12b843509f9) (w 0x1d22042cc3500b7 0x1d44042864f00b6 0x10602080430546 0x10e43288e30b3d)) (q (w 0x8cc1338157191d 0xa6412583b90462 0x13420b405b817a 0xff409080431012) (w 0x3a4101826502fa 0x302c3fb823317d2 0x75c12583f70526 0x57405e805b03a2))) (q (q (w 0x10e020801b0252 0x92c119817b1919 0x10c14480bd1816 0x10e020801b0252) (w 0x199423f8cbd0cd1 0x16408e808080b7 0x18640bb802f079e 0x9d402a85c1051a)) (q (w 0x57402d86770cc6 0x2f412782330252 0x16600d80410086 0x1704042c7cb0b4d) (w 0x7440eb81d50ce2 0x19dc05e866300b2 0x4a40ae804100b6 0x238c00740598086)))) (q (q (q (w 0x8c4067809701f2 0x18412583f7005e 0x198c13a80550b82 0x326a02ac669017a) (w 0x27f414680cf0ff2 0x17043e5824b005e 0x7440eb81d50ce2 0x16433a839300aa)) (q (w 0x198c05e805b0cee 0x4a40ae80430026 0x1baa00dc0410036 0x1563f886c509b2) (w 0x2fa4336405997d2 0x4c3d084dd049e 0x10400d8043017a 0xe8405380d28037))) (q (q (w 0x11fc23e8cc48083 0xa642af854b0087 0x6c3b9812902ba 0x9f42af82a880b7) (w 0xe6c217857880c3 0x6dc2e383f90732 0x1840e881d5054e 0x193435f80cb0d6a)) (q (w 0x11f443387330d26 0x32da053c29908fe 0x7f45b740ab8ee6 0x74e3b9854a836f) (w 0x6c02d80a70155 0x21fa02dc12902ba 0x1aec29880ab8966 0x2ecc63286b10c9a)))))) (q (q (q (w 0x57211cc54108fe 0xbee09482c18322 0x1d0c34d80b10db1 0x8e417d85190a26) (w 0x964009812902ba 0x2222058c05b0036 0x1af406585310726 0x6442af847f18ca)) (q (w 0x24a41e0829a8473 0x1b5a14dc3930abe 0x182c2e5829b02aa 0xa645b1812d026a) (w 0x1b5a0aac69b0d62 0x5d60e881d702ea 0x1a6c36d808302aa 0x2c411c85190e86))) (w 0x4c094815d00b6 0x1ad202dc01b04b2 0x11f44338733142e 0x41c24f08fe)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,205517995937372217347250667526),(8,12483739734),(9,12886425686),(10,11677450286),(11,807172572689278726433099333704),(12,121503618818080),(13,864786796234940474),(24,1139543212648169648),(25,954875284208885897),(28,1315899153751596966377522700900042364508717090),(29,119309226336310),(30,96218408689806),(31,4722915986902283173935),(32,75263491412736369298186390),(33,1135044005563588655),(34,134156727894228),(35,6494024117452704669832),(37,96768768655499),(38,129207784038539),(40,4353895520541424082966),(41,8966180598543021457582),(42,16242229367),(44,1089972277175566455),(45,58035376137024715138973761),(46,56523739179593322934091839),(48,4611978786491987329072),(56,792729752825897095),(65,9298280510072411775023),(66,42041886283435012336624115646599446673),(69,47282154250255),(71,562985691508981786),(72,4612235521361185693788),(83,623996739915794094171554799663),(85,606627495841284146276619214903),(90,136905574113473),(98,102816552321087),(101,1116992768381034553),(113,601709588153048809574619111562),(123,31073949968330192266533027456632610854),(125,8966171565502290649262),(126,71031291813405978875093145),(129,121508719665298),(135,8744238626131537256495),(138,516155),(148,105564794527897),(161,517946946456313882),(165,851243555451494426),(167,11289920815357093109778),(168,194621209395299),(169,1121502422637977753),(170,344404805209758529571355238195687835697199),(172,316946200146898634333009338407),(174,864786796705423406),(175,1139547061341741273),(181,8966180598543021744322),(186,626468691428488205374608252975),(199,1139547611231772903),(200,549504033107746863),(202,614073270333112924551812448304),(204,8596759265629327753272),(205,9150404786069051392062),(206,453134416945752442679775854639),(211,127005942538393),(215,1139543209359646895),(217,9335174030108084535449),(219,302093037140503958386337341495),(222,576527278931566665),(233,9297735538780485959739),(236,356560887527264672317203333134),(237,127008761127095),(251,12282355865),(252,4058639516323945988113),(253,217805640329047920983887349576220757319718),(255,30409133081966396258690910418658131982),(263,6789154008234084974740),(265,58337644507907577269280854),(267,116010960470195),(269,16644980855),(270,76171514199765411928932528),(274,138550679928951),(288,76473745663652078550229145),(301,549504033107746875),(303,26587602579229482468186951385163882534),(315,102265319989334),(316,1139547611097555120),(330,544999330814558233),(334,76166901946222505878020175),(337,15436529783),(338,128651115544635),(339,76171477310714335025569839),(352,475421569262386483338536665153),(353,2028466291749516060052333485178886),(354,194621209362531),(359,626470506366937841476809498769),(368,1121528813870317752),(371,1094503917570801798),(372,15436677319),(373,13423403142),(374,14564352151),(375,1085474175173714095),(378,576522880616620064),(385,136905372663961),(387,127007620407462),(388,84122774093878),(389,1139516821147566234),(390,13691871370),(391,8966176081197418266670),(392,1121523314298642585),(393,106114617417881),(396,129207784546474),(397,9335115480015736209596),(403,563010982424281168),(405,33249260510082084012220463),(426,1094503917638443208),(429,8929066404873044705419),(430,16242082003),(431,14228807826),(435,1139543212648358064),(436,41875712506500728483569499857993981994),(437,1139547611231649980),(449,1139543212648005808),(460,4353697344563486015526),(461,1085496716571312273),(463,131957100691567),(466,38690090632502035968614432),(468,16644776088),(469,106114684551321),(470,8375371309099063795754),(482,9335137998014409965762),(486,133605831155925),(490,65289853400915678606860424),(493,16913244316),(494,62128312811537),(505,15705358563),(506,129204361674891),(507,12282175623),(509,68613440138143526198296711),(510,16242229475),(511,16242262243),(513,544992733744791577),(514,62128312754193),(519,133056611369071),(520,3948013104425213616154),(521,7084391993652456505407),(523,129207784259722),(524,14564253839),(532,4722915986902752960559),(533,576529477887721504),(535,1085494517279621265),(543,1062978719843827886),(545,21270183535852147602737922894746837074),(546,1135012665119735840),(547,1085484072456175761),(553,1139543212648358033),(558,562985691509096496),(565,1135039063265132714),(579,15906709713),(580,4722929494947621216273),(581,72846377854976078946623630),(582,1121528814205796553),(592,132506990485680),(594,1089995916877168823),(600,133605830836370),(604,292768064666468384),(605,13724936103172250435636),(606,1116981224045748279),(611,1117027414004564156),(613,136904701304985),(626,480376352582726368486849978513),(627,138554572144733),(629,846779546028187787),(637,16913416315),(657,576529479565533244),(661,1103503417627091100),(681,623997044065971576529133903919),(688,1094504467595583690),(689,4464621029226359283768),(691,14942159955973048975366),(692,85771571175457),(693,1842027226665943074),(695,9335174031207529119897),(697,12064621030353373036610),(698,819723857564188704),(699,1139547611231617208),(701,316949222461456675905573486609),(702,16913350779),(703,14564303000),(705,124804368777350),(706,1121502972125511855),(707,116009685147786),(708,3285347),(709,720660613043462279),(712,121509726724252),(713,12953264273),(714,10201538649),(715,517963990832963654),(716,132506722107577),(717,1035908187906162790),(718,1089951383434608754),(719,1080944184179867760),(721,9298023807094353002650),(722,8633923006042299809963),(723,616566984871896539324799459478),(725,702641815480746012),(726,7158165463547801387146),(727,16644776141),(729,1116972981198831736),(730,1053922586415644778),(731,657604719695413264),(770,106114684608672),(780,9335174009767455023257),(781,8633652754326502228015),(783,1121524412534620214),(785,133053994319986),(788,12483674158),(790,47834259185689),(795,626472924366164548418442690754),(804,1058449279075868826),(809,8966176092743431454914),(857,9335147005211717787695),(879,4665246395938452914794178401460271),(882,9335151513212546416811),(898,139097952608303),(899,1040432681274515591),(900,128655075270710),(901,15435964527),(902,121510599205058),(903,7195067958344652161086),(904,131956831797359),(905,38688024583651682209234961),(907,1094503917638443206),(908,9298240006267967471818),(909,12416393279),(910,4722897968104921874491),(911,100617260687510),(912,12282380438),(913,4722915986902954598462),(914,544971292731129894),(915,15839617219),(917,106113610752145),(918,1058448728514674830),(919,33249260347934903160397866),(920,414381198463688733),(921,16107036719),(922,138554572234864),(923,38689795484596856347287584),(924,131951865233501),(925,106115422896285),(926,576509136183959569),(927,563014831990071358),(928,105565599940671),(929,15704998011),(930,102266795728959),(931,15436030071),(932,133053121749079),(933,16644882551),(934,139104933011672),(935,136351656632407),(936,16644489335),(937,136354878374007),(938,1080955727306866742),(939,562985691509030944),(940,102266258858047),(941,76171476923422913241735200),(942,6309281904905026920462),(943,8965991420966902775942),(944,4353697344013394558998),(945,846779546229465235),(946,3800425643785434161174),(947,1139543212648366288),(948,9298280541961001042096),(949,1139547611231568050),(950,851266649557827642),(951,80273610948694),(952,1139544862251368636),(953,16912441403),(954,132504104665248),(955,138550948356154),(956,4280162600086766542898),(957,80273610948698),(958,1121528812058198169),(959,864771402066083904),(960,837749804301860922),(961,9298028310144627245212),(962,1040432131049119914),(963,1094477526137757862),(964,138555109113975),(965,105565331054656),(966,819735405792378934),(967,1116998272918667321),(969,1040432131183337622),(970,136351656386614),(971,1139547611231355057),(972,1053944579198673062),(973,106114751053870),(975,614076294640081469416092958752),(976,136351925067834),(977,136903694680231),(978,1139516821147631770),(980,78624410157102),(981,102814740168794),(982,1058448728581857446),(983,105565331505215),(984,105565330784319),(985,1062978718233223343),(986,1117025761380720704),(987,1116998272918937664),(988,133053792837696),(989,1085473625686343855),(990,1139547611231699122),(991,97318524026966),(992,1094503917571162290),(993,9298280537558256320614),(994,4501523518525920698394),(995,1139547611231748312),(996,1121524407836917846),(997,1139543210634641553),(998,16644571265),(999,132506654916783),(1000,136351656714294),(1001,819750799357239312),(1002,1044962120432017583),(1003,1040432130981970062),(1004,1089997560506671187),(1005,1089998115900424375),(1007,105564794118208),(1008,15503745190),(1009,783706608773414958),(1010,15435948118),(1011,80273610948686),(1012,136354877939814),(1013,9298280541961001042065),(1014,106114617491598),(1015,106115154436238),(1017,16644964481),(1018,102816686727315),(1019,842274297670213779),(1020,132505715417264),(1021,131957100232815),(1022,138548129538064),(1024,35666521691354353029660697),(1025,12953452697),(1026,594249002290346497887880003626),(1027,138554371817681),(1028,1135039612953886896),(1029,1135039612953501872),(1031,102265051635847),(1032,1035927975893524519),(1033,38690238463189494776291419),(1034,8523269561548874842287),(1035,12953551008),(1036,106115489980576),(1037,6789199044230358679700),(1039,106664910053514),(1040,563012083009683516),(1041,9298253512661957206095),(1042,5030513005691547397458282919985184),(1043,6530723898583773839392),(1044,54103895071279337860964374),(1045,6973445756352803045408),(1046,571996609764109536384279568406),(1047,4353940558186428219451),(1048,1116992773347090489),(1049,616549754653358691810852618290),(1050,9298028310144627376284),(1051,9150422825756194070571),(1052,616567590700032047328494035089),(1053,828750302836629639),(1054,3800308532600855977998),(1055,38690090632502035633012768),(1056,1139543212648317098),(1057,1089973376754573487),(1058,1139544862318485724),(1061,139100838338653),(1062,11745443982),(1063,4612167954171159003215),(1064,76170997470230226033410202),(1065,6973445756352802979872),(1066,65289816507427531120648328),(1067,16107307089),(1068,35666521691354353029759001),(1069,1135040155125456974),(1070,1049405239536902200),(1071,1139544860908855483),(1073,8560226104488653357120),(1074,1080959577744744497),(1075,15704383535),(1076,9039481123398356893752),(1077,5571448169104866164774),(1078,9039449596551362306104),(1079,1085497268340801741),(1080,1103501219409182857),(1081,1139532215182966941),(1082,9298280542513307254996),(1084,7084333430913241235519),(1085,70424282919606135317520431),(1087,302093037177474007727421743159),(1088,16712106200),(1089,50583440990240),(1090,684627416971264024),(1091,106115221422129),(1093,1094478076094898330),(1094,1094477526070509718),(1095,1094477526070542490),(1096,9039481125597648486460),(1097,139104060383445),(1098,1035875196986581031),(1099,15435948079),(1100,16913006721),(1101,14564253830),(1103,6715263431551536775200),(1104,553978492321464352),(1105,576511335677034521),(1106,553993337540182041),(1108,131949650640955),(1110,1094498968359362743),(1111,563016481593212990),(1112,101716571013262),(1113,4464404833902378024992),(1114,4501537040870949789758),(1115,68724845707293),(1117,100063276326966),(1118,132506990739649),(1120,1121528813870252208),(1121,1139516820946133145),(1122,36876296263881448235851818),(1123,544986138285695008),(1124,544997684231471129),(1125,68725584248858),(1126,4722915986900672561199),(1127,1121528814205984976),(1128,6752197464743073595478),(1129,15503999174),(1130,133606435250374),(1131,292768064666533913),(1132,6973445789342178902124),(1133,4353827965996116664345),(1134,8966176068551893532811),(1135,562998336161054749),(1136,693638465322098830),(1137,693638465322098827),(1138,604188189162971132675796426774),(1139,680108420825276486),(1140,4464643538427195088921),(1141,562985691509096473),(1142,114907555790880),(1143,495439394686246926),(1144,132506655146167),(1145,16107036779),(1146,1139547611231781084),(1147,14564352146),(1148,576529477686001693),(1149,576510785988329501),(1151,531472589483597849),(1152,4722929497701635285054),(1153,869297544769020057),(1154,68725584363552),(1155,106115221422225),(1156,1134992876594921504),(1157,8389615702),(1159,139101174431901),(1161,396360202146021393),(1162,133049296576598),(1163,3948067152569081397327),(1164,101167352127638),(1165,4612095880082298912797),(1166,576511335744413721),(1167,792729752423284875),(1169,4722911482202070376473),(1170,1139547611097211064),(1171,4243215057748501389391),(1172,576522880885129295),(1173,562985691509047338),(1174,119305602302032),(1175,616566985867709920896671506464),(1176,576523981403512894),(1177,563016481593065532),(1178,105564793913407),(1179,100617193570454),(1180,576511335677304857),(1181,9298280541961001115832),(1182,1121515067424571552),(1183,1135039060446134318),(1184,864791193812328511),(1185,1044962122311205058),(1186,136904768684199),(1187,136904701657304),(1188,136904701427878),(1189,136904701657271),(1190,107212182732886),(1191,1121530463808970968),(1192,136905372827856),(1193,9335137998014611202235),(1194,47833453879321),(1195,106115221545120),(1196,1085473625417711761),(1197,138555110088899),(1198,38688024583653881836445721),(1199,4612235522460697346110),(1200,38688024583651132520529945),(1201,1094506666081501295),(1203,116560246309013),(1204,4722915982503162921015),(1205,132506990731457),(1206,1094477525197996179),(1207,4722897968105995853886),(1208,4501487489728901693519),(1209,62128581632032),(1210,8633918497494601515146),(1212,4169256924873861890073),(1213,4353827965996921970713),(1214,4722929497701635416126),(1216,4722897966455654572094),(1217,4722915986902551748670),(1218,4722915988552020582462),(1219,896281202939060246),(1220,544971293200973849),(1221,103366643826845),(1222,1053967119858139311),(1223,124806851911818),(1224,1094478076094660755),(1225,6604483882421463040082),(1226,596758433233332586776451547168),(1228,133603012305043),(1229,864776894657339417),(1230,8892389116999019921579),(1231,126456051982423),(1232,50033282474013),(1233,4722897970854976249918),(1234,824254399454986286),(1236,1139544860908806301),(1237,4722915986902954401854),(1238,35667370358692378021806087),(1240,7158129430352400441490),(1241,8929260055253136105518),(1243,4722897970854976380990),(1244,4538191809097368862745),(1245,6040461329),(1246,4722929482856147451921),(1247,481935193277063238),(1248,9297942706013082640430),(1249,136904701575321),(1250,136905574113463),(1251,36876591452328370553708631),(1252,9335151511563212128460),(1253,9335169527061636006076),(1254,9187564043226314244290),(1255,517963990832963606),(1256,517964540790063178),(1257,9335169527061367455956),(1258,8633913992245169733770),(1259,684617518278770705),(1261,73449401725068866288173190),(1262,1121530462466408600),(1263,9150368735829206351897),(1264,1085473625686147217),(1266,1044962122311344322),(1267,1121515617918664857),(1268,1121502421899804825),(1269,9298280542513911234761),(1270,1139547611097555160),(1271,76473745668182069678317762),(1272,1121523865061171353),(1273,1089974476467519658),(1275,136904768684215),(1276,842273746773524627),(1277,136904701575351),(1279,1139543212648169577),(1280,3948013102774872154138),(1281,75264229494205337832972438),(1282,4501523518525920698442),(1284,136905372598448),(1285,14564253847),(1286,87970997714971),(1287,136904835448943),(1289,136904768684225),(1290,76473745654662473696542925),(1292,9298280542513307263160),(1293,563013729324072989),(1294,1089973376754573478),(1295,1135013221654544545),(1296,106115490054301),(1298,8375353294700285845542),(1299,576522880884670481),(1300,9298276039463032807607),(1301,50583440973856),(1302,95663484682265),(1303,38690127625078721172922415),(1304,846779546028163211),(1305,819741454247182390),(1307,576508586428203033),(1308,549504033309188158),(1309,864786796167815192),(1310,576510785451458589),(1311,1058448728716075162),(1312,563016479981961241),(1314,576509136183992345),(1315,100063947497526),(1316,1058448728715903115),(1317,576525631207882811),(1318,38689795484596856615600145),(1319,837769594638655542),(1320,38689795484596856615723040),(1321,3984978655114472939567),(1322,1094501715594903735),(1324,138548129792081),(1325,1085463728604979342),(1326,106115221553297),(1327,127558852821167),(1328,127005405601962),(1329,103366643761299),(1330,106114617442457),(1331,85771571306524),(1332,4501487489728901668890),(1333,132506722107537),(1334,8375371309098996416554),(1335,8596714223584733315110),(1336,453136230334535913870138818642),(1338,38688024583653881769361433),(1339,6899906535768877908119),(1340,873796744135131270),(1341,8966135548799832473746),(1342,35667554925223303646330918),(1343,1040432681274695830),(1344,3549842628615114374820126641283122),(1345,83568924041249),(1346,8670987639222433071242),(1347,1040450824424702118),(1348,5030513005691547397458282919886880),(1349,9335174031209139765404),(1350,1139544860371943580),(1352,4058765635258407272490),(1353,292187098568775833105761493039),(1354,4501415414540529975325),(1355,4501487472134567903279),(1356,127008760782983),(1357,100615448510550),(1358,100065759912075),(1360,873799495061913738),(1362,8855256858896579870752),(1363,1139547611231699156),(1364,139104933011682),(1365,136905574211810),(1367,138544371318816),(1368,79171078561808),(1369,134156727894237),(1370,62128313196576),(1371,96768768483463),(1372,100617059180686),(1373,136905574121649),(1374,12214788186),(1375,102266795933759),(1376,102816149790859),(1377,414374600655503377),(1378,103366643761291),(1379,7158183480145401471146),(1380,36876591452328370083913778),(1381,1135043461848514738),(1382,864787345521631296),(1383,105561237168192),(1384,8929088879434633240640),(1385,3800470679781707866150),(1386,864793943195304000),(1387,576511335140163601),(1388,3948013102774872055822),(1389,9298028311794029101232),(1390,824254950217531534),(1391,127008760971398),(1392,127008760971407),(1394,1094503917571063974),(1395,1035933472713662528),(1396,1094503917638443174),(1397,101716570980494),(1398,36573806464478319221088278),(1399,10470006877),(1400,1094477526137757873),(1401,12416573610),(1402,129205167136943),(1403,576510785451434001),(1404,4243161012352271491098),(1405,100617059221646),(1407,134700376170642),(1408,76473745663651528794628242),(1409,73148645739437192012062782),(1410,8633913966403424993342),(1411,106115221553295),(1412,136349643128921),(1413,4169459600052776476686),(1414,4722929476255923544081),(1415,105565600006207),(1416,837755298839748666),(1417,1139543212648366256),(1418,105565330817087),(1419,96217066496016),(1420,409875948830457885),(1422,15571148995),(1423,58034195302163983754592288),(1425,100067235807295),(1426,16912711773),(1427,36876591447820373215297586),(1428,136902151110816),(1429,100067235774527),(1430,136902151102624),(1431,1139547611231781052),(1433,8486321992267675230262),(1434,1058470169796796554),(1435,53198639723788536736989320),(1436,7969822190145161576583),(1437,9335115465721481019580),(1438,102816082411659),(1439,136905573728423),(1440,1035933479626129471),(1441,3948067152569081389073),(1442,842261101517365390),(1443,1094499511604994134),(1444,869291496851112078),(1445,4353954082180255375410),(1446,1135044011536875687),(1447,117112015749264),(1448,864791194482761756),(1449,1135012671428460607),(1450,9335169524304802873450),(1451,106115221553303),(1452,1058470170803527855),(1453,864791193677455376),(1454,128655344214191),(1455,134705611301043),(1456,1139516821147680944),(1457,292768064398032928),(1458,56523739197617067829280831),(1459,1121528814205984944),(1461,1139547607875936432),(1462,1139544862318485692),(1463,36876591447815424607707186),(1464,35737819283481),(1465,136905574121665),(1466,553993337540452377),(1468,136904701657263),(1469,4722915986902954262575),(1470,1040455770481934478),(1471,1040455771018805398),(1472,139104060145757),(1473,16913465473),(1474,74959009283906837427200087),(1475,76171514204269011489194167),(1476,16644243545),(1477,4722659247085215547417),(1478,1121530463808970936),(1479,101167352111254),(1480,101167352111257),(1481,15637799054),(1482,9150287688078612643899),(1483,10201276494),(1484,1053925882802675799),(1485,1089954680358510679),(1486,106114617385023),(1487,1135044011470176432),(1488,563014832191529022),(1489,66526359715872),(1490,127555698098265),(1491,508942495779250208),(1492,128658095595687),(1493,596758433233301061579059953696),(1494,129758144512204),(1495,4501487493027436552234),(1498,50583441113151),(1499,14027415690),(1500,58032682556558299552669760),(1501,36574175300271255224442912),(1502,106115490054319),(1503,1135033558256771143),(1504,136902151209135),(1505,101167352037537),(1506,133602945056915),(1507,73449327915567977048694848),(1508,4501523517975896342554),(1509,4243161012353009967130),(1510,4243161012903638130713),(1511,8670843516337842946223),(1512,138554573152451),(1513,563012083009675324),(1514,563012081130143773),(1515,4612194984015327404061),(1516,8965959894120512241802),(1517,1094478076094898346),(1518,896317493198766215),(1519,1094477526137757831),(1520,1116976279062282272),(1521,1139547061408858300),(1522,136903225057464),(1523,1040432681274720431),(1524,127005942538390),(1525,127008761110662),(1526,127006546452650),(1527,576527278931632160),(1528,1135044011537268920),(1529,1135044011537260737),(1530,1058472918978617519),(1531,819743103312715800),(1532,824242304827080728),(1533,83570467921944),(1534,100617059246230),(1536,549472143847800858),(1538,128658296397871),(1539,1139547611231748280),(1540,4611978786491987329056),(1542,102266795712559),(1543,1139516821147631786),(1544,139104932995265),(1545,96768767647783),(1546,517963990765346838),(1547,517963990765592601),(1548,128655343706227),(1549,1089997561647743031),(1550,4243030392569445408790),(1551,5276264235127957438502),(1552,702641815480746077),(1553,83572547657757),(1554,517946396499173414),(1555,73148646009691107638010030),(1556,106115489988753),(1557,549472143847866394),(1559,136904701575361),(1560,7158165463547801428106),(1561,576527830432464955),(1562,16241319991),(1563,579425455678879381446652977166),(1564,100066296184895),(1565,1099011913835569335),(1566,7158165463547868733606),(1567,132502896590993),(1568,463918595744325646),(1569,414381198463688730),(1570,1053945679448522926),(1571,96768768458887),(1572,720660613043437703),(1573,788217906056077447),(1575,8255332438),(1576,136905372827793),(1577,7449788463),(1578,1058470714988478519),(1580,1058442681200525451),(1581,292768064599359517),(1582,1121529913650503855),(1583,7449960534),(1584,562985691509096480),(1586,139104126623791),(1587,1080943083996774432),(1588,720662262310920334),(1589,1080914493875806240),(1590,1116976278592421920),(1592,549472143847866410),(1593,119304595177489),(1595,14027382918),(1596,4501523500931586908202),(1597,562982942729912346),(1598,126451287154774),(1599,15704383574),(1600,864770297587687439),(1602,4722915986901142323247),(1604,16242262139),(1605,136905372475552),(1608,601709890642780653209114591366),(1609,9297978718315480530976),(1614,9335174016363987927223),(1615,1139547611231355047),(1616,9150639005139001606187),(1621,977344347165614102),(1623,8966135534505979953305),(1624,1094503917570941062),(1625,15503999161),(1628,1121523866068074690)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2076594 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20c14c855f03a5 0x16c00d812902ba 0x18411b8be88107 0x7d45654061817a) (w 0xa9c0da83f904ba 0x1afc35a827d00c2 0xa6423f847d10ce 0x7d40fd40618ee6)) (q (w 0x8dc119823102ae 0x1842a540b18552 0xa642af80830ee6 0x16c00d812902ba) (w 0xe41b183848107 0xb8c1c9833f1252 0x233c1888b3a8073 0x1ad429886b3098e))) (q (q (w 0x319443387330d26 0x6440dac47f08fa 0x1a6c04285ca83a7 0x1a7c04285ce83f7) (w 0x144c2b786d8810b 0x74e12781d30a32 0x83a058c2990161 0x7c20b8583014a)) (q (w 0x63409088e30c22 0x30ac12e80db01ba 0x2f4119823103ea 0x307a107c24b0dae) (w 0x36c11a812102ae 0x65c54b826103ea 0xe40b486d28473 0x35a12ec6990c42)))) (q (q (q (w 0x97436b815f02f6 0x157c0aa82370466 0x5d436d86b1036a 0x146428987430d36) (w 0x2f40da81d30322 0x4a40ae805b0106 0x16e00d82590026 0x152c0218061014d)) (q (w 0x57414c855f0ee6 0xe62021c01b0252 0x18611e81fd02b2 0x271a041c3ef0655) (w 0x1aec053c3ef0966 0x233c029843f13de 0x31942a08259085a 0x1ad4349873310ce))) (q (q (w 0x1932029c47f08fa 0x1aec0bf8a1d00c2 0x10fc1fc836702ee 0x219c632827504b2) (w 0x11fc23e86b50e66 0x11fc35880530d7a 0x14e12c80130abe 0x63c1f7832b0da5)) (q (w 0x1ac432886d91552 0xb0428c85130e86 0x1b62030c25902ba 0x8cc28c8513193e) (w 0x18405e824f0162 0x18613a815d0abe 0x2d9c21286df0ca1 0x1ac436b845f1626))))) (q (q (q (q (w 0x157c21485190e86 0x2c60eb81d104b2 0x2192042c0850de1 0x8e40428279041e) (w 0x7540eb81d10532 0x7ec36b4085817a 0x2c405e80850a32 0x1840e881d703aa)) (q (w 0x14c13a82590026 0x85c255406182ba 0xf4c14640858952 0x128416e84c3108a) (w 0x172c36c845f0736 0x144c3a1869b0dae 0x75c0ea81910a32 0x574029825903a2))) (q (q (w 0x4a400d805b0086 0x55614c81948163 0x34c25181031089 0x92c05e89990462) (w 0x117c0af843f02aa 0xfdc658410384ea 0xfe421f8529010a 0x40c36b80390da6)) (q (w 0x188434c86db0db2 0x146428987430d62 0x14c03080b10322 0x157c009805b0086) (w 0x6c12c812902ba 0x16fc38788388073 0x10e27082a30e92 0x266450188f70951)))) (q (q (q (w 0x93c25f8c070aee 0x196437c86e9017a 0x2d9c597805480a7 0x188c1208a8a80b7) (w 0x119430c82d50016 0x6cc021824f00b6 0x136426e84e100a6 0x310c06e861480a7)) (q (w 0x14ba02dc3c107a6 0xc14261805b021e 0x5ac422405b8d7a 0x1b6c02d86f516aa) (w 0x10bc3e582dd0986 0x86c35486fb0baa 0x96414c80530e96 0x7540eb81d109a6))) (q (q (w 0x2c1648a8480a7 0x2d9c2e6405b859a 0x16c2d384610736 0x137402180bd173e) (w 0x93c3aa823280b7 0xa6402d8659017a 0x75c0e884dd09c2 0x964009805303aa)) (q (w 0x157c0ae801b0072 0xda42d9405b8252 0x36c09088e300de 0x1b6c0cb83051886) (w 0x23c2030c0bd0d7a 0xf1c03086f507f2 0x86c36d86fb0baa 0x16c3a887890e96)))))) (q (q (q (q (q (w 0x7540eb84d30a7e 0xe412c801300a6 0x4a42af815d0036 0x16e12b8c0680a7) (w 0x65c1828a6d0109 0x193425f818f0cae 0x96415187490ca2 0x186270853f0a8a)) (q (w 0x327c05e824f00b1 0x18405e824f0466 0x16fc0f7804280b3 0x9642af892f026a) (w 0x2aaa021c2a309c2 0x208432b83f91122 0x9f41e380430cb2 0xa8c11287490ca2))) (q (q (w 0x10e270853f0abe 0x1bbc030c27d04bd 0x18438040b182ae 0xe8420a804480c3) (w 0xb72081c4ff09fa 0x63435686f70632 0x67412f81b904fa 0x40c25184c10532)) (q (w 0x7d4058831100c2 0x93c119823102ae 0xa6402c8043017a 0x136426e853f0a8a) (w 0x16612581a68087 0x14c02187510e96 0x57400d82590026 0x159a00dc0390252)))) (q (q (q (w 0x117c21f403981c2 0x14e2168cb88087 0xcaa030c439180d 0x16c1ff40b187e2) (w 0x2eb202dc053085a 0x182081c45f10de 0x1364593410f84ae 0x56625f808482ab)) (q (w 0x1a2a0aec96f0d01 0x156c34480b1021e 0x1a140ae88990f9a 0x19f43c5867f0c8e) (w 0x37c01c40b18d0e 0x156c02d86888073 0x152c33d88990f9a 0x18ac34385150162))) (q (q (w 0x1a043ef878b0f5e 0x28bc323405b8036 0x2aa2058c67d0cfe 0x1444347868b0106) (w 0x19fc32380b10a16 0xb0a058c6810cfa 0xf9419b833b00ce 0xebc1d980b3037a)) (q (w 0x2a4a033c3850712 0x20c08140b3884e 0x142c34780b30d12 0x191c058868d0a96) (w 0x1a14340878b0cfe 0x285418140b18cfa 0x11445d68315062e 0x1a2404180b388be))))) (q (q (q (q (w 0x2c444c87cd0ab6 0x191c3d7862b0d0a 0x6c3ef867d0cfe 0x1c74330408380b6) (w 0x1f7c3d7854a8163 0x27bc3b340df8f16 0x180a087c42d08be 0xf24299816b8eda)) (q (w 0x1a2a0bac51b0782 0x142c288868f031e 0x37a0c8c68101be 0xb7c46940df8036) (w 0x144434583f900ce 0x6443468acf01be 0x191c315861d0d06 0x1f7c33e878b0cfe))) (q (q (w 0x20c02d801b0d02 0x14c053810e80cf 0x156c0c786890d16 0x19c29b88990f9a) (w 0x1e2c340805b0106 0x14e00d867b0cfe 0x152a02dc5150d01 0x144434040678f6e)) (q (w 0x29e4e786808107 0x8c41ab81f502a9 0x143c05e867f0d02 0x14c127801b01bf) (w 0x6463a0854a821f 0x1a0426e82030a2a 0x18ac23e867f195e 0x93c087868b032b)))) (q (q (q (w 0xfcc343868500a6 0x2ee433f410f8036 0x5720cec67d159e 0x18ac23e81950e36) (w 0x1a340ce868b09a2 0x1a1c3428053021e 0x1a02087c3f30036 0x11f426b81959346)) (q (w 0x1a2c342801b0c56 0x80c058419d8036 0x19fc340823109ba 0x13f2058c47d017a) (w 0x92c05841b38946 0x6d64ff840a8163 0x14c34280b10339 0x132058c01b0c56))) (q (q (w 0x7c101887907fa 0x2f409082310466 0x1d0438d80fd0fee 0x14c094810f0162) (w 0x1a1406f868a8163 0x2c402987cd049e 0xe8402240df8036 0x226406f8577097e)) (q (w 0x2c402987cd049e 0x37e1f9801b0d0e 0x93c059806107f9 0x156c344889901be) (w 0x14c05887cd0036 0x2ce1f88b6e8163 0x37e05884cb00a5 0x2faa07ec3c90c05))))))) (q (q (q (q (q (q (w 0x14c058870707fe 0x8c41018190821f 0x14c3408515017a 0x134c31584790f9a) (w 0x6c06f868d0cfe 0x43e00d8687021e 0x19fc269847902b9 0x1a343e6810f0e36)) (q (w 0x6c315868701be 0x1f7c3e68194821f 0x6c06f87b50d16 0x14c3838bea8037) (w 0x43c058801b07f2 0x69a00dc0530496 0x14c058801b0e36 0x14e09f82b88037))) (q (q (w 0x2c626d84d70ca9 0x2c60588c1b0cb5 0x2c406fc61b0029 0x19cc28b86f2821f) (w 0x322408741299832 0x1b2c28786c682bb 0x65629b88c48323 0x156c0cb83f10d72)) (q (w 0x6762ad86710dae 0x674029c28700a5 0x304437c86e90de2 0x1af20cec55b10ce) (w 0x1b6c1f88557032a 0x1bfc0298557106e 0x155c0ce87e90dea 0x57400a88670036)))) (q (q (q (w 0x219c094854a80a7 0x944029415d8162 0x28644f840538036 0x141c28786f6832b) (w 0x3da087c053021e 0xef406d813f110e 0xf4436c8509060a 0x1bcc380861302b6)) (q (w 0x43c32d86eb0d76 0x219c00d815d1206 0x94402980b1002a 0x29bc0ca40f78036) (w 0x1c0437b815b07e2 0x219c2a8865f0dde 0x3dc5c182550162 0x14e00a801b00a6))) (q (q (w 0x37a058c3c90e61 0x1d2400840df8252 0x94415c40df81be 0x43e09f828701ef) (w 0x1bd206fc0df0036 0x1bdc13a893317e6 0x3de09f80f682bb 0x1b5437b83c702ba)) (q (w 0x219c02980df136e 0x193a06fc01b002a 0x37e06f874909b6 0x196c61a8b030db1) (w 0x37e00a886701be 0x1bdc3788c110de9 0x656128890e82bb 0x184439c87310ce1))))) (q (q (q (q (w 0x19d40588614833b 0x6540cec19d1822 0x69e00d85570ab6 0x1ab45c187c31971) (w 0x6e62a8855b0812 0xc1435c8c110d79 0x156c00d81b9034e 0x57402983ff0aae)) (q (w 0x37c2ad85570aa2 0x304436b41a78036 0x155c2ad81b90db6 0xffc02980df034e) (w 0x43c0dc41a78036 0xffc02981a701be 0x219c58240538036 0xfcc0ac8753002a))) (q (q (w 0xe4c1c440df80a6 0xc140ce41a785c6 0x1bd435e81950db6 0x56406f855b0aae) (w 0x37e029801b07e6 0x56612a8435180d 0xbac44d82d910a9 0x6040c181770842)) (q (w 0x67609f82bd1076 0x219c00d81590335 0x6e606f8053002a 0x10720dec2510ee9) (w 0x1d0c0dc41d382ee 0x6f40ac87f28373 0x6c06f81b9027e 0x145436d40df80a6)))) (q (q (q (w 0x43c06f41598dea 0x7b44f440df8036 0x219c3a88b04821f 0x6c08781b9802a) (w 0x43a0fdc01b027e 0x6c0fd8b83027e 0x824258410f81be 0x2403c8c6883f7)) (q (w 0x7ac0fd820f800a 0x3e409041fb93d2 0xbac0108025019e 0x6040bb83a30842) (w 0x7ec1f989c3086a 0x14c12a82b913d2 0x95415c82910036 0x1bf2029c0df0036))) (q (q (w 0xf520fdc55b0aa2 0x6e210bc35f11ee 0x37c08781fb00a6 0x19c40cb86f080a7) (w 0x215c0fd89088373 0x14c09181450292 0x14e06f801b021e 0x6a087c1ed1005)) (q (w 0x51600d813f037a 0x215c0a4c92d13e1 0x54c59281eb0306 0x15f40cd880303f6) (w 0x152a0dec1fb10ce 0x6f400d423983f6 0x37c0a28053002a 0x5dc05e823280a7)))))) (q (q (q (q (q (w 0x4fc12380df857a 0x14e00d8053037b 0x37a120c13f0579 0x303431440df827e) (w 0x4fc12fc0c504bb 0x98438d80de84c3 0x6a029c01b00a6 0x138441740df8eea)) (q (w 0x17042df85d10b96 0x676461819c84f3 0x1b4a14dcc410c19 0x310437442a79882) (w 0x4ac1538a3d0ab6 0x9e613c80650536 0x171c358855b15ed 0x67413c86b90c0e))) (q (q (w 0x230c008872b10ae 0x6c130801501be 0x1d243e082a2833b 0xa9e3b9877684f3) (w 0x85c10482790472 0xa443958181041e 0xaf415c80530022 0x6c13080150e66)) (q (w 0x6c09f819d01be 0x144c286870081bf 0x19dc2838672833b 0x94406f419d833a) (w 0x142c2e540df8036 0x85e0958972841f 0x2d1213cc50b0da5 0x1e60d2800f00f2)))) (q (q (q (w 0x2c9440181830291 0xae414381fb1206 0x4fc395885704a2 0x83e10785d68293) (w 0x85e03282170535 0x83c10b890b0d9d 0x8e439a84fb07f2 0x4ac5d142178ea2)) (q (w 0x181c2e386af0726 0x215c0a482170d7a 0x240c592872b0e66 0x4fc15c828708d6) (w 0xa1c5e8807904a2 0x4fc41d82b90e56 0x98400a814500a6 0x6c06f82511206))) (q (q (w 0x1e626986bc80a7 0x6e00d81bd00a5 0x1a22029c9dd0a65 0x19ca06fc5f50266) (w 0x1b620a2c5110a32 0x5160a286690a26 0x5262f685190bc1 0x6f62f685110bed)) (q (w 0x85e32885190c89 0x5a421a8c071439 0xa6e22f896a8473 0xaa62f4839d0d79) (w 0x19d2160c51514d1 0xe742dc42fb873a 0xfac15483410baa 0xcfc431431187d2))))) (q (q (q (q (w 0x45c48c43198672 0xc9612282b9056e 0x275a1a6c141120d 0x1ac430385c70792) (w 0xd045588a6686b3 0x243c1ac831107da 0x6c400d8245069a 0xd644928c6686b3)) (q (w 0x2e221acc245069a 0xa1c1ac838d193a 0x6c400d8245064a 0x17ac09885c886b3) (w 0x176409885ba86c3 0xda61a683639846 0x6c1ac8245121e 0x1ee44d143598362))) (q (q (w 0x25c054438f8d16 0x1a2c101898a8723 0x152c28c85110cc2 0x1a041f681270c06) (w 0xe6633f84d3072a 0x49c301871d0ed9 0xc64269839907da 0x9340bf81870d1a)) (q (w 0x1a043ef867d0a36 0x6c400d85e3072a 0x21a1ccc3590cfe 0x6241198117023e) (w 0x170c0f7831902fa 0xce419f83410d12 0x2b5446e439d8cfa 0x19843438bdf17b2)))) (q (q (q (w 0x266434085190a2a 0x1a1458082388767 0x152c26984dd0d1a 0x1a041c789990766) (w 0x80457f438f8cfe 0xece074826f0216 0x6c43ef8399071d 0x28dc33f438f86b2)) (q (w 0x48403788788733 0x9c41148201008e 0x180c2e180e904de 0xe6409181270262) (w 0x6143a0801b0bc6 0x19f40bf81870632 0xa2452286028733 0x61c18c83990773))) (q (q (w 0x178c1ca867d02fe 0xe663a0867f0036 0xf040ba83b30c05 0xfb41f28123024e) (w 0x19fc2f183950d02 0xe641ce83b9073a 0xe541c781150e82 0x6c1ac85e30cfe)) (q (w 0xbec2f041758362 0xd661e8861485f7 0xe3e30383d10d7d 0xfa43fe83dd09cd) (w 0x17ec1ca86ce8733 0xd661ac87028767 0xee60f581471651 0xef60f581470579)))))))) (q (q (q (q (q (q (q (w 0x5dc0c18787170d 0x9143ba43cf848a 0x1aba1eac13b07a7 0x1374369407980f2) (w 0x2e941cc43e78d82 0x9141a682bd0306 0x6c400d813b07aa 0xf561ca85f08733)) (q (w 0x105636d84d30d81 0x10a635880650b95 0x8cc11882031699 0x9141e78b29022e) (w 0xc941488be1079f 0x6c400d8399164a 0x17a409386068523 0x17b41e385fa8733))) (q (q (w 0xf94219c7fd0262 0x49c308444d90ae 0x3a413844618bea 0x215c5d283e4893b) (w 0xaf421981ed0306 0xa440918245069a 0x2a2148c1b10036 0x436083810d06fa)) (q (w 0xe740bf81870631 0xf1c1ca83e50cfa 0x1a3c2f186810cfe 0x6c400d81750522) (w 0xa460a3895882eb 0xe9a18cc14713c1 0x301c2bb83cd087a 0xe7600e888c86fb)))) (q (q (q (w 0x10ce35d83410ba5 0x10f633b81970ded 0xad2263c9730df1 0x199a0a3c285028e) (w 0x146435842a5854a 0x22a433842b58cca 0x133e58886688997 0x33a26fc4311011)) (q (w 0xf2436c44e7814a 0x15960c1841c8a3f 0xf44533456782d2 0xe54364456d94b2) (w 0x2e64363456f8bea 0x183426e86088ae3 0x17841ca86668af3 0x17641ca86088b1b))) (q (q (w 0x169e1ca85ec8b1f 0x16a600781731541 0xe6230bc3d11265 0x11861f484611472) (w 0x5d230ccc330f01 0x11a424a461b8542 0x175403286bc8c43 0x189605e8bf88c47)) (q (w 0x1eba335c4e118a9 0x454131426184c2 0x1a0e08a891a84c7 0x31a2348c00b1299) (w 0x14545d74699826e 0x26e04d87628d43 0xcaa355c2990e25 0x144443f432b88f6))))) (q (q (q (q (w 0x15ee14c857a8d67 0x7e236fc29f1079 0xa7c5dd46e188fe 0x8e612682388e0f) (w 0x13ba0dbc511036d 0xa5c41f470f8aae 0x139609e84e48e27 0x24ea0aac50f02a9)) (q (w 0x3434847159822 0x1c7608a8c1c8d23 0x1aca291c5510a45 0x15642bd46b389c2) (w 0x6de27081b68af7 0x1c4a394c11518b5 0x2b44e747138ab2 0x1d2616c8b4e8e57))) (q (q (w 0xafc35285970d29 0x172c1e485ba857f 0x110e28384428d2b 0x141e33682e30cc9) (w 0x1a962f985170bc1 0x18023a9c2cb0951 0x1b4a3aac6690796 0xe244e7876385c6)) (q (w 0xd0e1a18c408edb 0x374369477380ca 0x5843d647758c1a 0x1e26100800e8eef) (w 0x1ae2333c3930ccd 0x1c2e38586e908f6 0x1e460b787e11029 0x1afa3cecc7d0d8d)))) (q (q (q (w 0x2ad435f47a788f6 0x1ede1e386d28f6b 0x1bba3e0c4770d69 0x146436947a78f4e) (w 0x199c33a47c38cda 0x1f2e1e486da8ccf 0x12a3eec1df1029 0x1b462c47f182c2)) (q (w 0x1ff609885c28fef 0x2c5a3ffc0c113f1 0x148a406cacd026a 0x4cc2f0452384fa) (w 0x11bc2cd48158cc2 0xa6431e481d8b3e 0xcfc4df482f8d12 0x80438f89f8906f))) (q (q (w 0x20f657c86029073 0x9ca02dc05b0d0d 0x1e24137475d8eba 0x1aec28886b0907f) (w 0x3c4077859e908b 0x1ff63fe85e2908f 0x21263c085190ef5 0x9ca42ac5190d01)) (q (w 0xaba430c1a10402 0x1982242c3ed090a 0x3f4340485590aa 0x1216242854a81fb) (w 0x218e33a85190db5 0x219607780f10b65 0xe2437582e30d75 0x78c3f8486f939e)))))) (q (q (q (q (q (w 0x21de48286768fe3 0x78c43ec1610391 0x221e518883e90ff 0x2226336847b0cc9) (w 0x35617982f701a9 0x1b9a17bcae70cf9 0x245436747c18f82 0x11d423d86b69123)) (q (w 0x26ec2e544758f82 0x22763ab86688f83 0x229e09a81330b71 0x170a454c12d0b55) (w 0x15a62b486030256 0x1aaa455c9050e05 0x67c13948b98486 0x230e4e0863e917f))) (q (q (w 0x2a5246ec27514e9 0x2bc38e48e384ea 0xb2c0068a7a8e3b 0x49430048f7859a) (w 0x11c437848fd8bc2 0x4d42e346f191e6 0x4d434049038cfa 0x4d42e749078b96)) (q (w 0x17b4092860a9213 0x243654186809217 0x244634381330be5 0x1a1a48ac23f1059) (w 0x1ac248cc67d08ee 0x1a1248dc6d508ee 0x1b4a490c67d08f6 0x27da492c6b108f6)))) (q (q (q (w 0x1bc435b49298872 0x94c49e46f191e6 0x1ac419f86d691e7 0x24be0f4842e925b) (w 0x164249dc45f0941 0x4b4305459185ae 0x157c344493d8d02 0x229c3fe494d8ab6)) (q (w 0x65e0cb86a08ffb 0x32824acc5570d79 0x155c36d49658aae 0x25de19f80de92df) (w 0x294205ac0b507e5 0x25e42fd497f8532 0x265e34786fd0cbe 0x1c24d3c4eb13b5))) (q (q (w 0x1d7c4ba407182e2 0x26d609a8ad6935f 0x25224dbc5510d7d 0x3ac007494982ca) (w 0x13ae27589a701d7 0x17a44d3c13312f1 0x26ee33e86b90c9a 0x80c1268169045d)) (q (w 0x3ae07680ea937f 0x2b1a076c19f001d 0x270615581d104ea 0x270e19083170f65) (w 0x275e374815b0cb1 0x2766307812d0d0d 0x1c3a4e0c9c1055d 0xa1c3b849db9612))))) (q (q (q (q (w 0x17cc28a85ec93c3 0xa1c12887ba93c7 0x6840ef8ac693e3 0x5fc3cb49f5850e) (w 0x27f628a897093ef 0x27fe445804f17b5 0x1bd242dc85b0d79 0x1bda501c6bd08ee)) (q (w 0x8ca503c6bf08ee 0x73a508c16115e6 0x804115800f003a 0x1be46088700942f) (w 0x284a50cc55b0aa2 0xb343a94a138872 0x1cc61e587308ea7 0xe1a013c02717b9))) (q (q (w 0xc143984a2386a6 0x28be0be81c88e63 0x28c61828c370d8d 0x27ca51ac3cb13f9) (w 0x2dac3674a3d850e 0x29161e386d89487 0x5435387dd00a9 0x9242a385390c36)) (q (w 0x86c61a865b0d16 0x295e19c83ec8fbb 0x196c09980bd0bed 0x8e252cc7dd186a) (w 0x220c52287010512 0x39c09c8057021a 0x15461a865b0fba 0x43610d86cb1736)))) (q (q (q (w 0x1f74309851f1105 0x2f43658b9b14b2 0xfb228fcc350cb6 0x14e428f810d0866) (w 0x304061859d14b2 0x196c05e86cb1736 0x9345f4410d986a 0x86c0868c350cb6)) (q (w 0x6c2fb410d80aa 0x4342a5451f8266 0x233646686ba8fbb 0x291605d80b70b39) (w 0x152a52cc55b16f5 0x4344664a698aaa 0x4540628672919b 0x29260788a4894db))) (q (q (w 0x42602b80e70211 0x22d2539c9890d15 0x4543ee48b58532 0xd9e1b383fc9507) (w 0x295a545c4731169 0x286437f4a57871a 0x285c1194a198aae 0x2a3e0d08161045e)) (q (w 0x28440b0811f0e59 0x2a4e0a28c890342 0x2a5619f8b9b07d9 0x17dc09986bb0d96) (w 0x18fc29b81750036 0x322422f86f91526 0x36c074883c952f 0x2a7e48b867c907b))))))) (q (q (q (q (q (q (w 0x9bc062820315a1 0x180c06d82890272 0xf1c1e483bf0d1e 0x454330854307be) (w 0x150c1db8a9f060a 0xefe5a185c3060a 0x5d431581a11421 0x18ac0b6872c87bf)) (q (w 0x2b5429e8175023a 0x2a8e1ee8688953f 0x9ca556cad90b85 0xe2a558c2010132) (w 0xe5c1c4438b86ae 0x2b8e1ab83be95a3 0x8cc118816d0f11 0xefc59a868695ef))) (q (q (w 0x19f408a866106ae 0x2bf608b80c495f3 0x2bfe08a86610182 0x2bf608a8afd0cc1) (w 0x47c0ba8b3d0c55 0x1dfc08a86610a7a 0x2bf657e8aff0186 0x8c2462c3ef1189)) (q (w 0x15244774aff849a 0x198429e83de91df 0x46442643df822a 0x1ebc0628b018342) (w 0xc143438afd07be 0x454330868111de 0x2f2c0398a0c91df 0x1a1c0ba83050c56)))) (q (q (q (w 0x1a0457e853d07be 0x4e41c98b1e87bf 0x2836340853d0246 0x198450683df0189) (w 0x1741fa43df822a 0x2b8c57c80030d0e 0x454330868507fa 0x283624b868115fa)) (q (w 0xe12571c17100b9 0xffc21182df159e 0x18ac5068ae30e5a 0x170c47780631902) (w 0x454330854707be 0x1a041ab849715fa 0x20f433043df8cfa 0x18aa41ec681022a))) (q (q (w 0x1ebc29e88ef82ea 0x283403a8af8959f 0x125c340868507fa 0x2b643434a0d8cfa) (w 0x1a0408a8661166a 0x1cc2e1807500c6 0x264c51f4af98cfa 0x150c57c83ef07fe)) (q (w 0x125c08a86610a8e 0x2b3c41e868106ae 0x1cb41ff8b78907b 0x2b3c506883d15c6) (w 0x125c57e81150cc2 0x1721efc3df0d1a 0x2836446883d82da 0x198457e816300b9))))) (q (q (q (q (w 0x204c3444af9822a 0xdac0f184b30d1e 0x12c41a982650952 0x14f434283f3077e) (w 0x1cb434386810a86 0x73c08a8661039a 0xf7c3458acf15f2 0xefc4628b78877f)) (q (w 0x15242a181cf031a 0x2be439686870d02 0xefe08a8661159e 0xf240b54813800a) (w 0x170a0b5c115078e 0x7340b58ac303c2 0x204c56a83bf1322 0x2834062812315f2))) (q (q (w 0x1a0457e81150cc2 0xefe1ef868b159e 0x314091816b1585 0x25b44c881c7111a) (w 0x1cc56685c301de 0x2bf408a8661077e 0xf7c3458acf0d02 0x198457c872c82d7)) (q (w 0x4444b643bf822a 0x1ebc0d083bf1282 0x22321dfc1150cc2 0x198438fc2030e3e) (w 0xefc0624813822a 0x2bf408a86611026 0x25040e3896c877f 0x1ebc08a866115f2)))) (q (q (q (w 0x18c0398aac918b 0x2a8c2e149418f5e 0xf24301813903c6 0x23144a081cd1456) (w 0x1a1c34683930d02 0xf7c345816b077e 0x180a1dfc7af0246 0x45433080e91632)) (q (w 0x204c06283bf0246 0x19840b5868d0726 0x1a2c3408afd022a 0x23ba0b5c67d07be) (w 0x5d21dfc53d02c2 0x2b3457543df8a7a 0x27e411983df0c56 0x2bf408a8661077e))) (q (q (w 0x1ecc2968292877f 0xd6c32480ff061a 0x1984062816b1386 0xf7e1df87af022a) (w 0xd5c1ef89710d0d 0xf0434085430d16 0x3121efc67d02d6 0x231c346452d8232)) (q (w 0x314091816b0782 0x1ece08a8661077e 0x1c6c09b857707b5 0x28ac1c683950bc6) (w 0x48c0b583c10f66 0x19841ef83bf018a 0x44c06243bf822a 0x3bc5668a0d07b7)))))) (q (q (q (q (q (w 0xefc08a866115fa 0xf7c54f87ae87bf 0xf7e1df81150cc2 0xf0434082c10cf9) (w 0x1a1c1df80db02d6 0x1f1434542c187be 0xf041df80db0582 0x19fc2a1868102d6)) (q (w 0x3ae0758c9082d7 0x6c2818be5074d 0x78c0bf84c50583 0x1f3421c848f13de) (w 0x25444a6867b1132 0xefe2af87cd129a 0x123c0f1817f0581 0x2aec24942c18872))) (q (q (w 0x106c57343df8872 0xdb447244c585be 0x191c3fc80af05ba 0x8dc0bf824d1102) (w 0x14f429c8c07097e 0x226421c867b08ca 0x1f344a6855f077e 0x1a2c1ca85968f67)) (q (w 0x19f23e2c55f0f66 0x1ecc1ff87c5098a 0x226421c845f0d02 0x19fc3e6894d077e) (w 0x19ec3be85e30abe 0xefc4a6855f08ca 0xc321dfc7cd1132 0x10b458e44c5862e)))) (q (q (q (w 0x178c05786468f67 0x1f36144836a8f8b 0x250a409c1fd04c5 0x27b41ff4899963a) (w 0x231621c87c7128e 0x5218dc45f0635 0xc545d648c78f5e 0x9e4377431588a2)) (q (w 0x239626e854a84f3 0x106a477c1a11381 0x19f220dc94305e2 0x2b845be40cb8196) (w 0x1ace35986649283 0x250e37883f90e15 0x2ef24a6ca310665 0x4b41f54951848a))) (q (q (w 0x270e0f18a6092e3 0x49c2f549ed8342 0xaf4142860904a2 0x2836096867e93df) (w 0x1b0213bc12304ed 0x27bc15d49019202 0x9de091827703d6 0x2cf43b749ef941a)) (q (w 0x1cc09086990176 0x4cc2f5801b01d2 0x4c33f89ef0c12 0x6a13bc12304ee) (w 0xd8433f86090626 0x9dc2e481350256 0xd86218849284ef 0x27be36384e10cad))))) (q (q (q (q (w 0x6c400d89610bd5 0x193c2a3853904ee 0x78c47688c092c3 0x1f3430448ed84ee) (w 0xf041e383c90d9e 0x1f344768c6a8f9b 0x14e413b8abd0d5e 0x151c4b080150ea2)) (q (w 0x193c61a82a30022 0x1f1c52b83de91db 0xbaa4b0c277097e 0x10643f642eb8042) (w 0x10660b28949185e 0x279425188d91889 0x116c25984410d2e 0x14e434b87150d92))) (q (q (w 0x30bc00884190a7e 0x30d460382250546 0x1d4412984fd0c9e 0x1b2413b82f48883) (w 0x28ae129834c941b 0x1abc3e68ad70b92 0x30d429c8277157a 0x19fc00887510c9e)) (q (w 0x6c1d347cd91da 0x1a5c1fc8cb891db 0x1d4421a864f186a 0x1a5c65c4a318546) (w 0x154c33f4a57886a 0x10d40e88c2f0f8e 0x75c220867e8aa7 0x74447687f90d92)))) (q (q (q (w 0x28c42a989ef086a 0x30d43e68547002a 0x110615187510c9e 0x75c364896109bd) (w 0x11042608b730cfe 0x7443278c350a72 0xa8c3a884350f9a 0x11065188547002a)) (q (w 0x1f1c1128b9f1009 0x6340e680211136 0x2ea44a489ef07de 0x110462e8b7914c2) (w 0xa8c29f8545086a 0x7443278c350ea2 0x1cc0e640218f9a 0x1516236897c8883))) (q (q (w 0x301c17982eb15d5 0x25242a286cf0f8e 0xefc363843502ca 0x68423545458832) (w 0x15141fc818f0aa7 0x4401084190f62 0xfe452b45458902 0x1b3c284895e8f9b)) (q (w 0x25fc33f4805850e 0x1f343638805077e 0x1514595863308e6 0x44010827704ea) (w 0x201625f87708a8b 0x257e36385090d9e 0x22d624087cd116a 0x5462e895f0a95))))))))) (q (q (q (q (q (q (q (q (w 0x5245ac481116a 0x22d42398b4716f2 0x841df87b10cfe 0x2e8436345458a8a) (w 0x301c59587cd0d9e 0x10d42a282530832 0x156c51344198042 0x1f36010854a8a8b)) (q (w 0x45c08c8ae30fd9 0x443d880c51656 0x1b1c2368a68916b 0x257c28a86c092bf) (w 0x22d401086c70d9a 0x2e2417a48b58832 0x155413b86af0036 0x298217ac4190d9a))) (q (q (w 0x10660d081650aca 0x4445a83f905ea 0x19fc3c789c085eb 0x27d41df87b10acb) (w 0x1a5c0d0846b1552 0x22d6240801104ee 0x1ec41df82771511 0x31cc281495f8cfe)) (q (w 0x5fc0c185c912be 0x9dc0e881e103be 0x843d8854a9383 0x1424237854f1463) (w 0x14243e64a578d9e 0x311c0074a698a9e 0x29a406281191582 0x11bc0088697040e)))) (q (q (q (w 0x1b3c17a89c10d8a 0x2f0425988d894d3 0x295c5348acb0956 0x1b3c284845b0a9e) (w 0xbd445a86c70d8a 0x1dc443686cc88b7 0x2d841438b6b046e 0x21b624080210022)) (q (w 0x20ac24088690ee1 0x9dc366878f084e 0x19fc3d883bf0042 0x22d44e0845b10da) (w 0x722434c2f50d8a 0x1dc41328af3193e 0x257a436c4bf0f7a 0x21a246cc67f03ba))) (q (q (w 0x22d44e0845b10da 0x28fa22dc0110902 0x1cb427e84a3023a 0x77c0bb818311b2) (w 0x6840f085c915e6 0x4417a845b07e6 0x11bc2a7890090d3 0xefc2b2454f8d8a)) (q (w 0x153c36789f5193e 0x5e401082770d2e 0xfcc0d088690392 0x14b417a801108b6) (w 0xfcc0d088690396 0x116e17a801108b6 0x1abc032834d0b91 0x269c33f452d8c66))))) (q (q (q (q (w 0x193c00d852d0bd6 0x279c2bb452d8c66 0x159613b8ba68a9f 0x193c33f81d70dbd) (w 0x764296834d0c66 0x2cac327815b0a5a 0x1b020ecc63308e6 0x2964319452d9346)) (q (w 0x1b2c5958021189e 0x7660ec86c505ea 0x76411b85650c65 0xbd446486c48acb) (w 0xbd636685eb046e 0x155417a852d0d95 0x11cc59580210d9a 0x94c319801b03b2))) (q (q (w 0x7660ec85650cfe 0xbd60ec845b0d95 0xefc01084710a59 0x14b617a86af0f62) (w 0x1b1c287846d0f99 0x156c13b84888a1f 0x278425982948913 0x12243678a430d9a)) (q (w 0x182424082b7046e 0x172409f85eb0276 0x76406281df0282 0x84c36742958022) (w 0x156c2878295050e 0xbd4363852d0022 0xa5622d81d88427 0xa1c2358bf507f9)))) (q (q (q (w 0x44c32442f58342 0x2b8c0e7445b9032 0xa5417a845a88d7 0x4424081d90426) (w 0x2f044e541d98a5a 0xa5613b87128427 0xd4217ac1a11081 0x12cc249885f0b22)) (q (w 0x1654201870f084a 0x17ac15d81410276 0x2f8c232823713e2 0x79c14384e3056e) (w 0x317c17a81910a96 0x1b2417a86c70042 0x116e2ab801103b2 0x73420f82f105d5))) (q (q (w 0x107e218816506c2 0x1b1c01089830d5d 0x76436482f50322 0x116c3d885570022) (w 0x12263ce854a88b7 0x30443d883bf0042 0x1b345bc81d90d92 0x4417a819108b6)) (q (w 0x253a0c8c1d90d92 0x1b34216869713ca 0x13dc4f589cc85eb 0xb8222dc6cd0d2e) (w 0x1a5c17a845b13ca 0x1b24366842d0322 0x2a2433f42f583b2 0x9dc0e881e70f62)))))) (q (q (q (q (q (w 0x764364854d09c6 0x116e00881a114c2 0x7440f387130cfd 0x764364864f04ee) (w 0x14b657181cc8a1f 0xbd422d850f09bd 0x64436781d90d92 0x6840cc880885eb)) (q (w 0x6660f386cf0a9a 0x79c0e58af3160d 0xa1430b860888b7 0x66411b82b704ea) (w 0x4401081e708b6 0x66636781d90d92 0x440d0879d1461 0x2022287c6cf0a9a))) (q (q (w 0x1a5c2878a2f11de 0x764364801104ee 0x19fc3d886cf0a9a 0xa52271c4e30f1e) (w 0x66433f84e303a2 0x64444886cb0c9e 0x1f94199419985ea 0x115c19c83010d5e)) (q (w 0x72c5cf849300c6 0xa560ec86c9145e 0xa5614a81a10911 0x841df87b10f7e) (w 0x64444881d90022 0xcce0cc86cd05ea 0x116c0f381a1173d 0x664366833308af)))) (q (q (q (w 0x6440ec86c90022 0x1b2422b80108333 0xa54008433383b2 0xccc3d883bf0042) (w 0x78c36784b50d9a 0x64444882f50332 0x64636581d90d92 0x6441ff89ed07f9)) (q (w 0x6460ec86c90022 0x14d45f1870d1189 0xff4218876708be 0x8f4459419987fe) (w 0xbd62bd85c8852b 0x18cc59580211909 0x6463658c4f0322 0x1b32199c4790a95))) (q (q (w 0x15443678c110aae 0x6441df81d90d92 0x1b3413b8c6c8323 0x94460884930672) (w 0xa1c0f682b7030e 0x9460ec86c90022 0xefc35789810d81 0x78c56381a10d8e)) (q (w 0x1ec400880210d2e 0x115e0ec86c904a2 0x116e440870d07bd 0x20941df843912c1) (w 0x1ec41df819104ee 0x1b2413a82510cfe 0x20aa22bc45703b2 0x111c17a448984ee))))) (q (q (q (q (w 0xbd613b8697132a 0x17240e884470925 0x10ec271c57b055e 0x1e3c17a846505ba) (w 0x1a5c25f84c30d9a 0x764364864f04ee 0x19fc3d883bf0322 0xbd622b863304a2)) (q (w 0x10ec13b869709c5 0x14cc190869705ba 0x2252190c6330a62 0xce40e8821f06c2) (w 0x12b40fa83eb0e26 0xf0413b832106de 0x1b32190c6330a66 0xc8221dc69708b6))) (q (q (w 0x1224299843b047a 0x9441df87b10cfe 0x840ec86c90322 0x1843c743218c9e) (w 0x1b2417a8321046e 0x115c128819103b2 0x9dc21c882480c3 0x1b2403086cf0aa2)) (q (w 0x1602128c67f03b2 0x2340a781510b12 0x56c10f8223081a 0x53e2848332811b) (w 0x12f20a8c27504a1 0x7b40c382bd0872 0x87e32781d90d92 0x11f427684b70119)))) (q (q (q (w 0x8412c864f043e 0x1b3c2a88191092e 0x10e4366842500c2 0x1b2421886c50022) (w 0x840a8814f03b2 0x87e03086cf0aa2 0x684363879d12f9 0x843cd8431145e)) (q (w 0x1b2403086cf0aa2 0x4410f801503b2 0x12f4201415182a2 0x200c21c85eb0d9a) (w 0x1ec4062829f0f36 0x1b24008864f02a2 0x18ca0a8c42503b2 0x1e7a0a7cb2b029e))) (q (q (w 0x184367855104ee 0x2cac0c387ba843f 0x5440ec86c90f62 0x2b1c3dd850e84a3) (w 0x54400880610d2e 0x76436484310d9a 0x154401f42f5830e 0x8412880610d9e)) (q (w 0x10c436282f50c66 0x23201fc1d90d92 0x2f3c319821f0502 0xfc2a085090d8e) (w 0x1b1415b867f0f1e 0x193c34b8431030e 0x64424b802104b2 0x76436480610d9e))))))) (q (q (q (q (q (q (w 0x9440a884250022 0x2365128aaa807f 0x7643648439007d 0x11f4397403f8306) (w 0x87e0ec87be82a3 0x1843678551029e 0x74a0a7c6c70042 0xfc0c886c507f2)) (q (w 0x22c2e4414f829e 0x18cc0a781ef0dbe 0x1b2432781d1043e 0x1544480408b83b2) (w 0xa7c03080210d9e 0x106a010c64f08fa 0x124c34b880907f2 0xfc04580210d8a))) (q (q (w 0x764364819100c2 0x53e07789b08043 0x53c51f8ac10ebd 0x6840e481cb003e) (w 0x644030803f1012 0x22c0ec86c90d2e 0x4600880210c66 0x1f3c0e6830705d5)) (q (w 0x191201fcba90043 0x1a2a030c115018a 0x154447c40838106 0x17fc09385de8117) (w 0x6460cf8a10829f 0x2e3c0b0807715d5 0x644100859f03b3 0x22fa10fc161046a)))) (q (q (q (w 0x304061859f108e 0x94610f8229043e 0x8ac0e78049142d 0xbae0cf881e8503) (w 0x94410f86a31861 0x1d40b081ce843f 0x1bfa10fc21f033e 0x94632d868b0e0e)) (q (w 0x178217ac4db1865 0x60c3b34321946e 0xb8c4aa43338062 0xa2409d88168807) (w 0x72c0bb872c8837 0x209c530443b8342 0x4d453183fd04ea 0x1dc2e9800f166a))) (q (q (w 0x14dc21d807300ea 0x32240d086a70a86 0x2a544224457828a 0x14dc00d851f0d96) (w 0xf244b8445788ae 0x14d419c82890c26 0x115c37c845f0666 0x322427d81450a6e)) (q (w 0xcfc42244578db2 0x1226144849c88b7 0x184a05fc0bf11a1 0xfac1e4849d8836) (w 0x205c09186d90a6e 0x13ec22b8083050e 0x5042e944ad828a 0x254c37c84ad0692))))) (q (q (q (q (w 0x115c0418287102e 0xd260a284fb1912 0xce4018845b0df1 0x74422bcc8909f6) (w 0xd241e0853707d6 0xf0429b83ea895b 0x25cc42244b78692 0x322427d845f0df2)) (q (w 0x131a25ec3490782 0x211426284510332 0x32240d283c10d4e 0xd2427d84bd028a) (w 0x150c29b8852897b 0x14dc22b83ea8987 0x174a22bc3490782 0x7b437c81eb144e))) (q (q (w 0x14dc22b83490782 0x116c25b44c78106 0x12b426184bc88b7 0x1d2419944b7898e) (w 0xc5c24483d903de 0xd240a284b708aa 0x13ec644845f08ae 0x27cc0788aa0862f)) (q (w 0x1a9c0a284bd04e2 0xf6622b817702fe 0x14ac441838d0a09 0x13ec0a283d90512) (w 0x60c0bf83490782 0xd2622b84c70542 0x94413a8a9717c5 0xc5c37c8349055a)))) (q (q (q (w 0x13ec2a18537002a 0x94626382a1095a 0x9440f1845b0df1 0x49c24e425188ae) (w 0x147c00d8083037a 0xc5e12884fb028a 0x20c09684890c25 0xc5c0d08a93147a)) (q (w 0x322427d814504a2 0x4b4244860a84a3 0x684128851109f6 0x27ca18bc1451912) (w 0x20c14382b9048e 0x68427d8123062e 0x27d2123c1451912 0xa0411943178d36))) (q (q (w 0xabc11b820d02ee 0xc5c04185430a6e 0x9b432484fb048e 0x2f3c0e881a114c6) (w 0x14440a2869b1912 0xff459a428184a2 0x6840f0806d14c2 0x293436b406d8876)) (q (w 0x14dc0e4817d1626 0xc5c04181a10a86 0x1b42e58275048e 0x51464484fb0502) (w 0x9d441382510a22 0x20c2a185370502 0x9442888247062e 0x91e0a284fb1912)))))) (q (q (q (q (q (w 0x2c4c2e581dd0dad 0xa1c0be808300da 0x13ec0e88bcf0392 0x68412885110d36) (w 0x2a3a0eec1451912 0x1244f981a115e6 0x4bc15682750c92 0x14dc21d806d0b96)) (q (w 0x944288869b0a86 0x6f40a28c890342 0x20a024c1dd048e 0x13ec0a2804913ea) (w 0x944288869b1912 0x1b65d386d68093 0x262a097c0490035 0xd9c42041dd8512))) (q (q (w 0x91e0e881d70dae 0x9d429b890d0559 0x20c1348247848e 0x12400a8145050e) (w 0x322412885110a86 0xa06024801b09f6 0xabe2a1853714a1 0x1b841fe84530b95)) (q (w 0x94428886b1062a 0x20c2a18049002a 0xccc22f8145050e 0xabc36b84fb1912) (w 0x9cc0c6801b121a 0x5412885110502 0x20c13a85430092 0xa0627d8145050e)))) (q (q (q (w 0x20c1408265048d 0x12400a8145050e 0x322412885110a86 0x91e024801b09f6) (w 0x1eaa140c1a51589 0xabe137822d02ce 0x20fc18ac1671541 0x1a6c40f82af04d6)) (q (w 0x91c14082510a22 0xc52157c1451912 0xabc531877b0d36 0x91c14082510a22) (w 0x1cda157c1451912 0x114218ac5430a6e 0x117c29a8317898a 0x144448643498502))) (q (q (w 0xae41b3c12f04a2 0x1b5a1ecc2470246 0x7ac0f685cb080a 0x2f9418d440596c2) (w 0x1b5c22f833317c6 0xe54202808312f2 0xabc32883d90d82 0x9442888c8909f6)) (q (w 0x5142a18049002a 0x6f609781bd048e 0x1b434d81990691 0x144427d808306ce) (w 0x150c024801504a2 0x8dc0a28c89048e 0x276c36d4049837a 0x4bc29f84b304a6))))) (q (q (q (q (w 0x144402481bd046e 0x6436b406d84a2 0x48c0368b6d0a66 0x91c12885111912) (w 0x12440b884509f6 0x20cc4e74019848e 0x7d426c877b06ae 0x8042ce8229015a)) (q (w 0x80c00c8a9b0406 0x1b600c854a8093 0x1ac435d8ac90d5d 0x1ad405986ae8107) (w 0x6435886bb0d6e 0x136408640b380aa 0xe2a0a2c54b025f 0x29c33f41bd85c6))) (q (q (w 0x30c02440a78d16 0x11941a584948093 0xbfc0668871006a 0x67c43f40358316) (w 0x18cc4e78634819b 0xa640b542478c7e 0x173402885c884a3 0x1443ec8386855f)) (q (w 0x28ec1288a2c8693 0x2fc21b3c54b0697 0xe2e11482030872 0x91c1ecc2510a95) (w 0x11d402a83bf0032 0x282c21083fd1082 0x10161c68c11015a 0x6ec0598065055d)))) (q (q (q (w 0x1541238c0504a2 0x9940d2819911e2 0x7440f78405031a 0x24a427e838d006a) (w 0x3341c58c110872 0x8a4056820303ea 0x12400580030456 0x3361438324806b)) (q (w 0xd2450641bb879e 0xd9c02a83bf0166 0x47c59e8adf00aa 0x6405e8003015a) (w 0x6ec1df86f107fe 0xd4115820303ea 0x273c35840b38092 0x18f2123c76d03df))) (q (q (w 0x273a157c3bf07b2 0x18d431980150696 0x9dc4bf43498c7e 0x9d400c8a8b025e) (w 0xd261a483bf0502 0x1a041ab8833014d 0xd24345867f0f72 0x1ccc15740a78032)) (q (w 0x29c364863d025e 0x2cc1fa81bb0032 0x8a4056820303ea 0x12405e80350456) (w 0x12609786ae806b 0x80c1268b4d0465 0x27f42da40a7806a 0xd2c1f440b386ae)))))))) (q (q (q (q (q (q (q (w 0x3345c1861a8377 0x19044618a1a855f 0xabc00a86430bfa 0xa1413a80cd0406) (w 0x21f2157c26510fe 0x186c49f434983be 0xc9413282af0692 0x33405380cd1706)) (q (w 0x8bc0bb8b56819b 0x33612280cd0462 0x72461e87270355 0x77c0b082450096) (w 0x1d4c61e42af819a 0x77c0b082451086 0xabc06689510a52 0xd2608c81ca855f))) (q (q (w 0x914421895b1879 0xabe15781df02c2 0x1c8a19fc33f0df9 0x334157436789a2) (w 0x1fbc08f8232855f 0xabe157824902c2 0x9240668a1f056d 0xe2c15983248717)) (q (w 0xf4c0fd861a8567 0xabc06686290566 0x5dc4fb8a1c8567 0xc945e182bc864b) (w 0xe2e1598249019a 0x31c21e7c24916ad 0x186c2ad86710372 0x18a41e78aff03ea)))) (q (q (q (w 0xadc13a8c11055e 0x10fc06681290492 0x2cfc64f8529094a 0xacc19282b70716) (w 0x4a612480cd055e 0x2e8c36686231881 0xce430d87e912b2 0x8cc0be81690926)) (q (w 0xf4c1a68123022e 0x2e24066862903da 0x4a415782450036 0x9143f9861a848b) (w 0x4a406682af0c52 0x4a61ab8154819b 0x9164ac8c11136d 0x1a8a124c58d07d1))) (q (q (w 0x1fe41d342af8f66 0xace5c682e106ee 0xc962f0858d11b5 0x5aa1c5c38f07d5) (w 0x77c1c5829716d6 0x48c08a86650a7a 0x30e40a088570276 0xe2e14b816b042a)) (q (w 0x215c1c582a907d9 0x4fc0a081230a7a 0xa5c0b582151872 0xe3e47c86be8717) (w 0x454332853d050e 0xe3e29e838e879f 0x1d2438784b31519 0xf3c1c7885d0926))))) (q (q (q (q (w 0x151c35e82a9047e 0x4ec30381410246 0x85461c813f0bd2 0xe2c14b816b03ce) (w 0xaa46088b9e8553 0xe2c14b816b03ce 0xaa40d083488553 0x30e4332838b03ce)) (q (w 0xa5c0b58215022a 0x273a154c29f0c62 0x186a1a4c03513be 0x18c432682510a7a) (w 0x2f5c32c438b8552 0xaa6154864c871f 0xe2a1e7c83d0e59 0x9ca1e9c2a915f6))) (q (q (w 0x454332838b038e 0x19940778201046a 0x1dc3f382a9022a 0xe2c0c8838b07a6) (w 0x64608a86650552 0x454332819f039d 0x30c06087e70f52 0xe2c0d882a90322)) (q (w 0x1f9c078819f14ee 0x19940c880c30182 0x64608a838b0552 0x1752154c1610f31) (w 0xd4119438b8aae 0x7e00f839c87a7 0x3c2c182cb1159 0x8ba04dc09b0597)))) (q (q (q (w 0x14dc1d2439d87a6 0x9341ce43a58a86 0x257430743d382ce 0x92c2f9857d0512) (w 0x14dc0b48787046e 0x1a1c64482750a86 0x25d400484b087b3 0x9a41ec8c8907e6)) (q (w 0xf64143857c87b3 0x92c4ae85f287b3 0x10162a18537046e 0x8c455880f10b69) (w 0x1a1c307840517be 0x223c2be82870512 0xf6613a8c8907b2 0xf6464481610f0d))) (q (q (w 0x16d400f88b0880b 0x9a420280f101de 0x223a134c3d91912 0x9a438f82eb85d6) (w 0x9a634f8c8907b2 0x207a1ecc81f1119 0x101664489ff0d3e 0x223221fc3f30961)) (q (w 0x27fc445840501c6 0x26a071cc8904d2 0x6a4558409b93fe 0x22b41f9858302de) (w 0x3222134cc890b0e 0x9a4004843f14aa 0x32245ef87870462 0x278c4ae868084d3)))))) (q (q (q (q (q (w 0xa242a185370c16 0x8dc0718515050e 0x30c04d824b04ea 0x26e2be82691912) (w 0x1c7a071c3930e1d 0x1a1a04dcc890136 0x1d0a134c6610a2e 0x14544ec409b8136)) (q (w 0x10163a181dd127a 0x101421fc287102d 0x10162be87430246 0xefa228ca19077d) (w 0x12fc2544453819a 0x91612283be88ab 0x42222bc55d12fd 0xa7c0a841098272))) (q (q (w 0x5d6229817482a3 0x642229c4711615 0x2b640c8445b9402 0x1256489819088cb) (w 0x64224ecb1d13c9 0x2bb40c844a58eca 0x12b612987148953 0x268a25bc12f10dd)) (q (w 0x13641c444bd89b2 0x131626e80508987 0x13c2208c4110321 0x78c20f44c78aaa) (w 0x12162af8484883f 0x1862033c3bf00cd 0xa640ff44db903a 0x84e0d0821283ff)))) (q (q (q (w 0x72a14cc5590a95 0x15541b344e38342 0x13ee03a8b3c86cf 0x2302033c16b00cd) (w 0x16a282cb67100e 0x1c244f1850994ea 0x14dc1378275050e 0x15f4202809b0a86)) (q (w 0xb7c0c080288a1f 0x160c0b881cd12aa 0x1c2408d84b107e6 0x278c078809b023a) (w 0x143e644850f01de 0x16a288c5150b69 0x145e607826d11ba 0x145c078850f0351))) (q (q (w 0x150c2be84050a6e 0x6a64f1809b0e12 0x9bc13a82870a11 0x14dc4f187090352) (w 0x15f4202809b0a86 0x3bc28887aa8353 0x143e03b884c8a13 0x144613980f10a12)) (q (w 0x774089817f1075 0x144403b83fb0afa 0x145e64480050962 0x1fb413a82ad00b5) (w 0x5c40e8851704de 0x1dc25883f307f6 0x10142a18537000a 0xab62888c890352))))) (q (q (q (q (w 0x301c1fdc43507e5 0xe940ac87bd04ae 0x9bc13a828700b6 0x14440cf82ad0a12) (w 0x6a42be84051912 0x6a400d809b0e12 0x145434f41a98e86 0x6a400842ad8d36)) (q (w 0x1940df41a98136 0xe960a08748837f 0x253419a87630d81 0x26c1018742866b) (w 0x10165d284c48137 0x14261d988b70b1d 0x15b41f4451187da 0xe54482451587da))) (q (q (w 0xecc1e385ec8a2f 0x147e1f683eb072a 0x108a026c04d0875 0x13459a452b82de) (w 0x153612188ea809b 0x42a2aac50b0cbd 0x90c33a4559851e 0xa24275455d8bc2)) (q (w 0x15960bb893689d7 0x1af42b6cab50df5 0x15ee0f08ab68aef 0x5843bb817f0f0d) (w 0x8bc0c181b28b03 0x584166824d0b0a 0x161e1e386be8367 0x24122c4c1df1319)))) (q (q (q (w 0x1a84337458f871a 0x56c2aa88108b2b 0x161c358455584f2 0x1af423d86ec8b0f) (w 0x127c0fa87928c2f 0x186624b83ef07fa 0x1a2a30dc53f11fd 0xa92289c6610a26)) (q (w 0xe8c13486a516ea 0x6460887c7078a 0x10dc16b82d10782 0x188e527865e854b) (w 0x4e00980cd0021 0xf92318c3ef10f5 0x228231ec3e912ee 0x41442a8089114e))) (q (q (w 0x94c0bf828d01fe 0x1d0a07fc23704ea 0xa9c25f8ab307f2 0x95c2a741058032) (w 0x414283454f85ae 0x186c10b41058026 0x4c0a489dd049a 0xa3409f89e88a0f)) (q (w 0x141c1d18873151a 0x198c440837513ee 0x41400c82a7097e 0x21544868314820b) (w 0x150c5798253002a 0x113c11b81050a32 0x12fc5598743165e 0x1b5c4ee80ff0032))))))) (q (w 0x21cc152854f05fe 0x1d4c38681050a32 0x200a07fc019097e 0x16441d3828d13ee) (w 0x12fc1ba80ff151a 0x6425f88810032 0xff854e 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,205517995937372217347250667526),(8,1491030),(9,1523798),(10,11677450286),(11,807172572689278726433099333704),(12,1982587),(13,1425561),(15,1094477526070321287),(16,8892371089952704159910),(19,109413756493959),(24,1139543212648169648),(25,954875284208885897),(26,1121499123834839191),(28,122407096840672632358789126),(29,119309226336310),(30,96218408689806),(31,72846414748464226365735087),(32,75263491412736369298186390),(33,9335137998015013798062),(34,134156727894228),(35,6494024117452704669832),(36,16241320014),(37,96768768655499),(38,129207784399023),(40,4353895520541424082966),(41,9335174031757284933784),(42,16242229367),(44,15503646873),(45,128655746359360),(46,56523739179593322934091839),(48,100066296062006),(51,9150449851752139046976),(54,1089941486487584830),(56,1040428282691068039),(60,16643973198),(65,8928773635708933488690),(66,1099011914909302966),(69,68725382578205),(70,616567893004764974338412437542),(71,562985691508981786),(72,4612235521361185693788),(77,133606367748219),(83,1135044007845879987),(85,606627495841284146276619214903),(88,50032745603101),(89,4746445367458847232324928822501455),(90,1121530463339176129),(95,824242854582894678),(98,102816552321087),(101,1116998272918601785),(102,1581239),(106,7416487435122425118868),(111,1080969473886650401),(113,545000433883209784),(117,73450914385105060206190726),(118,7158178969948368552070),(123,12953551001),(125,8966171565502290649262),(126,105563586011200),(127,136904030240891),(129,139104396075234),(132,990878239617589387),(134,16241320050),(135,16174817433),(138,516155),(148,4243233078744281964594),(151,16241320023),(161,517946946456313882),(162,8928800659505318387774),(163,7121285486749087408273),(164,102264782938136),(165,851243555451494426),(167,819740904289386529),(168,463901001410535466),(169,1121502422637977753),(170,4243233078744013488178),(172,136355146326136),(174,8633945489401927565418),(175,1139547061341741273),(181,12885426239),(186,12281446447),(199,1139547611231772903),(200,639039),(202,139101174210713),(203,3948044634570407501871),(204,9335142504913243226300),(205,9150404786069051392062),(206,138554706968699),(211,4464643547224429158422),(212,15704932475),(215,1139543209359646895),(217,1121529913113239727),(218,5132046387854874449930519222960198),(219,4243192539750297198647),(220,8855491099955487432747),(221,58034859493057369588883488),(222,35667554893689309088047126),(223,33248374904214966652682257),(233,127558852821169),(236,100617059221639),(237,127008761127095),(238,139100771729565),(247,517962341498339350),(251,12282355865),(252,4058639516323945988113),(253,16913399937),(255,3712052378169726105789533627088910),(263,138548129783824),(265,626470808745795557639337664683),(267,102266796204086),(269,16644980855),(270,76171514199765411928932528),(271,1080966727188471920),(274,138550679928951),(284,1139547610426065079),(288,106115221553305),(290,16174293070),(291,8486033761890248351766),(292,6862873412938232184864),(296,12885418031),(301,549504033107746875),(302,102266796621887),(303,100067236380735),(304,100067236323391),(305,549471593488007194),(308,1053947878404218944),(315,704545),(316,138553901146214),(320,129205234262155),(328,1085473625417687185),(330,4464404833902378016800),(332,4501550554418610970686),(333,1139543212648358081),(334,76166901946222505878020175),(337,15436529783),(339,16912957563),(340,1053944579668443311),(342,15705071739),(343,136904701403248),(345,9187564043223495475352),(346,12483256398),(351,133047014588483),(352,1121528814205829329),(353,2028466291749516060052333485178886),(354,194621209362531),(357,8965959893568273334406),(359,626470506366937841476809498769),(368,1121528813870317752),(371,1094503917570801798),(372,15436677319),(373,73449401720563069046964375),(374,14564352151),(375,1085474175173714095),(378,4722915985253485469751),(379,126456722677824),(381,1116994972370542650),(385,136905372663961),(387,127007620407462),(388,84122774093878),(389,1139516821147566234),(390,13691871370),(391,8966176081197418266670),(392,9150269686876725805088),(393,106114617417881),(395,1062978719844114570),(396,1085473625686122641),(397,9335137998013873062076),(400,56220658998787250755944480),(402,56220658953751253811150903),(403,563010982424281168),(405,3800470679781707800623),(409,139104396075216),(410,8634112114888874254350),(415,1135039055814860879),(417,4169428079254035374094),(420,254561620178247718449710050632291886243862),(421,864786796168028223),(422,12953518225),(426,1094503917638443208),(428,1135043456009175133),(429,8929066404873044705419),(430,16242082003),(431,14228807826),(432,132506654998704),(433,85772108693537),(435,549505682576826430),(436,869295893622489121),(437,1139547611231649980),(446,9335174031210079256728),(449,1139543212648005808),(453,136349106577424),(455,594266229593942951748442701853),(456,116560246276245),(460,85772108152865),(461,1085496716571312273),(462,1121499123901980838),(463,131957100691567),(466,117112015691937),(468,16644776088),(469,106114684551321),(470,8375371309099063795754),(473,138548666663001),(476,136902150955153),(478,106115221397649),(479,1572993),(482,9335137998014409965762),(486,133605831155925),(487,71031291808897980530016319),(489,136901748514951),(490,1035911484024758359),(492,8965991420967171440778),(493,102816552280127),(494,62128312811537),(495,136905574195408),(499,15436013658),(505,15705358563),(506,129204361674891),(507,12282175623),(509,136904903041251),(510,16242229475),(511,16242262243),(513,463918595677020185),(514,70124486624071391296217110),(519,133056611369071),(520,481935193411149850),(521,7084391993652456505407),(522,16643973210),(523,129207784259722),(524,1058472921193210031),(525,139101174456477),(527,132506655146159),(532,79170877382671),(533,576529477887721504),(535,1085494517279621265),(537,133050571571281),(541,129205167054990),(542,9298212957725321977899),(543,139101174456480),(544,96768768655505),(545,2596457949944827000563421409927250),(546,1135012665119735840),(547,1085484072456175761),(550,76171181757503335379435553),(552,16241401970),(553,508950193299922958),(554,1139547611231699154),(555,508942496047685664),(557,481935192135802906),(558,562985691509096496),(560,4868164588112562001735919019425854),(562,481935192135704590),(565,69822365953251805557276735),(570,15705358447),(578,302093037066671931799896522784),(579,15906709713),(580,139100771664029),(581,72846377854976078946623630),(582,1121528814205796553),(586,48382739742737),(590,127558852821209),(592,132506990485680),(594,463919145969770518),(596,4464575984432314523670),(598,136905372483777),(600,133605830836370),(603,8929260009623403552790),(604,292768064666468384),(605,13724936103172250435636),(606,4722884457306039967806),(609,517962341498273814),(610,463919145969901590),(611,4464643552723128221752),(613,131953878589552),(615,102265051127866),(621,4868347813514909859593998165819510),(623,1135039612953878704),(625,1058448728581857422),(626,58639691477383589701820561),(627,55616491367525793297227912),(629,76473524082046261934661766),(637,12550791307),(642,9298280541963685781680),(644,9297861658260340867104),(647,11745443975),(648,9297861658262958112800),(649,1089976675423182912),(650,9297861653864911667232),(651,562999987039109145),(655,9297843630667557634080),(657,563013731203162171),(661,1040455772025577647),(662,69822365957758153963716671),(674,62128581246993),(678,563016478237351961),(681,9298240006267967332527),(682,9298194941127722131495),(684,623988277804297944960393756820),(686,9150422813657874776121),(688,1094504467595583690),(689,4464621029226359283768),(690,12282372246),(691,127008761110705),(692,105563586428961),(693,1842027226665943074),(694,9150665990447110414368),(695,131951596798041),(696,128653061865561),(697,12064621030353373036610),(698,819723857564188704),(699,1117024657037000736),(700,126454307151900),(701,11745239175),(702,16913350779),(703,14564303000),(704,1094503914618151087),(705,124804368777350),(706,1121502972125511855),(707,16912195662),(708,1053967120327983279),(709,720660613043462279),(710,102264782659642),(711,119305400967200),(713,12953264273),(714,70729023077654023236960298),(715,517963990832963654),(716,132506722107577),(717,1035908187906162790),(718,1089951383434608754),(719,1080944184179867760),(721,9298023807094353002650),(722,8633923006042299809963),(723,83568924237911),(724,8523269561548874596490),(725,702641815480746012),(726,7158165463547801387146),(727,16644776141),(729,1116972981198831736),(730,1053922586415644778),(731,657604719695413264),(770,106114684608672),(779,136354877866095),(780,562080092648846046909522927698),(783,1121524412534620214),(784,76171219020335036124201136),(785,1135009372893569078),(786,100615448510488),(788,12483674158),(790,47834259185689),(792,70428304345846849644978223),(795,626472924366164548418442690754),(798,72542633411219573229420623),(804,1058449279075868826),(809,8966176092743431454914),(819,136351924822074),(821,129207850950711),(833,562999985160208413),(840,1597526),(842,85771571404816),(844,86321931640974),(848,481939042305957930),(853,4722659247634904252433),(857,56219330774669348005593143),(882,9335151513212546416811),(888,16108044399),(898,139097952608303),(900,128655075270710),(901,16108011631),(903,545000433883217976),(904,131956831797359),(907,1094503917638443206),(908,9298240006267967471818),(909,12416393279),(910,4243142982560129671193),(911,133603213631638),(912,12282380438),(914,544971292731129894),(916,35738087718941),(917,680106771759169623),(918,1058448728514674830),(920,4612167953620597694493),(921,16107036719),(922,138554572234864),(924,131951865233501),(925,106115422896285),(926,576509136183959569),(927,563014831990071358),(928,105565599940671),(929,15704998011),(930,102266795728959),(931,15436030071),(932,14295900304),(933,16644882551),(934,139104933011672),(935,136351656632407),(936,16644489335),(937,16376553667),(938,837755300987248698),(939,562985691509030944),(940,102266258858047),(941,76171476923422913241735200),(942,463043377573797680209449050126),(943,8965991420966902775942),(944,4353697344013394558998),(948,9298280541961001042096),(949,1139547611231568050),(951,80273610948694),(952,1139544862251368636),(953,4169428079254035619857),(954,1035913683047768091),(956,4280162600086766542898),(957,80273610948698),(958,1121528812058198169),(959,864771402066083904),(960,837749804301860922),(961,9298028310144627245212),(962,1040432131049119914),(963,1094477526137757862),(964,7158178974346951868550),(965,105565331054656),(966,819735405792378934),(968,1040432681274704047),(969,1040432131183337622),(970,136351656386614),(971,1139547611231355057),(972,1053944579198673062),(976,136351925067834),(977,136903694680231),(978,1139516821147631770),(979,138553901154415),(981,102814740168794),(982,1058448728581857446),(983,105565331505215),(986,1134975283402309664),(987,126452226637917),(988,133053792837696),(989,1085473625686343855),(990,1139547611231699122),(992,9664413777),(993,126456320450662),(994,7084369463005371957271),(996,1121524407836917846),(997,136347495669789),(999,132506654916783),(1000,136351656714294),(1001,819750799357239312),(1002,1044962120432017583),(1003,1040432130981970062),(1005,1089998115900424375),(1006,8928800659505587011646),(1007,105564794118208),(1008,15503745190),(1009,783706608773414958),(1010,15435948118),(1011,80273610948686),(1012,136354877939814),(1013,9298280541961001042065),(1016,132503433502859),(1017,16644964481),(1018,102816686727315),(1019,1058442681200550027),(1020,132505715417264),(1021,131957100232815),(1022,105563317993505),(1023,102816619479187),(1024,35666521691354353029660697),(1025,12953452697),(1026,9335174031211019190460),(1028,1135039612953886896),(1029,1135039612953501872),(1030,864787345521631265),(1031,102265051635847),(1032,1035927975893524519),(1033,4501523500381562552346),(1034,864793393237540897),(1035,12953551008),(1037,6789199044230358679700),(1039,106664910053514),(1040,563012083009683516),(1041,9298253512661957206095),(1044,54103895071279337860964374),(1046,571996609764109536384279568406),(1047,1080969475363045439),(1048,1116992773347090489),(1050,9298028310144627376284),(1051,508965587872505926),(1052,102816619348115),(1053,828750302836629639),(1056,1139543212648317098),(1057,1089973376754573487),(1060,837749804301860987),(1061,139100838338653),(1062,11745443982),(1063,4612167954171159003215),(1064,76170997470230226033410202),(1066,105565599522880),(1067,16107307089),(1068,35666521691354353029759001),(1069,1135043461780512846),(1072,8670811988390866796691),(1073,136351925100664),(1074,1116995522328051832),(1075,15704383535),(1077,5571448169104866164774),(1082,9298280542513307254996),(1083,9297996732713990045728),(1084,7084333430913241235519),(1087,132503433502890),(1088,16712106200),(1090,684627416971264024),(1091,58639839069354977142194310),(1092,126456320352314),(1094,1094477526070509718),(1095,1094477526070542490),(1097,139104060383445),(1099,15435948079),(1100,127558852821192),(1101,14564253830),(1102,6862751794855760232480),(1103,6715263431551536775200),(1105,576511335677034521),(1106,553993337540182041),(1107,83572547919905),(1108,5756041752418271633441),(1109,9298275971834007191584),(1110,1094498968359362743),(1111,563016481593212990),(1112,101716571013262),(1115,68724845707293),(1116,38690090632493787752112145),(1117,100063276326966),(1118,132506990739649),(1120,1121528813870252208),(1122,1139547611097522392),(1123,105565331505198),(1124,544997684231471129),(1125,68725584248858),(1126,8928800659505586618415),(1127,1121528814205984976),(1129,15503999174),(1130,133606435250374),(1131,292768064666533913),(1135,562998336161054749),(1136,693638465322098830),(1137,6973418749048488607773),(1138,4722915982504236867646),(1139,680108420825276486),(1140,4464643538427195088921),(1142,119311240331438),(1143,4766846634117124281080467765526560),(1145,136903694753952),(1146,1139547611231781084),(1147,133603750527158),(1149,576510785988329501),(1150,6862891440529069260833),(1153,105562780581921),(1154,68725584363552),(1155,105562780680225),(1156,1053921484755968033),(1157,702645110793838625),(1158,105563317551137),(1159,139101174431901),(1160,1053947876122378273),(1162,571996609764109536384212213782),(1163,3948067152569081397327),(1164,128655746261056),(1165,15704383578),(1166,576511335744413721),(1167,792729752423284875),(1168,126456723005504),(1169,4722911482202070376473),(1170,15435948122),(1171,4243215057748501389391),(1172,136905372663991),(1173,562985691509047338),(1174,16106864721),(1175,1085494517279613073),(1176,576523981403512894),(1177,563016481593065532),(1178,105564793913407),(1180,576511335677304857),(1181,1139543212648112304),(1184,127008761045158),(1185,133606770761839),(1186,136904768684199),(1187,136904701657304),(1188,136904701427887),(1189,136904701657271),(1194,47833453879321),(1195,106115221545120),(1197,138555110088899),(1201,1094506666081501295),(1202,9150639005139001679915),(1203,116560246309013),(1204,4722915982503162921015),(1205,132506990731457),(1206,1094477525197996179),(1207,16644055130),(1209,62128581632032),(1210,8633918497494601515146),(1212,4169256924873861890073),(1213,4353827965996921970713),(1216,4722897966455654572094),(1218,4722915988552020582462),(1219,896281202939060246),(1220,544971293200973849),(1222,1053967119858139311),(1223,124806851911818),(1224,1094478076094660755),(1225,6604483882421463040082),(1227,623994322433377999307495825440),(1228,133603012305043),(1229,864776894657339417),(1230,8892389116999019921579),(1231,126456051982423),(1232,50033282474013),(1234,824254399454986286),(1236,1139544860908806301),(1237,4722915986902954401854),(1238,35667370358692378021806087),(1239,601709588411321238805166506118),(1241,8929260055253136105518),(1242,576511335140433937),(1244,4538191809097368862745),(1245,8855301946574799224879),(1246,4722929482856147451921),(1247,1121529913381707959),(1249,132506654728362),(1250,136905574113463),(1251,36876591452328370553708631),(1252,9335151511563212128460),(1255,517963990832963606),(1256,517964540790063178),(1257,9335169527061367455956),(1258,8633913992245169733770),(1259,8855473083357954695207),(1262,1121530462466408600),(1265,128653062004760),(1267,1121515617918664857),(1268,1121502421899804825),(1271,128655075237994),(1273,1089974476467519658),(1275,139104933011633),(1276,842273746773524627),(1277,136904701575351),(1281,136355146301551),(1282,4501523518525920698442),(1283,138554169589871),(1284,136905372598448),(1287,136904835448943),(1288,100617059385494),(1289,136905372664001),(1290,76473745654662473696542925),(1294,1089973376754573478),(1295,1135013221654544545),(1296,106115490054301),(1297,950324398467506198),(1300,9298276039463032807607),(1301,16711688337),(1305,819741454247182390),(1306,4612167953620799184925),(1307,576508586428203033),(1308,549504033309188158),(1309,864786796167815192),(1311,1058448728716075162),(1312,563016479981961241),(1314,1089955232597753970),(1315,100063947497526),(1316,129205167079563),(1317,576525631207882811),(1318,38689795484596856615600145),(1321,3984978655114472939567),(1324,549504033309048879),(1325,1085463728604979342),(1326,106115221553297),(1327,127558852821167),(1328,127005405601962),(1329,103366643761299),(1330,106114617442457),(1331,85771571306524),(1333,132506722107537),(1334,1089971176120139839),(1335,8596714223584733315110),(1336,453136230334535913870138818642),(1337,73147096181407600773398553),(1339,6899906535768877908119),(1340,873796744135131270),(1341,8966135548799832473746),(1342,35667554925223303646330918),(1343,1040432681274695830),(1344,3549842628615114374820126641283122),(1345,8928800659505587011643),(1346,8670987639222433071242),(1347,1040450824424702118),(1350,1139544860371943580),(1352,4058765635258407272490),(1356,127008760782983),(1357,100615448510550),(1358,100065759912075),(1360,873799495061913738),(1362,8855256858896579870752),(1363,1139547611231699156),(1364,139104933011682),(1365,136905574211810),(1367,138544371318816),(1370,62128313196576),(1372,100617059180686),(1374,12214788186),(1375,102266795933759),(1376,102816149790859),(1381,1135043461848514738),(1382,864787345521631296),(1384,4464643538427194843158),(1385,3800470679781707866150),(1387,576511335140163601),(1389,9298028311794029101232),(1390,824254950217531534),(1391,127008760971398),(1392,127008760971407),(1393,69822365953250156289835071),(1394,1094503917571063974),(1396,1094503917638443174),(1397,101716570980494),(1399,10470006877),(1400,1094477526137757873),(1401,12416573610),(1402,129205167136943),(1403,58639802162356030840946826),(1405,100617059221646),(1407,136901480038550),(1408,129205167055009),(1411,106115221553295),(1413,4169459600052776476686),(1414,4722929476255923544081),(1415,105565600006207),(1417,1139543212648366256),(1418,105565330817087),(1420,409875948830457885),(1422,15571148995),(1425,100067235807295),(1426,16912711773),(1428,136902151110816),(1430,136902151102624),(1431,1139547611231781052),(1433,8486321992267675230262),(1434,1058470169796796554),(1435,53198639723788536736989320),(1436,7969822190145161576583),(1437,9335115465721481019580),(1440,1035933479626129471),(1442,842261101517365390),(1444,869291496851112078),(1445,4353954082180255375410),(1448,864791194482761756),(1449,1135012671428460607),(1452,1058470170803527855),(1453,864791193677455376),(1454,128655344214191),(1455,134705611301043),(1456,1139516821147680944),(1457,292768064398032928),(1458,56523739197617067829280831),(1461,1139547607875936432),(1463,36876591447815424607707186),(1464,35737819283481),(1468,136904701657263),(1470,1040455770481934478),(1471,1040455771018805398),(1472,139104060145757),(1473,16913465473),(1474,74959009283906837427200087),(1476,16644243545),(1477,4722659247085215547417),(1478,1121530463808970936),(1479,101167352111254),(1480,101167352111257),(1481,15637799054),(1482,9150287688078612643899),(1483,10201276494),(1485,1089954680358510679),(1486,106114617385023),(1487,1135044011470176432),(1489,66526359715872),(1490,127555698098265),(1491,508942495779250208),(1492,128658095595687),(1493,596758433233301061579059953696),(1494,129758144512204),(1498,50583441113151),(1499,14027415690),(1503,1135033558256771143),(1504,136902151209135),(1506,133602945056915),(1507,73449327915567977048694848),(1508,4501523517975896342554),(1510,4243161012903638130713),(1513,563012083009675324),(1514,563012081130143773),(1516,8965959894120512241802),(1519,1094477526137757831),(1521,1139547061408858300),(1522,136903225057464),(1523,1040432681274720431),(1524,127005942538390),(1526,127006546452650),(1527,576527278931632160),(1529,1135044011537260737),(1530,1058472918978617519),(1531,819743103312715800),(1533,83570467921944),(1534,100617059246230),(1536,549472143847800858),(1539,1139547611231748280),(1540,4611978786491987329056),(1543,1139516821147631786),(1544,139104932995265),(1545,96768767647783),(1546,517963990765346838),(1547,517963990765592601),(1552,702641815480746077),(1554,517946396499173414),(1555,73148646009691107638010030),(1556,106115489988753),(1559,136904701575361),(1561,576527830432464955),(1565,1099011913835569335),(1567,132502896590993),(1569,414381198463688730),(1570,1053945679448522926),(1571,96768768458887),(1572,720660613043437703),(1573,788217906056077447),(1576,136905372827793),(1577,7449788463),(1582,1121529913650503855),(1584,562985691509096480),(1586,139104126623791),(1592,549472143847866410),(1593,119304595177489),(1595,14027382918),(1596,4501523500931586908202),(1597,562982942729912346),(1599,15704383574),(1604,16242262139),(1605,136905372475552),(1609,9297978718315480530976),(1615,1139547611231355047),(1616,9150639005139001606187),(1621,977344347165614102),(1624,1094503917570941062),(1625,15503999161)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2076594 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa2082c1e31411 0xad2152c0bb00ee 0x15043e1840b05c6 0x10941be83ef0a7e) (w 0x1d4c47a846313ce 0x220421a84f90026 0x6415384bf01fe 0x215409989b8862b)) (q (w 0xdac13a8149042e 0x1d4c440846313ce 0x23d41268253097e 0xa9c07f8315180e) (w 0x52207fc7430032 0x218a18ac8550266 0x109c263440b81fe 0x9bc1bf8390898f))) (q (q (w 0x634350410b8216 0xe4623b860e86ff 0x181a033c05b00cd 0xfc24943918722) (w 0x542188a5f03c6 0x6da01fc86708ea 0x5944a044f987de 0x153e0f683608a0f)) (q (w 0x1bc22c8c28b102d 0x8ec340403f807e 0x64041423b8bda 0x1e1c0c384208107) (w 0x124041461b82d2 0x20e09a85d48093 0xfb453383c90f81 0x4e42ea464f87d2)))) (q (q (q (w 0x50453346a38c2a 0xe542e446a58276 0x16e41e8855107d2 0x172236fc123027e) (w 0x1544062898109c2 0x1b7e06685bf0dbe 0x1b7e36f87310b81 0x26610280990f25)) (q (w 0x734370c077001d 0x176409685e28e0f 0x1c4e59986568e1b 0x28fa38ac47f115d) (w 0x27dc5b547238ebe 0x1cbe05280d08e4f 0x1cde25a81fd0ef1 0x1cf2054c0090151))) (q (q (w 0x16c425d473d8682 0x16c61c98ba28977 0x3423b1c3ef1325 0x271c36140d186da) (w 0x101c20086d10dc6 0x26c00c44018032 0x3461b980d08137 0x22b4258809d0e3d)) (q (w 0x142c2fd43738406 0x15440ae46c38bda 0x25520aec3bf0aae 0x2b5c2dd46d185be) (w 0x2a640b88b7c8b77 0x1d960b98b7e8dc7 0x16aa20ec1870839 0x14923b3c0c10186))))) (q (q (q (q (w 0x42241c5510906 0x16ca10ac21509c2 0xeda3b6c0e701ca 0x61e388cb0002) (w 0x166621c85990a05 0x195c5e981e30cb1 0x45c5718851039a 0x2d4414181130232)) (q (w 0x146c58780c50f5e 0x1652141c16b052e 0x1d43eb818d033e 0x64408a80c30b06) (w 0x5bc1ff8bc507de 0x29fc4468b5c8b2b 0x16560b783ff0b2a 0xfd43398af51541))) (q (q (w 0x4540b7859507f2 0x168a2cac2cd0506 0x94444689a501e2 0x2a423bbc7410406) (w 0x1524078888f031a 0x26ba3bcc191060a 0x5cc3bc87e301de 0x18fc1fc863b0eee)) (q (w 0xb341f785950e82 0x165614182510a36 0x9443a083730c7d 0x2b7c0ed80268eef) (w 0x14ae295816f0ef3 0xa0e14185950eee 0x18ea2cac7790845 0xf2c3198357109e)))) (q (q (q (w 0x3bc2d145fd8bfa 0x17f43bcca490fc6 0x1d042ca8173044e 0x94428d82830a56) (w 0x9c56f45958322 0x259c06a45fd8846 0x5a42fe40d585b2 0x264c11845958b2a)) (q (w 0x5cc11387788f1f 0x1e3c538874104a2 0xffc1f785470a16 0x125c2ca863306ae) (w 0x89e14182510a36 0x26942ee83491491 0x18cc11380ad017a 0x16541ff82510e82))) (q (q (w 0x1862113c283092e 0x151c285801306ae 0x125c1ff83f5131e 0x27e403b85828693) (w 0xfd44c783490e5a 0x16541ff822702de 0x11aa113c283092e 0xd260d08119022e)) (q (w 0x195c1828a050021 0x1ebc5a883cb0692 0xa0c1138b0f018a 0x5ac14b81910a16) (w 0x4e44de8b5a844f 0x2c3c141c0c50246 0x11ae11381910a7a 0x1cb22cac3ff0a55)))))) (q (q (q (q (q (w 0x1b8643083f50dc2 0x1b842ca82eb1119 0xbae0b787e101d2 0x1de62c1807713a9) (w 0x1de403a837f0fad 0x16545e2852b07de 0x4540b781910cde 0x1e6e1fc852a8f1f)) (q (w 0x14ac1ab898f0c31 0x1e3c1fa879b0ce6 0x4540b782eb0026 0xd2c48e42eb8a8e) (w 0x17740b5852b8a7a 0xbae175801b04a2 0xbaa0ddc53d0375 0xf1c23582270a16))) (q (q (w 0xbae0618afa844f 0x3943c0846b80ee 0x1e023c7c11501ce 0x26f42e042eb85d6) (w 0x30409081230272 0x4540c8853d05d6 0xf1c4da41398f1e 0x1cc2e081910a7a)) (q (w 0x5ac3a281150272 0x48c09b82488273 0x2f440a824885d7 0x1d41e382eb0242) (w 0x4543a2878f0272 0x17209cc16b0a7a 0xc13981cf0456 0x3a4175c19f00ea)))) (q (q (q (w 0x2a6c1e389388f1f 0x6423cec53d0c4a 0x2d9413940b38166 0x2ca3cfc20113f2) (w 0x1e7c3b7859d078e 0x1c7c1fe8b3503b2 0x89c0b5878f0f3a 0xa0a059c13901d2)) (q (w 0x2cc09c81910a7a 0x4e651a81908167 0xa0e11a816d0825 0x16d42ce83570271) (w 0x263c54d8b3506e6 0x221a09cc0c30182 0x30c00580f10526 0xa4c09c87668527))) (q (q (w 0x16d209cc0b30a36 0x166c3b7859d0252 0x2cd42d181f50402 0x89c209871f07fa) (w 0x76409c851b0166 0x3c417541298272 0xf6c094c1290273 0x311c0f1838e83b3)) (q (w 0x146c08c85a30ebe 0xa5c5a8864b018a 0x146c428865702d6 0x2742149c16b052e) (w 0x5ac14b865b1176 0x2cd432b8191060a 0x89c0ec829307fa 0x2d441e5816b052e))))) (q (q (q (q (w 0x73a0ecc0b30252 0xc03a819f00ba 0x4a4062811703b2 0x1d5429e82488253) (w 0x4a4059816b11fa 0x1c6c5c740b3822a 0x4a40598745017a 0x69440f40b382d6)) (q (w 0x1ddc447871f07e6 0x94431788c70c7e 0xf1c29541298e82 0x944059801b0bba) (w 0x2b5c3e940b382d6 0x48c09d8141164a 0x64428d853d04be 0x228a0ecc0b3019a))) (q (q (w 0x482113c53d024e 0x92603b80bb101e 0x1e0a149c3490189 0x89c2f0871b027e) (w 0xf1c059851b022a 0x7640598bf501ea 0x4fc11385f081eb 0x45407a866d018a)) (q (w 0x441e380b3019a 0x183207ac0b3019a 0x334062813b0526 0x13bc10c89ce844f) (w 0x14f433a8667096a 0x33432280110a8e 0x19cc5f981150166 0x86628d80b3022a)))) (q (q (q (w 0x19b410c83f90a0d 0x7640598115044e 0x5045a440f581ea 0xc9210cc1e500e6) (w 0x27a2113c547022a 0x2ed4333829383be 0x17041a08227027e 0x19141e381d90432)) (q (w 0x33400882e3022a 0x8660c880f50166 0x1c8a113c1df09c5 0x2cd41fe8111059a) (w 0x314113807500ee 0x33407a84090432 0x129207ac1d90166 0x94c0594219815e))) (q (q (w 0x77c56d8bc0844f 0x89c0ec80b30a36 0xc960f38808844f 0x4fc30082fb11bd) (w 0x45415e81230276 0x2cc0ef82270166 0x3d45ae422783b2 0x25ca0ecc22703b2)) (q (w 0x64409d8b250246 0x146c06681d9018a 0x2bc00842278166 0x64436f85ce871f) (w 0x764062814101ea 0x14f456b80b3019a 0x4ec59281230322 0x146c06681d9018a))))))) (q (q (q (q (q (q (w 0x64429e85bb0166 0x4ec59281410246 0x146c06681d9018a 0x154421540b38166) (w 0xf2e501854a81eb 0x1c021edc9ab0df1 0x221a209c6d90166 0xa5c32d846b0d4e)) (q (w 0x27e42ce442b8d16 0x1b6225ac13900ba 0x8d2113c701044e 0x196c0cf8161103e) (w 0x1a2c12882970c7e 0x9bc1398227050e 0x8d608a86730d4e 0x19cc128842b0c7d))) (q (q (w 0xa7c31f426f822a 0x9bc066865b0426 0x454339848104ca 0x1d42ce4213846a) (w 0x12a42fb426f80ee 0xe7405680bd0dfe 0x9bc23588b1096a 0x1b2c37085950dd6)) (q (w 0x18fc32d820102c2 0xc2c3458251052e 0x45433986a70426 0x1512109c227046a) (w 0x184c2e986d90792 0x29b4091813b0282 0x11ac2ce4227819a 0xa5c078863f0cb6)))) (q (q (q (w 0x27c113868b04a2 0x89e10981150ce6 0x196c2ce80c30505 0xa5c07880ef0c7e) (w 0x454339868b04a2 0x303a11ac2270426 0x2cc37987010342 0x18fc30986d908b6)) (q (w 0x196c536829f0276 0x36c1138235019a 0x84e08a86730426 0x1b64271845b0de5) (w 0x45433980db0222 0x79c536813b0c26 0x33432d829f0c7e 0x104a088c2130df2))) (q (q (w 0x45433981110f4a 0x13ec40f8720844f 0x1a2c14b865b0d4e 0x94431f81150ce6) (w 0x21fc32d4227844e 0x1a2c12882970c7e 0x454339811104d6 0x44611382130df2)) (q (w 0x78c21582650395 0x19cc066820104de 0x1be40888227022a 0x86437542358426) (w 0x94c20f86cb1712 0x9940d087bb07fe 0x19cc09f85f7044e 0x196c14b868b022a))))) (q (q (q (q (w 0x84c37c823514da 0xc2c58687008427 0x50430985d30426 0xa5c091868b0276) (w 0x14f411a865b14da 0x44408a86730322 0x944066865a8223 0x446088863f053e)) (q (w 0x44446642138fba 0x89e228863f0032 0x1f211ac1331171 0x4cc39e86ab0192) (w 0x1f6032834103aa 0x1cb2064c4510425 0x1bfa00ec023003a 0x10cc467814114e6))) (q (q (w 0x11641f581110672 0x184c1e881230a4a 0x1be42a5847b0dd6 0x17dc35d8111021a) (w 0x4f421988b68427 0x9fc0918bd50426 0x1c0433986bb0c26 0xaec09d819d08a2)) (q (w 0xf6a0cec51b04b2 0x31ec13a819d03ce 0x43435d808f0d16 0x114428682270222) (w 0x676018840e811f 0x674207893b0635 0x78c113419d84ea 0x23c3808c01033a)))) (q (q (q (w 0x1e62047c4511506 0x64047419d82fa 0x84e00c8c32811f 0x2672137c9810de5) (w 0x9fe20f89c30862 0x1aec00c84710191 0xe4c18186fe8193 0xc2e365838d1736)) (q (w 0x29fa13fc1e304fd 0x79c120431b817a 0x114418583ec8483 0xeaa185c6bb0682) (w 0x4c434585f703ce 0x89c1858123026a 0x43422886bb07b6 0x2972185c0190222))) (q (q (w 0x1cc52d81e902f2 0xeae113830b0ba6 0xce4380803104dd 0x44408683ed120a) (w 0x2e6c22886d90d76 0x174c11381e90d96 0xeac34581330616 0xc62fb80c90df2)) (q (w 0x19cc09080db011d 0x1cc3fb84e3148a 0x6340f48031027a 0xc2c2e98227187e) (w 0x1aec088810d04de 0x11441ed84510db2 0x44408686bb0032 0x23e19c88c08063)))))) (q (q (q (q (q (w 0x2b32064caf317cd 0x3340b7872d0402 0x1f5a086c1a10192 0x1e4c06080cd159a) (w 0x68c33d881e8223 0x44606687930222 0x10741f78b6f0d01 0x4440fa816f143a)) (q (w 0x18ac08685130062 0x3343dc867f019a 0x436066862b0f36 0x4461df89190a95) (w 0x3340868c8902d6 0x2f1a113c0cd0f72 0x18ac0b78227019a 0x78c3c8426f819a))) (q (q (w 0x19f416f84528617 0x170c34481830faa 0x18ac0b7826f039a 0x9bc0e681e3019a) (w 0x9be066862b02de 0x33433d83d913a9 0xcbc1c443ab80c6 0x19f456f83ef0896)) (q (w 0x2f42f183971232 0xc0c68687015a 0x89c1d5819f04d2 0x9bc03187d702de) (w 0x19fc269810d0c56 0x5bc56e4269819a 0x159a197c0cd0c56 0xcbc134868d0366)))) (q (q (q (w 0x9bc03181cd044e 0x6ce066862b02de 0x6cc06681e10c55 0x9344c2868c84d3) (w 0x246410281a90cfe 0x1e4402580710efe 0x43411381b304d2 0x5ac1df862b02de)) (q (w 0x11c42fa410d819a 0x2cc2f641b38bd2 0x28ec2a542058bf6 0x30946098c70844f) (w 0x122c5d6426983fa 0x267444c426f890e 0xe6c0bd808704de 0x24bc61f81e914b6))) (q (q (w 0x542f885f500e6 0x11fc23d84710be6 0x9be2a485e908ee 0xcbe039816514b5) (w 0x30ca1d5c9170be5 0xeac0d08815062a 0xce419785f109ba 0x2434091826f0abe)) (q (w 0x30fc2f485eb0542 0x624043432f914e 0x48c0f4832f0926 0x21a197c8a700e6) (w 0x1cc09181cd02f6 0xc542a543ab914e 0xc5400e89e287a3 0x177c5fb84e10a96))))) (q (q (q (q (w 0x229c0f083aa803b 0x5e420285f08757 0x17a42f58b9302ca 0xf405688a700e6) (w 0x221201ec8a700e6 0xf409080e701ca 0x1cc150870d0246 0xc742b0403d914e)) (q (w 0xbd41a782e90062 0x159401485df05e2 0x1cc0e689d500fe 0x152a014c003176e) (w 0xa40b681710546 0x3a440a8315022a 0x1c34137855f0242 0x229c03982a10246))) (q (q (w 0xa601e83ab065e 0xf401480c30039 0x48c453826f0abe 0xc5a00ec5eb0542) (w 0x2b940858b5f0a4e 0x77414484890dca 0x152c36189e30032 0x46c001855f0246)) (q (w 0x177c27080250046 0x13841e885eb0186 0x9bc2af80c30bbe 0x17ac09188a70e1a) (w 0x8e150801d1476 0x17e42ef824d0465 0x157c2a584d309c2 0x7451d826f0bd6)))) (q (q (q (w 0x8c09080e9062a 0x1c34453806f0246 0x23942f540258542 0xf64b485de8053) (w 0x9401485f102e6 0x8c09080e9062a 0x1c34137855f00de 0x28ec2f58123114e)) (q (w 0x89a011c2a1003a 0x229c150826f003a 0x3aa012c55f0246 0x1b0c4f180190512) (w 0xa638685e7062a 0x4ba03fc3c71885 0x9427085df1962 0x17ac15080230052))) (q (q (w 0x1fc11c85fa81d7 0x177c26985f9102a 0x8c014802509c2 0x3ac2f983050bd6) (w 0x26fc150890d0bd2 0x134c27085f90bbe 0xa42f58025025e 0xf2012c2a10046)) (q (w 0xa8451d85eb137e 0xf44c285f8807b 0x28ec2f5826f0abe 0x9bc2af81450542) (w 0x28ec2f58123114e 0xa840118029003a 0x4bc109403d8be2 0x17ca03fc55f0bd6)))))))) (q (q (q (q (q (q (q (w 0x17742f4819711aa 0xe42d082c505be 0x17ac2f285db05ca 0xe624b85f10bd2) (w 0xcec1618069066d 0xed41d883e5067a 0x24342af85ef0bb6 0x1a62f485eb0542)) (q (w 0x12c4090822b1539 0xfe4542800900d6 0xc0418285f305ce 0x8e42ef40098bd2) (w 0xe1426984e10bf2 0x1a41db83c70bf6 0x2407085eb0072 0x17c406d85dd00fe))) (q (q (w 0xe609182a1121a 0xf841988381076d 0x1fc004803907c6 0x9406d803d102a) (w 0x48c453826f0be2 0x742f485eb121a 0x239415080230052 0x7451d80230052)) (q (w 0xa84137855f0bd6 0x2a2004c123114e 0x17d200ec10906f2 0x155c2ad85f91822) (w 0x9651c85e88047 0xa62a880230bf5 0xe616682c916b1 0xaec0bc81190399)))) (q (q (q (w 0xf614381df056e 0x1b5a034c55b0cb1 0x156c36b407f982e 0x16e41ee85f48153) (w 0x1fe03f865881c3 0x38403f855b07d9 0x440188ba510ae 0x5fc0c181eb0246)) (q (w 0x3044393881716d6 0x196203fc287019a 0x1f4a070c5f5015e 0x48c0668141092a) (w 0x8c47d85ec81d7 0x1fc5c481230bb2 0x1942011c43f0836 0x33420d85ff11f6))) (q (q (w 0x48c01180af0fa2 0x334008807f1712 0x8fc35e4023887e 0x1d440ad80510446) (w 0x1fc5c480eb002a 0x8c01e80cd0022 0x1cf435a403d887e 0x50401e87e90b9a)) (q (w 0xf603f8b89087e 0x8c3a880510bd1 0x1fc5c4803d0be2 0x193201ec0cd0022) (w 0x8c01e865500a2 0x1fc3a880111712 0xc1c1a84023819a 0x25ac15b831d02f2))))) (q (q (q (q (w 0x50414381ed0a9e 0x1a541f440238046 0x106c1f4873907ba 0x1fcc5c481410246) (w 0x3dc21f802300fe 0x156c0dc403d850e 0x14631489651822 0x10f2075c55b02b9)) (q (w 0x6c41df80510aa2 0x3de64583be80a3 0xefc07b843f1705 0xa1c40289f28213) (w 0x14408481fb0fe6 0x4260c683bf019a 0x42e1df803d03f5 0x1544377411b80a2))) (q (q (w 0x14401e8b82825f 0xbe43104145877e 0x13f41bb83a705ae 0x9c415884391426) (w 0x44c0aec3bf1822 0x42409f8051031a 0x1461df811b028a 0x46a014c029077d)) (q (w 0x14602883bf03da 0xefc06685510cbd 0x44e0f683be8213 0x334613411b83f6) (w 0x20141058805077e 0x6c41df80cd0fe6 0xa2089c11b0226 0x14f429c813f10b2)))) (q (q (q (w 0x33400882370fa2 0xaec0fa8c11077e 0x46e08983bf056e 0x82405083ad08a9) (w 0x14dc59784590216 0x1fcc06680eb0a76 0xf4105410b877e 0x144066811b0216)) (q (w 0x94c5c1410b877e 0x42c08983bf056e 0x301c1fd84548217 0x46e2ab86748227) (w 0x11520a2c5510ced 0x82c05084bf016a 0x1fcc0fd82870412 0x46a0cbc3bf019a))) (q (q (w 0x14dc1438c1118e2 0x6e61df827503ea 0x7d429b8c710289 0x200c0ae414584ea) (w 0x99413380f703da 0x65c0dc8b83028a 0x3de02883bf0216 0xefc5c181ed173d)) (q (w 0x51663c80308217 0x1aa20aec1d102a1 0xd4c4bd41b98aae 0x89e01e83be8427) (w 0x8e624884a11675 0x14ec22381bf0715 0x1f440ad81b90a7a 0xaf20dcc3bf019a)))))) (q (q (q (q (q (w 0x12440c381b9074a 0x25ac3f481ed117a 0x42c6088051048a 0x14dc22441b9877e) (w 0xc144b741bf8a76 0x3ac1228051037e 0x42c60881b908b2 0x1694607410b877e)) (q (w 0x6fe2ad86708373 0x1ba2122c55b0c21 0x37405442658ab6 0xefc27a8a2084cf) (w 0x6fc13382450ee2 0xefc0d880f70372 0x9940e982630216 0x14dc0df81fd02a2))) (q (q (w 0xffc01881d100a2 0x3dc0dc810b100a 0x2a320a8c3bf0362 0x12fc3b5836b06de) (w 0xefc09d871d0062 0xa411381bf0022 0xaec15b823704aa 0x3dc1df80cd02a2)) (q (w 0x2c7434e41518216 0x3340a880688373 0x1a20a8c10b077e 0x9561df810b019a) (w 0x2d63de84bf0169 0x14429b81bf028a 0xa1c13a810b01ee 0x1fcc12a83bf02a2)))) (q (q (q (w 0x14608581fb0216 0x1b7207bc76b0061 0x1544356410b8aa2 0x54612983be828b) (w 0x87212ac4390a06 0x95427b84f303da 0x9561df8c11028a 0x98e12a815109f9)) (q (w 0x56c29d85390119 0x9540a88b8d025e 0x10941df8c110212 0x32ac085408d84c6) (w 0xefc608808d0062 0x2361df80cd0022 0x98c21b82db11d9 0x2bc014410b8362))) (q (q (w 0x23408589e70022 0x30440a28109019a 0x9540a884ff077e 0xc45d289ce811b) (w 0xa40c180af180e 0x3340088069027e 0x2340a883bf03f6 0x91447182b88213)) (q (w 0x7f429b890f0212 0x6fc0a887970062 0x23403481fb007a 0x1a2084c3bf019a) (w 0x37413a80cd0286 0x42415b828b048a 0x7ec01e81bf02a2 0x37604680a9077e))))) (q (q (q (q (w 0x2aa4603863104c9 0x14e406e8031031e 0x33402880690a76 0x2340a883bf03f6) (w 0x14414d87f2811b 0x3760468b83077e 0x3343e8815d0705 0x63406e87e9077e)) (q (w 0x2345c187f31082 0xa1c021410980a2 0x1440d883bf0212 0x10e0468b830fe6) (w 0x14ec29c8a6f1179 0x1fcc0288b8308be 0x2343e887e902b6 0x10c1f783bf019a))) (q (q (w 0x89c0d7404381ba 0x10c00a87f30f76 0x52028c3bf0a7a 0x14429e80431782) (w 0x2e4c5894051877e 0x14f402180150fe6 0x1fcc0d78b06811b 0x10c00a8287011a)) (q (w 0x2361df80510a7a 0x3761df88030051 0x5945d28c07096d 0x2a40e68b93071e) (w 0x37440181190022 0x5406680691652 0xefc608853d0086 0x77c1df808d04a6)))) (q (q (q (w 0xefc29e8043002a 0x10c0ef8014811b 0x12ea054c3bf0a7a 0x101c27482110ad6) (w 0x126c0a6819306ca 0x14e429b8c71093e 0xfc402882750a36 0x9d429b81fd04d2)) (q (w 0x1e640b287e901d6 0x2a404683bf050e 0x14429e8043002a 0x7d451184ae81bb) (w 0xa45c480af0ec2 0x14a40d785390482 0x123c3cc8ba902ae 0x1440548287033a))) (q (q (w 0x3740188011011a 0x14f402180150fe6 0xc2014c3bf019a 0x30440cb80b50296) (w 0xefc04680510052 0xa4608824504ce 0xa61df80510516 0x3343e88c1100d1)) (q (w 0x6fa014c029077e 0x14414380291822 0xa1c014811b077e 0x2e0c014c3bf00a2) (w 0x5140a887688087 0xa40fd80430052 0x10e0cd80298152 0x14635884290685))))))) (q (q (q (q (q (q (w 0x16ca034c0290a95 0x1f5c10d8099003e 0x7e3a880f10e96 0x7c3a8888f0435) (w 0x13ec287875e803f 0x2842046c6a904e6 0x14046820d0186 0x80404689f28133)) (q (w 0x152a054c0990b66 0x640148617003e 0xd6418840b5811a 0x5041428287027e) (w 0xa5c062816b0246 0x80432e80a9016a 0x26601480990b66 0x23404c813906b5))) (q (q (w 0x26400f806c8133 0x9cc014808d0c2e 0x197414b806c811b 0x1a3400f86a90dc2) (w 0x5940c18ae917ea 0x29844e186fb08e2 0xa40d086bd011a 0x1b603b8864803f)) (q (w 0x119436d401f803e 0x27e204cc6f500c6 0x3043c9808d038e 0x2642ea408d8402) (w 0x23204cc01f00e6 0x1d403b85b300da 0x8544c086da80db 0x26437a806d0cba)))) (q (q (q (w 0x7e014801f0d7a 0x2602036c96d0061 0x5641e5408d8052 0x1bc42a540998052) (w 0x5d408686848153 0x2d633f878b09ba 0x15f206ec3f90dc5 0x21644f140eb9552)) (q (w 0x15f40898257046e 0x150c07584a70e12 0x80c00881f50a7e 0xda2075c1a901fe) (w 0x205c142810984a6 0x205a085c01b0246 0x242f1411b850a 0x4cc05a854a825f))) (q (q (w 0x42c4888479025e 0x31407580150036 0x42e01481230406 0x4c43bf857b0b85) (w 0x2cb409784fb0266 0x54c2d541438246 0x516406807700ea 0x13ec0748c490ebd)) (q (w 0x4ac0a285690cf6 0x50c149807b026a 0x213203dc123040e 0x48c05d812104d6) (w 0x3144048859e828b 0x1ab423484b3078e 0xb4c3a9869b0d3e 0x1d7a005c0eb0016))))) (q (q (q (q (w 0x2e103800b09f6 0x51400584fb0b6d 0x50c149807b101a 0x2e091810b040e) (w 0x62444d84210669 0x240c06780d310ae 0x314052803f173e 0x95c0318073038e)) (q (w 0x2dc38f85a30386 0x14077896d168a 0x3a441d407b8246 0x5c405d8aeb0242) (w 0x12c440683f30b06 0x2c09184fb00f6 0x2ca203dc12314ca 0x48c39d836303ca))) (q (q (w 0x37c0f48b9e8217 0x5ac05a85c31472 0x4bc09981310cfa 0x2c075807b0216) (w 0x26b401b800080f7 0x180c18280e912ea 0x18743478679016a 0x49c48c867d0d02)) (q (w 0x24440978133072a 0x600d825904ee 0x400d873b0211 0x6075800b00f6) (w 0x23cc1dc838d0899 0x2e01481231916 0x3ac2a540378036 0x1cc4322407b8052)))) (q (q (q (w 0x27bc55e82250bfe 0xdc1cc854b09c2 0x3ac066825f10ce 0x431482770246) (w 0x260201bc0290036 0x37e33e8681016a 0x244409787410266 0xa4000801b006e)) (q (w 0x4cc08a80de806f 0xa4488812f102a 0x4260ec867681bf 0xc92085c115157e) (w 0x50e23a86f1085a 0x1ec00584e1029d 0x37c066810b0286 0x2e01b800104ee))) (q (q (w 0x141203dc12314c9 0x9f45e9865903d2 0x89432286510b7e 0x138400089ef133e) (w 0x1ec05a813504ee 0x173206fc0370016 0xc6c2bc869d09ca 0x4d409680df049e)) (q (w 0x9dc26e807b016a 0xda06fc00b006e 0x241a0a2c00b03ee 0xa8448489031302) (w 0x40a2810b01be 0x50c2a5414b8052 0x3ac085814b0222 0x51406f80370002)))))) (q (q (q (q (q (w 0x7944f441118052 0x11d428286f08287 0x3ac0f480a88297 0x4440a18b0f01be) (w 0x409180370016 0x152a054c029028a 0x50c58780a90296 0x2c06f81450222)) (q (w 0x48c0758001006e 0xfe410d40018052 0xa417a400b8e96 0x2a60148a4a806f) (w 0x6c35780af0bd1 0x44642d870e81bf 0xc20a1c4ab0061 0x125c264414587f2))) (q (q (w 0x5363af80308297 0xc20a8c49707fd 0x129c01841538946 0x57601483ec82b7) (w 0xc20c7c02907d1 0xa42784193897e 0x66e01484ec832f 0x14820cec49706b9)) (q (w 0xa41f541bf8052 0x7ee101803083b3 0xc2101c4970415 0x81c018420b8982) (w 0x83601482aa840f 0x21d2108c49707f9 0x22340184215892e 0x9160148968844f)))) (q (q (q (w 0xc212ac49713a5 0x266401842638e2e 0x99e014892284cb 0xc2134c0291865) (w 0x114018426f861e 0x9c61e68030808b 0x2e2a143caab0061 0x125c1ad42938052)) (q (w 0xaae01489308543 0xc2158c9910061 0x2b2c01842c39452 0xb4e1aa8030858b) (w 0xc216bcaf10061 0x1e1c01842db97be 0xbc64ad803085cb 0x2fca17ac49717c5))) (q (q (w 0x30ec0184301892e 0xc3e6038030860f 0xc2188ca7b0061 0x12c4018431586d6) (w 0xc9662e8030862f 0xc2197cbd90061 0x125c4d943319046 0xcde4b18030866b)) (q (w 0x86a19dc0290eb5 0x125c4f9421b892e 0x15624b8054867b 0xc2042c0850061) (w 0xa426d43439962 0xafe24b82be86a3 0xc21aac37d0061 0xa42304359993e))))) (q (q (q (q (w 0xd76014844286b7 0x210a1b2c4970fb5 0x23dc0184369892e 0xdbe4d7803086d7) (w 0xc21bcc49710b5 0x26fc018437d93ee 0xe1601484bc8703 0x7fa1c5c88f0061)) (q (w 0x2a9c01841ff8052 0xe963a98030871f 0xc2190c0290641 0xa451b43ab95d2) (w 0xec601488ee875b 0x2fba0ccc4970331 0xa428f43b58052 0x6624b8018877f))) (q (q (w 0xc21e5c0290a21 0x1c7c01842cb8596 0xf4624b8c88879b 0xc21ecc0290a29) (w 0xa432743db8c36 0xf8e275803087c3 0xc21f2c0290c79 0x3ec01843e98e9a)) (q (w 0xfae0148a4c81f7 0xc2024c4970091 0x1e6c01843ed8b02 0xff6329803087f3) (w 0x8d21ffc4970b29 0xa403e42358052 0x100624b840080fb 0xc2202c0291145)))) (q (q (q (w 0xdcc01844078e46 0x103e5e2803086e7 0x227a173c2e70061 0x44c01840298052) (w 0x104e3cb80308227 0xc206ec0dd0061 0x401840eb81d6 0xc64a180308003)) (q (w 0x102a088c4970221 0x1a220dc217047a 0x30441c44298e66 0x10ce26e80688857) (w 0x2d4a21bc4d700d1 0x5aa21ecb150166 0x1c2c0344297852e 0x1944059865e887f))) (q (q (w 0x112648285fa8887 0x112e03a81a31099 0x2b7a226c01900d1 0xc5a228c1a302a2) (w 0x732229c2091752 0x18408c845583c6 0x1c4c569865488b7 0x46422d815715c6)) (q (w 0x19140d08011022e 0x116e08a819100c2 0x18d2230c4d90119 0x2ce32180150166) (w 0x42608a81090cd1 0xed2232cb950ce9 0x136403443b58792 0x122e0998008890f))))))))) (q (q (q (q (q (q (q (q (w 0x195c32c88370c99 0x12561c286508923 0x195224bc38d031d 0xf240c7449b924e) (w 0x48c1c68651093f 0x572250c5ff00c2 0xec24a44a38682 0x4224ac0110942)) (q (w 0x1132243c019090e 0x18403444a189b2 0x12ae01e865e894f 0xee609983b90c8d) (w 0x11060b281e10881 0xaea257c7290bfd 0x16fc2ff828b03d6 0x4cc09881270c8e))) (q (q (w 0x16fa15dc5df0246 0x191c15d85930256 0x65432344b1825a 0x12c42ff82bb026a) (w 0x15c0f08080832b 0x15e03981210612 0x6c02b857b1465 0x191a02bc123005e)) (q (w 0x15c2ff812d0b26 0x30a20a7c14f00af 0x191a15dc28b03d6 0x15c2ef82bb0266) (w 0x6542df4057829e 0x164c2df405780ae 0x17fc093812b0bbe 0x53e23f80688257)))) (q (q (q (w 0x17fc095812d0c8d 0x65626c8a388257 0x1e32054c4d90151 0x15ec42681e1008e) (w 0x16fc0398699005e 0x6c03d8647026a 0x129a023c12b0246 0x2964313407b8ea2)) (q (w 0x1841b386550882 0xa14311865d0ea2 0x4c42df83b9102e 0x177c09986470246) (w 0xaee02b812b008e 0x15c142862300f5 0x4c42df83b9102e 0x4cc323812b0246))) (q (q (w 0x195203dc0470bbe 0x1ec23d880b0756 0x1964326817900ae 0x7ac15e81870576) (w 0x191c09181310b7e 0x1ee02385df0266 0x9d403d8a471265 0x16fc1dc88170cba)) (q (w 0x48c09981310c8e 0x177c09580570cbe 0xa8c0344047808e 0x19645d3862680af) (w 0x4ae23d806880f7 0x154a15dc1450ca9 0xf241c84309828a 0x3fc03443679236))))) (q (q (q (q (w 0x66e259819a8723 0x1852041c0830d19 0x7660ec85b10f96 0x19b21dcc08d0da5) (w 0x2a1a253c115007a 0x4cc4cd44b185e6 0x10a446344b5825e 0x12ee19c815c896f)) (q (w 0x5a25ec4d90021 0x4dc1d4401786ae 0x2e0225fc49500c2 0x1014324845b08ce) (w 0x177c3d780e90912 0x12fc4f3807f0022 0x45422186450512 0x1a424a864b008e))) (q (q (w 0xee00c84bd0076 0x1fe32f80470ae9 0xf0419c8a150cbd 0x63c0ae89050cb2) (w 0x16bc328864d156a 0xee1c680470076 0xf82202cb930a05 0x116e09d81410246)) (q (w 0x116c1c68c2f1711 0xa7c221445b827e 0x110e5c4818e853f 0x6a233c0c50211) (w 0x544283449594ca 0x12fe05784c2897b 0x13060238aa50c99 0x130c25f802501c1)))) (q (q (q (w 0x61c21082df0982 0x5940ef8b89057a 0x136400c830104fe 0x4422d849508ce) (w 0x1b6a012c4bd019a 0x2bc4e786dd115e 0x17ec38a85f88987 0xde413344c98bd2)) (q (w 0x1fc261847f0d7a 0x1fe0088b890992 0x11c32885170cbd 0x2cc180807e84cf) (w 0x3342338495004a 0x334243402588b6 0x5453281b280ff 0x1fc01f829b0e66))) (q (q (w 0x12fa03fc02508b6 0xa6c21084c105be 0x2e2401f8179030e 0x31c066801104a6) (w 0x18a203fc02500fe 0xaf40f681df0e66 0x9401e845b00fe 0x1fe06680110942)) (q (w 0xd5c22d862d00c1 0x1fc0668011157e 0x1c6c2f08025007a 0x1fc08a825f12ae) (w 0x33422d8025007a 0x65413f8670804b 0x6c38d808d0cde 0x6433486650bc2)))))) (q (q (q (q (q (w 0xc9a03fc01309b2 0x6ce1ab83b70652 0x3a14dc019070a 0x1cc03887f70d32) (w 0x318422e808303a2 0x1a0c30a86f50d52 0xa6c1c9879503fa 0x1364046801b004a)) (q (w 0x6cc4574071822a 0x64038868d0726 0x92c12b8115004a 0xe12038c013046e) (w 0xf1c0384083822a 0x32ca038c24b0cbe 0x4c03881b707de 0x246c13f86d680e3))) (q (q (w 0x1c413481b788e2 0x6c00984d90032 0x1cdc12b86bc80e3 0x1ac432686bf0152) (w 0x1c6009824b00e2 0x4bc2f18c090bf5 0x45411b802500e2 0x6bc2fa407180fe)) (q (w 0x2a623f8471002a 0x4c26c801900d2 0x1c403f8257022a 0x2d7422782f484d3) (w 0x1cba14dccb314c2 0x1dc08f800f1136 0xb340e6804b0842 0x5e40c38185026e)))) (q (q (q (w 0xa6c00d828d1966 0x6160bf801b004a 0x178c05482990bf1 0x9400c8269030a) (w 0x1fc08a801309b2 0x95c0c2407f80e2 0x1c6038807f0bd2 0x32cc53081a102a1)) (q (w 0x2a600d807f82fe 0x1f5a0c2c0710bd2 0xefa134c79304d6 0x28ec0a7426b8672) (w 0x136400c807f0bba 0x1c40c280a90bd6 0xb845c44071804a 0x6542fa8905071a))) (q (q (w 0x17b400c82050bf6 0x10d45d240a98bd6 0x81621a8502830b 0x66414dcab50be9) (w 0x81402984f3093a 0x179c2f4812f030a 0xcf453185a88333 0x22640a8844f0502)) (q (w 0x52e17a814b05b2 0x14cc0a584310535 0x6645c4818f0782 0x4bc2f480a90bce) (w 0x110a0a5c071004a 0x63a0ccc3c9025e 0x17641e48199030a 0x17b4054814b0512))))) (q (q (q (q (w 0x1c4012812f0bd2 0x9fc0a8841e8153 0x61607882a08297 0x1b8c0b8872d02a1) (w 0x46440d419980ee 0x6c0d0872d0392 0x2dc139809702ca 0x68459a858301de)) (q (w 0x6140cc84bd0036 0x1dfa0ccc01b0636 0x66405442059152 0x21ac090419980e2) (w 0xa6e27c8ade8503 0x1ac2150c4cf0775 0xdc00d81b7836e 0x19440cc86690032))) (q (q (w 0x31c038801b0636 0x183c13f8610806f 0xbd6303847708e2 0x1994238814b0ce1) (w 0x4c1ab82f51342 0xc6c587801900d2 0x136401280710036 0x31c0cc8013006e)) (q (w 0x28e415742f5826e 0xa02157c7e7001e 0x55c0b882af01ce 0x2c3c00c81cf0d32) (w 0x94038801b0636 0x31c0cc801309b2 0x1040ce42af85ea 0x10605b80a50146)))) (q (q (q (w 0x1d40e2858315bd 0x104540819d80ee 0xbd400984d9161e 0x66400d831b0406) (w 0x10601280c700e2 0x106020811d055d 0xa6a101c84d0035 0x6c1248203038a)) (q (w 0x31c0cc8013006e 0x29440d41c585ea 0x80e00d811f033a 0x39c3b687250efd) (w 0x1a640ab81710502 0x7140208203039e 0x6c18d8b0f03fa 0x4c26c802500e2))) (q (q (w 0x10617a80c70332 0xbd40e2c2031099 0x12bc06380710036 0xc6c01280410c8e) (w 0x74406380710036 0x119424b82e08083 0x133c23883b50ce2 0x2c3c00c80690c02)) (q (w 0x4d4332835709b2 0x714101c6610b82 0x6c18d80130082 0x31c0cc802500e2) (w 0x3a020c2f5006e 0x33a0e2c7e108a2 0x3e629a80f9005a 0x19dc07c844f1281))))))) (q (q (q (q (q (q (w 0x6ac0e083c1078e 0x48406d83bb0006 0x80c34c81c50176 0x1c418d80250032) (w 0x664009803706ae 0x70c0e082f5018e 0xea07cc01b0082 0x2ce40e241ab9026)) (q (w 0x36c0d580d3012a 0x1c418d80190242 0x70c0e0818d018e 0x2ec0e241ab8036) (w 0x70407c81ab016e 0x10617a801b0082 0x2dc05d81650389 0x62406b40b78036))) (q (q (w 0x31c038850305ea 0x2941c9846481f3 0x6240dc891f001e 0xbd402080d301ae) (w 0xd5c038801b0812 0x31c0cc8013006e 0x35a07cc0b701f2 0x734020813d0056)) (q (w 0x1c400d807702e2 0x204c3c041ab818e 0x2540798a330383 0x238406980db009e) (w 0x6c00c813d00e6 0x15a41f04095831a 0x6e400780a501e7 0x34c06b891f0312)))) (q (q (q (w 0x102417a804101f2 0x31c01280710036 0x6ac04a80b70356 0x1c400d831b0332) (w 0xa8204ac0b7018e 0x13c0e080e51026 0x6341ab801901b6 0x33c0c48420809f)) (q (w 0x4dc34c80a5038e 0x1cc47040f98036 0xec02780f30357 0x4c01b8095071a) (w 0x31c0cc80710636 0x6e600d80b7004a 0x6e448f80f90b05 0x10409081c715c2))) (q (q (w 0x226c02781ab05ea 0x2dc01b81990026 0x6c18d80950076 0x10201bc0c700e2) (w 0x5c40e6804f83c2 0xde00d803700ee 0x6c01b804f0395 0x1cc0208a60809f)) (q (w 0xde00d8037009e 0x8ec305827b11ad 0x10632886810bda 0x26842ec8a670759) (w 0x443fe804106ae 0x1d2446282148083 0x13e5c4842d1182 0x19942e083410641))))) (q (q (q (q (w 0x443fe8b0f0082 0x2563fe83e08083 0x4402080a9072a 0x432020c037004a) (w 0x27ec5c440a982ea 0x4240d78670816f 0x1e443c283ff0342 0x2dc04a40f9822a)) (q (w 0x1060208025006e 0x7fa03fc07f0f21 0x8d43ae86cd006a 0x18cc23f806503aa) (w 0x172435780e900fe 0xdc3fe85eb0026 0xd601280a90082 0x17a42e382350d79))) (q (q (w 0x2a400c806908fe 0x1964fd825109b2 0xa24121884b0e1d 0x28ec05986410376) (w 0x2a401b80f90eb2 0x52c00a407f804a 0xdc3fe848100fe 0x215c0ae407f804a)) (q (w 0xdc3fe807f012b 0x1944fd84d9004a 0x9401b8035016e 0x45c29640358082) (w 0x10658780c50232 0x13c5cb8a390add 0x16e2027c01109b2 0x2f342df40658946)))) (q (q (q (w 0x4403284a30b96 0x19341ab897a80cb 0x13c03286b10bd2 0x136401b87fd0032) (w 0x9401a80410022 0x175414c85c280cb 0xce442b83411182 0x1fe3fe847f02ba)) (q (w 0x1ac432680df139d 0x231c3d7804f00fe 0xd400884d900ca 0xd601280370032) (w 0x13e19c88c110ad 0xe3401287fd02b9 0xdc01a83a9009e 0x10042b98016806b))) (q (q (w 0xd1c1a283c3057e 0x13640ae818f0682 0x1d241608254802f 0xf042c3833318ca) (w 0x13e23f8867031e 0x171c2cb832d03fd 0x5744e78017015a 0x13e0548409009e)) (q (w 0x1ac42f6807d0b95 0x13e3fe80a9009e 0x19443408b710bd9 0x16e431685be80cb) (w 0x13c0328357002e 0x1aba00bc7fd0812 0x19fc2f585c900fa 0xb82027c025006e)))))) (q (q (q (q (q (w 0x5c1c68b8902fe 0xdc0d881f3009e 0x5e01a81d1004a 0x15bc0ca89fb0021) (w 0xe345c48b9703c6 0x5401a80370032 0x1ff404a404f802e 0x13e0278025006e)) (q (w 0x13a03fc3410759 0xd400b801503c6 0x68454d8a10802f 0x18cc0b783ff07ea) (w 0x5c12880110026 0x5fc550404f804a 0xffc0b783f50fc2 0x1fc2de4035806a))) (q (q (w 0xdc3fe80351476 0x9400b82510322 0x5444a04035809e 0x46408b834915c6) (w 0xd44638b0f00c2 0x9400b829704a2 0x12da01ac441002f 0x136401280350f5e)) (q (w 0x572027c0190022 0x1941ca81d1011e 0x42032c011121a 0x440578065182a) (w 0x17840558b8c80cb 0x19403881990bda 0x4426c80370032 0x99a032c04f004a)))) (q (q (q (w 0x1942ef803b118a 0xee0088037009e 0x191c32e847f0531 0x11fc0f7404f8c9a) (w 0x6402780af0942 0x1ebc463801109b2 0x11fc041404f9712 0x17a4032c5ed0bc2)) (q (w 0xd446380110332 0xec0278037004a 0xee01b8025006a 0x86c00c870500d1) (w 0xde412180e2809f 0x13c226847f0d7a 0x53c357404f8436 0x13e00c821b009e))) (q (q (w 0x1b243e4833914d5 0x1c613b8ab502ba 0x1024038838d13f5 0xec054804f0d5e) (w 0xe741b24071802e 0x2a4027817f02ee 0xaca03fc0170076 0x6403f8429049a)) (q (w 0x2a4027807109b2 0x5e01d8037002e 0x6642f480650bd5 0xd401b8015002e) (w 0x13e3958634802f 0x2fa465987630e41 0x94431a8357009e 0x5c1a589350a8e))))) (q (q (q (q (w 0x9401b803b006a 0xc143f340178032 0x3bc3d58bc90b6a 0x2202012c3d101b6) (w 0x274176835f06e2 0x4ec5ae82bc806b 0x74413a8382806f 0xee11e8b63052a)) (q (w 0x1062027c4250335 0x9c40224065828a 0x1fe16388d280e3 0x1032041c16508a9) (w 0xf1c19f408f9022 0x5740c7892d0b0e 0x27610f8670812b 0x2ae0d28167001d))) (q (q (w 0x2de1c68ab50d61 0x2ac53b40df87d2 0x8c43d583f304ca 0xf4c1b9824d05ca) (w 0x29e34d80a70702 0x9d427188210da9 0x77c5e0811915de 0x2c5459184670276)) (q (w 0x1a436e8109014e 0x2ae06f86b108e2 0x5a44e28153045d 0x2af41f3824d1296) (w 0xb941ac80a681bf 0x29e06f80ab01fe 0x5e40be80b70a05 0x3e621a83aa816f)))) (q (q (q (w 0x11140f580510b95 0xbfc0c581d10526 0x2cc00d88ed0bda 0x19441c686d30d82) (w 0x172c13a83ea80a3 0x77c0f0826d0d02 0x6842a981c902a6 0x13f4105848100a2)) (q (w 0x3fc2a180a7061e 0x2ac07580b701f2 0x25e4328405181be 0x17b457a8015021b) (w 0x94c12682570d02 0x52c02885028297 0x2ac2a180ff01d6 0x23c00a405181be))) (q (q (w 0x13cc14383ef0da6 0x3e40a580a70a82 0x60c3d684250a86 0x3fc07580b700a2) (w 0x182a047c0df0156 0x1a042e581470116 0x17b41ca810d07ba 0x1b7400a86c10036)) (q (w 0x60c3d6808f07d2 0x2dc0a580a700a2 0x2ac2a180ff01d6 0x8ec400405181be) (w 0x17b412886511022 0x74416b889c8117 0x93418786dd043a 0x10e406f86c10116)))))))) (q (q (q (q (q (q (w 0x14436b84ad0d02 0x251a045c6350d36 0x23e21c8145093a 0x1a2045c01b0115) (w 0x572053c08f01d6 0x11e405340ab8b4e 0x944045808f0daa 0x1b5c25680df0c6a)) (q (w 0x2aa045c69b00a2 0x123c19c831d0efa 0x10e404581e3020a 0x1b0434d80510dae) (w 0xc0c1d0844680a3 0x1a6c256890d120e 0x20418f834e8117 0x241c03981e1005e))) (q (q (w 0x48c12b8a6517ca 0x1cc043408b8116 0x22c48381e1005e 0x1440918b2d121a) (w 0x7ac09885ca8117 0x17b44868253057a 0x144091808b0036 0x1bf407f8a3880a3)) (q (w 0xd8c39f82850d7e 0x9dc02384e10e66 0x48c066825f002a 0xae45968183061e) (w 0x94c64582bd03d6 0x84a045c12300a2 0x1c6402380a30cd6 0x15641b783cd029a)))) (q (q (q (w 0x23e18682770246 0xac402380ff0489 0x23c04b810115fe 0x4bc25a827707ae) (w 0x47408f8089071a 0x21c037806b001e 0xbe4091857f0066 0x1fe439982510ffa)) (q (w 0xac2044c08b11da 0x11c12280ff0512 0x1ccc044830f049a 0xbf425a827704a2) (w 0x1ac007811d0ff2 0x15fc019808700de 0x1ff447682f90246 0x4cc31540338116))) (q (q (w 0x23b416880328113 0xce045812f0112 0x3fc28589a90d1d 0x4cc3ef80b500d2) (w 0x144019837506ee 0x4bc0448251096a 0x10bc16940338116 0xf1c34283e5086a)) (q (w 0x1a3c1ca8001098a 0x9dc0ba867d0f8a 0xfa4245812f0ffa 0x4bc04480510066) (w 0x122c17b40338116 0x11c15180af0712 0x7416884b11542 0x15fc10583d711da))))) (q (q (q (q (w 0x140c5d284fd061e 0xcc0bb817f0306 0x9dc25a87fd025e 0x82c1d3401d8116) (w 0x5e404384fd17ca 0x1cc5c981cd02f6 0x22c09187fd03c2 0x25140e64033803a)) (q (w 0x1ff40f080731726 0x76045801d0066 0x24c00d880d0399 0x6240c180d901ae) (w 0x48c47987a30a06 0x2e7a019c01d04ae 0xd3c166836b009a 0x204187831f13ce))) (q (q (w 0x1cc5c98ab9010e 0x6c1d18257005e 0x20600e80330246 0x21e33d81350b89) (w 0x48c406811f09cd 0x68c22940898036 0x1a640b180ed001e 0x41a045c1cd109a)) (q (w 0x23e14785590646 0xc3c04787ad0001 0x224052818902f6 0x1614045880d023a) (w 0x2042b4808705ba 0x6c59683a304ae 0x7401983a10246 0x24e05e85648103)))) (q (q (q (w 0x112c17482a5001d 0xc3c34c8001064a 0x60c2b480870112 0x2040bb81e10302) (w 0xcc1d1801b165a 0x6091801d04ae 0xe421d811d080d 0xe8c17482a50722)) (q (w 0x1c2c281843d0546 0x6040c1809307ea 0x95c0bb81e303be 0x3a00ec01b064a) (w 0x68403b811d00da 0x1b601c84e30067 0x2cda040c70b0721 0xbc039813d0116))) (q (q (w 0x47c08c80d6805f 0x1e8c28181cd0312 0x1da4040408784ae 0x112c151806d06d6) (w 0x200c1928257087a 0xa3200ec01b003a 0x3c0678531014a 0xa9408f811908c6)) (q (w 0xba44f3880300da 0x6240c1817d1726 0x64c18783a3074a 0xc94225801d07d2) (w 0x7612b801b1722 0xc3c1d083fb0089 0x11612b83e90326 0xe345cf80010129)))))) (q (q (q (q (w 0x6c00e8045010e 0x140c1c68094810f 0x11404381e30306 0x6c12b8001003a) (w 0x83c3b98734803b 0xb541d3404584f2 0x7b450987f9095a 0xd3409d83e0810f)) (q (w 0x241402286be8113 0x22442b8508808b 0x415e834d0276 0x22600e808704a6) (w 0x1c4414f804500d1 0x3e45d282a30362 0x2240bb818303d6 0x44129800100a2))) (q (q (w 0x11600e8087019a 0xa2c1c6834d07c1 0x1141f4819300a6 0x11600e82530002) (w 0x18a4297844f0391 0xd642098b6113ba 0x14e129819306aa 0x2cc5e08a1f1659)) (q (w 0x2c04022801d00a6 0x11402980b3165a 0x9140144045803a 0x3ac0088001164a) (w 0x7404387fb1456 0x334059829f008a 0x54c0e980568053 0xadc622818309fa)))) (q (q (w 0x1fec14f8029050a 0x21c12980cd0166 0xa602280eb003a 0x59402e82a306b5) (w 0x2e4c0e68c47174a 0xa1459281170232 0xa40ef8b2d1782 0x740438253019a)) (q (w 0x15a014c04501d6 0x3342c48b79073e 0x1962029c109010e 0x138461785bf18e6) (w 0x14c3fd80690546 0x42404380cd0022 0xa7 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,16711041057),(4,83567246057496),(5,136355214286967),(8,1491030),(9,1523798),(10,11677450286),(11,1892467),(12,1007731),(13,1425561),(14,16711360626),(15,1116995523670302840),(16,8892371089952704159910),(17,9335137974922652164248),(18,70729060227873191630889047),(19,109413756493959),(20,1135044008248565874),(23,480375747861562140291232776306),(24,131956629979247),(25,71031550081329410503426162),(26,16711835799),(27,8633945523490546639005),(28,129205704024239),(29,626470506329548886443423096864),(30,16980123835),(31,15704383550),(32,8523260553249638703167),(33,1116992771334193214),(34,136904969822322),(35,12214255649),(36,63779392569394),(37,96768768655499),(38,129207784399023),(39,1103510009931546680),(40,16711041114),(41,5111783784989066794632968934473760),(42,15436013683),(43,1035927978041524286),(44,15503646873),(45,128655746359360),(46,56523739179593322934091839),(48,100066296062006),(50,1058472918575865970),(51,9150639008438073278528),(52,67078129041470),(54,8670811984542575968370),(56,134155586969714),(60,16643973198),(61,72542264575382653808066592),(62,355820107844493329),(63,15503999171),(64,9187559539074246033470),(65,132506654728334),(66,1099002566376079474),(67,136905372475544),(69,480375747861562142490792935538),(70,531483586009358398),(71,623983744332474390100988608660),(72,4612235521361185693788),(76,1117021358502363198),(77,15704973435),(78,1080964527627829306),(84,15503646784),(88,50032745603101),(89,16912859182),(90,12885876800),(95,824242854582894678),(98,102816552321087),(100,1040432131183337642),(101,1116998272918601785),(102,1581239),(104,7859263322892843270280),(106,60755865068537200627622038),(110,1058472917770231922),(112,8855256894083166822423),(113,545000433883209784),(117,136904902140018),(118,7158178969948368552070),(121,105563586429016),(122,68725584298016),(123,1139547609016713330),(124,1121525515335024754),(125,8633923006042635354226),(126,105563586011200),(127,16711630971),(129,139104396075234),(132,16912957503),(133,138550948839487),(135,16174817433),(136,623996737665291319379556417592),(137,9335174026261203189874),(138,516155),(141,106115422748829),(148,8486367060702696194111),(149,549504032638099518),(151,105563317084184),(156,842273747377414207),(161,134155586650226),(162,129208120270962),(164,102264782938136),(169,134705409581170),(170,4243233078744013488178),(172,136355146326136),(173,124808731189362),(174,5906235424),(175,1139547061341741273),(181,12885426239),(186,12281446447),(194,842273197621600371),(199,6174736416),(200,639039),(201,139104933027954),(203,545000433077911608),(206,1040428832446890127),(211,4464643547224429158422),(212,15704932475),(213,788214607454060689),(215,1139543209359646895),(217,2535603292586757341266633493766223),(218,5132046387854874449930519222960198),(219,127005337968730),(222,35667554893689309088047126),(223,563017031416119356),(236,1116978475333976096),(237,127008761127095),(238,139100771729565),(251,12282355865),(252,4058639516323945988113),(253,102816619585650),(258,7084252366119948566561),(259,102816350888050),(261,136905641074802),(262,292768064666533920),(264,15436898419),(267,102266796204086),(268,3800425643784360353817),(269,16643973235),(274,138550679928951),(275,842273746773524594),(284,9335137998562622144688),(288,1085473625417834649),(291,8486033761890248351766),(296,12885418031),(301,549504033107746875),(302,102266796621887),(303,100067236380735),(304,100067236323391),(305,1058473471284658290),(306,101167351881842),(308,69822365989283351690920078),(309,1135022015263727648),(311,8670915580528077717550),(312,124259378307186),(315,704545),(319,132506923622575),(321,475425499119963077404219588671),(323,136905574072434),(328,1085473625417687185),(331,12885418039),(332,4501550554418610970686),(334,76166901946222505878020175),(335,138550679429167),(337,15436529783),(338,7305698874393506152583),(339,16912957563),(340,1053944579668443311),(341,63229100089406),(342,15705071739),(346,12483256398),(349,8670992131822111735862),(352,1121528814205829329),(353,9298276030114566692978),(354,1135043460707270770),(357,6899906522572792053874),(359,626470506366937841476809498769),(365,842274297670066290),(370,842274297670320242),(371,1058472917166243954),(372,15436677319),(373,6899906538516784439359),(375,1085474175173714095),(376,138555109695602),(379,126456722677824),(381,1116994972370542650),(387,1098993770350174322),(388,76171182131349937167130738),(389,1085494516138827951),(391,1139547610493157490),(392,8338874179505261527154),(393,106114617417881),(394,1139547609687883890),(395,124256760512626),(396,1085473625686122641),(397,1040432681274695833),(402,1121525515335098482),(405,3800470679781707800623),(407,6899911046513921441906),(408,9298181398442399359055),(409,139104396075216),(410,8486285963469381099566),(411,1080988716816547951),(413,9298275991628773253152),(417,1058472918307094642),(421,864786796168028223),(424,594280738954456769969970430070),(426,9335174021861411586162),(428,1139547607271792754),(430,309520677413186298173245317202),(431,14228807826),(432,132506654998704),(434,1040433780853497971),(435,128653330341981),(436,837770698043023475),(437,107214867447922),(441,124257364795506),(444,1135043453391888462),(446,139104932470898),(447,770174366729855055),(449,1139543212648005808),(450,517974436394754110),(453,842273747041992818),(455,1139547610090733682),(460,85772108152865),(461,1085496716571312273),(462,1121499123901980838),(466,16376160370),(469,1058473471284396146),(470,47834124779545),(472,581890458266250487958012887072),(473,138548666663001),(476,8486033757493141299262),(478,106115221397649),(479,1134990674820202528),(482,9335137998014409965762),(485,1134992878205534240),(486,102816619348082),(487,71031291808897980530016319),(488,15704481907),(490,1035911484024758359),(492,1134992877668728864),(493,1040440378124591218),(495,136905574195408),(497,76471716269595242729095282),(500,139104932790386),(502,1058448729051619442),(505,15705358563),(506,129204361674891),(507,12282175623),(508,1058472918307430514),(509,136904903041251),(510,8671010165468115255410),(513,463918595677020185),(514,1121515066820518030),(517,12483256440),(519,100616455217266),(520,481935193411149850),(522,16643973210),(523,129207784259722),(525,837769594503962681),(526,127008761127078),(527,132506655146159),(533,12550856851),(537,549499634591653950),(539,549502383840616510),(541,129205167054990),(542,138551351492671),(543,1080990362594361406),(544,15503581329),(546,1135012665119735840),(548,9297843610326659235864),(549,15772016779),(550,64878904459326),(555,508942496047685664),(560,4243233072146943696958),(565,12282355847),(570,15705358447),(577,37783433377478933802876977),(578,302093037066671931799896522784),(580,139100771664029),(581,10201079841),(582,1121528814205796553),(584,8855491097755055079478),(589,569507428439228404984684601398),(591,50033684906013),(594,463919145969770518),(595,1139537162514776127),(596,4464575984432314523670),(597,869297544634531894),(600,127008157278374),(604,292768064666468384),(605,14026473504),(608,131953609867318),(610,463919145969901590),(611,4464643552723061112888),(613,131953878589552),(623,1135039612953878704),(637,12550791307),(651,562999987039109145),(657,563013731203162171),(678,563016478237351961),(682,9298194941127722131495),(684,623988277804297944960393756820),(686,9150422813657874776121),(689,4464621029226359283768),(691,127008761110705),(692,105563586428961),(694,9150665990447110414368),(695,131951596798041),(696,128653061865561),(699,1117024657037000736),(701,11745239175),(702,16913350779),(703,14564303000),(705,124804368777350),(706,1121502972125511855),(707,16912195662),(709,720660613043462279),(710,102264782659642),(711,119305400967200),(712,139101174235293),(715,517963990832963654),(716,136905372664016),(717,1035908187906162790),(719,1080944184179867760),(723,83568924237911),(724,8523269561548874596490),(726,7158165463547801387146),(730,1053922586415644778),(766,1040455771086053542),(770,106114684608672),(779,136354877866095),(780,562080092648846046909522927698),(783,1121524412534620214),(786,100615448510488),(790,47834259185689),(795,626472924366164548418442690754),(819,136351924822074),(840,1597526),(844,86321931640974),(848,481939042305957930),(849,1116981226327212048),(850,106113677271068),(857,56219330774669348005593143),(865,138548666654744),(872,109407245885465),(881,127008761045127),(888,16108044399),(899,7158129430352131932298),(900,128655075270710),(901,16108011631),(909,12416393279),(912,12282380438),(921,16107036719),(927,563014831990071358),(929,15704998011),(931,15436030071),(933,16644882551),(935,136351656632407),(936,16644489335),(939,562985691509030944),(940,102266258858047),(946,1040455771018674311),(950,1116979029653635192),(951,80273610948694),(952,1139544862251368636),(954,1035913683047768091),(956,70730536107031019956355210),(957,80273610948698),(958,1121528812058198169),(964,7158178974346951868550),(966,819735405792378934),(968,1040432681274704047),(969,1040432131183337622),(970,136351656386614),(972,1053944579198673062),(976,136351925067834),(977,136903694680231),(979,138553901154415),(981,102814740168794),(983,105565331505215),(986,1134975283402309664),(987,126452226637917),(993,126456320450662),(994,7084369463005371957271),(997,136347495669789),(999,132506654916783),(1007,105564794118208),(1009,783706608773414958),(1010,15435948118),(1011,80273610948686),(1013,9298280541961001042065),(1016,132503433502859),(1018,102816686727315),(1022,105563317993505),(1023,102816619479187),(1024,35666521691354353029660697),(1025,12953452697),(1029,1135039612953501872),(1033,4501523500381562552346),(1039,106664910053514),(1044,54103895071279337860964374),(1046,571996609764109536384279568406),(1047,1080969475363045439),(1048,1116992773347090489),(1050,9298028310144627376284),(1056,1139543212648317098),(1060,837749804301860987),(1062,11745443982),(1066,105565599522880),(1067,16107307089),(1074,1116995522328051832),(1075,15704383535),(1083,9297996732713990045728),(1084,7084333430913241235519),(1087,132503433502890),(1088,16712106200),(1090,684627416971264024),(1092,126456320352314),(1097,139104060383445),(1099,15435948079),(1101,14564253830),(1106,553993337540182041),(1109,9298275971834007191584),(1123,105565331505198),(1124,544997684231471129),(1131,292768064666533913),(1139,680108420825276486),(1140,4464643538427195088921),(1153,105562780581921),(1154,68725584363552),(1156,1053921484755968033),(1157,702645110793838625),(1158,105563317551137),(1160,1053947876122378273),(1162,571996609764109536384212213782),(1164,128655746261056),(1165,15704383578),(1168,126456723005504),(1170,15435948122),(1171,4243215057748501389391),(1172,136905372663991),(1173,562985691509047338),(1174,16106864721),(1184,127008761045158),(1188,136904701427887),(1194,47833453879321),(1195,106115221545120),(1205,132506990731457),(1219,896281202939060246),(1220,544971293200973849),(1222,1053967119858139311),(1223,124806851911818),(1227,623994322433377999307495825440),(1234,824254399454986286),(1236,1139544860908806301),(1244,4538191809097368862745),(1245,8855301946574799224879),(1252,9335151511563212128460),(1255,517963990832963606),(1258,8633913992245169733770),(1259,8855473083357954695207),(1262,1121530462466408600),(1276,842273746773524627),(1277,136904701575351),(1281,136355146301551),(1283,138554169589871),(1287,136904835448943),(1308,549504033309188158),(1309,864786796167815192),(1312,563016479981961241),(1316,129205167079563),(1321,3984978655114472939567),(1324,549504033309048879),(1325,1085463728604979342),(1327,127558852821167),(1330,106114617442457),(1340,873796744135131270),(1342,35667554925223303646330918),(1343,1040432681274695830),(1346,8670987639222433071242),(1357,100615448510550),(1360,873799495061913738),(1362,8855256858896579870752),(1367,138544371318816),(1370,62128313196576),(1372,100617059180686),(1374,12214788186),(1376,102816149790859),(1384,4464643538427194843158),(1391,127008760971398),(1397,101716570980494),(1401,12416573610),(1402,129205167136943),(1403,58639802162356030840946826),(1405,100617059221646),(1411,106115221553295),(1413,4169459600052776476686),(1415,105565600006207),(1417,1139543212648366256),(1420,409875948830457885),(1426,16912711773),(1434,1058470169796796554),(1440,1035933479626129471),(1442,842261101517365390),(1445,4353954082180255375410),(1453,864791193677455376),(1454,128655344214191),(1468,136904701657263),(1474,74959009283906837427200087),(1476,16644243545),(1481,15637799054),(1483,10201276494),(1486,106114617385023),(1491,508942495779250208),(1493,596758433233301061579059953696),(1503,1135033558256771143),(1523,1040432681274720431),(1526,127006546452650),(1533,83570467921944),(1534,100617059246230),(1544,139104932995265),(1552,702641815480746077),(1573,788217906056077447),(1577,7449788463),(1595,14027382918),(1599,15704383574),(1609,9297978718315480530976),(1616,9150639005139001606187),(1625,15503999161)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2076594 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x14c0f583bd1069 0x94c00e80010052 0x2722014c04501d6 0xfa40c9857f13ba) (w 0x94c04380450052 0xfec1874029803a 0x12ec1ef404586aa 0x12c41d383750c6e)) (q (w 0xfa42bf838d0002 0x1140bc8193074a 0x9c41c74045803a 0x14c02283f280a7) (w 0x3f4452404587d2 0x3fc4d4820d0bc6 0xa8c3d7833700d2 0x8dc1268af30022))) (q (q (w 0xff41e280290002 0x742bf8193074a 0x14c0228893089e 0xfa41ba831504ea) (w 0x17d44dc861e8113 0x2ad44dd409388ae 0x3fc0fd80930d12 0x9d41c680290002)) (q (w 0xc3c07b8375062a 0x2241ac81c904de 0x742bf83c506fa 0x224c2278193074a) (w 0xfa41b6804500a6 0x94402b409385b2 0x1ba426286b880af 0x5d400980ad08ae)))) (q (q (q (w 0x24c02b83070466 0xd640e4826f066e 0xc5422782750112 0xb641ba836d1126) (w 0x14c1c680290002 0x1141e283fd06fa 0x64c1d2801d0afe 0x384111405387d2)) (q (w 0x3da02bc9d70cb2 0xe1c110835303ea 0x15c5d387c50c8e 0x15e151801104a2) (w 0x2bd407f8b0f087d 0x9341518057118e 0xe9c17e830f046e 0x1141e283fd00a6))) (q (q (w 0x64c1c6857f074a 0xa400e800107d2 0x14e1518080808b 0xcdc034850b132d) (w 0x1440298af50166 0xa4022843d0002 0xe941fe82a3050e 0x14e00e857f09ee)) (q (w 0x1b0c2aa88010cbd 0x225c03440578a16 0x113c0e480b300ae 0xff41518053091e) (w 0x742bf8051050e 0xa4022843d0022 0x5fc0bc8187046e 0x1a2029c4f7074a))))) (q (q (q (q (w 0x13842484057807e 0xfcc21082df00ae 0x14402980eb1016 0xa4022843d0022) (w 0x1c40bf8179030e 0xe34649405389ee 0x144000858e80af 0x252452c80b280e3)) (q (w 0xbe424682f30dfa 0x3ac234820b074e 0x15fc21a83fd09fa 0x1c4356801109c2) (w 0xa421e805300ae 0x144000801d008a 0x1bbc26286be80a7 0x1c42fd80af00a6))) (q (q (w 0x4028801100ae 0x14e1c68045003a 0xbbc2eb807d0165 0x1afc55a86fd0fd6) (w 0x14c126838d0002 0x1a3c00e85fb0d5a 0xfca029c0450052 0xdcc0fd832f1492)) (q (w 0x163c029405784ca 0x1ab2029c0510002 0x1632038c5e70a2e 0x24142b781d70eae) (w 0x96a03ec0b302ea 0x1f4377867709ba 0x16140598a0f02ea 0xb9407f801300e2)))) (q (q (q (w 0x24a428187a30306 0x4028824d13f6 0x1c60298045003a 0x11b437783250ded) (w 0x296403488c708de 0x166418e82c080fb 0x89403e86fc8103 0x226482807d81fe)) (q (w 0x138425c84830e7d 0xe542f185df04fa 0x22400883c70b1a 0x19c2044c07d01fe) (w 0x1f404486890a46 0x3d41d9815c80fb 0x12cc03e85990672 0x3e45df407d9102))) (q (q (w 0x140c234817912aa 0x220410584390102 0x2263da86fc8103 0x20632f80110102) (w 0x20404482c10b31 0x17ec1d988810416 0x74022805300e2 0x145c00840818002)) (q (w 0x17c418488c68113 0x1cfc2fa846f08e6 0x17d427080910be6 0x220425980890bbe) (w 0x2261e3850b0022 0x44044826b0b31 0x14c038843d00fa 0x400e8029008a)))))) (q (q (q (q (q (w 0xb12000c0510102 0x255200ec7031052 0x400e4029977e 0x1b3c05780190a7e) (w 0x51401486ce803b 0x150c00e80190afa 0xeac0278142803b 0x7d40ab81a9028a)) (q (w 0xa626a82210446 0x454066809d105d 0x13e560806c808b 0x129a029c71b0481) (w 0x25540d382df0f9e 0x6442a38011015e 0x14c33a86450bc2 0x42406681151822))) (q (q (w 0xcec029808680db 0x4ec0a08123007a 0x3340368011018a 0x14c14f80b280a7) (w 0x97c1308023019a 0x8e066805304ba 0x200c2f083950431 0x4543228011094e)) (q (w 0x5c0ef80cd007a 0x14e066803d04ba 0x1b60668b9d04b9 0x50442b858d02b9) (w 0x42a038c0230246 0xefa03ec053019a 0x48c0a0813f10ae 0x44029807d018a)))) (q (q (q (w 0xf2a029c023019a 0xf409d813f0246 0x3140a0802310ae 0x4540384023819a) (w 0xbec25240718046 0x334011810a80fb 0x8c03680708103 0x21e0a28cb280e3)) (q (w 0x178432282190021 0x33403681150b1a 0x21c5ae406d8046 0x255c029806d094e) (w 0x8c12e808100e2 0xd5c2084023819a 0x19d42ae84c680a7 0x8c0b58547022a))) (q (q (w 0xbec4c3842080db 0xc6c0c180ad0026 0x151c5ae82a914fe 0x1d6414b864502c2) (w 0x1c608a802302d6 0x4c040c3570cd1 0xfd455081db028a 0x1d640b0866300e2)) (q (w 0xa5c08a864502d6 0x54c28040898046 0xda45f380271136 0x2de412684351292) (w 0xa5c08a86450112 0x9e011816b0eb2 0x2a841fa81130211 0x584331824d06d2))))) (q (q (q (q (w 0x5ac3ac82970c8a 0x4a044c1150046 0x8cc05680bd00fa 0x1d6414b864502c2) (w 0x1f608a802302d6 0x112048c1150cda 0x454040409380da 0x1fc438340818026)) (q (w 0x45432281610cc6 0x8c0b58759052e 0x2042078093012b 0x244125817f05f6) (w 0x584013866d0112 0x1d6414b81150c8a 0xd42013c02302d6 0x151c2a1840f0756))) (q (q (w 0x1dc0258b5d030e 0x19140b0817f039a 0x5ac3ac8297022a 0x186456f40818046) (w 0x20440f806d0cda 0xbec0e6804b00ee 0x150c126824b02fe 0x1d640b086630a8e)) (q (w 0x454322804502d6 0x1402036c023052e 0x54c21080711136 0x30c2b3818307f2) (w 0x29fc5f3879106ca 0xa5c08a864502c2 0x1c6011816b0eb2 0x1c4336808900f9)))) (q (q (q (w 0x9e013811500da 0x19140b5875905de 0x8c08a8663052e 0x2060d7810880e3) (w 0x5ac3ac802700e2 0x20411640278046 0x78c04a881f0142 0x19140b086630fe2)) (q (w 0x5ac3ac8297022a 0x1f2038c0270046 0x9c1a9807100da 0x1f401a823280fb) (w 0x5ac3ac81610cda 0x8c14b81150c8a 0x9c1a9807100da 0xd940ad85fc806b))) (q (q (w 0x1c4036803517ce 0x1d640b0802706a6 0x5ac14b81150c8a 0x5a417240278046) (w 0x16f201ac027002e 0x1524031806b1616 0x18e01182510322 0x48c00d834b1569)) (q (w 0x210402280630242 0xd5c0aa863b034a 0x18e431982e30c6a 0x3c4108819104a2) (w 0x1c840fa8023004e 0x8c12880b3006a 0x292453e863a80c7 0x15242a380630456))))))) (q (q (q (q (q (q (w 0x18e431982e3004e 0x64401a802304a2 0x59c43c406382ae 0x28ea031c02300c6) (w 0x190405680bd15a2 0x151c031839d0466 0x18e431982e3004e 0x64401a802304a2)) (q (w 0x1f8c078812880c7 0x9c011825105b6 0x9c2158063006a 0x5541ab869a80c7) (w 0xe40fa81fb0b6a 0x8c400386970d3a 0x1fd401a813915ee 0x18a003c02700c6))) (q (q (w 0x12a42cd406d82c2 0x3c44328a9b0c4a 0x30c05687f5006a 0x1b4013839d000e) (w 0x2e144e7869a806b 0x2b43fa8a791536 0xe7400380bd0186 0x1b4117802705ca)) (q (w 0x18c013803505d6 0x1eac0de8372800f 0x151c05680c3131e 0xd601380f10322) (w 0x9601380f10049 0x165c003871b0ae1 0x2cd417180db00a6 0x9c07884090422)))) (q (q (q (w 0x1c6c2d340538322 0x296c2e54063800e 0x5740c88341125a 0x242c031816d00ee) (w 0x84459a802500a6 0x3c4003871b02d6 0x1024011802701d2 0x940fd8282804b)) (q (w 0x960138023006a 0x1c01ac179044d 0x1c6c1a54053804e 0x18e4938023000e) (w 0x944d2863500a6 0x9c07882510322 0x5c31c40258046 0x14e012802304a2))) (q (q (w 0x1b4c30681251631 0x30c03b82690be2 0x3a4003871b02d6 0x166a036c023004e) (w 0x9c07780f1002e 0x1b413483d480e3 0x14c03880c300ee 0x94003871b004e)) (q (w 0xa0c0b9863880a7 0xdcc2c1898f044e 0x944012805303f6 0x8c01380ef01e2) (w 0x6441bf81ce804b 0x89c36386c507e2 0x1dc0b683cf04d2 0x18cc3b78a9b0d82))))) (q (q (q (q (w 0x94407880ef004a 0x1dba012c023004e 0x4e402e805393f2 0x944319846b004e) (w 0x3b4139406d8046 0x9c03680c10452 0x18cc2358697004a 0x1b6011800704a2)) (q (w 0x1d454d846b00a5 0x9c128863300da 0x9413940538046 0x1a5c03680750f12) (w 0x944319846b004e 0x71c02940718046 0x944319806d00e2 0x103c16540538046))) (q (q (w 0x1b6013819f08d6 0x166c1f886a10ef5 0x1ffc0c681910b6a 0x6840cf846b002e) (w 0xf6a036c06d004e 0x5c1e680ad130e 0x1c601380530a8e 0xe5c00382370ac5)) (q (w 0xcd41e6407d80a6 0x8c1288053004e 0x1c431c82e311ce 0x14c0c88547072e) (w 0x944003871b1476 0x1902038c06d0046 0x8c1288071049a 0x18d2036c06d000e)))) (q (q (q (w 0x944029819100c6 0x94013838b0046 0x8c128863900da 0x94036838b002e) (w 0x9343544053804e 0x221400b859b00fa 0x21fc09c80450f12 0x1c38d82730402)) (q (w 0x94013806d0716 0x1c0bc805308d6 0x151c3ca8388800f 0x8c00882e3052e) (w 0x1c5a08191000e 0x78c55240258046 0x64401287950082 0xa5c00387af008e))) (q (q (w 0x2d02012c0010046 0x6442a38017037a 0xa5c00386510022 0x1e52012c0250046) (w 0x1060118007052e 0x2d6c52d857b00b9 0x2ad40ae86590682 0x10401280ad008e)) (q (w 0x9c3d780610232 0x1c01182970322 0x5c4938b40804b 0x194400881910002) (w 0x940118297000e 0x177c38d8404804f 0x9c1c68119072a 0x1ebc0308011004a)))))) (q (q (q (q (q (w 0x1e0118297000e 0x12cc5a5402388c2 0x19b412b81fd09fe 0x1b9c376844b166a) (w 0x136400b82110be2 0xe4c1c6812b0022 0x6401184d9072a 0x1952011c0070022)) (q (w 0x6426c80230256 0x8e0038011002e 0x96003847b0865 0x40ac801f0875) (w 0x441c980250816 0x59456f401f8046 0x264012c14501ba 0x441c986ed0ea2))) (q (q (w 0x7e003801f0046 0x11d4013c00700d1 0x8c000801e8083 0x8e00b8000803f) (w 0x177c270844d0001 0x6c23f8b89072a 0x1c008801f118e 0x1160c28b34803f)) (q (w 0x7f41f886650d6e 0x6435a80490932 0x13841ab80170422 0x1af2024c0110c9a) (w 0x95c5cb40538002 0x17600883930d7a 0x1aca030c35d0d6d 0x161c030844b166a)))) (q (q (q (w 0xd5c32684e10d7e 0x18600b82110022 0x17427f84b30091 0x6c1c986bd00a6) (w 0x441c6801f172e 0x6409586d2803f 0x1c3588abd002e 0x7c1c986db00a2)) (q (w 0x45c4401f8022 0x2a4245818f0093 0xf543624051878e 0x1ad402a83b880a7) (w 0x5202ec0070dce 0x84423f8475008a 0xc4c00f4063800e 0x204c3ba81b300a6))) (q (q (w 0x112c3628417031a 0x11fc00a80190caa 0x1e9c1e380630cda 0x84423a870b0206) (w 0x1b12031c0070da6 0x1a600386d3070a 0x1a22036c0070441 0x1c155407183ca)) (q (w 0x206003843e80fb 0xb9a044c16f081d 0x1c2c00286f102ca 0x24439980148123) (w 0x1c1064091800e 0x2560038a388127 0x2eaa046c0070119 0x1c4c44099800e))))) (q (q (q (q (w 0x560038014813b 0x235a050c0071059 0x1c24240a3800e 0x2ae0038298814f) (w 0xec2059c0071229 0x1c01f40b7800e 0x3060038436807f 0x10a061c0070899)) (q (w 0x1c01d4043800e 0x1e00380288077 0x1bc2014c1f500d9 0x23a2036c70b00ca) (w 0x134c07140c589a6 0x36626881a681af 0x9a043c017010d 0x6406040db854e))) (q (q (w 0x24e13a80928183 0x3ea01ac0350ced 0x8dc066868f0126 0x67c40f87928127) (w 0x7ec35680930192 0x24e33b82c307e6 0x24c524898f0069 0xd633b81fb0586)) (q (w 0x15e172816900ad 0x96402b824d0069 0x2f409985fa806b 0xd4066868f079a) (w 0x15e3a58080806b 0x6600c8055004d 0x2062e681310be1 0x2fb44b5844f14bd)))) (q (q (q (w 0x17c40f382bd030e 0x11dc23d80150be6 0x61c249409388fe 0x24c01340c9857a) (w 0x135409180950bea 0x1b0c09780470bf2 0x3260f380c881bb 0x171c23d81650101)) (q (w 0x248206fc131018e 0x1ba2071c1330882 0x38c0bc81650522 0x38e238847b01be) (w 0xaf2038c1e900e1 0x180c306860f010e 0x11ec238807101c6 0x4cc093812308ee))) (q (q (w 0x794302408781be 0x48c06f80870cfa 0x11c433e40878266 0x7340f2807101bf) (w 0x4c42e3407180e6 0x38e099808700e2 0x17440f380210191 0x38c23d84710102)) (q (w 0x48c04380710ffa 0x860998131018e 0x116435f8379037d 0x61c0bc896b0756) (w 0x9d4145825309be 0x1ae40f883190522 0x54239847f0a82 0x5423e847f0d6a)))))))) (q (q (q (q (q (q (q (w 0x5423f80c70732 0x8409987df0042 0x8400a847f0b8e 0x11c42cf40218262) (w 0x43c39940718fce 0x17d2040ca65002a 0x2045fd85e90126 0x171a040c0210246)) (q (w 0x1a22043c5d108e2 0x4d4043409381be 0x1732043c0810126 0x11dc23d85cf04fe) (w 0x11fc2e340939206 0x21c0408093002a 0x246413f87de8127 0x21c04981351242))) (q (q (w 0x58c00740818102 0x21340e686990346 0x2a140d6408783c6 0x3c2c1807e8127) (w 0x5423e80c080ff 0x2212060c07f0b36 0x1e3400d876f0806 0x3c16480930596)) (q (w 0x1fc2cd80c10b06 0xab2049c00f0d26 0x1a4201cc8490072 0x11ec013859b09ba) (w 0xe403f859b0fce 0x1eda01cc00f0126 0x1fe2c387a708f6 0x182a049c8970029)))) (q (q (q (w 0x1bc401340c18236 0x1d0c01e857c818f 0x37e27d801a8193 0x16d45a280730035) (w 0x37e074858b01be 0x1b9a071c1ab0035 0x6c00f84c50882 0x1adc07180ad017a)) (q (w 0x39c07285b4815b 0x3441af40ad815a 0xfcc37389270622 0x7c4ea86d502e2) (w 0xac35b801b15f6 0xc00280bb00de 0x4b430780df015a 0x48c34389111212))) (q (q (w 0xd9c0c7400584ee 0xae0f3803d006e 0x15201bc2df0189 0x124037c0c3002e) (w 0x14c13f85708093 0x11ec23b856f002a 0x1245cb847108fe 0x14e10d80c28093)) (q (w 0x9a056c08d0de9 0x4cc17b40bd89a6 0x12448680170b2e 0x1b34055867e8187) (w 0x193424d8650818b 0x37e24f860881a3 0x38e02980170c2d 0xeb422f83390131))))) (q (q (q (q (w 0x39e2a687a681cb 0x1c2c44489210206 0x14c00b821108ea 0x52075c0e3019a) (w 0x225c23a80ed809a 0x14c07580170422 0x334054892081d7 0x18e23d806281df)) (q (w 0x344081823f0222 0x5c10884750e16 0x14c10d804901c6 0x37a029c0eb0022) (w 0x1d1c02886cf03ba 0x4c0fd86cd0092 0x292454d872081bf 0x7ec06f80c50136))) (q (q (w 0x33402980130d82 0x37e0018342818b 0x48418b822b15bd 0x175435183ef00d6) (w 0x5465081f90d42 0xc30a876d0dea 0x1aa411b82650b52 0x1ae185856c8007)) (q (w 0xc1403580b10005 0x16a406f82370dea 0x1d2c20a823704ca 0x134c35487a100f2) (w 0x207c3b283428007 0x1aa43a5800b01be 0x1245ae806a8017 0x175422c82ce80d7)))) (q (q (q (w 0x38e35481f914a6 0x1bec07182750145 0x1ac00a8ca1174e 0xc1405886150dea) (w 0x1054269800b0dea 0xc3d080790e96 0x14c06280cd016a 0x134c20a88ab0092)) (q (w 0x2b2001c0c50092 0x57438183390666 0x1b6c2bb86bd120a 0x16b43f886888017) (w 0x19ec33e8015156a 0x8dc121826502ea 0x2122035c00b019a 0x2e9c3b280150112))) (q (q (w 0x37c08184cb103e 0x26203cc09b028a 0x132c04cc45f0976 0x1e603c87c31192) (w 0x2ac04d85190cc6 0x28c42a80268147 0xc00580cd00d6 0x26a035c04900a6)) (q (w 0x1a0412180ab00f2 0x2c066806b0d36 0x36c02480530006 0x127c30a40038006) (w 0x144005c03503ba 0x12426984150e96 0x263c390406b83f6 0x241400540799492)))))) (q (q (q (q (q (w 0x2e0fd80490db6 0xdcc03cc1fb00f1 0xfcc05580a88137 0xdcc0fd809b0352) (w 0x314001806b0016 0x107c00a400380a6 0x15dc005c47f028a 0x1ae30b86bd1406)) (q (w 0x1c204dc24301c9 0x1ccc06f80150dc6 0x26c048870b0062 0x153435f4071807e) (w 0x39c44440918cca 0x246c0288a068137 0x11fc00a809b07f2 0x28e00980710122))) (q (q (w 0x31fc3f283f90029 0x14448d40a998a6 0x1c401a807908ea 0x3bc05183730152) (w 0x14c024800300d6 0x27428e80d68007 0xd626980270486 0x5d400a80731571)) (q (w 0xc09980cd0ffa 0x14620580268007 0x85c01d8ab50995 0x14405e82b5054e) (w 0xc008874f0092 0x1854352859080a3 0x63c0ae87030f96 0x12436d868d120a)))) (q (q (q (w 0x10e001804280e3 0x1f0c03cc1450141 0x2bc4aa80d905be 0x85c04ec2b5047e) (w 0x14c02880710086 0x9a021c0030022 0x443a780430e86 0x12403540438006)) (q (w 0x2ca028c04300a6 0x131415d4037806e 0x44260864d0206 0x1c2c018803680d7) (w 0xc6008806b0076 0x1934081847b0575 0x4401880af01c2 0xc62a08049014e))) (q (q (w 0x26c19880af006d 0x2414018865f0122 0xda01dc0110092 0x11ec05786d3028a) (w 0x14c01d86b10ca2 0x20c402180110e9e 0x10c01f80510006 0x15dc0058616806f)) (q (w 0x9fc32a400b8d7a 0x193423f847b002a 0x12411f803b8982 0x61c58340518006) (w 0x1ae0f38b131726 0x540358a410f4d 0x1e444b870b1242 0x44057895505be))))) (q (q (q (q (w 0x540db86d280e3 0x1c4358847f08f6 0x12400580510076 0xdc021800300a6) (w 0xac1e38a068017 0x219c48c8015031e 0xdc005891b0de2 0x1bea005c0490086)) (q (w 0x1340818015174e 0x51420186ec8057 0x1af448287030056 0xae00886db0cba) (w 0xde026810300f5 0x195446480990cb1 0xd432f8037028a 0xebc45240358022))) (q (q (w 0x4405e80350c5a 0x1e436940358092 0x2bc4aa80d905be 0xac01a86b10ca2) (w 0x2c00880530092 0x3b2015c0031062 0x1af430b847f028a 0x540328654806b)) (q (w 0xde326847f08f6 0xb7c05b80790125 0x1d3c018895505e2 0xdc05780351062) (w 0x44029800b0056 0x564013402b8006 0x2bc01440318e9e 0xc405e87090352)))) (q (q (q (w 0xc41880110e9e 0xa6015803f0056 0x1a34482803d0e05 0x191a018c6db0057) (w 0xf45df40358956 0x255416f807905ee 0x241401a80af047e 0x1b4403c40378022)) (q (w 0x1b4a01dc23f015e 0x1944057803b098a 0xc402980370d62 0xc008800b0052) (w 0xf403340318092 0x2c9409d811a806f 0xa40c78037088a 0xc402480030016))) (q (q (w 0x12448280348063 0xd6014800b0006 0x248400a81e7009d 0xb7c03c88970e16) (w 0xd4057823f12aa 0x4402980490056 0xc4014800b0006 0x246401e8a068057)) (q (w 0x124015818f078e 0x2e01880290016 0x44029803b1249 0x246c00186510db6) (w 0x2552005c0310016 0x98a014c03d05ee 0x51416f842302fa 0x1af426286ed12aa))))))) (q (q (q (q (q (q (w 0x11c05780530092 0xae00580030022 0x2bc11f8007004d 0x1d3c01080470056) (w 0x2c02980030022 0xa60998028800f 0x7428580c11219 0x49c00180470246)) (q (w 0x1c014401d8016 0xac013809d003a 0x44023874f00a6 0x1e00580210006) (w 0x1c01380c900b5 0x2c3a780210266 0x17c2001c0030022 0x17ac0248927002e))) (q (q (w 0x6d2003c5ed0bd2 0x11ec171815d0672 0x40c1f781450be2 0x134c0248ab50bea) (w 0x178c00485eb0bf2 0x112400180070bd2 0x17b42f180090092 0xcac2f840098006)) (q (w 0x1ac1f78145002a 0x1c04a85f50206 0x17ac2fc84d30292 0x2401e80cd0bbe) (w 0x2e00185e90006 0x1242f680dd1209 0x2c2fd8009019a 0x2600185e90006)))) (q (q (q (w 0x17cc2f4808d0bd9 0x17ac2fc84d30012 0x1fc0c740038006 0x1bc23a870b0206) (w 0x2600b82110092 0x24005c0010005 0x5601180028013 0x400480c304ed)) (q (w 0x2bc12340098006 0x54151800101a2 0x12400480cd0022 0xe00580070006) (w 0x4400180bf17f9 0xc349877c800f 0x19a433388768013 0xc0fb801a8017))) (q (q (w 0x1a4495829c8023 0x44200ac063088a 0x7f400a86bd0196 0x34408180550016) (w 0x105c0c68013003e 0x44001801b0896 0xda2005c0170422 0x76001801b049e)) (q (w 0x249c33481fd0029 0x2abc009806300d2 0x4c06882110206 0x7c2258417031a) (w 0x6c00b8211003a 0x112005c00b0006 0x2c001801b03ee 0x62005c0170422))))) (q (q (q (q (w 0x5c00580158e16 0xf4402a80408017 0x172005c0170016 0x16002801700fa) (w 0x1841bc839b0011 0x18c358810303d2 0x6c03780810e16 0x2c00b82110006)) (q (w 0x1600580050022 0x6c00281e71005 0x5c00a40058006 0x4fc5324005800a) (w 0x21fc05c80388013 0xc5fe83f70fe2 0x78c4c6841e8017 0x46001801b04fe))) (q (q (w 0x2baa00ac743018d 0x10743bc804b033a 0xfe40b7831b0112 0x9200bc0050006) (w 0x5c3a78015000a 0x4c001801b0022 0xbc2b483d88023 0xdac00f844b0706)) (q (w 0x14146800b03c6 0x1d2c02080030036 0x78c11c40158022 0x40c22f828d059a) (w 0x6c00a82a70e86 0x57c3cc40158006 0x29406780d302f6 0x1dc03a811f001e)))) (q (q (q (w 0x78c0d7836b0116 0x4dc00d80050016 0x23c02f40178006 0x1cc00780a5020e) (w 0xa3c03b8075023a 0x660018137010e 0x27c04b837b0ab1 0x21416284cd0412)) (q (w 0xbc400c83f30016 0x1400a8137002e 0x2e00880030036 0x15a00ac1e1005d) (w 0xa00bc0110016 0xa00ac005002a 0x106c0cb401983ee 0x132c1c984270032))) (q (q (w 0x5c42a840b0f86 0x1d2c00980030036 0x6c004800b0022 0x2e00280010006) (w 0x1f3c1b0807718ed 0xc00d808303c6 0x4e02c80028023 0x1c2b4885703b1)) (q (w 0x6c00884fb0882 0x1dc200bc00b0006 0x140ee828902a6 0x642be80268033) (w 0x25043a7806d00ca 0x440b28013000e 0x6c002801709f6 0x14000800b0006)))))) (q (q (q (w 0xdcc1f683f2800f 0xcc21d4011800a 0x4e00282cd07e6 0x13ec1028c21031d) (w 0x2c0038011003e 0x3ca00bc0030036 0x4400f800d002a 0x6c005800709f6)) (q (w 0x35417440118006 0x58c0168aeb054a 0xc5c00b80bb00ee 0x1427d80130022) (w 0x1c00580030036 0x81c1f182c48023 0x312c001400d801a 0xe424482f0802b))) (q (w 0x540068005001e 0x3a427d80010026 0x140038011026e 0x2400580030036) (w 0x30036 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1.H4 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z896 := (m.upC 17 0 [21, 49] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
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
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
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
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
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
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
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
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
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
  intro h48 h79 h84 h90 h95 h109 h111 h123 h128 h184
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u84 (R u82 Z901 82) 84)
  have u86 := (R u84 (R u82 Z906 82) 84)
  have u114 := (R u84 (R u82 Z909 82) 84)
  have u20 := (R u84 Z970 84)
  have u34 := Z1712
  have u98 := Z1713
  have u47 := (R u111 Z2382 111)
  have u112 := (R u48 Z2435 48)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u111 Z3255 111) 127)
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u206 := (R u184 Z3826 184)
  have u208 := (R u184 Z3827 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u214 := (R u184 Z3831 184)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u107 := (R u127 (R u111 (R u79 Z2427 79) 111) 127)
  have u103 := (R u127 (R u111 (R u79 Z2428 79) 111) 127)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3397 u213 213)
  have u142 := (R Z3452 u207 207)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s2076594 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1273,(R u34 (R u18 Z2551 18) 34),Z3945⟩,⟨Z400,Z1513,Z2859,(R Z4069 u109 109)⟩,⟨Z714,Z1852,(R Z3121 u123 123),Z4166⟩,⟨(R u84 (R u82 Z1008 82) 84),Z2172,Z3559,(R u84 (R u82 Z1008 82) 84)⟩⟩,⟨⟨(R u65 Z127 65),(R Z1364 u155 155),(R (R Z2645 u119 119) u123 123),(R Z3997 u109 109)⟩,⟨(R u65 Z452 65),Z1606,Z2946,Z4095⟩,⟨(R (R u79 Z771 79) u95 95),(R u98 Z1948 98),(R Z3199 u190 190),(R (R u79 Z771 79) u95 95)⟩,⟨Z1064,Z2265,Z3773,Z1064⟩⟩,⟨⟨(R u1 Z213 1),Z1407,Z2700,Z4032⟩,⟨(R u79 Z550 79),(R u34 (R u1 Z1666 1) 34),Z2994,(R (R Z4114 u107 107) u109 109)⟩,⟨(R u79 Z811 79),(R u48 Z2020 48),(R u63 Z3238 63),(R u79 Z811 79)⟩,⟨Z1156,Z2329,Z3902,Z1156⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),(R Z1471 u157 157),Z2782,Z4050⟩,⟨Z638,Z1751,(R u63 Z3037 63),Z4145⟩,⟨(R u84 Z948 84),Z2117,Z3317,(R u84 Z948 84)⟩,⟨(R u84 Z1214 84),(R u48 Z2448 48),Z3924,(R u84 Z1214 84)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z1282 u81 81) u90 90),Z2594,(R Z3950 u107 107)⟩,⟨Z405,Z1536,Z2901,Z4075⟩,⟨Z719,Z1877,(R u63 Z3126 63),Z719⟩,⟨(R u84 (R u82 Z1012 82) 84),(R (R Z2195 u47 47) u171 171),Z3635,(R u84 (R u82 Z1012 82) 84)⟩⟩,⟨⟨Z139,Z1370,(R Z2670 u20 20),Z4018⟩,⟨(R (R Z509 u66 66) u90 90),(R Z1628 u160 160),(R (R Z2959 u123 123) u125 125),Z4100⟩,⟨Z791,Z1961,Z3221,Z791⟩,⟨(R (R Z1072 u81 81) u86 86),(R (R Z2272 u107 107) u112 112),Z3817,(R (R Z1072 u81 81) u86 86)⟩⟩,⟨⟨(R u65 Z231 65),Z1427,(R Z2724 u181 181),Z4036⟩,⟨Z585,(R u98 (R u65 Z1692 65) 98),(R (R Z3015 u90 90) u114 114),(R Z4120 u107 107)⟩,⟨Z820,(R u48 Z2031 48),(R u63 Z3245 63),Z820⟩,⟨(R (R Z1177 u95 95) u119 119),(R u48 Z2333 48),(R Z3907 u107 107),(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z319,Z1481,(R (R Z2804 u86 86) u114 114),(R Z4055 u109 109)⟩,⟨(R u79 Z647 79),(R (R Z1793 u103 103) u107 107),Z3084,Z4154⟩,⟨(R u84 Z952 84),(R u34 Z2134 34),Z3327,(R u84 Z952 84)⟩,⟨Z1218,(R (R u48 (R Z2458 u47 47) 48) u176 176),(R Z3928 u103 103),Z1218⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u18 Z1303 18),(R Z2620 u179 179),Z3957⟩,⟨(R u1 Z424 1),(R (R Z1551 u86 86) u90 90),(R (R Z2909 u119 119) u128 128),(R Z4079 u103 103)⟩,⟨(R u79 Z752 79),(R u34 Z1911 34),(R u63 Z3136 63),(R u79 Z752 79)⟩,⟨Z1027,(R u48 Z2228 48),Z3644,Z1027⟩⟩,⟨⟨Z185,(R (R Z1390 u95 95) u123 123),(R u84 Z2680 84),(R Z4022 u103 103)⟩,⟨Z528,Z1644,(R (R Z2964 u123 123) u125 125),(R (R Z4104 u103 103) u109 109)⟩,⟨(R u48 Z795 48),(R (R Z1979 u47 47) u167 167),(R (R Z3225 u125 125) u128 128),(R u48 Z795 48)⟩,⟨Z1129,Z2283,Z3849,Z1129⟩⟩,⟨⟨(R u65 Z238 65),(R u84 Z1437 84),(R (R Z2747 u119 119) u125 125),(R Z4040 u109 109)⟩,⟨Z613,(R u98 Z1730 98),(R u63 Z3023 63),(R Z4125 u109 109)⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z2059 u103 103) u112 112),(R u63 (R u48 Z3267 48) 63),(R u18 (R u1 Z840 1) 18)⟩,⟨Z1182,(R u48 Z2345 48),Z3914,Z1182⟩⟩,⟨⟨Z332,(R (R Z1497 u95 95) u125 125),(R u63 Z2814 63),Z4061⟩,⟨(R u79 Z658 79),(R u98 Z1826 98),(R Z3096 u188 188),Z4158⟩,⟨Z962,(R u98 Z2151 98),Z3488,Z962⟩,⟨Z1228,Z2499,Z3934,Z1228⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1347,Z2636,Z3981⟩,⟨(R u65 Z443 65),(R u63 Z1562 63),(R Z2933 u185 185),(R Z4083 u109 109)⟩,⟨(R u111 (R u79 Z759 79) 111),(R u98 Z1937 98),(R u63 Z3140 63),(R u111 (R u79 Z759 79) 111)⟩,⟨Z1039,(R u48 Z2235 48),Z3730,Z1039⟩⟩,⟨⟨(R u1 Z205 1),Z1395,(R u84 Z2691 84),Z4028⟩,⟨Z541,(R (R Z1655 u95 95) u128 128),Z2989,(R Z4110 u103 103)⟩,⟨(R u79 Z805 79),Z2011,(R u63 Z3233 63),(R u79 Z805 79)⟩,⟨(R Z1151 u151 151),(R (R Z2298 u47 47) u173 173),Z3895,(R Z1151 u151 151)⟩⟩,⟨⟨Z282,Z1447,Z2753,Z4046⟩,⟨Z617,(R u98 Z1736 98),(R u63 Z3030 63),(R Z4130 u109 109)⟩,⟨Z934,Z2077,(R u63 Z3271 63),Z934⟩,⟨Z1192,(R (R Z2377 u109 109) u112 112),Z3918,Z1192⟩⟩,⟨⟨(R Z349 u103 103),Z1502,(R u63 Z2821 63),Z4065⟩,⟨Z703,(R u98 Z1836 98),Z3117,Z4162⟩,⟨(R u84 (R u82 Z998 82) 84),(R u98 Z2158 98),Z3498,(R u84 (R u82 Z998 82) 84)⟩,⟨Z1242,Z2525,Z3938,Z1242⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1274,(R u34 (R u18 Z2557 18) 34),Z3946⟩,⟨Z401,Z1516,Z2863,Z4071⟩,⟨Z716,Z1854,(R (R Z3122 u123 123) u128 128),Z4167⟩,⟨(R u84 (R u82 Z1009 82) 84),Z2178,Z3613,(R u84 (R u82 Z1009 82) 84)⟩⟩,⟨⟨(R u65 Z128 65),(R Z1366 u155 155),(R (R Z2646 u119 119) u123 123),Z4007⟩,⟨Z455,Z1617,Z2947,Z4096⟩,⟨Z777,(R u98 Z1949 98),(R Z3200 u190 190),Z777⟩,⟨Z1065,Z2269,Z3774,Z1065⟩⟩,⟨⟨(R u65 Z221 65),Z1413,Z2706,Z4033⟩,⟨(R u79 Z555 79),(R u34 (R u1 Z1668 1) 34),Z2997,(R Z4116 u107 107)⟩,⟨Z814,Z2021,(R u63 Z3240 63),Z814⟩,⟨Z1158,(R u48 Z2330 48),Z3903,Z1158⟩⟩,⟨⟨Z300,(R Z1473 u157 157),Z2787,Z4052⟩,⟨(R Z639 u15 15),Z1763,Z3071,Z4147⟩,⟨(R u84 Z949 84),(R u34 Z2122 34),Z3318,(R u84 Z949 84)⟩,⟨(R u84 Z1215 84),(R u48 Z2453 48),Z3925,(R u84 Z1215 84)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z1283 u81 81) u90 90),(R Z2615 u179 179),(R Z3951 u109 109)⟩,⟨(R u1 Z417 1),Z1542,Z2904,Z4076⟩,⟨Z720,Z1888,(R u63 Z3127 63),Z720⟩,⟨(R u84 Z1021 84),(R (R Z2196 u47 47) u171 171),Z3637,(R u84 Z1021 84)⟩⟩,⟨⟨Z172,Z1381,(R Z2673 u20 20),Z4019⟩,⟨(R (R Z510 u66 66) u90 90),(R Z1629 u160 160),(R (R Z2960 u123 123) u125 125),Z4101⟩,⟨(R u48 Z792 48),Z1962,Z3222,(R u48 Z792 48)⟩,⟨(R (R Z1074 u81 81) u86 86),(R (R Z2274 u107 107) u112 112),Z3823,(R (R Z1074 u81 81) u86 86)⟩⟩,⟨⟨(R u65 Z232 65),(R u84 Z1428 84),(R Z2726 u181 181),Z4037⟩,⟨Z595,(R u98 (R u65 Z1694 65) 98),(R (R Z3016 u90 90) u114 114),(R Z4121 u107 107)⟩,⟨(R u18 (R u1 Z833 1) 18),Z2053,(R (R u63 (R Z3247 u47 47) 63) u191 191),(R u18 (R u1 Z833 1) 18)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2339,(R Z3908 u109 109),(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u79 Z328 79),Z1490,(R (R Z2805 u86 86) u114 114),Z4057⟩,⟨Z650,(R (R Z1794 u103 103) u107 107),(R Z3092 u188 188),Z4155⟩,⟨(R u84 Z953 84),(R u34 Z2137 34),Z3328,(R u84 Z953 84)⟩,⟨(R u84 Z1225 84),(R (R u48 (R Z2459 u47 47) 48) u176 176),(R Z3929 u107 107),(R u84 Z1225 84)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u18 Z1306 18),Z2623,Z3958⟩,⟨(R u65 Z434 65),(R (R Z1552 u86 86) u90 90),(R (R Z2910 u119 119) u128 128),(R Z4080 u103 103)⟩,⟨(R u111 (R u79 Z754 79) 111),(R u34 Z1917 34),(R u63 Z3137 63),(R u111 (R u79 Z754 79) 111)⟩,⟨Z1032,(R u48 Z2229 48),Z3665,Z1032⟩⟩,⟨⟨(R u84 Z186 84),(R (R Z1392 u95 95) u123 123),Z2681,(R Z4023 u107 107)⟩,⟨Z532,Z1646,Z2965,(R Z4106 u103 103)⟩,⟨(R u48 Z796 48),(R (R Z1982 u47 47) u167 167),(R (R Z3226 u125 125) u128 128),(R u48 Z796 48)⟩,⟨Z1130,Z2293,Z3854,Z1130⟩⟩,⟨⟨(R u65 Z239 65),(R u84 Z1438 84),(R (R Z2748 u119 119) u125 125),Z4042⟩,⟨Z614,(R u98 Z1731 98),(R u63 Z3024 63),(R Z4127 u109 109)⟩,⟨(R u18 Z896 18),Z2064,(R u63 Z3268 63),(R u18 Z896 18)⟩,⟨Z1184,Z2374,Z3915,Z1184⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z1499 u95 95) u125 125),(R u63 Z2815 63),Z4062⟩,⟨(R Z669 u109 109),(R u98 Z1827 98),Z3111,Z4159⟩,⟨Z963,(R u98 Z2152 98),Z3489,Z963⟩,⟨(R Z1232 u86 86),Z2511,Z3935,(R Z1232 u86 86)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1355,(R (R Z2641 u119 119) u123 123),Z3985⟩,⟨(R u65 Z446 65),(R u63 Z1566 63),(R Z2934 u185 185),(R Z4084 u109 109)⟩,⟨(R u111 (R u79 Z763 79) 111),(R u98 Z1942 98),Z3177,(R u111 (R u79 Z763 79) 111)⟩,⟨Z1046,(R u48 Z2240 48),Z3756,Z1046⟩⟩,⟨⟨(R u1 Z206 1),Z1400,(R u84 Z2692 84),Z4029⟩,⟨(R u79 Z543 79),(R (R Z1656 u95 95) u128 128),Z2990,(R Z4111 u103 103)⟩,⟨(R u79 Z806 79),(R u48 Z2013 48),(R u63 Z3234 63),(R u79 Z806 79)⟩,⟨(R Z1153 u151 151),(R (R Z2299 u47 47) u173 173),Z3896,(R Z1153 u151 151)⟩⟩,⟨⟨Z288,Z1455,Z2755,Z4047⟩,⟨Z618,(R u98 Z1739 98),(R u63 Z3031 63),(R Z4131 u109 109)⟩,⟨Z935,Z2089,(R u63 (R u48 Z3272 48) 63),Z935⟩,⟨Z1197,(R (R Z2378 u109 109) u112 112),Z3920,Z1197⟩⟩,⟨⟨Z353,Z1503,(R u63 Z2823 63),Z4066⟩,⟨Z704,(R u98 Z1837 98),(R (R Z3118 u123 123) u128 128),Z4163⟩,⟨(R u84 (R u82 Z999 82) 84),(R u98 Z2160 98),Z3500,(R u84 (R u82 Z999 82) 84)⟩,⟨Z1247,(R (R Z2537 u81 81) u114 114),Z3939,Z1247⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1277,(R u34 (R u18 Z2560 18) 34),Z3948⟩,⟨Z403,Z1529,Z2869,Z4073⟩,⟨Z717,Z1866,(R Z3123 u128 128),Z717⟩,⟨(R u84 (R u82 Z1010 82) 84),(R (R Z2191 u47 47) u171 171),Z3632,(R u84 (R u82 Z1010 82) 84)⟩⟩,⟨⟨(R u65 Z129 65),(R Z1367 u155 155),Z2647,Z4009⟩,⟨Z486,Z1618,Z2948,Z4097⟩,⟨Z789,(R u98 Z1950 98),(R Z3201 u190 190),Z789⟩,⟨Z1069,(R (R Z2270 u107 107) u112 112),Z3794,Z1069⟩⟩,⟨⟨(R u65 Z225 65),(R u84 Z1425 84),(R Z2721 u181 181),Z4034⟩,⟨(R Z562 u107 107),(R u34 (R u1 Z1669 1) 34),Z3003,(R Z4118 u107 107)⟩,⟨Z815,(R u48 Z2026 48),(R u63 Z3241 63),Z815⟩,⟨Z1161,(R u48 Z2331 48),Z3905,Z1161⟩⟩,⟨⟨Z310,Z1478,Z2793,(R Z4053 u103 103)⟩,⟨(R u79 Z645 79),Z1764,Z3075,Z4151⟩,⟨(R u84 Z950 84),(R u34 Z2125 34),Z3321,(R u84 Z950 84)⟩,⟨Z1216,(R (R u48 (R Z2456 u47 47) 48) u176 176),Z3926,Z1216⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1285 u81 81) u90 90),(R Z2616 u179 179),Z3955⟩,⟨(R u1 Z420 1),(R (R Z1547 u86 86) u90 90),(R (R Z2906 u119 119) u128 128),Z4077⟩,⟨Z721,(R (R Z1900 u103 103) u109 109),(R u63 Z3128 63),Z721⟩,⟨Z1023,Z2223,Z3639,Z1023⟩⟩,⟨⟨(R u84 Z175 84),(R Z1388 u95 95),Z2678,Z4020⟩,⟨Z512,(R Z1630 u160 160),(R (R Z2961 u123 123) u125 125),Z4102⟩,⟨(R u48 Z793 48),Z1965,Z3223,(R u48 Z793 48)⟩,⟨(R Z1075 u81 81),Z2281,Z3847,(R Z1075 u81 81)⟩⟩,⟨⟨(R u65 Z233 65),(R u84 Z1429 84),Z2732,(R Z4038 u103 103)⟩,⟨Z600,(R u98 (R u65 Z1695 65) 98),(R (R Z3017 u90 90) u114 114),(R Z4122 u107 107)⟩,⟨(R u18 (R u1 Z836 1) 18),Z2056,(R u63 Z3265 63),(R u18 (R u1 Z836 1) 18)⟩,⟨(R (R Z1180 u95 95) u119 119),(R u48 Z2341 48),Z3912,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z329,(R (R Z1495 u95 95) u125 125),(R u63 Z2808 63),Z4059⟩,⟨Z652,Z1799,(R Z3093 u188 188),Z4156⟩,⟨Z960,(R u98 Z2145 98),Z3428,Z960⟩,⟨(R u84 Z1226 84),(R (R u48 (R Z2460 u47 47) 48) u176 176),(R Z3930 u109 109),(R u84 Z1226 84)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1341,Z2624,Z3959⟩,⟨(R u65 Z437 65),(R u63 Z1557 63),(R Z2911 u128 128),(R Z4081 u107 107)⟩,⟨(R u79 Z755 79),(R u98 Z1932 98),(R u63 Z3138 63),(R u79 Z755 79)⟩,⟨Z1037,(R u48 Z2230 48),Z3670,Z1037⟩⟩,⟨⟨(R Z189 u66 66),(R (R Z1393 u95 95) u123 123),(R u84 Z2682 84),(R Z4024 u109 109)⟩,⟨(R Z534 u15 15),(R Z1653 u95 95),Z2966,(R Z4108 u103 103)⟩,⟨(R u48 Z797 48),(R (R Z1983 u47 47) u167 167),(R (R Z3227 u125 125) u128 128),(R u48 Z797 48)⟩,⟨Z1133,Z2294,Z3866,Z1133⟩⟩,⟨⟨Z244,Z1439,(R (R Z2750 u119 119) u125 125),Z4044⟩,⟨Z615,(R u98 Z1732 98),(R u63 Z3025 63),(R Z4128 u109 109)⟩,⟨(R (R u18 (R Z900 u2 2) 18) u20 20),Z2065,(R u63 Z3269 63),(R (R u18 (R Z900 u2 2) 18) u20 20)⟩,⟨Z1190,Z2375,Z3916,Z1190⟩⟩,⟨⟨(R u79 Z340 79),Z1500,(R u63 Z2817 63),Z4063⟩,⟨Z671,(R u98 Z1828 98),Z3112,Z4160⟩,⟨(R Z969 u81 81),(R u98 Z2154 98),Z3495,(R Z969 u81 81)⟩,⟨Z1235,Z2512,Z3936,Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1356,(R (R Z2642 u119 119) u123 123),Z3987⟩,⟨(R u65 Z447 65),(R u63 Z1568 63),(R Z2935 u185 185),Z4092⟩,⟨(R u111 (R u79 Z765 79) 111),(R u98 Z1943 98),Z3184,(R u111 (R u79 Z765 79) 111)⟩,⟨Z1048,(R u48 Z2242 48),Z3765,Z1048⟩⟩,⟨⟨(R u1 Z207 1),Z1401,(R u84 Z2693 84),Z4030⟩,⟨(R u79 Z544 79),(R (R Z1657 u95 95) u128 128),Z2991,(R Z4112 u103 103)⟩,⟨(R u79 Z808 79),(R u48 Z2016 48),(R u63 Z3236 63),(R u79 Z808 79)⟩,⟨(R Z1154 u151 151),(R (R Z2300 u47 47) u173 173),Z3900,(R Z1154 u151 151)⟩⟩,⟨⟨(R (R Z294 u66 66) u86 86),(R Z1469 u157 157),Z2779,Z4048⟩,⟨Z628,(R (R u98 (R Z1745 u66 66) 98) u114 114),(R u63 Z3035 63),(R Z4132 u109 109)⟩,⟨(R Z938 u20 20),(R (R Z2111 u107 107) u109 109),(R u63 Z3273 63),(R Z938 u20 20)⟩,⟨Z1202,(R (R Z2379 u109 109) u112 112),Z3922,Z1202⟩⟩,⟨⟨(R Z378 u136 136),Z1504,(R u63 Z2824 63),(R Z4067 u103 103)⟩,⟨Z706,(R u98 Z1839 98),(R (R Z3119 u123 123) u128 128),Z4164⟩,⟨(R u84 (R u82 Z1000 82) 84),(R u98 Z2161 98),Z3517,(R u84 (R u82 Z1000 82) 84)⟩,⟨Z1248,(R (R Z2538 u81 81) u114 114),Z3943,Z1248⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z1280,(R u34 (R u18 Z2561 18) 34),(R Z3949 u103 103)⟩,⟨Z404,Z1530,Z2897,Z4074⟩,⟨Z718,Z1867,(R u63 Z3125 63),Z718⟩,⟨(R u84 (R u82 Z1011 82) 84),(R (R Z2193 u47 47) u171 171),Z3633,(R u84 (R u82 Z1011 82) 84)⟩⟩,⟨⟨(R u65 Z130 65),Z1369,Z2652,Z4017⟩,⟨Z498,Z1620,Z2958,Z4098⟩,⟨(R u48 Z790 48),Z1959,Z3220,(R u48 Z790 48)⟩,⟨(R (R Z1070 u81 81) u86 86),(R (R Z2271 u107 107) u112 112),Z3799,(R (R Z1070 u81 81) u86 86)⟩⟩,⟨⟨(R u65 Z226 65),Z1426,(R Z2722 u181 181),Z4035⟩,⟨Z565,(R u98 (R u65 Z1689 65) 98),(R (R Z3013 u90 90) u114 114),(R Z4119 u107 107)⟩,⟨Z817,(R u48 Z2029 48),(R u63 Z3243 63),Z817⟩,⟨Z1167,(R u48 Z2332 48),(R Z3906 u103 103),Z1167⟩⟩,⟨⟨Z316,Z1479,(R (R Z2802 u86 86) u114 114),(R Z4054 u107 107)⟩,⟨(R u79 Z646 79),Z1769,Z3081,Z4153⟩,⟨(R u84 Z951 84),(R u34 Z2131 34),Z3325,(R u84 Z951 84)⟩,⟨Z1217,(R (R u48 (R Z2457 u47 47) 48) u176 176),Z3927,Z1217⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),(R (R Z1286 u81 81) u90 90),(R Z2619 u179 179),Z3956⟩,⟨(R u1 Z421 1),(R (R Z1548 u86 86) u90 90),(R (R Z2907 u119 119) u128 128),Z4078⟩,⟨Z722,Z1905,(R u63 Z3135 63),Z722⟩,⟨Z1025,(R u48 Z2224 48),Z3641,Z1025⟩⟩,⟨⟨(R u84 Z184 84),(R (R Z1389 u95 95) u123 123),Z2679,Z4021⟩,⟨Z522,(R Z1631 u160 160),(R Z2963 u125 125),(R (R Z4103 u103 103) u107 107)⟩,⟨Z794,Z1971,(R (R Z3224 u125 125) u128 128),Z794⟩,⟨(R u18 Z1077 18),Z2282,Z3848,(R u18 Z1077 18)⟩⟩,⟨⟨(R u65 Z237 65),Z1430,Z2733,(R Z4039 u107 107)⟩,⟨Z612,(R u34 (R Z1729 u2 2) 34),(R u63 Z3019 63),(R Z4123 u107 107)⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z2058 u103 103) u112 112),(R u63 Z3266 63),(R u18 (R u1 Z838 1) 18)⟩,⟨(R (R Z1181 u95 95) u119 119),(R u48 Z2343 48),Z3913,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z1496 u95 95) u125 125),(R u63 Z2811 63),Z4060⟩,⟨(R u79 Z656 79),(R u34 Z1810 34),(R Z3094 u188 188),Z4157⟩,⟨Z961,(R u98 Z2148 98),Z3445,Z961⟩,⟨(R u84 Z1227 84),Z2488,Z3932,(R u84 Z1227 84)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1343,Z2630,Z3960⟩,⟨(R u65 Z440 65),(R u63 Z1560 63),Z2912,(R Z4082 u107 107)⟩,⟨(R u111 (R u79 Z757 79) 111),(R u98 Z1936 98),(R u63 Z3139 63),(R u111 (R u79 Z757 79) 111)⟩,⟨Z1038,Z2233,Z3706,Z1038⟩⟩,⟨⟨Z194,Z1394,Z2690,Z4026⟩,⟨(R u79 Z539 79),(R (R Z1654 u95 95) u128 128),Z2978,(R Z4109 u103 103)⟩,⟨(R u79 Z804 79),(R (R Z1984 u47 47) u167 167),(R u63 Z3232 63),(R u79 Z804 79)⟩,⟨Z1136,(R (R Z2297 u47 47) u173 173),Z3868,Z1136⟩⟩,⟨⟨Z275,(R u84 Z1440 84),(R (R Z2752 u119 119) u125 125),Z4045⟩,⟨Z616,(R u98 Z1735 98),(R u63 Z3029 63),(R Z4129 u109 109)⟩,⟨Z917,Z2076,(R u63 (R u48 Z3270 48) 63),Z917⟩,⟨Z1191,(R (R Z2376 u109 109) u112 112),Z3917,Z1191⟩⟩,⟨⟨(R u79 Z343 79),Z1501,(R u63 Z2820 63),Z4064⟩,⟨(R Z694 u142 142),(R u98 Z1829 98),Z3113,Z4161⟩,⟨(R u84 (R u82 Z997 82) 84),(R u98 Z2157 98),Z3496,(R u84 (R u82 Z997 82) 84)⟩,⟨Z1236,Z2513,Z3937,Z1236⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z1363 u155 155),(R Z2643 u119 119),(R Z3995 u107 107)⟩,⟨(R u65 Z449 65),(R u63 Z1571 63),(R Z2938 u185 185),Z4094⟩,⟨(R u111 (R u79 Z768 79) 111),(R u98 Z1944 98),(R Z3198 u190 190),(R u111 (R u79 Z768 79) 111)⟩,⟨Z1063,Z2247,Z3771,Z1063⟩⟩,⟨⟨(R u1 Z211 1),Z1404,(R Z2694 u114 114),Z4031⟩,⟨Z546,(R u34 (R u1 Z1663 1) 34),Z2992,(R Z4113 u103 103)⟩,⟨(R u79 Z809 79),(R u48 Z2019 48),(R u63 Z3237 63),(R u79 Z809 79)⟩,⟨(R Z1155 u151 151),(R (R Z2302 u47 47) u173 173),Z3901,(R Z1155 u151 151)⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),(R Z1470 u157 157),Z2781,Z4049⟩,⟨Z637,Z1746,(R u63 Z3036 63),Z4143⟩,⟨(R Z941 u20 20),(R (R Z2112 u107 107) u109 109),(R u63 (R u48 Z3274 48) 63),(R Z941 u20 20)⟩,⟨(R u84 Z1213 84),(R u48 Z2446 48),Z3923,(R u84 Z1213 84)⟩⟩,⟨⟨Z398,Z1510,(R u63 Z2826 63),(R Z4068 u107 107)⟩,⟨Z713,(R u98 Z1840 98),(R (R Z3120 u123 123) u128 128),Z4165⟩,⟨(R u84 (R u82 Z1007 82) 84),(R u98 Z2163 98),Z3525,(R u84 (R u82 Z1007 82) 84)⟩,⟨Z1260,(R (R Z2539 u81 81) u114 114),Z3944,Z1260⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
