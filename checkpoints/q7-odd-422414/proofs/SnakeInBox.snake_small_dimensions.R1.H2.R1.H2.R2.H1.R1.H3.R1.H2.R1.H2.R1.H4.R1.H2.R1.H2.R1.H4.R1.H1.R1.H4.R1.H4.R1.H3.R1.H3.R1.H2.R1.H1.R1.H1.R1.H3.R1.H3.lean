import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s2574519 : Store4 := (node (node (node (node (node (lf 548875) (lf 11879686315) (lf 63228026200147) (lf 9664225296)) (node (lf 113811198713999) (lf 1089973376486105250) (lf 106994141352965631956762658) (lf 12886237248)) (node (lf 101715631349897) (lf 35738222026805) (lf 7584211023) (lf 15704342595)) (node (lf 12953329821) (lf 1035945575462789254) (lf 8255332459) (lf 12953329821))) (node (node (lf 11208302727) (lf 495422350444249102) (lf 16443416787) (lf 102264782405656)) (node (lf 97317584773263) (lf 16443154581) (lf 128108608413863) (lf 105564793733166)) (node (lf 50031738740763) (lf 1581243) (lf 132506722107568) (lf 133055269191766)) (node (lf 1417379) (lf 128656686547147) (lf 1056887) (lf 1417379))) (node (node (lf 5033287691) (lf 35737416622097) (lf 118211594469526) (lf 102265050841116)) (node (lf 86321931657363) (lf 35737953558553) (lf 136905372803241) (lf 737334)) (node (lf 18144022454287) (lf 12953559201) (lf 133605831098546) (lf 136355146301546)) (node (lf 1035923583015338118) (lf 4058707078016750108686) (lf 3293443) (lf 1035923583015338118))) (node (node (lf 17043571204103) (lf 132504104607889) (lf 6376087639) (lf 10603749406)) (node (lf 87421443301523) (lf 1116994424494424216) (lf 129758144512170) (lf 136351925076026)) (node (lf 35736342749213) (lf 1630279) (lf 7986896999) (lf 35736342749213)) (node (lf 32438747488267) (lf 14027448521) (lf 3318163) (lf 32438747488267)))) (node (node (node (lf 1335431) (lf 12685025453) (lf 102158438020455122562727954) (lf 9664503824)) (node (lf 96217938911367) (lf 1482805) (lf 133056343859362) (lf 14362632278)) (node (lf 828750302635278472) (lf 35738221912093) (lf 7449960495) (lf 117661569302606)) (node (lf 12953329809) (lf 13490512009) (lf 8255266875) (lf 12953329809))) (node (node (lf 13355835527) (lf 11879702695) (lf 16443416725) (lf 117657945423896)) (node (lf 7674638256168252850312) (lf 31339772698647) (lf 127558852591782) (lf 11677679662)) (node (lf 711654513434574986) (lf 1532063) (lf 4501537042520553046098) (lf 15704342618)) (node (lf 1482925) (lf 14832738507) (lf 1007727) (lf 1482925))) (node (node (lf 13624254603) (lf 62126769446953) (lf 4501428942933745877066) (lf 117658213859356)) (node (lf 954862087519248530) (lf 66524816023605) (lf 1117020816129196200) (lf 16107044918)) (node (lf 423355959239458838) (lf 106115557171361) (lf 136905641320661) (lf 423355959239458838)) (node (lf 12416524455) (lf 113813078204559) (lf 3227941) (lf 12416524455))) (node (node (lf 25840603750411) (lf 8855301943827497320592) (lf 6376054815) (lf 126454441230366)) (node (lf 118207768879239) (lf 67624059232283) (lf 1941613) (lf 12885639232)) (node (lf 18143888220177) (lf 127007486189767) (lf 7986798647) (lf 18143888220177)) (node (lf 102815948431499) (lf 14027448465) (lf 3342709) (lf 102815948431499)))) (node (node (node (lf 89070240874630) (lf 15906218125) (lf 133605092909203) (lf 133050571571216)) (node (lf 6420178585566483398790) (lf 12416622771) (lf 958565) (lf 15704809578)) (node (lf 17044376608779) (lf 12685107373) (lf 1974385) (lf 131955220676686)) (node (lf 417827) (lf 1044949476249747592) (lf 16443482301) (lf 417827))) (node (node (lf 92919001391241) (lf 11745452175) (lf 4353854988144777773078) (lf 128653061865496)) (node (lf 10134659219) (lf 65424633159703) (lf 66527500754985) (lf 131953073193006)) (node (lf 1286173) (lf 35738222010417) (lf 134706483716307) (lf 16241279077)) (node (lf 56628540153895) (lf 14027432077) (lf 909407) (lf 56628540153895))) (node (node (lf 11476885643) (lf 132504104607919) (lf 1810525) (lf 131951865233436)) (node (lf 30238650343447) (lf 136902151184565) (lf 4501501009324950700074) (lf 12482797626)) (node (lf 88521357582479) (lf 614467) (lf 16712114389) (lf 88521357582479)) (node (lf 15637815465) (lf 114363102445710) (lf 3162411) (lf 15637815465))) (node (node (lf 43432789794823) (lf 32439284441139) (lf 14765654176) (lf 136350046027806)) (node (lf 963857191877664914) (lf 549472143847800858) (lf 132507057873069) (lf 131954281152576)) (node (lf 10805829789) (lf 127007083520135) (lf 4722911483303528431672) (lf 10805829789)) (node (lf 129205167022219) (lf 132505178579089) (lf 85771570872336) (lf 129205167022219)))) (node (node (node (lf 4764852231) (lf 61026184060967) (lf 1744981) (lf 10200834072)) (node (lf 1187857) (lf 12685090997) (lf 4353927054535982366758) (lf 16643981347)) (node (lf 32437673615379) (lf 12953559197) (lf 132506789224625) (lf 14362124374)) (node (lf 1466531) (lf 50033081278475) (lf 16376365244) (lf 1466531))) (node (node (lf 900812294115631238) (lf 35737416622125) (lf 14430126278) (lf 86871887822876)) (node (lf 14161207443) (lf 531454995955236886) (lf 136904835915977) (lf 12885426230)) (node (lf 8117414157133615939732) (lf 576496490458251296) (lf 134156727894226) (lf 133056342933606)) (node (lf 127004935774343) (lf 1695823) (lf 8657969217) (lf 127004935774343))) (node (node (lf 918828891648401546) (lf 132503030833297) (lf 14832738461) (lf 95668115193886)) (node (lf 47830836371475) (lf 136902151184537) (lf 130307900334251) (lf 126456320278586)) (node (lf 720663361889681550) (lf 1679561) (lf 8121147507) (lf 720663361889681550)) (node (lf 8560118009301034123400) (lf 62127843434513) (lf 3244349) (lf 8560118009301034123400))) (node (node (lf 113809185431691) (lf 133603213615283) (lf 14765654176) (lf 1335350)) (node (lf 1253401) (lf 103916399648939) (lf 16175177901) (lf 14362001475)) (node (lf 88521223381137) (lf 127008023044231) (lf 136905574121656) (lf 88521223381137)) (node (lf 1417261) (lf 16174948497) (lf 95667175669776) (lf 1417261))))) (node (node (node (node (lf 9518817198302440800262) (lf 12684992683) (lf 63228026216531) (lf 113259361976336)) (node (lf 96217938911371) (lf 1089970077883973778) (lf 106994141370980030466244642) (lf 548899)) (node (lf 720660063086346376) (lf 35738222026797) (lf 7584210991) (lf 16107044931)) (node (lf 106113677861009) (lf 1646665) (lf 8255332443) (lf 106113677861009))) (node (node (lf 13355786375) (lf 495421800352890894) (lf 14295916693) (lf 105563317338136)) (node (lf 97317584773257) (lf 9002857885867424759956) (lf 127558852821190) (lf 11677491246)) (node (lf 50031738707979) (lf 1581231) (lf 1085497268139327664) (lf 136353804124246)) (node (lf 1482915) (lf 113263389532298) (lf 1056879) (lf 1482915))) (node (node (lf 2885902347) (lf 62126769446959) (lf 66526426882121) (lf 105563585773596)) (node (lf 117108525703317) (lf 66524816023607) (lf 132506789159081) (lf 827446)) (node (lf 18144022421519) (lf 12953526449) (lf 2007157) (lf 133057014022256)) (node (lf 3825541159) (lf 114912858300615) (lf 3326211) (lf 3825541159))) (node (node (lf 25840603766799) (lf 7084346957107568115856) (lf 6376087631) (lf 113260301500446)) (node (lf 118207768879251) (lf 1531963) (lf 129758144315562) (lf 12885450816)) (node (lf 18144022437905) (lf 56630151028807) (lf 7986896983) (lf 18144022437905)) (node (lf 58827831894059) (lf 132505178595529) (lf 3162467) (lf 58827831894059)))) (node (node (node (lf 1204363) (lf 15906250925) (lf 133605092925651) (lf 126453501706256)) (node (lf 113810124955783) (lf 3825639475) (lf 133056612294818) (lf 737315)) (node (lf 828750302635262088) (lf 11658630518499585720364) (lf 7449927759) (lf 13825163342)) (node (lf 7084274890716363292816) (lf 15638077641) (lf 8255135803) (lf 7084274890716363292816))) (node (node (lf 11208417415) (lf 97318524477583) (lf 1098999269653364884) (lf 10201284632)) (node (lf 7674638256168252833928) (lf 65424767508519) (lf 127008761233574) (lf 11677769774)) (node (lf 837756402579759250) (lf 1433759) (lf 4501537042520553046066) (lf 16107044954)) (node (lf 98967590600866) (lf 15906480331) (lf 1007711) (lf 98967590600866))) (node (node (lf 10403045515) (lf 62126769446929) (lf 4501428942933745877018) (lf 10469720092)) (node (lf 1237015) (lf 66524816023593) (lf 1117024664621220008) (lf 16241279030)) (node (lf 423355959239458830) (lf 106115557105825) (lf 136905641320629) (lf 423355959239458830)) (node (lf 15637749927) (lf 114363102478534) (lf 3260709) (lf 15637749927))) (node (node (lf 43432789794827) (lf 8855301943827497287824) (lf 6375989279) (lf 128653464518686)) (node (lf 118208171532435) (lf 32439015923739) (lf 62129722712109) (lf 12885729344)) (node (lf 35736342732825) (lf 113812943986823) (lf 7986667575) (lf 35736342732825)) (node (lf 129205167038635) (lf 132505178595473) (lf 3252619) (lf 129205167038635)))) (node (node (node (lf 1105927) (lf 8707709976289488486540) (lf 117661972979858) (lf 136349106503696)) (node (lf 7600842271574581174410) (lf 12685058227) (lf 1892455) (lf 16107462768)) (node (lf 32437673631771) (lf 12685107357) (lf 132507057856721) (lf 133054732320846)) (node (lf 811043) (lf 1663051) (lf 15906611389) (lf 811043))) (node (node (lf 110512261177481) (lf 11745419407) (lf 4353854988144777674774) (lf 131951596797976)) (node (lf 12013707411) (lf 531455546046693414) (lf 136905372803303) (lf 133052584837166)) (node (lf 33537319477275) (lf 292766964886405152) (lf 134706483716275) (lf 16643981413)) (node (lf 30239724199943) (lf 15906611405) (lf 576527830432464990) (lf 30239724199943))) (node (node (lf 13624369291) (lf 132503030849681) (lf 1810645) (lf 133051376877596)) (node (lf 47830836387863) (lf 136901614280857) (lf 4501501009324950503466) (lf 113262180548666)) (node (lf 10805829783) (lf 680003) (lf 16712114357) (lf 10805829783)) (node (lf 12416524425) (lf 113813011087502) (lf 3309867) (lf 12416524425))) (node (node (lf 43433863536647) (lf 32439284424723) (lf 1802400) (lf 11677319203)) (node (lf 963853893275631750) (lf 549471593488007194) (lf 15906726093) (lf 133053792796736)) (node (lf 10805829785) (lf 127008023109831) (lf 4722911483302723125304) (lf 10805829785)) (node (lf 6862972516324592599178) (lf 16174948553) (lf 86871082516496) (lf 6862972516324592599178)))) (node (node (node (lf 2617434119) (lf 61026184060943) (lf 5973385299) (lf 10939990040)) (node (lf 44532435656719) (lf 12416622741) (lf 4353927053985891008550) (lf 16644333688)) (node (lf 50029859659795) (lf 12685058205) (lf 132506990739664) (lf 126458199326806)) (node (lf 1859747) (lf 129206509478091) (lf 15839494332) (lf 1859747))) (node (node (lf 900812294652502150) (lf 62125695688749) (lf 118211594469526) (lf 10940022812)) (node (lf 12013756563) (lf 1515577) (lf 136904835915945) (lf 548918)) (node (lf 8117414157133615939724) (lf 576496490189815840) (lf 134156727894194) (lf 136354877866086)) (node (lf 127005338427527) (lf 4058707078566841499718) (lf 3162371) (lf 127005338427527))) (node (node (lf 918828892453707914) (lf 106114751733905) (lf 1810589) (lf 10603642910)) (node (lf 47832446984211) (lf 136901614182553) (lf 130307900137643) (lf 128655343566906)) (node (lf 1318945) (lf 1745097) (lf 8121147495) (lf 1318945)) (node (lf 1400875) (lf 14027448525) (lf 3350935) (lf 1400875))) (node (node (lf 87420906365063) (lf 133602810945683) (lf 1859683) (lf 12482723875)) (node (lf 48930482233367) (lf 12550824107) (lf 1080994218401956012) (lf 737347)) (node (lf 106113677893785) (lf 1035945575865450695) (lf 16712106168) (lf 106113677893785)) (node (lf 3288703019) (lf 8855378520966094717072) (lf 9664118800) (lf 3288703019))))) (node (node (node (node (lf 1138823) (lf 11611234445) (lf 50033618214931) (lf 117657408552976)) (node (lf 113810124955787) (lf 8929061900174174208146) (lf 133606435250403) (lf 13825761358)) (node (lf 828750302635278484) (lf 35738222026781) (lf 7449960551) (lf 16241279043)) (node (lf 10805780625) (lf 14027399367) (lf 8255332411) (lf 10805780625))) (node (node (lf 10134610055) (lf 11879702699) (lf 16443482325) (lf 10201096216)) (node (lf 7674638247921714299016) (lf 31339772796967) (lf 127558852821158) (lf 113261375242286)) (node (lf 102814874558611) (lf 1581215) (lf 1990771) (lf 827482)) (node (lf 1417385) (lf 128656552321162) (lf 1056863) (lf 1417385))) (node (node (lf 9597722763) (lf 62125695688721) (lf 66526426882073) (lf 10469531676)) (node (lf 810733705035423890) (lf 66524279136297) (lf 136904835670185) (lf 15435874358)) (node (lf 17044242358287) (lf 12953526433) (lf 13724918087123332661300) (lf 136355548954736)) (node (lf 7046897705) (lf 114912858300559) (lf 3350935) (lf 7046897705))) (node (node (lf 43432789811215) (lf 8855301943827497320616) (lf 6376087583) (lf 117658348077086)) (node (lf 87421443301511) (lf 33539064487979) (lf 1062978719843958954) (lf 113262583201856)) (node (lf 35736342749209) (lf 56630687948871) (lf 7986896951) (lf 35736342749209)) (node (lf 90068884532266470469812234) (lf 114912858284177) (lf 3309923) (lf 90068884532266470469812234)))) (node (node (node (lf 1335435) (lf 12684992653) (lf 118211795902611) (lf 128652524994576)) (node (lf 113811198697607) (lf 4094107701) (lf 827491) (lf 1335386)) (node (lf 1269787) (lf 12953559227) (lf 7449927727) (lf 126457662455886)) (node (lf 319523) (lf 14027399305) (lf 16443613405) (lf 319523))) (node (node (lf 13355901063) (lf 11879702671) (lf 1761367) (lf 10201374744)) (node (lf 1812127763) (lf 65424767508503) (lf 1908841) (lf 126455514972206)) (node (lf 837756402579759242) (lf 105565599940766) (lf 4501537042520552914994) (lf 16241279066)) (node (lf 1368103) (lf 14832771277) (lf 974959) (lf 1368103))) (node (node (lf 11476787339) (lf 132503030849709) (lf 4501428942933745811482) (lf 126454307012636)) (node (lf 17044108140563) (lf 66524816023577) (lf 1925227) (lf 16643981366)) (node (lf 423355959239426062) (lf 869298094524989600) (lf 16443662549) (lf 423355959239426062)) (node (lf 12416589993) (lf 936862535504150670) (lf 3309861) (lf 12416589993))) (node (node (lf 43433863536651) (lf 8855301943827363070096) (lf 14832771233) (lf 131951999451166)) (node (lf 118208171532423) (lf 549472143847866410) (lf 16175177963) (lf 126456722931776)) (node (lf 35736342732817) (lf 127008023060679) (lf 2039929) (lf 35736342732817)) (node (lf 129205167055019) (lf 16174948557) (lf 3187075) (lf 129205167055019)))) (node (node (node (lf 1543626759) (lf 1433647) (lf 133055135768722) (lf 85772107743256)) (node (lf 7600842271574581174406) (lf 12148170901) (lf 4353927054535982596166) (lf 16241279011)) (node (lf 50029859676187) (lf 12953559221) (lf 132507057856689) (lf 136353267253326)) (node (lf 1368227) (lf 50033081294923) (lf 16376496348) (lf 1368227))) (node (node (lf 110512261243017) (lf 792729753094504590) (lf 4353854987594686316566) (lf 133051108442136)) (node (lf 14161191059) (lf 531455546046693398) (lf 132506789404873) (lf 136351119769646)) (node (lf 6936696433977169445004) (lf 576496490458316848) (lf 134706483585203) (lf 128658296356966)) (node (lf 56628540203047) (lf 14832738445) (lf 8658034801) (lf 56628540203047))) (node (node (lf 13624500363) (lf 106114751766673) (lf 14832803997) (lf 136349911810076)) (node (lf 47832447000599) (lf 106115288604825) (lf 4501501008774590709802) (lf 117660227125306)) (node (lf 10805829775) (lf 811075) (lf 16443416757) (lf 10805829775)) (node (lf 15637881001) (lf 1712209) (lf 3277107) (lf 15637881001))) (node (node (lf 43433863667727) (lf 63225878470707) (lf 14765654176) (lf 11678277678)) (node (lf 963857191877664902) (lf 12685107379) (lf 15906726061) (lf 136352327729216)) (node (lf 10805829777) (lf 118211393151111) (lf 136905641238713) (lf 10805829777)) (node (lf 8633859947400709554314) (lf 14027399313) (lf 9663963152) (lf 8633859947400709554314)))) (node (node (node (lf 4764917767) (lf 495422350444281894) (lf 7852433491) (lf 95667712540696)) (node (lf 97316511015053) (lf 16443187381) (lf 128108608643271) (lf 11677384750)) (node (lf 32437673615371) (lf 12684992669) (lf 132506990739632) (lf 128657222615126)) (node (lf 10773348927599370633250) (lf 113813212455051) (lf 134156258083004) (lf 10773348927599370633250))) (node (node (lf 1812062219) (lf 35737416622121) (lf 14430126230) (lf 95667980976156)) (node (lf 14161240211) (lf 66524279136309) (lf 128108608430249) (lf 13825065014)) (node (lf 8117414155484147122316) (lf 12953559225) (lf 134156727763122) (lf 131957099724906)) (node (lf 783718705347707014) (lf 4058707078566841499662) (lf 3187075) (lf 783718705347707014))) (node (node (lf 918828892453732493) (lf 132504104607913) (lf 14832803997) (lf 102265185058846)) (node (lf 30238650327047) (lf 864792845361676440) (lf 129207851638955) (lf 131953878499386)) (node (lf 18144022470681) (lf 1745101) (lf 8121147479) (lf 18144022470681)) (node (lf 32438747504683) (lf 132505178595533) (lf 3178821) (lf 32438747504683))) (node (node (lf 96216999387271) (lf 133603213598867) (lf 63229100089443) (lf 12483584058)) (node (lf 88520954929301) (lf 846779546229620890) (lf 7584211051) (lf 827459)) (node (lf 10805813401) (lf 963883583378350214) (lf 16712007864) (lf 10805813401)) (node (lf 4094009387) (lf 1728595) (lf 102264245534736) (lf 4094009387))))) (node (node (node (node (lf 1204359) (lf 15906218155) (lf 63228026183699) (lf 9664413712)) (node (lf 113811198697611) (lf 1089973376418857106) (lf 128658297348258) (lf 14362001443)) (node (lf 828746454143238280) (lf 35738221977629) (lf 7449960527) (lf 16643981379)) (node (lf 12953329817) (lf 15638012103) (lf 8255266907) (lf 12953329817))) (node (node (lf 11208351879) (lf 97318524510351) (lf 14832803989) (lf 113259898847256)) (node (lf 7674638256168252850316) (lf 31339772796951) (lf 1044962122311188646) (lf 117659421818926)) (node (lf 102814874558603) (lf 1532079) (lf 67627683438643) (lf 15435874394)) (node (lf 1482921) (lf 14027432139) (lf 1007735) (lf 1482921))) (node (node (lf 11476770955) (lf 62126769446957) (lf 50033349713947) (lf 113260167282716)) (node (lf 954862087250813074) (lf 66524279136281) (lf 1080992019110232232) (lf 15704342582)) (node (lf 144132232251097102) (lf 12953460897) (lf 16712114419) (lf 136355683172466)) (node (lf 11879653543) (lf 114912858267791) (lf 3178789) (lf 11879653543))) (node (node (lf 43433863553039) (lf 8855234388183685070992) (lf 6376054863) (lf 10603937822)) (node (lf 118208171548823) (lf 67624059232307) (lf 129207784521898) (lf 117660629778496)) (node (lf 35736342749201) (lf 118211393167559) (lf 7986798679) (lf 35736342749201)) (node (lf 129204361732267) (lf 16174948559) (lf 3342691) (lf 129204361732267)))) (node (node (node (lf 1335443) (lf 15906349229) (lf 133604958691475) (lf 131951059927056)) (node (lf 113811198828687) (lf 7852236853) (lf 860261) (lf 15436374118)) (node (lf 17044376608787) (lf 12685107381) (lf 7449731119) (lf 128656685744206)) (node (lf 352291) (lf 15638012041) (lf 16443613373) (lf 352291))) (node (node (lf 13356032135) (lf 11745452199) (lf 4353854988144777773126) (lf 126454038577176)) (node (lf 3422773267) (lf 30239992635415) (lf 66528037642343) (lf 128654538260526)) (node (lf 837756402512576650) (lf 1581121) (lf 4501537041969656250418) (lf 16643981402)) (node (lf 30239724216359) (lf 15906513101) (lf 974943) (lf 30239724216359))) (node (node (lf 13624270987) (lf 132503030849705) (lf 4501428942383386017818) (lf 128653330300956)) (node (lf 17044108140551) (lf 106115288703129) (lf 4501501009324950700106) (lf 105565599039546)) (node (lf 423355409148067854) (lf 581699) (lf 16443662517) (lf 423355409148067854)) (node (lf 11879653513) (lf 114363102478478) (lf 3326245) (lf 11879653513))) (node (node (lf 25840603750407) (lf 1466419) (lf 1802448) (lf 133051511095326)) (node (lf 711652314142883974) (lf 549472143847866394) (lf 132507057873101) (lf 128655746220096)) (node (lf 35736342700049) (lf 118210990497927) (lf 4722911483303528562744) (lf 35736342700049)) (node (lf 129204361715851) (lf 14027432081) (lf 83572547584016) (lf 129204361715851)))) (node (node (node (lf 2617368583) (lf 26941189316623) (lf 133055269986450) (lf 86871619387416)) (node (lf 7600842271574514024582) (lf 16443154611) (lf 4353927054535982596134) (lf 16241680498)) (node (lf 50031738724379) (lf 12953559213) (lf 132507057660081) (lf 14362034262)) (node (lf 1400995) (lf 58829979639883) (lf 16376496316) (lf 1400995))) (node (node (lf 756688309946753158) (lf 1450033) (lf 118211661586583) (lf 136349643374616)) (node (lf 12013723795) (lf 531455546046595094) (lf 132506789404841) (lf 12482723894)) (node (lf 8117288054694580748428) (lf 576496490458316832) (lf 133605898215603) (lf 131956831289446)) (node (lf 127005338443943) (lf 15906480269) (lf 8658034753) (lf 127005338443943))) (node (node (lf 7453250302387237781643) (lf 132504104607917) (lf 1810637) (lf 10940039198)) (node (lf 30238650327059) (lf 136902151184553) (lf 130307900334283) (lf 12482986042)) (node (lf 10671546511) (lf 11953940565911115726914) (lf 1117027414004367540) (lf 10671546511)) (node (lf 15637749897) (lf 44535523123217) (lf 3309875) (lf 15637749897))) (node (node (lf 96216999387275) (lf 92487031319405306755432466) (lf 1704096) (lf 442403)) (node (lf 963857191810515078) (lf 12685107371) (lf 16175177933) (lf 13825065027)) (node (lf 12953329823) (lf 127007486173319) (lf 16712106216) (lf 12953329823)) (node (lf 8633913990596238000266) (lf 132505178546321) (lf 10939924496) (lf 8633913990596238000266)))) (node (node (node (lf 9597689991) (lf 495422350444281870) (lf 14832804051) (lf 10200989720)) (node (lf 88520417992841) (lf 16443220149) (lf 128108608643239) (lf 102266258800686)) (node (lf 50029859659787) (lf 7084401006900703232156) (lf 132506990543024) (lf 131955757547606)) (node (lf 1384611) (lf 129206509461643) (lf 1056891) (lf 1384611))) (node (node (lf 2885804043) (lf 62125695688745) (lf 14430027926) (lf 10469425180)) (node (lf 14161436819) (lf 35737953558569) (lf 136905372803273) (lf 14362001462)) (node (lf 1302559) (lf 12953559217) (lf 1099011914909499570) (lf 133056611369066)) (node (lf 1035920284480454790) (lf 4058707078566841466894) (lf 3285391) (lf 1035920284480454790))) (node (node (lf 1171471) (lf 132503030800529) (lf 14832738461) (lf 105563719991326)) (node (lf 47832447049751) (lf 1116998273120764072) (lf 129758144512202) (lf 133053390143546)) (node (lf 18144022470673) (lf 14228750536) (lf 8121147447) (lf 18144022470673)) (node (lf 58827831877675) (lf 114912858316945) (lf 3342675) (lf 58827831877675))) (node (node (lf 113809185431687) (lf 837768498751226002) (lf 106993846205060452603936802) (lf 12885426211)) (node (lf 101715631349911) (lf 1548349) (lf 7584211047) (lf 15435874371)) (node (lf 10805813393) (lf 1035941177416278150) (lf 136905574121656) (lf 10805813393)) (node (lf 4094042157) (lf 50033618231379) (lf 105562780467216) (lf 4094042157))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1d26122824b0d41 0x1d242fc82430bfd 0x13fc280870c8e93 0xf4c1c283ce8e97) (w 0x1d3e1b084388e9b 0x1ab23a8c55b0929 0x1ac23a9c7370a06 0x1d4e3a984ff0a1a)) (q (w 0xcea3aac063043d 0x4840a447578482 0x1d6e02680908eb3 0x128a3aec24b0675) (w 0xb3419d475f890a 0x1c9c09086d88ec3 0x1d962c585b28ec7 0xaca3b3c4ff0b65))) (q (q (w 0x72c26547698586 0x1db601283d08ed7 0xf7e1ef83e506bd 0xcea1f2c1b50439) (w 0xc14328476f8486 0x1dce1ef83ca8ee3 0x1b5a3bac0e9087d 0x1c6a3bbc5870b12)) (q (w 0x1cda3bcc55b0aba 0x1c8a3bdc4fd0a0a 0x1de63bc873b0ace 0x1a9a3bec1210295) (w 0x1b323bfc6b50aba 0x1afa3c0c55d0ad6 0x1e063c087230abe 0x1e0e2ad855f0d89)))) (q (q (q (w 0x1e0c36685690e75 0x1e160f1821e8f07 0x1e1e0cc827d0021 0x1e2638b83730e4d) (w 0x10fa3c5c3e907a1 0x12bc24c478d870a 0x1e4625785728f1f 0xe141bf83dd06bd)) (q (w 0x1e56068814c8f27 0x165a3cbc29104fd 0x146a3ccc203040e 0x151c29e479b89da) (w 0xc6418986ce8f3b 0x1e861f384768f3f 0x1e8e19283230cb1 0x11da3d2c0e70205))) (q (q (w 0x118433347a787e6 0x1a3634680108f53 0x1eae36b8125024e 0x42340c6810021) (w 0xf841af467d8cfa 0x1ebe22b84530f5b 0xf2a3d8c47308ee 0x114c1af47b386e6)) (q (w 0x1c5a3dbc4570f6b 0x4aa3dcc46308ce 0xd7a095c12d0016 0x1eee372812d87b6) (w 0x1ef633184690e11 0x1ef423584670cc9 0x155c1d785948f7b 0x157c35e47bf86be))))) (q (q (q (q (w 0x15ac33247c18e2a 0x19e400847c38cb6 0x1afc16187228cf3 0x1ec435e47c58dce) (w 0x9dc2df85d48f8f 0x1a240d545bf8b96 0x19942ae86708b97 0x196c2af86708bab)) (q (w 0x19b428086628d13 0x6742e285ce8f93 0x173e2a3857a8b8b 0x1f2e37280850d01) (w 0x1f3637a85590de5 0x1f3e35c855f0de9 0x13823e8c5470a75 0xfcc3db47d3890a))) (q (q (w 0x19c23ebc66d0fab 0x11ba3ecc65f0b6e 0x12fc3db835f07da 0xd9c1e847db8aa2) (w 0x1f7e201844a8fbb 0x15da3f0c5b70e45 0x16e437a47e38a8e 0x12cc38d47e58b6a)) (q (w 0x13dc28f47e78e3e 0x1ab425986b08fd3 0xf2c02780908fd7 0xea41af47ed87a2) (w 0x1ca23f7c4750796 0x1dde3bb86db0b16 0x19923f7c3db0fdd 0x119438b47a98f52)))) (q (q (q (w 0x19aa3d4c7a908d2 0x198a3f8c66d09fa 0x19aa3f9c6690a16 0x19323fac6630a0e) (w 0x1b7a3fbc6d9060a 0x1b923fcc653060a 0x119439747fb8a1e 0x19d400847fd8ce2)) (q (w 0x1c24285871a8fff 0x1a1634280109003 0x200e337847d0cd5 0x10f23c9c7930a41) (w 0x72c2904805881a 0xe2c2644807838e 0x1cf2404c51f0a3a 0x1ac2405c50509fe))) (q (q (w 0x1aba406c73d0a12 0x2036406850309fa 0x203e02984e30915 0x2046101820f09c5) (w 0xbc2409c37707a1 0x16943ab481583c6 0xbba40cc15b102f 0xdd41e8481b84ea)) (q (w 0x207e0e68262903b 0x208636081b50e4d 0x171c411c5ed0b75 0x15ba412c19d0006) (w 0x8dc1104827895a 0x20ae12082209053 0x20b63a082c30ddd 0x16ee2de85bb0005)))))) (q (q (q (q (q (w 0xbb22dec02d07a1 0xb1c15b482f84ea 0x20ce0ad83369063 0xcea41ac7c5066d) (w 0xb0c31b4837846e 0x78c35a48398582 0xb0c350483b8dc2 0x6d415b483d8d3a)) (q (w 0x21061638570907f 0x88a421c3e306bd 0x66c2444845836a 0x13402784e68913) (w 0x21260da8220908f 0x1382425c2c30675 0x150c295484d89da 0x21461828336909f))) (q (q (w 0x1662429c2750565 0x13b42ca485585fe 0x2166122821c90af 0x14ba42dc2c30cbd) (w 0x91410f485d84ea 0x218606882b490bf 0x9d415a4863858e 0x219e06582b690cb)) (q (w 0x1652434c5430b31 0x13ea435c59b053e 0x13a42cd45178a2e 0x21be25a851a90db) (w 0x205a438c2ff0671 0x10942cd48738586 0x21de1f3846e90eb 0x21e6045808f0ffd)))) (q (q (q (w 0x166243dc5a50eb9 0x904307487d8aa2 0x854121887f8d62 0x21fe3a4887e9103) (w 0x11da441c5430add 0xb1c37a488582aa 0x134c17f886c910f 0xda41e8486d85e2)) (q (w 0x222e06582b89113 0x10fa446c367087d 0xd7c20f846f0786 0xf4a447c88d087a) (w 0xf843dd489186e6 0x23c1e747bb8dca 0x22561b383ca9127 0x1f2e372808b0f95))) (q (q (w 0x21b2136c1a904d9 0x1322436c5b10b56 0x132628d851f03a2 0x21b244bc0530749) (w 0xe4c37788970752 0x1ba244cc6cf021a 0x2276372889b88c6 0x14c1d1489f8736)) (q (w 0x118444786e69143 0x227e44f88a10dd2 0xc7a450c32b0255 0x228435048a38412) (w 0x227c377889903c6 0x5c423a48998d9e 0x11941d483a70cbe 0x227c02986e9074a))))) (q (q (q (q (w 0x2286194865e913f 0x227c44c86e908ca 0x227e1c2835e9133 0x21b2452c5af1061) (w 0xe6c08b86ef03c6 0x1b3c35086430752 0xca41958171111e 0x1194373865f02b2)) (q (w 0x226c37286e908c2 0x1fba0acc3931132 0xf241ac835d02aa 0x223c0ac84650cbe) (w 0x227437484610dce 0x1fbe27386ee82b3 0x1f2c20687bb0795 0x56423086e707a6))) (q (q (w 0x119432f84630dca 0x118437384410dd2 0x107c1af440d8dd2 0x1ba244cc78d10db) (w 0xc7a44ec6e708c2 0x22141e748a78526 0x118c37284650cbe 0x9a2454c1590dd2)) (q (w 0x1fba134c26b034a 0x6d410e81db03c6 0x1b3c35087490d72 0x102c24483290656) (w 0x16c41b9843d0dda 0xfa420687bb02b2 0x22a437283e70de2 0x19c10f4159913a)))) (q (q (q (w 0x56644d815884d7 0x56432f84650dd1 0x103613a852c82b3 0x1fbe0ac815308ed) (w 0x197a44dc15308e5 0x1fbe37484650fde 0x126415d84ad0af9 0x22a62d885af056e)) (q (w 0xb72452c1b51149 0x75426348ab8522 0x226a456c5770af6 0x197c21c88af883e) (w 0x1fbc3dd815908ca 0x22a23ddc6e908c6 0x1a840da81590196 0x1fbe232865f0656))) (q (q (w 0x1bd4452832b0d41 0x197c0ac80cb0fde 0xdcc376862308ca 0x39c35c87bb06c2) (w 0x118c23286e50cbe 0x56644e81590dd2 0xf2a096c3e10259 0x186c00847bb87ce)) (q (w 0xc41185dc8c37 0x9cc41247ef86ae 0x118c397482384e2 0x67c008489d8e2a) (w 0x22a61f9835e833f 0x22c636084630d79 0x22ce31384630c55 0x11ca45ac47b0a75))))))) (q (q (q (q (q (q (w 0x1c2245bc477075a 0x1ee63dc870b08c2 0x1b5a45cc1b50571 0x192245dc6d508c2) (w 0x1aa245ec717022e 0x18aa45fc6a708c2 0x1caa460c62908c2 0xd7a461c71f08c2)) (q (w 0x109429c40338066 0x231e1828338918b 0x15ea464c59f066d 0x17ea465c57703aa) (w 0x233e34e88cd80c6 0x1caa2dfc5bf0339 0x34c0a448d18b16 0x16ca46ac46911a7))) (q (q (w 0x162c3ef48d78ab2 0xe541cc87ee91b3 0xe2c1c284a891b7 0x237e242853891bb) (w 0x6aa470c20f0b29 0x232c2ca8299041e 0x16dc19b48e38af6 0x11cc0bf83fa91cb)) (q (w 0x239e1ae835b08de 0x1482474c25d0a39 0x48422648eb8966 0x10141ff87ee91db) (w 0x10161f688a887ff 0x161c1cb81150899 0x22a61cb84d48fdf 0x522477c0650295)))) (q (q (q (w 0x57c30a48f18226 0x7c01d48f38bde 0x16ca01dc0ab014e 0xe4c22748f58a1e) (w 0x23e63a4833a91ef 0x137a47dc55b0b65 0x53247ec39b09e6 0x13c40d548ff80ca)) (q (w 0x232c45682911203 0x13b435849038af6 0x37c0a449058b6a 0x24262a68538920f) (w 0x56c0a4490b890a 0x243e2578750921b 0x22b2488c6b10ea6 0x240613c88cb1202))) (q (q (w 0x1e5c2bd49138cea 0x14f421e80b71202 0x244435649018a92 0x10e41b0891189da) (w 0x1ad42a6853908f6 0x1ec2480c6751202 0x144c2bb4915830e 0xf2c2a488ad122f)) (q (w 0xc8434f49198702 0x53c15a8121107a 0x1a7402f865901be 0x24763b2869e9237) (w 0x9bc353891b0652 0x1eec3a9854d0a7a 0x159c1e989190d6a 0x240435388bf0702))))) (q (q (q (q (w 0x16ca480c6a90d5a 0x244c48e491988c6 0x142c23185490ace 0x244e2a4853d0d5a) (w 0x244248dc1f10f0d 0xd942a6853908f6 0x244c35a86ad0d4a 0x1a941bf84390d4e)) (q (w 0x1962480c6a91202 0x1d4c2d949118652 0x240426b89089227 0x247e1b283ba9203) (w 0x10f2490c11705dd 0xefa491c439005a 0xa41e5492580ca 0xbd448e4927879e))) (q (q (w 0x1d4c48ec7b70b32 0x248c35385670a7a 0x1ab448084ed0a9a 0x1aa44808923117e) (w 0x210622288409203 0x2402494c3e7124d 0x121448149019216 0x1ad42a485390a7a)) (q (w 0x240633a8901120a 0x240e491837f0871 0x24ae1e589270701 0x24b634e85690b65) (w 0x24be1d783b308dd 0x13cc1af493186be 0x112a480c9011267 0x108445649358242)))) (q (q (q (w 0x2404279893786be 0x24ee20589309273 0x108420f891708dd 0x240449c84ef06be) (w 0x178c2f685dc9273 0x1114217435786ae 0xd7c20f846e8bbb 0x20f249ec901125e)) (q (w 0x15cc3d885990682 0x25063a48338927f 0x61c17f89438d42 0x18743d8859902b6) (w 0x156c1f4893f088a 0xd5a49fc6b1095e 0x10bc1ca84830886 0x1a941b283bb092a))) (q (q (w 0x1a9c49e83d5127e 0x108420f86a9117e 0x24bc1af84190816 0x1a8c3588753095e) (w 0x133429286ab0ce6 0x156c482890107fa 0x13b435689390d6a 0x12940e4857c86af)) (q (w 0x238c2cc442f8976 0x13cc2a3835f083e 0x238e2b5869c8887 0x24e633a84431201) (w 0x128c252802f06f9 0x24fe1bb84aa927b 0x1dae251876b0955 0x25024a2c93b1201)))))) (q (q (q (q (q (w 0x56c35286a107d2 0x11cc28082ff0682 0x14ec48e859908de 0x24044998421083e) (w 0x12144a2877f117e 0x1aa449c83570d62 0x1dfe259857686af 0x1ad21abc4ed06ad)) (q (w 0x19d41ab89050886 0x61c30e43579202 0x110e34e883d058e 0x22b2480c5470b29) (w 0x3440a4491d8a8e 0x25163db89009273 0x1d424a3c177116d 0xe6c26f847b0e9e))) (q (q (w 0x240c35a835f06ae 0x247435a84af0ea6 0x16ca3a8c6ad0d62 0x252635a855b0b6a) (w 0x11cc1f7815b1281 0x1a7c18686a108de 0x166c17f89490b16 0x1aa43a888bf0f6e)) (q (w 0x1d4c1af86ad06ae 0x1ac448e86b50b6a 0x24761f684c88ea3 0x204428d84c10355) (w 0x165c1d483ad0526 0x25062a389010a7a 0x19d44a084050991 0x1d463a8835f06ae)))) (q (q (q (w 0x22b24a0c0650779 0x162c49049498a92 0xbfc17a863d0d3e 0xad24a5c59708ba) (w 0x244434f494d81be 0x23b62c588ec9223 0x1d424a7c3650929 0x45c48849518a9a)) (q (w 0x252c2ca4911822a 0x14f4137875106ae 0xe8a3a8c6a912a2 0x252e27084df00aa) (w 0x15344a8c4530b29 0x25563db859492a7 0x255e17c820303e5 0x25661d483a708dd))) (q (q (w 0x1d424adc3730871 0xea42cd490b9216 0x1544ab890b06be 0x1f4c242854109be) (w 0x19d633a83570ea2 0x23ba3a8c4b30a35 0x156c48c490b822a 0x2576160833a9233)) (q (w 0x25164a285b50d69 0x18f24afc0650bf1 0x121a4b0c44b1222 0x66414244878336) (w 0x6f60ca81bc850b 0x122a0e0c1950381 0x664141448b8336 0x7ce0cb81f28507))))) (q (q (q (q (w 0x7d20fbc19703ed 0x6540df41f5832e 0xa1e0cc8286837f 0x9fa140c1990501) (w 0x6643cb427f8332 0x21fe197887e8f2f 0x255a43cc08510f1 0x63c0f249578332)) (q (w 0x7962488544831f 0x102213bc19104ed 0x64c240440986a6 0x11fe0c9847e8903) (w 0x2012241c1930905 0x11943ac449181c6 0x201622a88e68a8b 0x236a407c19b101d))) (q (q (w 0x11ac47748db86a2 0xffe1a983fe91cf 0xa4b1c56b0b65 0x170c00145c18b82) (w 0x170e2e3819c8007 0x6722e3c5c90339 0x17b42f1419d8b9a 0x17362f685d08b93)) (q (w 0x17022e3c5eb0b8d 0x176c00145c18bc2 0x6560ca80108007 0x420d1c1a30021) (w 0x65c008419b8336 0x6660cc8010832f 0x420d0c1a10021 0x1a3c00845d18cae)))) (q (q (q (w 0x178634b80108bb7 0x422f1c6930021 0x1a6c00845eb8c76 0x18ee34880108bdb) (w 0x6aa008c5f70021 0x340d540098012 0x3e00781aa801b 0x11fa0d5c3550901)) (q (w 0xd54241447f86aa 0x6ae24681aa8903 0x120223fc48d08fd 0xebc28b4481891a) (w 0x145e2af87688907 0x23b22fbc469120d 0x144407465788ca 0x1a3e2af886280a3))) (q (q (w 0x2552348c46111b1 0xd5c33a835f0842 0x14c44ac84de8d27 0x1a6e1ab89548d2f) (w 0x19d434983570d2d 0x1edc23743578d36 0x14141cb891e8ceb 0x161c28285b28d27)) (q (w 0x1a9c2b383570d5e 0x1a5e356835f0816 0xf541f386930d49 0xd5c24385388d27) (w 0x166234dc35f0a9a 0x1da62db86a10682 0x1da435a8693126d 0x1ab423784730d2e)))))))) (q (q (q (q (q (q (q (w 0x107c1ab86af0d52 0x102c45f86a70842 0x662349c35f0d36 0xcda34bc00d0012) (w 0xb34428469b90aa 0x23662c385b2901f 0x1122476c87907a1 0x2fc29d4907872e)) (q (w 0xecc28f491f8826 0x104c49d8954926f 0x14e429d835d017e 0x24ee3498357090e) (w 0x11bc1ed89190d49 0x1ab428286b508ae 0xd5c35785870d26 0x259627b84c89233))) (q (q (w 0x24ec2a389190d51 0x259e2b4869c9233 0x1a722b8c4430ae1 0x25ae218896981aa) (w 0x113a4b6c12105dd 0x13dc48e496f872e 0x247635a85b50d62 0x24722ebc5c10bad)) (q (w 0x1a4c49d89190a8e 0xfb44a286b08d27 0x187248cc46f075e 0x23e4350491d91aa) (w 0x24ee08a85f691f3 0x1502462c41f1189 0x23624a2c53b0842 0x141c2d949718a0e)))) (q (q (q (w 0x25d60a5865892e7 0xf2c4bbc04f0749 0x157c34e497987a2 0x25f647185b292f7) (w 0x248c07e889b01dd 0x25fe0598473087a 0x25fc4bec97d0d4d 0x14f42c385070856)) (q (w 0x260e2ae85b29303 0x26161ab86af0a0e 0x1a9c21c83610775 0x11bc35a83d5130a) (w 0x161c1cb89810a92 0x114c35785070d52 0x25f24c0c35706be 0x10ac43b897f101a))) (q (q (w 0xd5c35785870a7a 0x2604352835f08a6 0x25fe149827e92fb 0xd7c2a6897d0d51) (w 0x260606988f092fb 0x1a9c35288e312e1 0x25f435786a90816 0x1aba4c2c35706be)) (q (w 0x13ea4c3c80d11b2 0x262e2cc8989841e 0x238c4c3498d92a2 0x1a9c354898510ee) (w 0xd7c229897d0816 0x118c35448e386ae 0x256c45f497d8d4a 0x261420588be930b))))) (q (q (q (q (w 0xd7c34988e312fa 0x26162a4877e91c7 0xef24c3c40b12b5 0x257e1ea83f912be) (w 0x1d824c7c9110899 0x25024c8c61d0e92 0x5fc23a499387b2 0x265e02681f4932b)) (q (w 0x1ffa4ccc8370a3d 0x266e006800f0012 0x250432c89471285 0xbfc2fc88b702b6) (w 0x1ac440686a5072e 0xebc1f683db0b36 0xd5c35783d507de 0x166a4a0c8e308ae))) (q (q (w 0x250423749438682 0x23524a0c8e308ae 0x187431e899d822a 0x267e0ad81870302) (w 0x166a45ac26f1169 0x37c0a649a1861a 0x26962c485b29347 0x1aa241ec83d0675)) (q (w 0x104422049419282 0xdcc1e8887901d6 0x1194352865907b6 0x250435488bf08c6) (w 0x11ca43cc69311c6 0xd5c4c647698ed2 0xd5e1af84530a9a 0xd5c4c287690d69)))) (q (q (q (w 0x21e41af84530a9a 0x21e448c83578d26 0x267c32c46938f6e 0x14a23b4c1770d4e) (w 0x160c2d9487988fa 0x24660af88e691c7 0x1f7a203c40711b5 0x32c0a447df8b06)) (q (w 0x14042d94941887a 0x14a24d3c6a5133f 0x11142b849a988f6 0x1f7a2b8c1870c3a) (w 0x109445649ab9222 0x187408a88d2935b 0x45c22548d38cb2 0x26c61c083d0935f))) (q (q (w 0x24ac1d2804f000a 0x111406984309367 0x5f40b8861d0cb2 0x5d40c288d2936b) (w 0x1962469c15b07f6 0x56c194869d0bee 0xd044348570936f 0x1a843a488c68ae3)) (q (w 0x24444db869f0ae2 0x26d431e88d307d2 0x1ed4237847302b6 0x1acc20186b10ab2) (w 0x16622b8c6b50d26 0x15644d348698842 0x1ac434986b30b06 0x187449c869c91a7)))))) (q (q (q (q (q (w 0x269e0ad81870f46 0x10f44a0889b0cb1 0x108443885989283 0x269c35087491282) (w 0x11cc0ad86b11222 0x1a824a0c46f07d2 0x6040be89919322 0x234c1f489410c7a)) (q (w 0xd7c237847302b6 0x1a9c35886b50f6a 0x1ed423945718ae2 0x2506065843e91a7) (w 0x1e4635682cd0f21 0x18f24d3c4ed1295 0x17e4485c6591216 0x6140b9817d136b))) (q (q (w 0x56c222861d136f 0x26de0ad89b69373 0x26e44db896b0c39 0x21dc35285590806) (w 0x5cc0be890a92d7 0x5dc48549b782b6 0x1962485c15b0302 0x32c44d89b991fe)) (q (w 0x17e443b86a5087a 0x56c3da846f07f2 0x1acc3da896b0d4e 0x26dc352496b8d26) (w 0x11bc1fc85f910ee 0x25ac210869a936f 0x26dc30e82cd02b6 0xfe42fc890b0d42)))) (q (q (q (w 0x21dc352835f08de 0x1ad42b888d30f6a 0x1a6e2c085b28ae3 0x1aa2469c2bb0675) (w 0x16142d945718ae2 0x5dc0ba89909217 0x1964239815b02e6 0x1a9443b86b108ca)) (q (w 0x1ed42b886a908c6 0xe5c1dd45718d6a 0x23bc2fc496b8a0e 0x26462ac897291df) (w 0x1a724dbc99f0d61 0xa644cd49bb8aca 0x15ec2ca859909ea 0x5324dec5511196))) (q (q (w 0x1ed44de49bf81a6 0x26224e0c35f0ae2 0x15442ca8599122e 0xd7c2b887b508de) (w 0x234c2bd45719382 0x26264c585948f6b 0x15442ca498b8aa2 0x270e1fe843c9383)) (q (w 0x271634e81151271 0x1efa4e3c29f0b35 0x15c41ae83af10d6 0xa7c2ab47bf8d26) (w 0x1edc3df846e9393 0x272e2c184488f7f 0x27262ca89c90b35 0x241a4e6c3a909bd))))) (q (q (q (q (w 0x160c4b949cf87fa 0x274e073843c93a3 0x117e22e845f06bd 0xff422449d58b36) (w 0x2766104859a93af 0x10fc21c80b90829 0x128a4eec36d13b7 0x1ad24efc36d096a)) (q (w 0x11ec29549919322 0x278e1b684a293c3 0x252a4f2c36d087d 0xe1428d49e786b2) (w 0xe2c28e49e9870e 0x39c21f49eb8a3e 0x27be205843c93db 0x14e24f8c48509bd))) (q (q (w 0x12a24f9c54d0816 0x153c29d49f586da 0x27e627689e893ef 0x10e24fdc02b0379) (w 0x71c0de49fd86da 0x280614b827e93ff 0x280e25583870949 0x2816103805503e9)) (q (w 0x12144f883a91295 0x28261bc843e940f 0x10e2505c2930505 0x14ea506c4ed13d2) (w 0x165a507c54f04f2 0x11ba508c94b0a62 0x101423a4a13880a 0xe8c0058412942b)))) (q (q (q (w 0x28663d38692942f 0x11bc1f983ed0ae1 0xd6c1c289da9437 0x287e50d89b6943b) (w 0x27723dfc7a70f7d 0x32c4e149dd86b6 0x1efc4ee89129387 0x1aa42c189ab0d4e)) (q (w 0x11443db845b0c7a 0x1ad4359855908e6 0x20342c088d68f7f 0x272427984f70d5e) (w 0x235e1ae86b50d66 0x15c2489c4f71391 0x110c19d48d791ae 0x56c35a86a10e92))) (q (q (w 0x267c2c2869f0642 0x286c23786b107ea 0x1efc35a86b30ab2 0x12d424448d791ae) (w 0x13b43cd894b133f 0x1aa42c189909393 0x27244db49918d66 0x1aa42c189910d5e)) (q (w 0x235c3db845708da 0x1acc2ac83b90f7e 0x235e50c87bf8d6a 0x5b441e4991936e) (w 0xc842fc86a10e92 0x11cc22d863d07ea 0x1ac241ec6b10d26 0x20f423b47918f22))))))) (q (q (q (q (q (q (w 0x1ad44c8858b0d3e 0x25ec46b87bf0d52 0x12d43cd483d8d6a 0x142c28386ad0d5e) (w 0x42c05880c891af 0x11143c840b18212 0x2646188899a8f23 0x287a4dbc3970779)) (q (w 0x1a824bdc6b512f6 0x5cc0bb861d0f22 0x1e4449286588f23 0x1ad43af86ad06ca) (w 0x286c3588501107a 0xe2c1ea897b0b4e 0x1a4c1fa85f9070a 0x161c357846f0f7e))) (q (q (w 0x1a7a3c8c97b0d52 0x26e42c589258652 0xfd43c685f90196 0x1e44353846f0d52) (w 0x20f40ad87bf0d26 0x235c35845f992f6 0x260c35a47918a02 0x1efc349846d0f22)) (q (w 0x24923c8c83d0bf2 0x1a841668337060a 0x1ad40b981770c3a 0x17e422d863d02b6) (w 0x270c22548d7907a 0x196408a8149124b 0x18f4228815b11ae 0x20f42fc86a908b6)))) (q (q (q (w 0xcea3c8c7910d4e 0x614477497b90fe 0x45441e898382b6 0x116c31e88d70cb2) (w 0x56c48e85f90d52 0x235c32c8115107a 0x17e4354845b0c7a 0x28441878990923b)) (q (w 0x13b43cd8a0d0986 0x1ac41249b986b2 0xc1c12480cd019e 0xcec0a4814b03fe) (w 0x1a8c35582cd066e 0x260c30e815b0ce6 0x196422d863d022a 0x11b44dc86b111ae))) (q (q (w 0x1abc48e86a7107a 0x162c34f86930b0e 0x1efc2fc86a90f22 0x23ba339c6b50772) (w 0x45433986a10312 0x18f435488d70cb2 0x20f40ad85f908b6 0x19ce0768a088bf3)) (q (w 0x6f2355c1cd0af9 0x13dc2ca4791805e 0x12943c884a28f7f 0x137a41ec42f0f23) (w 0x12e425148d789de 0x247625c89e291df 0x146a4c1c86d1205 0x44c17849b989de))))) (q (q (q (q (w 0x13d4408859a9387 0x2866499859a93c7 0x6f250dc2d90af9 0x12cc41e4a1f8392) (w 0x13d4188859a9443 0x154c18785989447 0x1aa447186b2944b 0x13d418e859a91c7)) (q (w 0x266c23d842e944f 0x28a62a185530a52 0x13b426086ab0a39 0x28ae10082628d57) (w 0x28b61ad835d0ae1 0x1fae28585010fd5 0x137a517c12111cd 0x11ec2704a31893a))) (q (q (w 0x150c51485290406 0x1edc279859b0b2a 0x11ec4a54a338ae2 0x150c514852909ea) (w 0x28cc1ac84b90aee 0x158c2fc85830772 0x28a635486b30806 0xb4c4b4c9690c39)) (q (w 0x266a519c5530af6 0x13cc27a8571098a 0x14b4157869c946b 0xe4c27242af8a86) (w 0x11444cd84490f32 0x28d415785951196 0x100c2b185831466 0xabe2b184ad0932)))) (q (q (q (w 0x23da296c2db12d1 0x18f434f84e5022e 0x166c5138a230406 0x116c4b044e589ea) (w 0x14b44cd84e508a2 0x100c2c18a330afa 0x142c1b28435055e 0x100c51486ad0912)) (q (w 0x17e435986a90ac6 0x158451886ac855f 0x15c427989590b66 0x1acc2c187eb070e) (w 0x1a9c51686a913b6 0x1e6a157c5f9055e 0x140447144e5880a 0x28b415784e50d62))) (q (q (w 0x1aa2157c6b31376 0xabc35786b313a2 0x101a157c6b31376 0x10144dc44018802) (w 0x14b61ea851e880f 0x14f22b8c3ad06bd 0x165a471c54b04f2 0xa644c848f789f2)) (q (w 0x247e48f853892c3 0x11ba48ec4851239 0x1fac49649698716 0x151c2bb84b90d5a) (w 0x1fae2fc82af0d26 0x4a421f800501dd 0xbf419480bd0826 0x14ec169853d09b2)))))) (q (q (q (q (q (w 0x25842cb8a350522 0x28b43f5858b0d3e 0x116c1c388cb0af6 0x15dc1c5846f0d52) (w 0x17e415786930a8e 0x161c4b389728fd7 0x1ab435487eb0d5e 0x1a4c2a385770972)) (q (w 0x128a157c5f9055e 0xe6c1af45f986e6 0x1fae10381f28d5b 0x1db61ba876d087d) (w 0x24b61ad85511159 0xdcc4ed841f1379 0x1e43ff496792b6 0x13d42cb497380fe))) (q (q (w 0x26e60138a1e9323 0x15da4c5c98b06bd 0xd9c4ed49bb8b1a 0x1341e749bd86b6) (w 0x28a61cf84e713a3 0x266a46bc39b11ad 0x125a518c317062a 0xf2a0d8c4b10362)) (q (w 0xe7c1e744b1870e 0x1ffe4b987ff1467 0x102c51ac5490a71 0x210e1ee8842946f) (w 0x10f244ac3e31129 0x2dc3cb4a398822 0x28f60e685209477 0xdcc3d9897707a1)))) (q (q (q (w 0x28fe06f854492ef 0xd64520c36712f1 0x291625b88e89487 0x21b2523c4ed13d5) (w 0x12e42bb4a498752 0x10fc05c895a9497 0x71c2544a4d86e6 0x1ffc4b9881c949f)) (q (w 0x10fc0e589fa8fff 0xdcc255881d8946 0x244e1ae891292e7 0x12ec4fdc2db0af9) (w 0x23be1b488ee94a3 0xf42529c3af06bd 0x100c2184a5586d6 0x2966096847694af))) (q (q (w 0x296e1b384110871 0x1fb252ec12d08dd 0x23b452fc3670eda 0x10e2476c36714b6) (w 0x26ac3534a6186ce 0x1edc22886a9137a 0x11bc22d863d0d66 0xabc3528a2d025a)) (q (w 0x12fc4dd851a9357 0x299623787b714c7 0x25d602f815512e9 0x1ffe52d87ff11d9) (w 0x11341c98975079d 0x114423b815b1222 0x4b4237845b0c7a 0x23b615786a5145a))))) (q (q (q (q (w 0x135c2cb49118d52 0x247c1c389610796 0x151c2bd85771196 0x24ec32c49618ffe) (w 0x25d634e863d0d52 0x25d40bb817511f1 0x1a7c4b086b50886 0x1ffc35389110b16)) (q (w 0x1ac44d586930d52 0x11bc22d847702b6 0xabc3528a2d025a 0x1abc2c388ec8887) (w 0xbf2221c6a90886 0x165c27081290a66 0x82410080070d3e 0x263c13187ed0b16))) (q (q (w 0xe4c1cf834702aa 0x147c3dd83d10142 0x139427684c3070e 0x18f422884770d52) (w 0x1a4c221846f08b6 0x1a94516812d1356 0x163448f47ff855e 0xd9c1b489e9090e)) (q (w 0x110c23787ff12f2 0x4b44d5869306b2 0xabe15786a5145a 0x28c2221c5530af5) (w 0x26d23ffc59b11d2 0x56c0bb81810312 0xd142be48e988ee 0x1a9447486a891db)))) (q (q (q (w 0x23e615785b90d42 0x6241fd892f1285 0x16e435087b708e6 0x239a488c2af0d62) (w 0x9d44304943822a 0x18742a3869d0d66 0x286c2bb869f0576 0x16843d183210afa)) (q (w 0x1a8447c89110716 0x1ac42da85b90d6a 0x153c2cc469f855e 0x24462a7859691f3) (w 0x1ad42db88e90d41 0xabc35286a914ca 0x144c2ca48e98d3e 0x15dc202855108a6))) (q (q (w 0x12224b0c4050aa2 0x252c3ff8a31096e 0xe5c35789050b36 0x1a840bb865912be) (w 0x11cc4b086b50b6e 0xfb41f984530d26 0x168c34f88e9080a 0x1a4e15786a50d52)) (q (w 0x1aa234fc4031395 0x61c30e815b138a 0x1a4c3d881770cb2 0x18f6237845b0c7a) (w 0x1a842dc8a630d61 0xabc23787b70c7a 0x62452f87688c7b 0x1ad42db86a102ee))))))))) (q (q (q (q (q (q (q (q (w 0xabc23787b70c7a 0x18f634987b10d52 0x10fc255802b01dd 0x259c52683730916) (w 0xf6c1ab8769125a 0x4b42da86b507c2 0x1a843548177030e 0x18f41f386b10b72)) (q (w 0xabe34987b1055e 0x1daa1abc20b0b2d 0x2e40ca463d890a 0xdd421f46938056) (w 0x1abe2c386c68d43 0x1ad636385070d79 0x139a3b4c2cd0d99 0x90c19c47ff890a))) (q (q (w 0x46408e800291d3 0x8e411e85c2920b 0x46c08f85c092bf 0x259e22f846e8237) (w 0x1fa243ec45d10f9 0x158448547e987e2 0x3c00686789217 0x263e229859a92eb)) (q (w 0x8ae013822b13fd 0x1af24bac00912e9 0xcac32d49ab8a16 0x27162a286b6936b) (w 0x16624ffc08707a5 0xc6c2cc4a2d8526 0x14b6274852c9463 0xe9252fc08f07a1)))) (q (q (q (w 0xfa423a4a63874e 0x75c1c7803a94cf 0x82c2cd403b8156 0x72c0df4a698412) (w 0x9e42a5853a837f 0x29b6104851e94d7 0x113252bc56314ad 0x11940a54a6f872e)) (q (w 0x2441e74a71822a 0x29d611b823494e7 0xf4253bc1e309a1 0x165a03fc37500fe) (w 0xa0a53cc33905fe 0x29f617e8a7b852e 0x10fa53fc2cd0edd 0x1352540c4390d26))) (q (q (w 0x93440444d583c6 0xb0440b4a83834a 0x16941608336950b 0x280429c4a87860a) (w 0x298c1e84a898a82 0x2a2e0fe882494c7 0x6f2546c1ad0571 0x2a3e25184ab0396)) (q (w 0x2a1a548c373087d 0x5b44634a8782d6 0x21ee0b7887a918f 0x15f2549c5af056d) (w 0x11ec42e4a958716 0x2a66014843e952f 0x137a54dc36d151d 0xd7a3f5c4e70fd6))))) (q (q (q (q (w 0xdcc25549e593ca 0x2a7e3e2833a953b 0x2a4a550c3610935 0x6b446e4aa3836a) (w 0x2a9e12285fc954b 0x2092554c24312b9 0x1262246c355091a 0x11f424b4aab836a)) (q (w 0x1e242544aad836a 0x2abe1c3843e8f13 0xb72558c0670441 0x15ec46582990692) (w 0x2ace0f182ec8693 0x12aa55ac33702b1 0xaca55bc0270052 0x12cc2524ab9858e))) (q (q (w 0x181c54288c09577 0x5dc0ba817302b2 0x11540964a8582b6 0x2afe2398abd88ee) (w 0x38607080e50d19 0x38408280c314b1 0x3861f484768187 0x1ea2072c0d51061)) (q (w 0x5bc5544831864a 0x231c32580c31182 0x9143dc87a90b4a 0x20c40ac83291176) (w 0xf9c1f488c30c0e 0x11dc3dc84610f52 0x30e23087a9150a 0x1b0252cc2410671)))) (q (q (q (w 0x1cba061c4610186 0x1d5c30347618ec2 0x2b061b487b6950b 0x562561c7b10f71) (w 0x56c0bb8175150a 0x169406182bb1586 0x234a061c4610f52 0x181c120815b0b4a)) (q (w 0x5dc0ac846102ea 0x12fc4d848d38f52 0x206430349b187ce 0x5dc0ac846102ea) (w 0xe1c1c048198f52 0x154c109800c950b 0xd7c262858d0b22 0xf341ce80550092))) (q (q (w 0x214237857b084a 0x1454287b90f52 0xf36496812c8427 0x144d882690426) (w 0x5dc0ba87b9010a 0x15442bd42138f52 0x11ba561c12d1363 0xe741af857b084a)) (q (w 0x84c25c8ac3079e 0x85440c82cd0e5e 0x23043dc80c3010a 0x5dc0ac846102e6) (w 0x15f2061c8d30f52 0x9043b080c311a6 0x5cc0ac86071182 0x16940ad817702ea)))))) (q (q (q (q (q (w 0x1ee2061c7a908c2 0x231c0ac421381c2 0x169419483251176 0x84c30382450f52) (w 0x11843dc87a11186 0x2afc32542138186 0x11843dc80c30426 0x22fc19587a88187)) (q (w 0x11f429540c38186 0xe7625f851a8427 0x1a5c27a83110b2d 0x15ec46587970522) (w 0x151c29d8539017e 0x13841d584e68ec3 0x19c03a85f29033 0x198c03186029177))) (q (q (w 0x1d40a648bf9176 0x19b408986509187 0x13c427048d38dba 0x3400485e09587) (w 0x34004867c958b 0x342e84ac7801e 0x155a564c00f0012 0x1a02565c597084a)) (q (w 0x2b36004800d001e 0x1b9a567c4850955 0x1292568c6ed06ca 0x2b2c5114ad3890a) (w 0x104a511c31109ea 0x21d42ab4acb883e 0x2b5627c8a8290eb 0x79c56bc4f509c1)))) (q (q (q (w 0x2b6e278880895b3 0x147256ec4050a41 0x151c2cb4adf89da 0xe641ca83fe95c3) (w 0x16641d984fa872b 0x248c07743998b2e 0xfd41af43ff887a 0x263c2024ae387de)) (q (w 0x15c62128570931f 0x11ba572c1e71585 0xa4429d4ae7918a 0xe144034ae9853a) (w 0x2bae26184a50946 0x199a576c5330911 0x20f2577c66f0b06 0x71c1a64af18972))) (q (q (w 0x271c42b4af38392 0x15c42cd49c789da 0x12cc28e45718b2e 0x15443ec88c695eb) (w 0x9043db84050b2a 0x18e42f983110cba 0x15c418b865f063a 0xe8a57bc4f907e6)) (q (w 0x2be624f8235009e 0x14741018ac31022 0x2a0c1f685710412 0x1edc2ca84050aa2) (w 0x13e457b865907e6 0x26de23189b695f7 0xd842018a810cc9 0xeec227823500ae))))) (q (q (q (q (w 0x45c1cb89b700be 0x199c09583a108c6 0x161457d866b0fea 0xfb42ca854d0cde) (w 0x80c1ea87b7080a 0x197418e8639041a 0x2bdc32c86630622 0x13e41f985710412)) (q (w 0x26ba57bc3f907ce 0xc3c2cb49af8b16 0x12fc3db4afb8aa6 0x2bfe512852115fb) (w 0x15da580c5530aed 0x2bec48b8aff0a2a 0x7342bf4aff8aa6 0x130428d85210b1a))) (q (q (w 0x14aa2bfc5110fae 0x154450947d79006 0x2bfc564857f1196 0x19a413a87d68aff) (w 0x122c0e484a50cb6 0x150c26086ab0afa 0x19742a3866f0b0a 0x159432d457f8afe)) (q (w 0x151c337857f0faf 0x1544465457f9196 0xa643db85989007 0x165a57fc4bf0aa6) (w 0x100c4d74b0389da 0x2c0457f857a960b 0x15fe2bf8ac90aa6 0x87a57fc4030a5d)))) (q (q (q (w 0xb5c2bc4b01917e 0x2c261cb8666960f 0x255a585c3f706bd 0x255e3e989f100aa) (w 0x1292586c4850ec1 0x13cc4f84b0f8976 0x140c2d94b118736 0x162c276866d0b6a)) (q (w 0x246c0f7865d0cb2 0x17441cf89f109ce 0x251420786670f52 0x2c441af8909090a) (w 0xda458686710baa 0x2426242837306ee 0xdf23b2c4630ec9 0x6dc501891b887a))) (q (q (w 0x24242428ac903e6 0xe1c48d4b1180aa 0x2c440d281e70f22 0x1c05f827b016e) (w 0x9fa48dc909090a 0xe8c1ae891f0a9e 0x15448d85d106f2 0x166a48dc4851212)) (q (w 0x242448d82f9140e 0x1c20942f989b6 0x10442e8491b86fa 0x279c48d4b1186f2) (w 0xbe42a089451622 0x242424284db00aa 0x29445d83c085f3 0xe8c1c988470092))))))) (q (q (q (q (q (q (w 0x2b240e381b70cb2 0xa5c27684f50f92 0x1ef450b85390a82 0xe141b683891406) (w 0x2424331836106b6 0x121417c881909c2 0x144f9837c9237 0x206448d835f0746)) (q (w 0xbe6484848505f2 0x24cc48dc48513e5 0x185a4f3c2f913e2 0xff421181070bba) (w 0x1534265853903aa 0x8c016893309da 0x19942ea893d06fa 0x1214333846313ce))) (q (q (w 0x19c4484866306c2 0x292011c2f913e2 0x88c10e88bf046e 0x7bc02386590a1e) (w 0x139c0ed8663108e 0x24241c4838505f2 0x12140118a03035a 0x41c42086168bbb)) (q (w 0x9f42a08693016a 0x7240db865b0fd6 0x153c3368ac90b6a 0x139c4f8820709da) (w 0x174448f8543090a 0x280c33285d50bba 0xd6c1b683710712 0x121433882f90046)))) (q (q (q (w 0xbe605f827e8047 0x2a3a011cb0d0045 0x8c242800503de 0x17440dd81f286e3) (w 0x14e429d80bf04f2 0x81c56483898a9e 0x1d7c24284ab0396 0xe222eac3710046)) (q (w 0x8c24284ab0352 0x1c547438986e2 0x11442cd45dd84fe 0x17544f883930892) (w 0x10443d483fd0406 0x17742a086670b16 0x2b240f5865d03ce 0x121425581cb0712))) (q (q (w 0x147a224c0230ebe 0x21642f9484195ee 0xe3c2e88ab7014a 0x132c22485030716) (w 0x14ec2a388410cda 0x79c0f586590bba 0xe245648201040a 0x6b40ed83710baa)) (q (w 0x1d7c24284ab0396 0x2ae430b40a58046 0x854547802b020e 0x81632d84ab035a) (w 0x199c33187c90ec9 0x19640dd85d1073e 0xa54344865d040a 0x14ec13782790522))))) (q (q (q (q (w 0x2b242da838f0a9e 0x13d4338866d0996 0x12ac0e58b0d09da 0x138427380230ebe) (w 0xd7a102c485014a 0x13d456443718972 0x12ac0e5827b0713 0x29427080230ebe)) (q (w 0xe22102c205090a 0x1384102853b0a9e 0x1d7c25581cb014a 0x11da011c4850046) (w 0xe2c26540a582ee 0x14d405f8284840b 0xd741fd4285852e 0xe1c481438986b6))) (q (q (w 0xe3401c44498872 0xede1db80588073 0x17561f383f9117d 0x10f429c80b71401) (w 0x2b222eec9450816 0x19ba3b2c2d705a2 0xe943a648418046 0x57449c485986b2)) (q (w 0x24ce2a78a309213 0x1b0249cc4f30b35 0x1d40a7493d8efa 0x95412d897493cf) (w 0xc8449e86b69403 0xc8c192865b119e 0xebc271493d9402 0xe340658108942f)))) (q (q (q (w 0xd7c0908477029e 0x11cc22c84550d82 0x58c0af861f0c7e 0x1adc1a18347127a) (w 0xc9432d88cf0642 0x116650085fb0646 0x11da49ec4650d81 0x2b8c1334a01868e)) (q (w 0x44c1774a31880a 0x28042298a309573 0x11640d481a70646 0x1166192865b127a) (w 0x53a500c0750d79 0x249c5394a318196 0xd7a539c3250646 0xebc2cc8af78aaa))) (q (q (w 0x11641a384729623 0x1e16284878488b3 0x120a061c42d0185 0x3c34b44838416) (w 0x295e2308a568d2f 0x1df23f7c4630fdd 0x157c0d8477d88ca 0x26760ae899c8363)) (q (w 0x12324d1c4691345 0x6a4511448d8326 0x29de2c48a769447 0x2b6a3efc4610fbd) (w 0x11ac4c94adb834a 0x2c4e230844e9327 0x26da234c469137d 0x16dc4cc49b78a0e)))))) (q (q (q (q (q (w 0x24c0028094937f 0x3c400380f48127 0x3c62848a76812b 0x22a207ac5b91551) (w 0x118c4b848a98a0e 0x264e280899292e3 0x1a7a4e4c3591391 0x16e43b7446188c2)) (q (w 0x1a6e2b1869a8d3f 0x11c227dc20709f5 0x94c56e4a7795c6 0x243e27f890e9553) (w 0xbe01784a1037d 0x136c02a820703ed 0x12862f38480837f 0x2c561e783931625))) (q (q (w 0x2c5e2528a030995 0x7ca58cc1890be5 0x2c6e27084df00aa 0x27c402a820103e5) (w 0x100c5894b1d8fa6 0x23404385d09627 0x114458286e8963f 0x3400785ec960b)) (q (w 0x108421e45ed8012 0x13e443a88f69643 0x34007819a9647 0x3c0ca4b258012) (w 0x131c1c584b0964f 0x2ca643a85968963 0x198a595c2450be5 0x8c3354b2d86ca)))) (q (q (q (w 0x12ec2be4b2f8cde 0xb445924b3185ae 0xf42583c579160e 0xea44474885910a) (w 0x11dc0aa8153079e 0x18ac23286171182 0x186a460c8b30f5e 0x2cce004800d001e)) (q (w 0x18ea470c8e10b31 0x2cd6007800d0012 0x2cde0078009032d 0x3c00680090d09) (w 0x1c340da86bc8d0b 0x15e42c7851c9673 0x2cf6260857c9677 0x2cfe27b85710a3d))) (q (q (w 0xd7a5a0c55106be 0x2d042cb84f71362 0x15e25a0c57d097e 0x1cd25a1c5970a2a) (w 0x192a5a2c50d0a12 0x52c3be8b478226 0x2d0e5a18b409693 0x1e425a5c47d01e1)) (q (w 0x84c2ed4b4d8966 0x11642b28275169a 0x19f412b8581164a 0x65c4268b350642) (w 0x3c0068009158a 0x150c2a38553164a 0x95c59e83231686 0x161455942139682))))) (q (q (q (q (w 0xc8c4cd445984ea 0x213459a84591337 0x65c1868ac705fe 0x2c9434b87d1158a) (w 0xc5c007800d0012 0xc5c4ba8213062a 0x88222cc213062a 0x151c2bc4b3d80c6)) (q (w 0x78c28484d28af3 0x16241784b418b12 0x206e2c2881a9687 0x2cea5a3c121168d) (w 0x84c22c825d0982 0x11663db84728427 0x84a59dc5750b2d 0x15d42cc4b4f867a))) (q (q (w 0x195a5a7cb4f0426 0x1d943428657872e 0xb6401d832514e6 0x16c1a282d105ae) (w 0x114422f868d074a 0x144c1908ac7169e 0x2cd427b8515097e 0x34007800909da)) (q (w 0x84c16882d709f2 0xb4427c899a8077 0x2b1a3b2c21305ae 0x1e442ed8b4b0642) (w 0x178401d8765042a 0x3c0048b350fa2 0x13e4592800d0d2e 0xb5c16884e909da)))) (q (q (q (w 0x6d4429403b8426 0x2b141908ac70ad2 0xaec0cc85db0fa2 0xb4416b8b2512ea) (w 0xb5c16880090426 0xb4416b800d0426 0xb5c168800f0426 0x2c9410a8b4d0426)) (q (w 0x266c10982d105ae 0x1d9610982d705a2 0x23da436c86d1245 0x95c109851d0aea) (w 0xee01d8765062e 0x84e2c285810db5 0x18a23b2c5690e71 0x12624cdc0df01a2))) (q (q (w 0xad2539c1b50ad2 0x1b1a5a7c2750aca 0x1c9a5a8c6b703c6 0x15944294b4b9696) (w 0x45c090863896a7 0x118c232866296ab 0x2d6608a864096af 0x188432e80d30da9)) (q (w 0x187c06986be96b7 0x340084b5d9336 0x3c00485da96bf 0x3c5624b61801a) (w 0x2d8e0318848958b 0x2d962fe86d90cba 0x1e125b3c06314e1 0x6d439d4b6980c6)))))))) (q (q (q (q (q (q (q (w 0xfac2904b6b8d9a 0x2dbe23583c096db 0x2dc61c2845b08dd 0x2a2a5b9c0df056d) (w 0x2dd6110821d007e 0x22d25bbc1131211 0x15bc28b84970a86 0x2de61378516916b)) (q (w 0xcda56bc1eb15ad 0xae25bdc2c102ca 0x2dfe0568b7d84e6 0x2e0607180e9032d) (w 0x2e0e28780750441 0x5325c2c1610299 0x100c2064b8780c6 0x2e26259857c881b))) (q (q (w 0xd7a5c5c8430f35 0x15ac39048ef91de 0x1d243784b8d8aca 0x142438748819102) (w 0x7341324b8f8a1e 0x16e42db87449723 0x18bc0b286689727 0xb4c16d8684972b)) (q (w 0x2e6605b843c972f 0x2e6e1b2850b077d 0x11325cec17308ed 0x2da43324b9f8b16) (w 0x9840bb86a70c0a 0x1df25d0c23704a2 0x18c3324ba380be 0x2e9e0ee821c974b)))) (q (q (q (w 0x171249fc1bb127d 0x16ea5d4c2c5057a 0x8dc4254bab823a 0x1c8c3e288e4975b) (w 0x6de0db8b0e975f 0x2c3e35f8b7b0c51 0x1922419c83308ed 0xfe428f4bb18226)) (q (w 0x2ed61cd84e29767 0x25b438b4bb789de 0x11cc22a8ae29773 0x56c23b4bbb88ee) (w 0x18145dd8648977b 0x2efe0ad816702c2 0x104a5dccbb90cc9 0x2a325e0c541128a))) (q (q (w 0x6042394a8d8196 0x2f1655c86489787 0x15ea5e3c1210e2d 0xbba5e4c54b05a2) (w 0x3742dd48bd917a 0x2f3615683369797 0x172a5e7c5450e2d 0x2b7a5e8c31b063a)) (q (w 0x27ac22f4bd3896e 0x1f125eac4f90b36 0x2f6615d8bd78b9e 0x212a413c543104d) (w 0x5f42394bdb8b6e 0x16ca5efc45b17bb 0x16e419d4be18b6e 0x2f962a388ca97c7))))) (q (q (q (q (w 0x1b545ef8b5d179d 0x151c5d74bcf8cca 0x19241828834975f 0x16dc5e786e70daa) (w 0xc7c14c857b0e46 0x1b9c2cc8595041e 0x1b9c1828baf179e 0x2f9e36a8bcf0c92)) (q (w 0xff438b87a9135d 0x2f9c5d784510a7a 0x1b545e78649060a 0x10740f24baf8dce) (w 0x10760be87b083cb 0x2ee25f3c5050e35 0x1afc39082750b0a 0x19925f5c6d517d3))) (q (q (w 0x1c8413a85851572 0x2fb637383050d7e 0x2ae25f7c3f908f1 0x1b9c5ee8649060a) (w 0x1c8413a85850cca 0x2ae636a86bf175e 0x2f4241ac8350dcd 0x20d42a385991196)) (q (w 0x83c4534bd197d6 0x20d42a389010b32 0x2ae45e8864917da 0x245c23c48358daa) (w 0x2fac0be85471202 0x16dc39185b90e3e 0x167c5e286e7106a 0x9bc33286d5106a)))) (q (q (q (w 0x5e41db48359572 0xa5c09c813d0b3a 0x2c05d80b30352 0xeda453c2870502) (w 0x4e409e81790422 0x2a2400580bb0166 0x16642cd8533050a 0xbfc1828649114e)) (q (w 0x1b9c36a8ab9106a 0x9d45d787208177 0x4e635f86d504de 0xb0458785a10569) (w 0x18a435f866516ba 0xc145e78648850b 0x4e405d86e7050a 0x162c4b640bb8daa))) (q (q (w 0x1922142c6650e2e 0xa1418283b788b6 0x1b5409c80bb0dce 0x2ee3738665177e) (w 0x5c423941398656 0x14ce2a18856850b 0x1afa41ac5470b31 0x172a453c6291212)) (q (w 0xc8c09c496d862e 0x2ae61cb8b408273 0x2c3e1398b7f05dd 0x15f25bfc4e901e1) (w 0xfe423b4baf8972 0x18145e7c175178b 0x2f4612182410e3e 0x3c25f5c3b306bd)))))) (q (q (q (q (q (w 0x2d7415b4bed8356 0x2fce5ae82b497e3 0x214a5fac1af0565 0x2fd210cc2190b5a) (w 0x1f9c5b64853858a 0x4645d547e78e3e 0x11da5fac5c31757 0x35c5e54bf78302)) (q (w 0x2fe60c480e09797 0x7840d981af1045 0x2fe43024bfb83ba 0xc25081b097fb) (w 0x1c7a0d8c2731046 0x162c38b44a195be 0x15c44ab894497ff 0x2c7428f89eb1086))) (q (q (w 0x1c7438484ed090a 0x140c284850f0e3e 0x1c5a4abc1390d4e 0x154442141238246) (w 0x7942974c018aee 0x17242f4847f0a56 0x12920f2c5c30b8a 0x11fe242853b104e)) (q (w 0x117422f84b51715 0x1c7438484ed0b36 0x140c284850f0e3e 0x17160da85168a5f) (w 0x5142f4c3250cc9 0x192408985e8904f 0x1992601c3191717 0xd34192817b1762)))) (q (q (q (w 0xaec16386291806 0x88c11b8827056e 0x1434178817b843a 0x12bc2504bb1836a) (w 0x88424c8237095a 0x762868015003a 0x1c7c110823715bd 0x126c25684af0032)) (q (w 0x2ea42f38481092e 0x7740d8801d056e 0x1be438e8bb103c2 0x6d428686870e32) (w 0x78c0bd8b428033 0xaf400e882482f7 0xacc15c81e103ba 0x1c6437c82ed10a6))) (q (q (w 0x6200ec1b50d0e 0x5ec38e801d04ea 0x6628681b5161e 0x25b200ec3190a5d) (w 0x2374437417b862a 0x166c38f81b188be 0x6ac07884e909d6 0x48c2e088230bca)) (q (w 0xbc438e8b8b0632 0x9cc1528bfb08fe 0x1a1c38c86f904de 0x6cc0d6871b0a4a) (w 0x5441140f1835e 0x12661928bb88247 0x1702250c4bb160d 0x2e9a275c06f00d2))))) (q (q (q (q (w 0x15342cc41ff83fe 0x1796276851e8a5f 0x2d0c111803d0245 0xfe42f2871d03c6) (w 0x8f411c871f0c0a 0xadc11b82430482 0x1c6437c83350a2e 0x6d428685b70d0e)) (q (w 0x18141fc85e490a7 0x8dc12182410e3e 0x1c74583c33512db 0x25b410e4b0f8b6e) (w 0x8f4091496d8a1a 0x87411182b70082 0x25b438e804189a6 0x1be4172859b09d2))) (q (q (w 0x6d428686870e32 0x192422d830305fe 0x2fba091c853060a 0x48c28b485382ea) (w 0x16dc5834123836a 0x147c274804092db 0x8e438f860507f2 0xcd411b82430482)) (q (w 0x1be44b6871d03c6 0x255c2db86870e32 0x48c38d82750e42 0x1c8c3c086e70f8a) (w 0x1b5435f81390d4e 0x2c1e2db847e92db 0xfe40d58b7f0a3d 0x257c38f86050b92)))) (q (q (q (w 0xcd411b82430482 0x25b40d68b070e3a 0x9bc13a82710e42 0x1c6c2db86870e32) (w 0x1e0437387c50246 0x1afc09c86a70e46 0x2acc58741ab8daa 0x1c8c37387c50356)) (q (w 0x6ae36a81390d4e 0xd7c25e8b710ebd 0x1c6c51384f30b96 0x1c8c3c087c50246) (w 0x15342cd81390d4e 0x192422d85990a9e 0x6ac17f86e7060a 0x1b5435f82750e42))) (q (q (w 0x1c6437c8040897b 0x17245f640418d0e 0x1c7402081af0b86 0x255c2cd84e9097a) (w 0x1c6413a82e50e42 0x1f14091871b0d0e 0x4e435387230f02 0xc0418182ff0d7e)) (q (w 0x6ac182864908b6 0x2652020c6e70daa 0x2d74332412387f2 0x11cc0b8817d097b) (w 0x1afc3c0845b056a 0x6ac18286490082 0x10636a86e70f8a 0x1a9c28689570e35))))))) (q (q (q (q (q (q (w 0x209c15b41ab8272 0x254c20245c985e2 0x88a413c4ed0bca 0x11fc38d45c98b92) (w 0x255e39081ad036a 0x2bcc0bb81870979 0x14ec27a858f0b96 0x121423f87d313ee)) (q (w 0x1c8400c871b056e 0x172a00cc6bf12ae 0x95c12e817b1222 0x6223fc4ed104e) (w 0x1c744ab85c903b6 0x6635f827504de 0x1c822c7c1e30b91 0x3c60da827501e2))) (q (q (w 0x163a2e4c18914cd 0x6635f801901e2 0xc943328bc705e1 0x11fc38e81e301e3) (w 0x1c8400c85b50e3e 0x67200cc6bf04ea 0xc9411f866509d6 0x1be40ff8223043a)) (q (w 0x2d720cec6870e32 0xc9433287bd122a 0x16d44ab819c83ff 0x1c8435f847f0e3e) (w 0x13ae41885b288ff 0x1edc2cc854d1429 0x1afa2c7c1870f4e 0x163c3c085e917e2)))) (q (q (q (w 0x974290482785fe 0x10141af85cb096a 0x13e427b854d0a9e 0x1e9a418c59b0b32) (w 0xfcc25a85211742 0x6d438d88310f6e 0x13ac2da871f104e 0xbfc172847f0e3a)) (q (w 0x9bc3c087230032 0x9d4390827304e2 0x1ef40a740198d7e 0x1cc192847f8cca) (w 0x7840ee82eb1046 0x1a1c38c86f901e2 0x245438482a7058a 0x1c7a078c2c70c52))) (q (q (w 0xbfc172858f033a 0xb1c152862901e2 0x9cc39081ab0032 0x1afc36a827504e2) (w 0x10439181390d4e 0xad40ff85b28033 0x2fcc35f40f18d7e 0x16d438f858f0bd2)) (q (w 0x3c624c82ff01e2 0x8dc23f82a90441 0x1c241a68bc700ea 0xc9448a81870cca) (w 0x3c415d82c70c52 0x1b540d5849905fe 0x1c8c09c86a70d7e 0x3c600c80410f02))))) (q (q (q (q (w 0x24545e388a70c91 0x143c38d8709003a 0x18a200ec5b10a1a 0x19943de89150d1e) (w 0x165c23d884e833b 0x78c38e84ed109a 0x2fa417f82f303b6 0x6742d985b50e3e)) (q (w 0x1afc332801d178e 0x7639087810e46 0x720cec3e70a41 0x23d200ec6a7064a) (w 0x720d5c7090f7a 0x1b54020801901e2 0xedc41a40198272 0x11ca00ec2ff060a))) (q (q (w 0xe2c3db404188b6 0x5cc2bb847308ee 0xfe430240f18a8e 0xccc0ad816f08ee) (w 0xcd42dc871f03ff 0x745ec80f10c52 0x6405d8bd10daa 0x7609c86a70dce)) (q (w 0x1924078c45b0509 0x1e9c22c4271860a 0x18a2142c17304e7 0x16e438f828503fe) (w 0x9c43538bd1066a 0x11cc22d88bc83ff 0x7fc160862902e6 0x74390827504e2)))) (q (q (q (w 0x1afc36a86e70176 0xb642bd401d8272 0x247c52584868177 0x20d427a87b708a6) (w 0xb5c0bd85cb15c2 0x642e7854705a2 0x2a543db417b803a 0xb640ffc47708e6)) (q (w 0x51a142c18704e3 0x6ac5fe806302c6 0x2f1c142862916ba 0x24340ff41478cca) (w 0xa145ae88650576 0x19945e381470b4a 0x1c845c683250d7e 0x1b5400c801d02f6))) (q (q (w 0x2ffc09c86a70d7e 0x61c23940198daa 0x4e61cb8b9e803b 0x51e100820b09c5) (w 0x172a0bdc3f11615 0x15120d5c25f04b2 0xa642cb41ff8196 0x15643904285853a)) (q (w 0xa9e1fb886e854b 0xaa625a83f70a41 0x275216bc5530731 0x61423b42e5854e) (w 0xede03a877c8667 0x181223fc17f08ed 0xd7a24cc2430fce 0x2a5423744eb8986)))))) (q (q (q (q (q (w 0x16c62a88a5c8b1f 0x1eda2f4c92d14b9 0x614239462987ea 0x115420284768d0f) (w 0x1dec405873488ab 0x1c6616183368dab 0x1dee39f85070e25 0x1ef62ae85630e8d)) (q (w 0x212a13bc5d704ed 0xaec41b45d78482 0xd3c1a984348fcf 0x64405782769017) (w 0x1fd401187f2815f 0x209e29b876084ef 0x15f2418c56b1299 0x82457a484f898a))) (q (q (w 0x13f439548a7841e 0x141c27e8710917b 0x2536286870c921b 0x159c36249578a1e) (w 0x23d44a6495f8ad6 0x280432d48f58b66 0x20e43b4861e929b 0x20e444386228ed3)) (q (w 0x2d7406a86169073 0x7ac5614887885a 0x26560068b3692db 0x27562a982d30af5) (w 0x2ed2500c547123d 0x161c39f4a1589e6 0x1ab426f4ac38b06 0x2126286884895e7)))) (q (q (q (w 0x1c4a583c2c30edd 0x1b22585c70f0b02 0x161c3874b0f9346 0x9041354b378e16) (w 0x143c281871084d7 0x184c16185fa96e3 0x1b9403385fe96ff 0x2e7e4b8866a9717)) (q (w 0x19445d0c07514e1 0x29c43214ba78cda 0x194408a872a9753 0x170c18383369763) (w 0x25c438045bb8b76 0x1c643384bb58df6 0x29c432a4bb98cb6 0x2aae1b28aaa978f))) (q (q (w 0x191a5e8c1130bed 0x24825ecc70b022e 0x18c3be4921860a 0x1c5c06f86c097d3) (w 0x1ca42c0872c97db 0x1c0944ac39586 0x3c5af4bef800a 0xa5c34b4b5f8012)) (q (w 0x2fce09086b697e3 0x2e0a41dc83b0e81 0x12dc29042ab8556 0x2c1e2db8b0697f7) (w 0x29c25fec5b911d1 0xa943914bff82c2 0x100422542a58f7a 0x152c2bd4401889a))))) (q (q (q (q (w 0x161c395454b85a6 0xb0c38a47bd8e7a 0xb0c2f64c038d7a 0x15a435f4c0592ea) (w 0x17aa4afc95f0e36 0x301e0068009001e 0x3026338855b0cd1 0x34004800f0bc5)) (q (w 0x2bfe13a8afe9817 0x1e5a606c4ed0cd9 0x303e29c853b017e 0x2bca3cfc79f0c85) (w 0x16ca579c35f09e6 0x295c37447cf8f9e 0x30462c286ce94af 0x304e0e882011329))) (q (q (w 0x3400785650bc1 0x19ba60ac9750012 0x158436247d78fae 0x1d943654c178aca) (w 0x162439f4765982e 0x1c7260cc2130dbe 0x2c9260dc7210b02 0x1b0260ec317062a)) (q (w 0x197260fc72f0abe 0xe62610c66b0b12 0x1cba611c1a9062a 0x1c9a612c7410b0e) (w 0x19b2613c7350b0e 0x8840a58b2b9656 0x2f0634b8bc09853 0x1e12615c11311cd)))) (q (q (q (w 0x6a41334c2d80ce 0x1d432e4c2f834e 0x1e1432e4c318da6 0x2a9e55386dc9867) (w 0x1b5a61ac5850cdd 0x199a61bc64114e2 0x1b8261cc65d0b16 0x184a61dc6b70abe)) (q (w 0x57c5384b6996d2 0x162c36f4c3d80c6 0x16143964c3f8b06 0x188261fcc3f0dae) (w 0x1d12620c62b0b16 0x18ba621c6c90abe 0x18d2622c61f0ad2 0x1ada623c62b0b06))) (q (q (w 0x2f02624c6c10b16 0x1a325e0c00f164a 0x312e007800d0012 0x29ba626c4ed1489) (w 0x4843704a6f8b0e 0x18c2344c4f8e5e 0x1b4c2a2870a98a3 0x315634b87d098a7)) (q (w 0x2c6a629c8c318a5 0x156c3704c5789da 0x156c39c4c598db2 0x15843a34c5b8ab2) (w 0xdcc4ee876a98bb 0x316c62e873a8ed7 0x256c21089da98b7 0x7c42734c5d86e6)))))))))) (q (q (q (q (w 0x340048b2698bf 0xd5e1ab8398964f 0x1c2a4c8c3171321 0x1b72630c6d30b16) (w 0x21d44c848d191a2 0x155a631c31709ea 0x82c13345579642 0x23c42a2864a9643)) (q (w 0x1c9c2ad872e98cb 0x31a62ad874098cf 0x31ae30980670e29 0x2c7a44bc3a9112d) (w 0x8544404b1f811e 0x119e2338b9a9103 0x318a4b5c46312d5 0x161c4544b9b8352))) (q (q (w 0x2dce2b58b729153 0x2c8a4c6c4531319 0x157c0724b238352 0x10362c1840c81cb) (w 0x2eea559c5891565 0x143c1354c6382f2 0x2e1e0b38b8684d7 0x2bfa555c50b1555)) (q (w 0x6444114aff8b06 0x230e23588c29047 0x1002582c1591609 0x118c53744018b06) (w 0x26362a6898c94df 0x175a206c56b0819 0x159c55545d78b6e 0x2bfe2b58afe9557)))) (q (q (w 0x10025eac31d17a9 0x81c4ca440188c6 0x2cb6596866898db 0x31be31a85850c41) (w 0x31c62fe858b0c0d 0x199c30381630c55 0x31d60b185f098e7 0x18443968c3d0ca5)) (w 0xc778cde 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,15089733908562725388294),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(12,14362820694),(14,14765531289),(17,1094503917570736158),(23,15637995687),(25,954875282531164297),(28,941344690761965702),(29,16712081601),(32,1310877),(40,1090000867430719627),(63,968388282986668167),(73,927837191354318991),(74,117658348617879),(82,13960224927),(87,282270278373146871828672757766),(88,64079857652130375701569672),(93,136905573802137),(97,778327),(112,13892845713),(114,544983387358937113),(120,1302685),(122,4169256924873861890073),(141,122407096840658888262115334),(145,132505916383377),(149,102265185861787),(150,14228791503),(156,32342234076958386618327066),(163,129206173704365),(172,12885680192),(189,132505379938449),(199,10994736881380184383498),(202,91819019944070),(203,94018043199622),(204,98416089710726),(205,124804368777350),(206,132506722099376),(207,92918531571846),(208,95117554827398),(209,99515601338502),(213,8892294512816187121750),(216,8892393620048488743069),(219,1121523315976298665),(222,95668787273862),(223,130305752514731),(224,126455515504774),(242,1360508812254935739502189928356846109486022690),(249,837765199746654346),(250,1053937981860438154),(251,1053944578930204810),(255,680093575471693855),(258,1117024664621293736),(265,128655343706227),(268,34760712756848120325087279),(277,11879637135),(308,1080969475564880016),(309,355820107844632593),(310,8855301946026721869968),(312,136902150979737),(313,1974432),(315,1094487969752801310),(319,102266662445202),(320,133053390684339),(321,133052988022930),(322,15839207605),(323,133053390676114),(338,136355683942519),(339,1085497268072161425),(340,1085494517279621265),(341,35968457975834282608156703),(343,11677712430),(363,9187559541273404022956),(370,8892393620046274076817),(380,116010960453811),(409,13959897233),(420,1121530460318736536),(427,1099010266178748593),(440,1121524415823773900),(452,1080981022584717456),(458,2028466291749516073564784185065478),(460,1099010266178748588),(462,1121528814205796553),(475,3357663238224448061471),(486,1121528264047337679),(495,116562259992721),(498,4058747597217511890986),(511,968389379210018962),(512,2332724720236450689190755142156294),(514,16174973137),(515,1085496718383546573),(516,12470512453668838203410),(518,4280162589091381600311),(526,13892821145),(535,136904701657257),(545,16711614645),(548,1049465171444646094),(554,132505983516829),(556,1638560),(559,14832697501),(560,517964540790104138),(563,463918595744325646),(564,391830761847857166),(575,13959930001),(576,194621209395299),(577,130307833077937),(579,15705358563),(580,16242229475),(581,16242262243),(582,29922832695026112912244742),(584,118211795427475),(588,41376562317021060765335333297044447248),(592,75264635322574957832405161),(600,8855486620551492485288),(606,963857191877132311),(612,9150670557827942711496),(618,36876296263881447094837295),(626,132506923630804),(629,1085495617529675945),(637,1080994218401956011),(651,544971292731129894),(662,132502963200081),(663,133605428469948),(665,132506923532405),(674,409860003831472150),(677,136905506594969),(683,9150688575523980214422),(696,129756399468732),(700,136905507012792),(703,1121528809910419486),(711,136903963254968),(728,136905641132239),(733,11693128225752495857303950861905512449347739009030),(734,936862532081139847),(735,2312442300355490579888528234397714),(736,14942159955973048975366),(737,14315123789751604543522),(738,4464575972337149952047),(739,14647165183078376472610),(740,120960172171409),(741,963869287847886934),(742,3186987),(743,16712097976),(744,711649014735487006),(746,1085482419764977679),(747,4464404830053214715921),(749,1035908187906162790),(750,1094498968695120058),(752,1089951383434608754),(753,1080944184179867760),(754,132506923434160),(756,1121528264047427791),(757,702641815480746012),(758,1116991675178483832),(763,391843406298734618),(764,1044962122311327951),(781,684627416971264024),(788,14832771217),(797,1053922586415644778),(798,74962367014719950362837190),(811,3948017612972643278879),(825,127008022716551),(826,1704136),(828,80273610948662),(830,837749804301860922),(832,864771402066083904),(834,927840490828922958),(835,14765203601),(836,136350046019614),(838,80273610948698),(839,544965794837291033),(840,4243165518152532975642),(841,116009685147786),(843,98968060395688),(845,4722884457307113766999),(847,508942495779250208),(848,118211392749703),(853,136905372819625),(854,1058462474557808840),(855,128651115585590),(858,128656685785142),(874,131957100691567),(908,4722911454162711928864),(932,864786795631353905),(933,126457662546031),(934,113813011112078),(935,14430126151),(936,1121528814205984976),(937,131956831797359),(938,4058499894839557218321),(939,4722659247634904252433),(940,3468397745861227175958),(941,6420237140058287759494),(942,4722875425365424341009),(943,1094503917638443206),(944,136905507037410),(945,1035930175721955355),(946,16242229367),(947,4722915986902954598494),(948,136349642924089),(949,74962330121229603585056975),(950,118211460325511),(951,4722875425365424463904),(952,8855139778499468304443),(953,954876934013632657),(954,118210788794503),(955,15704998011),(956,136354878636151),(957,1089999766509469807),(958,409860003831472142),(959,136905574195431),(960,16644751479),(961,16644882551),(962,481917598943272974),(963,1094477525801844870),(964,70126220865746935122444374),(965,113812742217870),(966,118211527385238),(967,36574359983911165934223398),(968,1044962122310992040),(969,72846340956976084891861126),(970,3468235601431167705102),(971,102266997989522),(972,16375980203),(973,132506923630800),(974,136905506832562),(975,864795036599402524),(976,16174932128),(977,12952387614),(978,7932820615056929751176),(979,16174882976),(980,14362591327),(981,707150362641645626),(982,116562259992780),(983,14832771279),(984,1695904),(985,1040449725382910154),(986,9187577497389541752864),(987,1810632),(988,14362984543),(989,132505044336838),(990,131957099815024),(991,134156593627341),(992,136353267245134),(993,117658348347422),(994,1117010368217661497),(995,10738057270),(996,1080977170870689822),(997,7084265876919165763648),(998,1117025761380720704),(999,74960484942359143195066432),(1000,136905506963634),(1001,1094504467595583658),(1002,16175046865),(1003,133051511136286),(1004,1116998271308406814),(1005,136905641304297),(1006,968388282987126926),(1007,517964540790104090),(1008,1117010363989803073),(1009,16712098024),(1010,136352327802993),(1011,833263246433067040),(1012,132504909906065),(1013,8670987639222433071242),(1014,62871780463815627174445190),(1015,3948017612972643049501),(1016,1080992564033478686),(1017,1035941174596984862),(1018,1053955573106466846),(1019,8486340029205837258813),(1020,8929061886975671803965),(1021,927847083804196911),(1022,136350046027871),(1023,1094503917571096746),(1024,1035945575864721494),(1025,16711852201),(1026,131955691208861),(1027,132505111175335),(1028,9150670557827942449320),(1029,531476438915244054),(1030,131957100232815),(1031,38690090632500384821911577),(1032,129206173802669),(1033,1040445877024571527),(1034,4501487472134567878682),(1035,3505174138770073845777),(1036,129207784546474),(1037,517946946456313882),(1038,8523413693780387545255),(1039,7084382987553988771984),(1040,126449877377063),(1041,2028404386284037923462673126735878),(1042,2028404384168011861222355525255174),(1043,1121529913650340019),(1044,797197610338533390),(1045,4058576456032953966606),(1046,9150639008432972570679),(1047,4501523500931586908202),(1048,391843957598208031),(1049,936819095599808568),(1050,136905506914492),(1051,797207507151290400),(1052,1116998270905163831),(1053,9150639005139001606187),(1054,1121523866068074670),(1055,4353895502947090292758),(1056,1058472916629209118),(1057,132505379938511),(1058,4058747597217444741134),(1059,129207784038539),(1060,463901001410535438),(1061,4722911454162376327200),(1062,132506923581610),(1063,136902688047273),(1064,4722659249284775673885),(1065,132505916399761),(1066,16376365117),(1067,134156593750236),(1068,1053956125748215946),(1069,7084261359569871495198),(1070,36876591447815424003498039),(1071,4169459582458711384078),(1072,4353683833214512390169),(1073,4464643520833666670617),(1074,4353949547791953354774),(1075,680108418677530662),(1076,120960574972092),(1077,15839494325),(1078,995413728840712327),(1079,1085497268072218825),(1080,851250702679670816),(1081,36573511217480752852893713),(1082,9150688575525389566132),(1083,16175038671),(1084,36876591452328371157786706),(1085,4169392038360845066257),(1086,136903493386397),(1087,1080959577744744497),(1088,1080969473349263407),(1089,9039481123398356893752),(1090,114363102445727),(1091,711652309847171095),(1092,1040445877025054862),(1093,680108418610380838),(1094,118211393167510),(1095,968387733030002838),(1096,1040449725315760270),(1097,936862535503962271),(1098,1085485721589465289),(1099,128657693171867),(1100,8154429270512010625174),(1101,14765252759),(1102,136353267253343),(1103,116562259968199),(1104,105565666148382),(1105,7084401006900703273116),(1106,36573806500493921026777110),(1107,1121528813870096557),(1108,481939042305957930),(1109,864792845294567576),(1110,1121530463741853896),(1111,117112149631127),(1112,13825204278),(1113,113259898986520),(1114,330775730749548494280787476455270182740006),(1115,1679520),(1116,4353895502396998934550),(1117,711647911263723535),(1118,131948845293658),(1119,927828394320977935),(1120,121506236194840),(1121,355810211233259542),(1122,133605831188693),(1123,4722659249284238778385),(1124,553978492321464352),(1125,16712106153),(1126,648548036309671951),(1127,783705503623798799),(1128,131953878589552),(1129,8855274911783164182555),(1130,391830761847865369),(1131,1085496717980852429),(1132,4722897968105995878491),(1133,2028466290842674116885172300431366),(1134,127007620407462),(1135,1099011915513651410),(1136,16376365229),(1137,1121529911972421813),(1138,544971293066723360),(1139,355801964828901393),(1140,4722875425365692899360),(1141,1121528813870252208),(1142,136904768495777),(1143,9187519004480322003148),(1144,3468253615829677219862),(1145,5756068777307792465944),(1146,69520835262927376313204783),(1147,134156593365165),(1148,133605428265141),(1149,4722915988552020713566),(1150,129207784562893),(1151,3468343687822224572433),(1152,136905507045596),(1153,1035946125889749192),(1154,123615100291544634567647238),(1155,36876185524866912287866959),(1156,3468235600881277681689),(1157,4722884457306845331515),(1158,131955220668523),(1159,544997684231815238),(1160,133606502006965),(1161,1117025764669882573),(1162,13893116057),(1163,1121530463809020113),(1164,355801414938869777),(1165,1094503917571203285),(1166,9187573052624927908041),(1167,1099011914909532372),(1168,4501415417289309044765),(1169,14430126215),(1170,64984264233229251885875223),(1171,114363102478471),(1172,132505044336775),(1173,8486466158589753508040),(1174,136905305669845),(1175,1941709),(1176,15906537672),(1177,133605428207773),(1178,36875705900513246224801823),(1179,1085489020191482032),(1180,129207381893308),(1181,3357699264821437128733),(1182,6375784479),(1183,1040455772629491847),(1184,14430027799),(1185,3357663223379967320081),(1186,133605831123122),(1187,13758898335),(1188,9187573055373639852232),(1189,1062978719843991756),(1190,927828388281180175),(1191,35667370430758769427931215),(1192,16376496341),(1193,16309387477),(1194,16376496328),(1195,126457662529583),(1196,1679563),(1197,127008023134415),(1198,4722659247085215547417),(1199,15436791927),(1200,16712081617),(1201,4722915982503632887863),(1202,9150670554527931408584),(1203,13960282269),(1204,15638167753),(1205,481935193277063238),(1206,1085496717980688557),(1207,36876185524866361928048666),(1208,576525630670856271),(1209,1040455773166624942),(1210,98967590600758),(1211,8634116676221453066444),(1212,1053956675907190982),(1213,72541969292404120854396960),(1214,113261375381550),(1215,103916332540050),(1216,28412966760142583349092377),(1217,8486497687635368706248),(1218,1121529914053157077),(1219,1094501717474189519),(1220,1099010266179010764),(1221,9187559541275551695048),(1222,1094506666551582924),(1223,132506990551228),(1224,134156190752941),(1225,508950193568473105),(1226,98967590625448),(1227,1053937981860438159),(1228,72846488431803294284185632),(1229,963853886832238615),(1230,409875396927135769),(1231,1090003616613032137),(1232,129757137608891),(1233,391843406298734606),(1234,4722897968105995878459),(1235,1085496717980844236),(1236,8375371313497647243346),(1237,113257147588662),(1238,9187559539076595622088),(1239,3468402267056396263453),(1240,16711852216),(1241,70730646913614396473835720),(1242,11744493598),(1243,481935193277063182),(1244,101716503879823),(1245,136905104359645),(1246,133055337062601),(1247,72846488431799445993488416),(1248,136905037152469),(1249,4501275802401184669725),(1250,6862598652675005603862),(1251,132506923532469),(1252,8929309628392195866825),(1253,4243174525901812154442),(1254,1062978719844114637),(1255,63775338472162517446254671),(1256,936862535503929483),(1257,118211594150041),(1258,16711590041),(1259,7785075489943191248970),(1260,129757137477805),(1261,133055337103558),(1262,133056410869961),(1263,1085494518957662409),(1264,8375371313497647243314),(1265,129207381868717),(1266,1040449725651320982),(1267,3468343696068561813526),(1268,132506990485703),(1269,132506990485680),(1270,118210788843673),(1271,133605092925590),(1272,1094504467595583690),(1273,133605831139541),(1274,1044962121573015718),(1275,133605830860978),(1276,132506923376839),(1277,136904768299161),(1278,127008023134409),(1279,932356186829086859),(1280,1121529913046384852),(1281,127008761258150),(1282,1067481768171782315),(1283,8966180598543021744334),(1284,127008022642823),(1285,133053592002706),(1286,1085496717242679497),(1287,133605830910133),(1288,73450951463253438006657212),(1289,16175038676),(1290,129206509478058),(1291,1058460825156141226),(1292,1058466872939839676),(1293,136904768495769),(1294,133055337078985),(1295,101716503879814),(1296,1121528813870399662),(1297,1117025764266959021),(1298,136903963140277),(1299,129207381631133),(1300,1058470171206344843),(1301,7084346957107501006992),(1302,134155184021683),(1303,3357663238223441420305),(1304,680095222860038158),(1305,1058460275534053515),(1306,1121529913046376658),(1307,1121529913046393045),(1308,133605092409491),(1309,102266997989527),(1310,1085495067505270953),(1311,3357699267022003896351),(1312,8634044614779057307849),(1313,1053960524265021641),(1314,1085497268072095913),(1315,132506923376816),(1316,121510196502728),(1317,136905574113481),(1318,127008023109779),(1319,1044962120431968425),(1320,136904701190297),(1321,130306356682952),(1322,936862535436583047),(1323,7084067686645966045206),(1324,4722659249833927507985),(1325,1094492920844198035),(1326,14765686991),(1327,936862535235526815),(1328,118211594543305),(1329,8634008583232654786698),(1330,16712081616),(1331,120960171901073),(1332,14765400237),(1333,1121529913046163637),(1334,1085497266528559277),(1335,481935743771074586),(1336,409845160357371918),(1337,4058752127206894788655),(1338,788223404419432497),(1339,120960507445393),(1340,9003074027855427272736),(1341,134706416214162),(1342,74055635522307258066354322),(1343,38690090848676466477236249),(1344,118210788909194),(1345,9150670557827942441133),(1346,1049465171377447046),(1347,3505174140419878133785),(1348,1094498968359354514),(1349,16616688737389691836617105506075492358),(1350,752184158818066482),(1351,1040455772025503878),(1352,127008023109782),(1353,427872754617073686),(1354,136903225057464),(1355,68611041800172174246895671),(1356,118207567487111),(1357,8523413693780588871814),(1358,1040455773166624934),(1359,614082944101024231350946103328),(1360,7342335626572483805222),(1361,3800457151938784780310),(1362,127007620407335),(1363,8855274904080005603375),(1364,1085495067773624465),(1365,3837386685927263756335),(1366,292188609947429304022713425967),(1367,128107534688406),(1368,4058639506978097119249),(1369,481918149437308975),(1370,7084126237287600554016),(1371,127008760782983),(1372,3984978655114472939567),(1373,1121528813870399654),(1374,121509927714973),(1375,13892845725),(1376,127008425763015),(1377,16242262139),(1378,1089970077414260850),(1379,837768498281513018),(1380,810742502202261534),(1381,121510397894802),(1382,864790096045736000),(1383,1094503917571063974),(1384,8486466149785069477952),(1385,1094503917638443174),(1386,1117025214175502509),(1387,129207784399021),(1388,129207784300717),(1389,9150670557278186635437),(1390,132506722140336),(1391,132506923630768),(1392,136905507045564),(1393,14228791441),(1394,1085496717980590253),(1395,133605831123152),(1396,133605830893749),(1397,1085494518957547689),(1398,134705611301043),(1399,133051511169054),(1400,1121523315976511662),(1401,1058470171474780360),(1402,1121528814205984944),(1403,134703866249397),(1404,4726373434563130295001223171268778),(1405,136905036882101),(1406,136905372803293),(1407,4243192539750297198647),(1408,62265509529859517418168362),(1409,134156593750204),(1410,66800235601394356569202717),(1411,4464621008333423632416),(1412,711627570298839070),(1413,1089999766509543502),(1414,136905507037415),(1415,8854941606369753817102),(1416,8744747597768737390773),(1417,4501523517975896342554),(1418,515045623493308057539496787994),(1419,9150666051479267508390),(1420,869283249371987984),(1421,8707921672960638042284),(1422,73450951463264431780536494),(1423,932341339932188702),(1424,8855504605810728960144),(1425,1117025764669620397),(1426,124806650757288),(1427,98967590600871),(1428,1117025764334076084),(1429,8855148803289835233310),(1430,8486430102296889712670),(1431,1040418382992457758),(1432,136904701386921),(1433,810742502202212376),(1434,1053941280395296874),(1435,128656685883470),(1436,1035941169227751463),(1437,1121526065225236665),(1438,4058499894839288782865),(1439,1085480223561449648),(1440,486447588594638895),(1441,481918149437243418),(1442,128658296397871),(1443,85765866643483),(1444,5755807521800093687822),(1445,69517477865425720410857519),(1446,9187564043226314031272),(1447,517946396499173398),(1448,1053944571010342955),(1449,517946396499173414),(1450,711654509138894875),(1451,113260301639771),(1452,6862891406993494630427),(1453,7896044219949998620695),(1454,117657944973335),(1455,810742502202146832),(1456,1035926881885814886),(1457,33249260316405857410867217),(1458,4665414770292381391469059561095215),(1459,3357519108191891464209),(1460,614061785242755238289490698271),(1461,1117019159478525991),(1462,1085495067438088337),(1463,4058639521273291726862),(1464,131955220668463),(1465,391843957598109727),(1466,1226677109833320969141501487879933566155636742),(1467,3468253628474060939289),(1468,806210858115325990),(1469,4722659249834464370713),(1470,4353697344012589121555),(1471,1116971876787626000),(1472,968367938397724810),(1473,355810761995763743),(1474,3468280636877551353870),(1475,3468280645673778593809),(1476,136905372786872),(1477,7600923328665922953231),(1478,133055269232695),(1479,128656685785135),(1480,8855301948225745174700),(1481,136355549028417),(1482,8486213926217247629345),(1483,9187406391946964574286),(1484,118211594313875),(1485,1117025764267008173),(1486,13959946393),(1487,70727990195108728535638046),(1488,3357663231626371653661),(1489,644064778452729887),(1490,7895918079570966880271),(1491,594258977182745913992707170336),(1492,58034195135515950376542222),(1493,117570471193471488694116358),(1494,6530723929370300702752),(1495,136904701452472),(1496,1080949679992332315),(1497,132506990280849),(1498,1053912689468366915),(1499,1085496716705767594),(1500,74959230563730791508213790),(1501,10738704529),(1502,1703969),(1503,963817603619627039),(1504,1094492369276207272),(1505,14765531293),(1506,16174547089),(1507,74959156740739991423148046),(1508,136905506693301),(1509,117570471175457090184601610),(1510,38690016845524641283047447),(1511,16174538897),(1512,3209999211442194341917),(1513,1085496718316142761),(1514,132502963724445),(1515,8966081495708564373561),(1516,927827290380263451),(1517,544971292731113504),(1518,14765236377),(1519,1286297),(1520,4501550554418611208257),(1521,508942495779258400),(1522,16712097961),(1523,1035945569489346646),(1524,3357573159633824243729),(1525,130306960687304),(1526,117653784223767),(1527,86871888846983),(1528,134702188298408),(1529,837719562094108699),(1530,16616688732437931716369072554770653190),(1531,13960224925),(1532,13893116049),(1533,1085494517749383337),(1534,508942496047685664),(1535,409863302299230222),(1536,1121528813937369295),(1537,1117005962520567865),(1538,9150395803062139101241),(1539,810742502202245148),(1540,1117019162029252638),(1541,1080962878159519856),(1542,1067482314907189278),(1543,1099011914909302969),(1544,864793391291850816),(1545,128105185681579),(1546,1089970077414260855),(1547,15436013683),(1548,133056611958907),(1549,1089999767046414422),(1550,124807523311784),(1551,16643973210),(1552,1053944577990287390),(1553,1099010266178789557),(1554,136355146326136),(1555,128658296496230),(1556,39880044850824833393469692880116465678),(1557,2914851293618390671377),(1558,3947959048583220944913),(1559,1080963428250927248),(1560,7600896314764337471503),(1561,56220880265119100404219918),(1562,1089957979497127966),(1563,6862891388849807941646),(1564,102265185591326),(1565,136351925067834),(1566,409853406694580241),(1567,16241868923),(1568,102264782938136),(1569,136355548946544),(1570,126454038716440),(1571,133051108515864),(1572,12483256374),(1573,98967590600794),(1574,1085496718316282025),(1575,1116994970222583835),(1576,3209945155602215018513),(1577,62266542322313028094386198),(1578,9187573047673702678696),(1579,8892389113697733558444),(1580,1117019163908300858),(1581,136355684073591),(1582,1103514965116641487),(1583,1058470170803527819),(1584,113262180917326),(1585,10537345169),(1586,5755807521800093687830),(1587,136354877857882),(1588,1117021358435156071),(1589,9150512881256066572303),(1590,130304208887976),(1591,1089973374606598168),(1592,102264246067216),(1593,711652313672663073),(1594,5756032687487743918105),(1595,8928935786188119097391)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574519,get4 s2574519 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574519 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x31d2479c8f30c2d 0x119a63ac8f302ba 0x1be263cc06707b2 0x45c3934c7b9016) (w 0x142c3884c7d8c9a 0x1ce23a5c74b0e6e 0x1c7263fc73f0a0a 0x1942344be797ce)) (q (w 0x11dc01c810a9903 0x19344c086688073 0x42e38d86d90c5e 0x260636d85050db1) (w 0x320e32685050c9d 0x321639385050e51 0x2502643c0630c19 0x89c1e7494186c2))) (q (q (w 0x30ca644c4e3044f 0x30ce45f866b1656 0x2d22645c2450ea9 0x27f41af4c8d80ea) (w 0x323e283870c93fb 0x1c9a648c7b70b35 0x17ca649c6d90b16 0x31d4479863902d2)) (q (w 0x1b7427f86d891e7 0x30d661a865c98eb 0x185264ac5850dc1 0x325e30b85ef1856) (w 0x32665aa8b470ccd 0x1cea64dc0cb18c9 0x14f264ec74509fe 0x161c3744c9f884a)))) (q (q (q (w 0x1c4c2c1870a9943 0x1b4c3ac870a9947 0x28ce03c8a32994b 0x329e33e858b0d19) (w 0x1ba2654c40b0a79 0x1b92655c6cf0b16 0x25be37786e912de 0x18ea4e8c05513a1)) (q (w 0x197a656c5db0a0a 0xd7a657c6cf0eb2 0x210c521896592ca 0x21341018b229487) (w 0x65c4264cb198ae 0xeac2644cb38336 0xeae4bc83cb06b2 0x315a65ac4f11505))) (q (q (w 0x1bba65bc84d0406 0x28b265cc6ed10f2 0xc141784a2d852e 0x2b4656886e49977) (w 0x1c3a647cc8f0e69 0x323c65ec5050a16 0x19a4282866a991f 0x33063bb85b2997f)) (q (w 0x1662661c3c50745 0x1c2a662c8e1063e 0x11ae5ab866708d6 0x148a5abc1650c4d) (w 0x119433445239052 0x118c38648298e4e 0x118c3884cc78e4e 0x118c3034cc98e56))))) (q (q (q (q (w 0x1744232868c9997 0x1cac232866c999b 0x1aa42328658999f 0x1aa609683ca8cb3) (w 0xf42654c54d1951 0x119430b4cd1809e 0x10dc3544cd38c56 0x4b421b8cd10816)) (q (w 0x27bc0964cd58816 0x1fdc166833499af 0xbfc4344cd98c5e 0x19ba434c339087a) (w 0x19d266dc72d08ca 0x337e4968cdd825a 0x3332670c1e31685 0x32ca666c43919aa))) (q (q (w 0x7b41314cd5873e 0x33961c3837e99c7 0x339e36984630dad 0x2934540819b1539) (w 0xf440278ce986e6 0x332e665860299d7 0x118e32384630c95 0x2ad2676c18702b1)) (q (w 0x150c2cc82ff061a 0x33be2d785a50ade 0x562425c84b02b1 0x24f432d4cf18eba) (w 0xe7c3b68ce8927b 0x119432e4cf38f66 0x1d244254cf58dae 0x33a40778087030e)))) (q (q (q (w 0x293449e85a5004a 0x1ea42358373087e 0x33b4669474982b6 0x212e49e82c70586) (w 0x119630384650be5 0x15ec01580ff01dd 0x31745268a9d087e 0x334e3d4846b06e6)) (q (w 0x56419d8a7510fd 0x9444884dd068a 0xaec07f849f01de 0x334c21f857b0aee) (w 0x16941b98c5d149a 0x2936235815b0f52 0x29d64148aa31279 0x16bc2d288831311))) (q (q (w 0x12bc1ed87b11096 0x122c3d4876b1052 0x11bc1f38ccf0ffa 0x334c66f488388d6) (w 0xf9c1f087b11106 0x220e235848b08de 0x165426b87491121 0x333c1f4876b18ba)) (q (w 0x220c23787b107ce 0x1d263fe846b0f52 0x9d42a1885505d9 0x76c6778cf50ade) (w 0x16ac2d785a509ce 0x212c0ad893d19b6 0x20a425784890f62 0xf9c66787fd0e92)))))) (q (q (q (q (q (w 0x16ae235888308de 0x166417f83411569 0x56c2d284390842 0x1ff442585ab0786) (w 0x11ac237812d0f62 0x293466f45ab8f52 0xfa41f087b10b56 0x11ac441846f07ce)) (q (w 0x12f644384bc8b57 0xf9c1ed898d0259 0x1ff442584728b5f 0x4b4205895b1292) (w 0x11bc1f383e10f52 0x11923a4c5ab08d6 0x1196235846f07d2 0x11cc191815b19e1))) (q (q (w 0x29d432c84650b4a 0x102c065895b0e92 0xf9c0968cd7199e 0x16ac3d4846b08de) (w 0x8a401081bc88cb 0x14842548391100e 0x74c16e45ab896a 0x15f42bb829d0202)) (q (w 0xda425c88ed0722 0x26f43db410188ee 0x11ac3d484650cb3 0x1ff61b387b68e93) (w 0x3332403c7b708c9 0xd9c52d888d0eda 0x11ac3d48749100e 0x119623584650f5e)))) (q (q (q (w 0x10f42bd8a3b0a79 0x1d2607f85ce88d7 0x107c212895b1159 0x201e1f0812d0f53) (w 0x1852414c16d0bdd 0x3322425c5f102de 0x294232485590f6 0x11945ce8768814b)) (q (w 0x17c2441c0a502b2 0x1cda443c16b02de 0x119249ec6c90b8a 0x3ac51c4a3b8656) (w 0x20a64148614949b 0x29d6307816f0c65 0x62551c1530879 0xca42324ab58652))) (q (q (w 0x205c4be4ccd8032 0x5d4665815b0656 0x21cc4be481788ca 0x56440b847690e7) (w 0x2d0a052c883014a 0xc140f1826b17b2 0x2941b388849107 0x119455a867508ca)) (q (w 0x54c55740a58186 0x1ac255ac465110b 0x1da419d46b1927a 0x232c455853a927b) (w 0x2ad43db48ab8af6 0x11bc2a385770f72 0x135c1e54ab5814a 0x1edc0808387090e))))) (q (q (q (q (w 0x15dc1a488ab0b2e 0x151c232817302ee 0x2962378ab5014a 0x56445882c1102d) (w 0x11940b988c102ee 0x26f433a481788de 0x30c6668817014a 0x7441008ce2814b)) (q (w 0x205e28f84e10a36 0x339a052c0a508ed 0xc941948159150e 0x118c20f89d31166) (w 0x1ee4232845f06be 0x118e05283ad1162 0x22946638aa51525 0x2943dc878d0196))) (q (q (w 0x25f2163c8b1058e 0x27b445982c70656 0x1ee42328463070a 0x1f8a163c89d014a) (w 0xb1c3db8a1d0716 0x21ca163c7b9014a 0x56c0bb81591476 0x11941fc84731996)) (q (w 0x118e44e88b1014a 0x332c0ac883910f5 0x5cc0ba81771166 0x332423988b108ca) (w 0x11ca231c2c708c6 0x21ce23287b982e6 0x20d243dc40b1205 0x167244ec5470692)))) (q (q (q (w 0x10142a88349122e 0xb0442a8473014a 0x5d40bb8ccb02b2 0x118c43984731166) (w 0xb1e16388b108ca 0x118e16387af0149 0xcea2cec45f08e5 0xf4a3d7c24b02da)) (q (w 0xe1421c4855874a 0x42414d80c890e7 0x56c434429b8206 0x1ec4096887f1136) (w 0x118c192832b02b2 0xfa41f384650b4a 0x30c66680a5058e 0x30e4438828814b))) (q (q (w 0x16ca0acc55f0d8d 0x118e5c782c7814a 0xe82232c8390d71 0x140439e43a18752) (w 0x9421f45a5921a 0x29463245b38052 0x21a664d843c9053 0x221e0b381610be1)) (q (w 0x1d640a680650c0d 0x2e7c33148a5814a 0x229465248b18cce 0x29449a48a5814a) (w 0x230660488b09167 0x1f3a49ac0a5120d 0x58432547cf814a 0x57432f497d8cce))))))) (q (q (q (q (q (q (w 0x185251dc6430c46 0x5643a04a8782ca 0x2a4e4d7864e82b3 0x1512552cb7b0d79) (w 0x141c3774ab581a2 0x9646254b9f8dca 0xeb449b4c9b84be 0x1b9428586ec926f)) (q (w 0x331e4eb843c994b 0x33260908a6f02b1 0x332e1d683b30991 0x24de1d48147126d) (w 0x1bb2666c5690d81 0x1c3a667c6f50ab6 0x1a222d2c90d0b4a 0x275c4fe490d9992))) (q (q (w 0x3326208827e93af 0x184a669c2451091 0x15a435e4cdb91ce 0xb446644ce38e1a) (w 0x33262bd85390a76 0x339e39b85690d91 0xaba543c161150d 0x25c43184ced8656)) (q (w 0x33c6483866a99df 0x3382666cccd0e4d 0x2f64323870f060a 0xdb43db4ce18dca) (w 0x33d623b8153087e 0x2a4e05289711525 0x3362526ca4d1511 0x336639d860b0482)))) (q (q (q (w 0x156c41d826b0c25 0x29417182af19b2 0x220c303426b999e 0x2a4c374864b0e52) (w 0x29341fe826b1107 0x11dc0ba8cf5090e 0xcac1578ce108a2 0x2e74052845b05c6)) (q (w 0x33b2135c453080a 0x56266cc0a519c2 0x220c670cc1f126a 0x27f419583fd055e) (w 0x220e05282e30eee 0x330605282e31981 0x330267bc0a50895 0x33644418cc18f06))) (q (q (w 0x181a441c5a502ea 0x2a4c374864b118e 0x1ddc4408ce119f3 0x33646768ce185c6) (w 0x2b8c1c2843907fa 0x220e052888308ee 0x27b65ce838513d9 0x115c228826b1105)) (q (w 0x9ae22d87b708a6 0x189c33183051549 0xe42441c6e50c8e 0xaa425a836d0146) (w 0x32c63288c08147 0x19aa154c0a5155e 0x23065aa8a6f076e 0xabc4608c8d0ccd))))) (q (q (q (q (w 0x1e9c0ad82a91552 0x62c44180a3014a 0x16aa051c7a7080a 0x2494452488386da) (w 0xb8c3858bd90cc6 0xff467c48c1814a 0x2b742c682370a72 0x116c22984510a36)) (q (w 0x2a965a48666924b 0x23043c182a91249 0x28c0c28883090e 0x114420287a702b6) (w 0x116c3db84530eee 0x198a051c26b05c6 0x22c2154c70b0a8a 0x307a492c0a518ca))) (q (q (w 0x2d54225490d921a 0x2492632c0a517b3 0x10fc06582a9121a 0x203c31342a986da) (w 0x243637287150c8e 0x29bc1fe88690cd5 0x24960528b551526 0x18ac374880f0c95)) (q (w 0x1cd2407c9250e5e 0x29bc6334a9398d2 0x2a4e6048b471526 0x203e154890d101e) (w 0x23cc486c3f508ed 0x203e407815b18cf 0x199c3038b4711cd 0x23045498925924a)))) (q (q (q (w 0xcca460c2e30eee 0xaa44604a9387ea 0x198c0b386028553 0x8342cb48c18dca) (w 0x14c402b805d0422 0x128c349822f0466 0x1e341c2838b11ba 0x230467082af1982)) (q (w 0x11dc1c2843907fa 0x203c54982a902b6 0x9ac09580a30b4a 0x1edc22b83a108a2) (w 0x28e05282e308b6 0x83637285b70e29 0x19543a081170271 0x190a09cc0a50b6e))) (q (q (w 0x4e60528139135e 0x84639785b70dd1 0x121c09c83fd1499 0x114c228840519ea) (w 0x1bc209cc2e308b6 0x2aba135c7e51726 0xedc15742a983fe 0xdbc3ba44a3814a)) (q (w 0x15c20881990fcb 0x89411685390a76 0x2b7402e818b0b1a 0x128c56a8aa90a36) (w 0x4ac3ec84870552 0x1e9c09c888302b6 0x834108826b080a 0x114c22d87b70146)))))) (q (q (q (q (q (w 0x15e1d082e308ae 0x10f454480b70a81 0x28e4fe848700bb 0x4ae05288b319e1) (w 0xd7a09cc0a50291 0x27cc19581499536 0x281c24286730766 0x1e9c44284e48947)) (q (w 0xff43a7878e8ce7 0x1bc435c89af036a 0x29437686f50c86 0xcac47a82ae8e9f) (w 0x29402b84a30b16 0x114c33987b6901f 0x203e02b880f04d6 0x8c1b681ff087d))) (q (q (w 0x18e41828bb88047 0x10f40658caf0eb2 0x162c171844b07fa 0x203c22880a516aa) (w 0x139415487b68eb3 0x1d6413587d908a6 0x112a154c057101e 0x1e0a3acc0a50b16)) (q (w 0xd7a251c0570946 0x12141d989f30046 0xff44344023940e 0x8c60480a50eb2) (w 0x114415484a316aa 0x18aa011c45b00ae 0x27b439582af14fe 0x114c3db86730656)))) (q (q (q (w 0x32c09c42a9814a 0x203e1b6843f0947 0x310454988e718e1 0x156c1638851059a) (w 0x2d1c40787270a16 0x116c32582a90cce 0x1cbc37482110f6e 0x15c17180230e16)) (q (w 0xaa65aa87588047 0xc7a3acc58b058d 0x162c459480f834e 0x1eda442c3fd10d3) (w 0xe143af48b38f4e 0x23d623b87b70716 0x1e0c4d7884b0e9d 0x2b8c4f6832b055e))) (q (q (w 0xe1421c83fd06b6 0x2f64052815b08ee 0x11dc1c2843907fa 0x22cc47a874b0f6e) (w 0x8c0ad805708a2 0x1d3e22d80a50b16 0x192c571816d0c0d 0x1ba4229845b08ee)) (q (w 0x8e011815b0e9e 0x121c23b87491155 0x1edc25c838b155e 0x8c3a7c5470aee) (w 0x192c47886669097 0x32c0ad81530552 0x1edc1c58aaf08ee 0x2942a3857708a2))))) (q (q (q (q (w 0x2c34224845b07fa 0x8c2a385771096 0x1edc20288828047 0x1ddc5ec42a988a6) (w 0x2a94425c0a505c6 0x56c0bb8189117e 0x14e41fe87b70f4e 0xc8c15782a9090e)) (q (w 0x22ce052802308a2 0x10f429e80e304fd 0x1c542da871091eb 0x1d042da873c949b) (w 0x1cbc2da872a94ff 0x23d405b80ee9537 0x23d621e89230a7a 0x1c2c3338b4713cd))) (q (q (w 0x294171877718ca 0x121c1b6843f0196 0xff4208827f0a76 0xb8c19182af11ea) (w 0x2a6a47ac0a51846 0xc9447a412b8256 0x8c22888b30f6e 0xc9401148b388b6)) (q (w 0x1b043ca862a91eb 0x1741fe884b0cce 0x6240c38487117e 0x10143d3888302b6) (w 0x153422888f50f6e 0x8c19182af1166 0x181a02ec0a505c6 0x18ac549892502be)))) (q (q (q (w 0x199c60f86c116ee 0x1ddc632870b0c96 0x19b2425c0a505c6 0x2932492c6710b6a) (w 0x28c1fe884b0256 0x1edc1ac82e30eee 0x1534228805d11ea 0x291a02ec45b1166)) (q (w 0x4ae3db87a7068e 0x12141b6881d1405 0x181c0af8b48903b 0x29438580750c96) (w 0x22ce0c4890c9097 0x2dc43ac884b0ccd 0x1cda3acc8b30f06 0x10f2425c73b0b6a))) (q (q (w 0x2d5444280a51462 0x22fc3ac8a9b124a 0x1edc47a881d1166 0x4ac19182af08a2) (w 0x176052802300ba 0x13b45088a0d06bd 0x17622d805c8eb3 0x22162da83d90c25)) (q (w 0x10e247ac0d10271 0x12e424e835f083e 0x264457084870766 0x33241688b25183a) (w 0x151c2e785771196 0x8e171802300ba 0x121a02ec7710de1 0x25c437742d18942)))))))) (q (q (q (q (q (q (q (w 0x190c3f7865e8943 0x18e23b8c6e50dde 0x28ec543861702d6 0x260e6658982921b) (w 0x1d9a4f3cb6b0441 0x1d9c3864a11814a 0x242608a89088ecf 0x18dc32a86710d9a)) (q (w 0x57447a4a31814a 0x182c0da85fa9477 0x2a965cc83fe950f 0x52a5c9c41f193d) (w 0x294663414b814a 0x2ee6092819a9733 0x6ee1bc81bb0955 0x12a25dcc1271771))) (q (q (w 0x59c3344bd98392 0x22d616188b49813 0x239a632c2371601 0xe2c23b4c6982ce) (w 0x1cdc0da86c8991b 0x32be25788b4993f 0x28c36d8777139d 0x114c22b86d708a2)) (q (w 0x1942fe40a3814a 0x2a4c47385fc939f 0x4540b08a3b0c42 0x1b4c36b832b0cba) (w 0x19ce339832c9983 0x6d43398caf0db9 0xabc40e850f0db2 0x1b842db855f1982)))) (q (q (q (w 0x1b3c32086b70da6 0x242432e4673814a 0x11dc3a4862102a6 0x151c2bb8aaf0716) (w 0x114c35b86d70ce6 0x28c22d86410f6e 0x19ce05280230da6 0x143c0958aa70441)) (q (w 0x8c36985fd00ce 0x6d40528323055e 0x22cc157881d0db2 0x1edc05186730646) (w 0x29401186b70da6 0x189c06886628047 0x180c0c28175056e 0x220c0ad8b390eae))) (q (q (w 0xc9c20287a7055e 0xcd2051c0a50d7a 0x2c1c121844b0266 0xc9c4fe82af07fa) (w 0x28c3888767014a 0x300c3e086bd0f6e 0x1b9438a8647041a 0x8c2288b370e16)) (q (w 0x28e052845308ae 0x181a095c7570c15 0x1e0c23141338bae 0x18c408a88f48897) (w 0x112c2c3864f0cd6 0x14ec2c685228897 0x22d428b84ad04de 0x2a4c45f812b036a))))) (q (q (q (q (w 0xc9c1578b8f0896 0x1e9c0ad8783090e 0x4ca095c0a50586 0x230c068862b1526) (w 0xc9c157812b0cce 0x4ae05287a702b6 0x52a099c7710dd1 0x2e84338444b80ea)) (q (w 0x4ac39784638caa 0xabc05183290266 0x1e9c0ad8453080a 0x8c19382a90f6e) (w 0x2e62095c0a508a2 0x1bb41cb81b510ce 0x31ac41545238dde 0x148c2db8b6b0c26))) (q (q (w 0x2e3c4f681751072 0x2f1a291c59f0f06 0x1f6403a8ba90b6e 0x28c09582110a46) (w 0x1edc3d3815b055e 0x114401183270552 0x161c5f0412b814a 0x1b0436686c70d72)) (q (w 0x2e3c15487830256 0x2940118327055e 0x2945c2864e8257 0x25c45c2864a8553) (w 0x4cc45880750552 0xabc135855f0652 0xdb421f80cb064e 0x30944834133814a)))) (q (q (q (w 0xff4099872f0e82 0x115c22887b713fa 0x8c09580a308a6 0xe5c4eb4133814a) (w 0x4cc36086c70b0e 0x28c229845708a2 0x5d423b4133814a 0x1d72291c3f50553)) (q (w 0x1cf4318860d02d6 0x1ebc30346738c9e 0x19cc4b8864b0e56 0x19cc25086e88ce7) (w 0x9ac4f688390a46 0x1d7430644a18f6e 0x45451d86311526 0x193c335873d02c2))) (q (q (w 0x19c2339c2c312e2 0x1d9e32a87410fde 0x9ac3b386730ee1 0x23fa339c4510f06) (w 0x2943ca4767814a 0x1dc403885ba8ee3 0x4445ed82470492 0x1c943158a3b021e)) (q (w 0x1cbc0b082c30d16 0x2a4c3ae860680e3 0x1cac161816100e2 0x192c39786e90cce) (w 0x9ac5da84a10ce6 0x1e0c3db80a30256 0x236436340718266 0x9ac2d280710d82)))))) (q (q (q (q (q (w 0x29409987830256 0xc9c40e835e80e3 0x8c24289f308ae 0x13942618b248147) (w 0x1d644a5830f0622 0x114c22b84ed1306 0x12bc59c88b4821f 0x1c5435e87110e1a)) (q (w 0x1d2c13587830dca 0x148c41c897a8223 0xaba095c26b13da 0x118a099c0a5174e) (w 0xabc0958133160e 0x2c1c395412b814a 0x4443db812b0e5e 0x8c0878327055e))) (q (q (w 0x4ae05280710146 0x4ce2ff88811561 0x197c123c0d11185 0x4cc54985230c46) (w 0x4ac37687b7036a 0xc9c15781110e96 0x1c40518023021e 0x27b449e412b814a)) (q (w 0x118c5d0865a88c7 0x1ae436487b70486 0x9ac09586c10c7e 0x43c19382af0222) (w 0x29403880a30046 0x18e40b685f28257 0x2b8c443832908c7 0x12860ad845308ee)))) (q (q (q (w 0x2b8c35c81b50265 0x56c25086ed08ee 0x114c15781110256 0xc9c051810f0e96) (w 0x1c6052802300e2 0x1c2087c0a511b1 0x161c315407188b6 0x1abc36041118c62)) (q (w 0x128647385fa8257 0x1c6011832100e1 0x13222ddcb090cd5 0x3152339c4ed0ae2) (w 0x1d3c03846af964a 0x13645f782fc8e9f 0xd240a98ae101de 0x104441384770e92))) (q (q (w 0x15dc224838b155e 0x28c2a380230f6e 0xc84038874f0ec2 0x118a011c45b0046) (w 0x15943a34071910e 0x156436640a38abe 0x1d02224c0a30d96 0x117a231c7150a0e)) (q (w 0x6b411a474993ba 0x53415b823700be 0x5323a7c0a50676 0x2940a7414d814a) (w 0x1136052844c829f 0x10d2219c0a50865 0x2942184435814a 0x113e052844e8863))))) (q (q (q (q (w 0xefa1dec0a50779 0x2941dd43bf814a 0xf0605283c08777 0x258a3acc0a511e1) (w 0x2944e5475d814a 0x1ebe052890a8f2b 0x26ba157c0a5055d 0x29434d481d814a)) (q (w 0x20ae05289a48d37 0x2dda433c0a51691 0x2944054883814a 0x221e0528b869017) (w 0x23ea45ac0a51851 0x29408548d9814a 0x23c60528c528217 0x25ba47dc0a518f5))) (q (q (w 0x45409c40a5814a 0x241e3db887691ff 0xe7425f89bb10ed 0x2992483c3e7120e) (w 0x44c0a5490992c2 0x196a4b0c15f1217 0x62a25ecb5d097a 0x12f421849638652)) (q (w 0x25be5b286b68863 0x5324bdc0d50865 0xd941e04983897a 0x13c40a3851e934b) (w 0xa400f8390935f 0x151c57e85769397 0x27b64338c3693af 0x252a4fec00b07fd)))) (q (q (q (w 0xe92532c3ed0a26 0xf441e7838113fa 0x4e42a28b588703 0x2ac619182ae93fb) (w 0x181257ec0630299 0x21143344b09974a 0x224403c8ce89673 0x48419086de9693)) (q (w 0x91411082b1029e 0x6f425484b30e86 0xdcc39685ad0d66 0x1844448805f0fae) (w 0x28c5c687651692 0x15ec1a28472837b 0xf441d38c5d10da 0xdcc4de86a1004a))) (q (q (w 0x2d260518765171a 0x8dc1218235055d 0x137425987430676 0x12a40b282c10916) (w 0x1bcc3eb86350956 0x3b407480250056 0x28c2d086a11692 0x2d263b28b8d06e6)) (q (w 0x26f44ad8a491315 0xe7c0518c5d0efe 0x276c1ae8b4919d2 0x2d263b28b8d06e6) (w 0x6f25acc32b0cdd 0x224404280a31662 0x145a4837313fe 0x221a0dec765171a))))))) (q (q (q (q (q (q (w 0x6f4379843f0196 0x1e435987d70c22 0x22441b989ff010a 0x2165c687651692) (w 0x224404285b319d1 0x2163b28b8d1692 0x6f612182ab0d3d 0x2d2611082b11185)) (q (w 0x1d42d68611048a 0x2d225b2c0850e26 0x30525a4c0750b5a 0x8dc1a6829f062e) (w 0x1c4c5b281831692 0x1d0c2bd8b31010a 0x28c3b282d91712 0x53c0ee8bf48307))) (q (q (w 0x6bc0d98289043e 0x9541108c150562 0x1a543828731046e 0x21438980750b5a) (w 0xd342c884728367 0x15ec19086df0366 0xc943eb818302b6 0x28c3b282d91662)) (q (w 0x57c2ce86528367 0x60c0ad81b30c22 0x286c25c83250fae 0x60e55887650146) (w 0x194c3fc8bcd0eb1 0x6ce19386df0b42 0x5f45ac81830de6 0x20dc57a428982b6)))) (q (q (q (w 0xaec2458c1509e2 0x1dfc5c48b4d053a 0x5cc3eb81bd0e86 0x168452882890d66) (w 0x28c04287130eca 0x60e0ad81830de6 0xaba144c941077d 0x1d9c308429f8656)) (q (w 0x1fe619382ae8563 0x11cc23b8a1d0f6d 0x60e5c681831283 0xac2474c2ff11d1) (w 0x1d943a4847302fe 0x59406880850e26 0x6cc5c681830c6a 0x6ce0c1863502ca))) (q (q (w 0x6cc158c8c30d65 0x59406880850e26 0x1dfa0d9c1830c6a 0x168419d4b318aa2) (w 0x6ce0d987d69693 0x5325acc29d05b9 0x28ea5b2c06502c6 0xc8c1584b77822a)) (q (w 0x344042871302b6 0x6cc37981830c6a 0x2165c689410fae 0xcac37980f50d65) (w 0x2140c18635064a 0x194c3a484728367 0x1bca158c15b02d6 0x1d940d982b1064a))))) (q (q (q (q (w 0x2e3404281830c6a 0xb740e68adc810b 0x2e2414e803b0aa2 0x2143a184b30efe) (w 0x21605187650306 0x532051c4a30879 0x1d5c359418380be 0xac603c83d08367)) (q (w 0x2a2a251caaf098d 0x2b4021801b0386 0x5340a58221043e 0x6e19d8339051a) (w 0x29b2056c2bb1711 0x82c47544c789f2 0x2a44390420b8ea2 0x250603a801a8faf))) (q (q (w 0x30fa042c0850d95 0x140c1634a6d8652 0x2e1628782c69517 0x53a555c4ad1555) (w 0x1d40a74b878242 0x2e960ad84729743 0x194c459815f0c21 0x19bc5d2845b0f6e)) (q (w 0x2a4c3084ba7864a 0x116c3db865302da 0xb1a5d4cba70de6 0x2f1e3898bb58a02) (w 0x2a2a5d4cba91749 0x148c22f4bcd8b72 0x19bc308865308e6 0x18d40b2816f02d6)))) (q (q (q (w 0x56c5d386f31752 0x2ea6194866e974f 0x1d0a5b7c07516dd 0x61423c4be18d3e) (w 0x2fd656182c688f3 0x1222614c3a71985 0xc444a58ac517a6 0xfc42b883eb061e)) (q (w 0x1d0c27685e5148e 0x8dc12082430c22 0x322a629cc3f1586 0x58c3114c558a06) (w 0x298e53183d298bb 0x22a2635c3d9077d 0x160c16348a988f6 0x13b45238c9098f7))) (q (q (w 0x32be3b385fe9917 0xfb420384b712c9 0x1392203c35906ba 0x4543cf496589d6) (w 0xa642cc479f8242 0x19c2660c5530af6 0xe5c2274cc38afe 0x332649d86c8998f)) (q (w 0x190a665c3a90745 0x2d421e4cd9903a 0x33b620a83fe99c3 0x22541b38cd512f1) (w 0x115c3db89bd14b6 0x33561f388770eda 0x13c2f185b90d01 0x2e43b683d10796)))))) (q (q (q (q (q (w 0x1ff40968439087e 0x1ff666a812d08de 0x3fc678c3490b31 0x1ea43d88a910af6) (w 0xd6c135892d0aa2 0x1b3a3d4c7fd19aa 0x1df43fec6e10b6e 0x131c2cb8aed05fa)) (q (w 0x28ac1318bef109a 0x55411687d90122 0xeac261805f009e 0x27ac28d87bb07a2) (w 0x1edc22d89e910de 0x8443d0815b07ce 0x1d1a576c26b10ee 0x14fc5f7c6f30b6e))) (q (q (w 0x195229fc3fd0806 0x114466c85b7103a 0x9ac43b821108b6 0x100c48f86f299ab) (w 0x84424382e30032 0x16dc490865499b3 0x335429f826f19b2 0x116c2cf82e30032)) (q (w 0xda4243821108a6 0x21dc3db845712f2 0x279a29fc26b07ce 0xca415787d900c6) (w 0x24862d18613064e 0xc9c1578b630d71 0x1bb419487d90b46 0x1ff449085b70bfe)))) (q (q (q (w 0xda42c687a90a7e 0x25e41c3819d046e 0x1edc22b8aed09da 0x248613583e710ee) (w 0x27441d2822703e9 0x114c22b87ad0402 0x1eb62a88576844f 0x7d2576c5191801)) (q (w 0x8044e881f7064e 0x2bb4112826896c7 0x2652576c92116c6 0x15ec14c88cb0406) (w 0xd7c229898a96c7 0x24841f383e107b6 0x12fc1d2892a9803 0x147c29089d109ee))) (q (q (w 0x16e4379492b91d6 0xb6c0c54cd58e86 0x33d62bb892099b3 0x33e637384030dd1) (w 0x16e438f84030e55 0x21e439b4cf999f2 0x21e62d0859f0e7a 0x33e443c85b91971)) (q (w 0x1f8c66a8cf50a86 0x25e41d28927150a 0x115c2d0859f13a2 0x2bb4600892b08de) (w 0x265243cc7a91242 0x25e2493c57b0532 0x115c43c892b9582 0x1e6243ccc0108de))))) (q (q (q (q (w 0x13144ca81070aea 0x9400f89d50192 0x1fb40c580071396 0x24841e8823102aa) (w 0xcb40b982dc803f 0x258a262c1a503d6 0x13144ca81f305b6 0xcac66c8994898b)) (q (w 0x15f42a984c503ce 0x1edc00f83870aee 0x116c23b89d11242 0x7e43c846f08a6) (w 0x197a262c8cb124d 0x13142cc48799276 0xd7c2a884530f32 0x248400f83e107b6))) (q (q (w 0x13162608a3c803f 0x148427b84bf1365 0x249e2f2851f11d6 0x258e49385151675) (w 0x1eda4d9c9071241 0x24842be8979070e 0x12224e5c46f08ae 0x13d427087b7175e)) (q (w 0x173c237801f1396 0x16e4566401f9242 0x213c3db49cb9816 0x11bc490801f1396) (w 0x7e49084431366 0x297c41fc83f055d 0x15dc25c83870e6e 0x18cc0c586c901aa)))) (q (q (q (w 0x24842d0855305a6 0x1c7c00f82bb08ee 0x114c22b835f0f52 0x26cc237845b0b72) (w 0x335467c8434909f 0xe443f180d506c2 0x7543648633147b 0x213c60582db03a6)) (q (w 0x16842dc871f06be 0x115c22989210f52 0x213e00f89b308de 0x74c0ea8a3d0c45) (w 0x7c49085a105b6 0x11bc3db87a90dce 0xcac41f4a3d9366 0x7c15d85a10dda))) (q (q (w 0x188c06a8a4b0d72 0x272c2a982d30316 0x11dc49086b9147a 0x1ea4373801f08b6) (w 0x26cc237884f0f6e 0xb740b98878907f 0x1b9c37486430d72 0x56c237845b0f52)) (q (w 0x6940d4801f08ee 0x24ec336484f907e 0x1b2416e817310f3 0x28f6328872b02b6) (w 0x6a400f847708b6 0x1ea438f883f034a 0x26cc237884f0b72 0x15440b98cf0803f))))))))) (q (q (q (q (q (q (q (q (w 0xd7c3d884531242 0x20fe00f83e107b6 0x21e2427c3931625 0x56c32886c9107e) (w 0x1cac3d4871f0f62 0x21f241fc9b30b72 0xd260be85510692 0xd7c3d88921107e)) (q (w 0x20fe00f83e107b6 0xd7c3d883491241 0xd2600f83e107b6 0x20fc374859f089d) (w 0x237c4c648798726 0x21f61fe840319aa 0x278c2cc82991395 0x114c43c898b1583))) (q (q (w 0x24b443e857b1196 0x1ea441f86e70dd2 0xf841af89210aa2 0x7e4d9801f07b6) (w 0x45c08a88a10d9d 0x1ba41a48643003e 0x13142be401f907e 0x1d042db86ee8693)) (q (w 0x18dc2db8622907f 0x19542db864290f3 0x4843ec817110fb 0x16e436748a1822e) (w 0x16e432149218dba 0x16e439549b38ca2 0x16e432f4aed8dd2 0x16e43114b3b8cda)))) (q (q (q (w 0x16e438f4baf8c66 0x235646a8c018dce 0xf4265cc3e9003d 0x336628f89e90142) (w 0xd9c2c6853f0ff9 0x3364276845712f2 0x11bc00f87b70f4e 0x1b9a29fc9091972)) (q (w 0x2fbc23087e18fc2 0xbf413c85770422 0xe4c44b800d0a7e 0x97c05083cf10b2) (w 0xd9c1c3819d044e 0x13b42c9858d12f2 0x1edc3d38cd909f2 0x11bc22b8451003e))) (q (q (w 0x23545d742279972 0x56c59d81150f52 0x2bb423b8a930a46 0x116c113835f1366) (w 0x7c237845308ae 0x35435c401f9972 0x35436642278c46 0x89e11385b70c6e)) (q (w 0x239a230cb410ff9 0x1da4232453f82b6 0x1da6182881a88cb 0x1ae23d4c4571225) (w 0x1bb244bc6cd0b6e 0x62a46ac73b0b6e 0x16e439b49138656 0x16e43884b418dda))))) (q (q (q (q (w 0x11ca65cc01f0dca 0x33d622d8cf182fe 0x2a4c67dc99d175d 0x33f667a89b30f6e) (w 0x2b062bd88cb1581 0x26cc67e868719f5 0x45448c4cfb99ea 0x33fe67d85ff19fb)) (q (w 0x26cc0be8469175d 0x194239815b19fe 0x26ca234ccfb0bfe 0x17fc234845b19fa) (w 0x167c67b446999f6 0xff40514cfb822a 0x4540ad8cfb19fb 0x8c50e89b308ee))) (q (q (w 0x7c22887b708b6 0x300267dc4691802 0x11cc0ad84690146 0x9aa051c11519f6) (w 0x29440c54ac19582 0x154c2a88acd15c6 0x11bc13589e31582 0x24642ff4acd88e6)) (q (w 0x45467d846f15c6 0x113c1c98acc99ff 0x24b400f859f014a 0x45405183fd19fe) (w 0x33ec135813f0262 0x5fc29f85fe8147 0x33ec23980a31366 0x2874498859a814b)))) (q (q (q (w 0x2014052879f106a 0x33ec23780a31366 0x9ac00f84691802 0x29603283bc8147) (w 0xa7a051c0a315d9 0x7c2d183bf1716 0xe244ed83610263 0xf540b98175113a)) (q (w 0x2cec00f846f08e6 0x4c2234c26b0146 0x276c2ff836107b2 0x1edc22980230a46) (w 0x28c59d86f1003e 0x2c14490446988d2 0x2cec22d89b30652 0x150c206453f8146))) (q (q (w 0x14fc19485951242 0x28c59d8cd50d72 0x14fe2348c010dd2 0x15dc2a98bd905b9) (w 0x5cc25c8385152a 0x7c237847307f6 0x24bc0518b3b04d6 0x1edc2c68a4a8f3f)) (q (w 0x4c23cfc26b0f3e 0x14fc3cf813195a2 0x11a40518b3b003e 0x14fe37885ff07b2) (w 0x28c59d801f0261 0x4c637885ff07b2 0x1edc4c5892f12a9 0x151c0988b0d0972)))))) (q (q (q (q (q (w 0x11a4135853f0fc6 0x5d429184588263 0x28c59d813108d3 0xcac50f8a948147) (w 0x4c61c583850952 0x2cec30789431365 0x16e40b9868702fa 0x2bb4239815b0146)) (q (w 0x56c6408b3a8a7f 0x183c29f8baf08e6 0x33523cfc0a30b72 0x1b2444e8543081a) (w 0x1cf41948ac11242 0x16e41358393072e 0x11cc29f8aed0146 0xabc03383bc9263))) (q (q (w 0xf542d189310656 0x28c2dc860f08de 0xca4490479f8f3e 0x2cec4ce89b29263) (w 0x11cc3cf817519ea 0x1e7e29f8baf15da 0x250e1df8067053d 0x168c4a14a1f9676)) (q (w 0x292e23783d51287 0x4f409083131241 0x292c59d818b11ce 0x240420a80b5017a) (w 0x10f41fd892f0762 0x11cc0ad826b0f1a 0x1e7c38f853f15da 0xe2405185b90c1e)))) (q (q (q (w 0x287a525c46f003e 0x183c52580cb0ece 0x56c23783d50b46 0x287e05185b908e6) (w 0x262c14c84f51395 0x232c13585990b2a 0xfbc57185510af6 0xfbe237826b07ea)) (q (w 0x287c1b0889d13b5 0x1e7c38f83ef0712 0x16e4135801f0a7e 0xfbe239846f0146) (w 0x16e423489430c1d 0x74c51e43f58146 0x40a29fc4770722 0x4c4003802b0192))) (q (q (w 0xe3425481c905ba 0x15f42a9853f08da 0xd945a084b90aee 0x1edc13583f506c2) (w 0x30041f7845b08a6 0x2d02064c0a30b72 0x12b425c847b092a 0x168c2d087e31402)) (q (w 0xfbc22987b704d6 0xabc53986c88207 0x16e42d184ad0656 0x252a098cb410146) (w 0x122400f83ef08ae 0x40c09885770b1a 0x1e52098c3ef04d6 0x1144098873d072e))))) (q (q (q (q (w 0x33e405185b915da 0x4c61f7810319aa 0xca4490840d0d91 0x4c425c85770a86) (w 0x2bb4135810319aa 0x16e41f787b71802 0x8401b41038146 0x15f41c884a903a6)) (q (w 0xd841b28b410972 0x3241ea8b9d0206 0xfbc3db826b08d2 0x58466440219802) (w 0x16e460080211676 0x116c4d98aed0146 0x56c67e402187de 0x7c0118a1d08ee))) (q (q (w 0x2cec5d880210f6e 0xfbc22d80a30b72 0x167c59d8bb119ee 0x16e422d8aed08a2) (w 0x24c201bc3ef0146 0x26cc5768451103a 0x28e01b83ef08b6 0xdc05183fd1545)) (q (w 0x840118a1d08ee 0x8600f83ef0f6e 0x54c3d387b71135 0x8400c843d006f) (w 0x28e20183fd0652 0x2284064c3290ff9 0x225a081c02104e6 0x168c27284ad14e6)))) (q (q (q (w 0x167c450844c8263 0x20fc1cb802104e6 0x119411382b48393 0x121c2a0826f112e) (w 0x168419582af0262 0x23541b2827302e6 0x1f8420287b710de 0x844a98a130046)) (q (w 0x28c4848bef003e 0x312098c02107fa 0x10ac29e80b3145a 0x322062c4530a9a) (w 0x31450984510392 0x3c4139817309da 0x28c484813117de 0x842051c02107fa))) (q (q (w 0x28e01080a31212 0x31628d89e90ae1 0x13b4245832b1441 0x12fc28986748193) (w 0x4c44dd8a128263 0x8409887ad0042 0x1eb4202851a8263 0x1d420e4c0210262)) (q (w 0x12fc4aa41d3880a 0x8409881c90fb6 0x272449a883e8263 0x167c22887b708da) (w 0x8413980a3003e 0x72609882110a4a 0xcac157832908c1 0x20fc27483970262))))))) (q (q (q (q (q (q (w 0x840e488570b2a 0x40a0e4c1310422 0x28c2cf844f0262 0x4c4108883f072e) (w 0x163443787b68207 0x26a44d3422788de 0x7c2d0859f0206 0x4c429287a90146)) (q (w 0x28e0e485430042 0xca43fe8ab90421 0x13a4098832b055e 0x844454891e8393) (w 0x78c237822708a6 0xca43fe832b055e 0x4c401080a317de 0x10140e4895284d7))) (q (q (w 0x28c5f7802104d6 0x2c7464541c98262 0x9ae2768485196e 0x15c21e840b1425) (w 0x1ff4135883f0392 0x7c194832b006e 0x4c40518bef0042 0x11ec4a787e0806f)) (q (w 0x115c25689a70046 0x13b44a98a1309ca 0x2fbc01b88d50206 0x7c2d185a10146) (w 0x184a01bc0210262 0x1f6423783f90ece 0x84139815b006e 0x116c518821080af)))) (q (q (q (w 0x225c43c80d100ae 0x272202bc0370fb2 0x284a051c7b708da 0x20fa081cca90046) (w 0x28c37486430fde 0x1f6400f845108b6 0x4c60108273006e 0x4c423783f9195d)) (q (w 0x9bc08180570b6e 0x56c00f85a1056a 0x344232802104e6 0xdc3ec889710f2) (w 0x56c538821080af 0xdc3ec806504e6 0x17fc32181038042 0x84139818502fa))) (q (q (w 0x5f408186548263 0x61409885b70c26 0x1952081c02104e6 0x40c02b4131822a) (w 0x184c2db85fe80af 0x21e40be887c8207 0x56c0a68a7101a6 0x9cc01b87d90422)) (q (w 0x15e02b87e10042 0x84432b83270ff9 0x11bc2f28451107e 0xabc08183f904a6) (w 0x1f6402b807500ca 0xde48480370042 0x122a02bc9bb0739 0x13043f1842f0d56))))) (q (q (q (q (w 0x40e1ea83bc81a7 0x284a010c0370041 0x2cc40e940379382 0x7c01b820c8393) (w 0x154448b80211972 0x7c106846f1426 0x15a01bc0211972 0xdc3db84bf08da)) (q (w 0x32e400f820d04e6 0x13e40e4401f8042 0x1dfc2a980d30d0a 0x2c9427b88ee8043) (w 0x84421820b0ea2 0x1dfc59880d30aa6 0xde00f82c68043 0x32b402bc5810ac2))) (q (q (w 0x2459a8ac516c2 0x13142a9800f001a 0x146c2be857709f2 0xb1a0e9c7e30f36) (w 0x1f4456285810ac2 0x1a5c59a8b61195a 0x2c94007800d0012 0x130400f84f909da)) (q (w 0x15c562420b83a6 0x18ec59286970fa2 0x26545b0884d195a 0x2c94007800d0012) (w 0x2fd202bc1d30982 0xabc5a2801f0eca 0x2b84244884d049a 0x15c263851f0402)))) (q (q (q (w 0x18c0a540578416 0x12fc3db8a248417 0xe02106c05703a6 0x60e2bf890d0306) (w 0xcac1578b45058d 0x249c21e80cb0306 0x7c2cc845f083e 0x15ec3b282990352)) (q (w 0x13dc1af85150aa6 0x8342768c19097e 0xa140e9805713aa 0x15ec14c89630eda) (w 0x60e0e980570aa6 0xa640c187b71069 0x12fc02b85530af6 0x1b5a02bc02103a6))) (q (q (w 0x15a0c1c82913fa 0x13b42b8405787ce 0x137c1d3894a83a7 0x255c57286a4841b) (w 0x16141634211991e 0x24dc101859a84d7 0x9fa1c0c4f9109a 0x2e5c05f88f70622)) (q (w 0x22ac29c853b13aa 0xe4602b85cf0a8e 0x8402b8ce3058d 0x275c480439d803e) (w 0xe7464784ed0912 0x215a1f7c0570042 0xfd627684df1996 0x1a14260824f15bd)))))) (q (q (q (q (q (w 0x21340f783f50aa6 0x255c35283ef0422 0x8402b839d191e 0xe763b08ca28423) (w 0xa14592831118c1 0x122435585cf15c2 0x8402b84ed073a 0xe44585439d8422)) (q (w 0x15c108839d090e 0x5944ae40218042 0xe4660186e48423 0x191a1f7c24b17b5) (w 0xca433243f582c2 0x12561f5851e88c3 0x62262c781058d 0x62230cbbf08c2))) (q (q (w 0x1184373853f8642 0x15fe5c2870888c3 0x4da2cec7a70b39 0xc9c00c40c18182) (w 0x195e4e881f48b73 0x2d22352c49d0aed 0x90424c42ad855a 0x11843da4499846e)) (q (w 0x1e042d084990a8e 0x1b9c35f8b8d0ad2 0x6419382af0642 0x18144c2817a8933) (w 0x1aae11b824111d6 0x1c7c35582ab1691 0xabc24c8709037a 0xc8419386650dce)))) (q (q (q (w 0x257c23080190652 0xaae35f8b8d0f02 0x12662bb8b590af9 0x1a9a355c2ab058d) (w 0x43c38b47098d3e 0x1d962308a9e821f 0x1a7a3cac2430421 0x5cc3d8479f88c2)) (q (w 0xcce1f483328f5b 0x118429f87090dcd 0x31ea384c53f17ae 0x14fc00f85030556) (w 0x1c2439087170d4e 0x199423089828e13 0x1f6654987b68f6b 0x1e7c35347db8d0e))) (q (q (w 0x1b9a384c7090576 0xc9c00c87090642 0x6a416b47098032 0x114c25a8adc85af) (w 0x5f42ce44b58f6e 0x1e6c46e87b68f3f 0x172c25b8bd3038e 0x215c2cb830f0622)) (q (w 0xb408347e189da 0xf0c3da842906fa 0x12a41d38b0906be 0x7343cd81ab11ba) (w 0x12dc5e981c7039e 0x1c2438f87e1034e 0x72451141ab8032 0x73624584ed0912))))) (q (q (q (q (w 0x15c40bd8263148d 0x172c1878555039f 0x73624584ed039a 0x1d4428f87c5106d) (w 0x1b9c3f081ab039a 0x138c1948321003e 0x12242dc86a708c2 0x1c7c24584ed0032)) (q (w 0x73c4cc41ab8e12 0x11842e585530f8a 0x166c21286e7003e 0x1c2438f84ed0b2e) (w 0x71c06284a8839b 0xbdc0e684b717a6 0x1c2438f84ed0642 0x2ca2062c01903d6))) (q (q (w 0x12240d384ed01a6 0xc3c0e641c78916 0x6aa0e6c0190b96 0x122424585b9018a) (w 0x6ae16188e4818b 0x15fa0e7c5d70c09 0xf9c2dc86a70556 0x1c5a1bec7090e3e)) (q (w 0xdf6390837d0b06 0x7ac0e883210399 0x1c7c42685e50f36 0x6406285b90e12) (w 0x10a619882b2839b 0x15fe39085810d55 0x1c72115c22b07a1 0x15fe1be857f039a)))) (q (q (q (w 0x14fc51087650dcd 0x8dc2bf850d0e36 0x1a9c384871f0a42 0x3161be80c50b72) (w 0xb1a2bfc4611331 0x1c7460d85818a12 0x1f142bf86a709da 0xdf42dc82ab0dce)) (q (w 0x1c2438f80c50966 0x2ab438e457f8a7e 0x1c6c0e6850d0e42 0xdf406284ad0afe) (w 0x16e435382ab0d7e 0x736190801e818b 0x73a062c019018a 0x73e230899902f6))) (q (q (w 0x181411b817b0a41 0x130c23085d70676 0x13042bc437d86be 0x1c2438f82bb0f8a) (w 0x73a261c53f018a 0x2b842a687230f8a 0x1afc18884f911ee 0x7c06287090e3e)) (q (w 0xc9c353853f0dce 0x13dc1be45798032 0x172c39187c5039e 0x1afc2a785470a9a) (w 0x7c06287090e3e 0xc9c353853f0dce 0x104a062c5790032 0x43a0e7c41f017a)))))))) (q (q (q (q (q (q (w 0x142429f801f0556 0x3142cb84ed0e3a 0xc9c35387090e3e 0x13043f140c58032) (w 0x172c2618336821f 0x15e406282ff061e 0x118429f801f0dce 0x14341f240c58032)) (q (w 0xdf616082b28557 0x18fa1f2c9e90f6d 0x60432d85fb1856 0x130e0ad81770312) (w 0x14fe37985830dd1 0xfc00a81df1049 0xfe09c814b1686 0x7a0efc32f006d))) (q (q (w 0x2ec42264579864a 0x11da2bfc4510e56 0x234c47a45b987aa 0x18cc33683210d92) (w 0x5dc0c0815b030e 0x21422e5c01f0b72 0xcac336460582c2 0x49409385e28d4f)) (q (w 0x1afe4be86e88d57 0x1c2637082c30d9d 0x1c5e00f87f1058d 0xda226c1150899) (w 0x48436e471d8a12 0x2c1c3a347238e56 0xb1a3b2c6cb0de6 0x11144bd47b58aca)))) (q (q (q (w 0xd5426787008f8b 0x158404247e186a2 0x1ff661f82c68fdf 0x274410384db03ed) (w 0x21401b41f7846a 0x20960318cd2903b 0x10cc21a841b0811 0x106e0c382728813)) (q (w 0xabc5d387650e85 0x15b62b683250656 0x2f6c1208bcf0c21 0x1b2c19582af174e) (w 0x15b62b683250de6 0x2aca3b2c50f0041 0x1b403988230852 0x8744228239047a))) (q (q (w 0x1cc4382873f03c6 0x1b60da86df010a 0x137c02a83810745 0x1b4276884d18ae) (w 0x1b2c19484890e72 0xcac15787650de6 0x1d1c19280210772 0x1f9c28e406d8ada)) (q (w 0x1b42598b890192 0xc94379801f174e 0x166a036c56d0e8e 0x7c3fe407391d2) (w 0xca403687430a06 0xc94042832b055e 0x166c10184e080db 0x28fc06587d68193))))) (q (q (q (q (w 0x1b43378ba70a8a 0x7c0428bc68473 0xcbc40e4381865e 0x1ce411c86ca8853) (w 0x1cb416386df09fe 0xcbc00f80850702 0x19bc090872c8703 0xbc0fb456d80da)) (q (w 0x2db424a83cf07a2 0xbe1f582530102 0x13220fbc32f0e39 0x27a41ce8cb1093a) (w 0x7dc39f84ed0f36 0xcbc1f583b907a2 0xe043a1802f055e 0x19bc5d38ba3010a))) (q (q (w 0x7de39686df00da 0xaec1618b890e8d 0x32c06f87d68e3b 0x77c63f814d0ecb) (w 0x1b43378ba7010a 0xd8420487208faf 0xadc0d684ab153a 0x46448285df0e3a)) (q (w 0x1a5438282390272 0x19bc3b28ba7010a 0x1840ef8c7f00da 0x1b433780850fae) (w 0x1b7c365848b0e86 0x1860fb86110702 0x4661cf81ef09cd 0xd9c1af84910bc2)))) (q (q (q (w 0x122435088d7087e 0x3443b287210c6a 0x2e9c09c85f70196 0x1acc365806d0cde) (w 0x15b4036866f00c6 0x19bc5d3856d0296 0x7dc308806100da 0x18636f83810e86)) (q (w 0xcda0f7c4891961 0x74c24482ff0e3a 0x8c452385e5109a 0xcbc00f8ba7045a) (w 0x1c7419d41f78d96 0x7c5d38adf046e 0x2eb43a34239865e 0x8e424f84b3046a))) (q (q (w 0x7c5d3884d0912 0x83211cc6cb065e 0x17942768af50912 0x102438c87468813) (w 0x291c2f281d305fe 0x7c5d38239044a 0x7de0fb86cb065e 0x1d0a11cc0df0869)) (q (w 0x143c21441f783ee 0x7de38981f7055e 0x1840fb877b058d 0x214197801f0702) (w 0x2e9c1db872c80c3 0x1020fbc06d0cde 0x7dc15743818302 0x28c3d341f78646)))))) (q (q (q (q (q (w 0xd142c744098f6e 0x6043d0442988e6 0x245444186348923 0x194c365806d0cde) (w 0x1bcc0fb87130702 0x18661f86df00c2 0x16a036c5a9043d 0x16e05480ab008a)) (q (w 0x1e6a054c32100c1 0x312a055c5e503a2 0x1b2a0fbcac50b06 0x18443ed8c470422) (w 0x29c4629859f00c6 0x160c22d865302c2 0x13944cf884c893f 0x1aca272c7b708a6))) (q (q (w 0xc9c61f456d864e 0xabc1948c768b1f 0x2a4c22d8c3f0b1e 0x116c0be84748bbf) (w 0x194e1908c3e8bc3 0x194c29f849f1751 0x1b2a24fc72d187e 0x179236fcba701ea)) (q (w 0x139627280ab1456 0x1d1a24fc49f08dd 0x1a7c15d82cd0afa 0x177c31a42cd974e) (w 0x14fc3db838b059a 0x31da2efc49f0e86 0x1f6c2398bdd02e6 0xb361c582cc8e3b)))) (q (q (q (w 0x167c1fd84f300e5 0x2502039c7431586 0x1c1434a85a90b3e 0x19ba390cba70e62) (w 0xb34039872108d2 0x2e9c651871d188e 0x311a039c74318a6 0xb363d881730dbe)) (q (w 0x2bbc36fc0630035 0x1cc1f48611059a 0x167c3a1849f0bbe 0x1cc438286950b52) (w 0x1ce29f8c53174e 0x167c1f9887103a5 0x1392166cac318a6 0x11dc3db840919b2))) (q (q (w 0x1cc27682cd08de 0x8545d38ac30a7e 0x30fc2b68c3f0642 0xb3646182ae80e7) (w 0x7da204ca4703a5 0x127e61f830f0622 0xf2427084a90911 0x165c27185751996)) (q (w 0xb7c0f584f50b36 0x2b0c61f849f03ee 0x1e2439341f78ca6 0xb6c39785c51062) (w 0x2bbc04b8861188e 0xabc61f85a70652 0xaec13786530a7e 0x7dc0ea80070d82))))) (q (q (q (q (w 0x163c4dc82830016 0x7de03985830522 0x218216fc69f0e55 0x56c00d43c98582) (w 0x1c942d4859f020a 0x311c0fb868b0df6 0x169c3608aef0792 0x90c14a805f04de)) (q (w 0x1cc2c18b030e56 0x163c15786530a7e 0x2b0c5058a7b0506 0x1cbc16182b48507) (w 0x7dc14180cb0af6 0x169c03985830d82 0x29ec329853f04de 0x41c04f81048507))) (q (q (w 0x2dc0598091013f 0x311c14180070016 0x163c2d38aef0792 0x7dc13786530a7e) (w 0xca403985830d82 0x1b41574105987e 0x181a036c05f0b1e 0x59c62381078fb6)) (q (w 0x14fc039858302ca 0x5320fbcaef0ca6 0x1eac0128a9917da 0xbf4025812900be) (w 0x6a036c06d03b6 0x16a42cf824303ee 0x160c34586fb0e4a 0x17c2c782af00e6)))) (q (q (w 0xa0e57786530a7e 0x2f4a14ac04f1851 0x122410f83c9846e 0xa5427184df03b6) (w 0xabc2d4849f0156 0x2b0c276805f0b1e 0x5ec4218092843f 0x179411b806c8127)) (q (w 0x166c58184250126 0x163c61f82e3043e 0x1cac2768aef020a 0x2b0c03985830506) (w 0x6d83ee 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,15089733908562725388294),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(12,14362820694),(13,174242850776866923983668606799832529756174),(14,14765531289),(15,1572993),(16,136905372467278),(17,133605495595214),(23,1085481322133446801),(25,954875282531164297),(27,105561304514670),(28,55616786528941771397922950),(29,16712081601),(31,1193225992035504769351963476334033625973735442),(32,1310877),(40,1090000867430719627),(43,1121528812259508302),(45,515044718053547161499015979144),(46,8855301932278463569979),(48,16241868914),(54,1089957981041320059),(56,711654512695713825),(57,16241352818),(63,968388282986668167),(66,16241320050),(74,117658348617879),(79,6789090952341408063631),(81,8929309628393068282017),(82,4058644027621966602257),(84,16241926258),(85,132506923434153),(86,136905372786745),(87,282270278373146871828672757766),(88,64079857652130375701569672),(93,136905573802137),(96,66496823744058005826723980),(97,702645114417717281),(98,1753174),(100,1062978719844106413),(105,136905372786857),(112,13892845713),(114,544983387358937113),(120,1302685),(122,4169256924873861890073),(128,1121523314768601289),(129,941312800562167822),(131,10268393488),(133,569517102465524759047630012448),(135,136905507086505),(136,128653062004760),(140,1058470171138973835),(141,122407096840658888262115334),(145,132505916383377),(149,15704481846),(150,14228791503),(152,9150287688078612226075),(153,594269252609481766774331793446),(156,17594266632214),(163,129206173704365),(164,69823804979456633365446790),(165,17594266632206),(166,17594266599438),(167,17044175241230),(172,136355146293354),(189,132505379938449),(193,837755294745616406),(199,10994736881380184383498),(202,91819019944070),(203,94018043199622),(204,98416089710726),(205,124804368777350),(206,132506722099376),(207,92918531571846),(208,95117554827398),(209,99515601338502),(213,544971293066715168),(216,8892393620048488743069),(217,599215572010157218385327554577),(219,1121523315976298665),(221,1040455773166362759),(222,294663884419202946561789394975),(223,130305752514731),(224,126455515504774),(227,1090003616210059433),(228,136905372827879),(230,1532033),(231,121510397894811),(233,1085496716839944380),(239,67078129041473),(242,1360508812254935739502189928356846109486022690),(247,74962330125735402503880878),(249,837765199746654346),(250,1053937981860438154),(255,680093575471693855),(258,1117024664621293736),(261,211686776753045521),(262,1062978719844016334),(264,4722659247085215539225),(265,128655343706227),(268,34760712756848120325087279),(275,134706349531344),(277,936862535235543207),(284,4353823459647710224415),(291,2914833287466285522969),(308,1080969475564880016),(309,576525631207882811),(310,8855301946026721869968),(312,136902150979737),(313,1974432),(315,1094487969752801310),(319,102266662445202),(320,133053390684339),(322,15839207605),(323,133053390676114),(324,7932595391639884849166),(333,64078972100324597892792456),(335,1302574),(338,136355683942519),(339,1085497268072161425),(340,13959946385),(341,463901001410535466),(342,4390617853758443618327),(343,1425454),(344,936862535235281035),(355,70376932425838),(358,783669768019501078),(360,75264635336085756714516649),(363,1121528264315601077),(367,8854842515084934504480),(370,8892393620046274076817),(380,116010960453811),(409,13892788369),(420,1121528813937361065),(427,1099010266178748593),(440,1121524415823773900),(446,4353724365611158781977),(448,1581213),(452,1080981022584717456),(456,1117005970171084857),(458,2028466291749516073564784185065478),(460,1099010266178748588),(462,1121528814138556494),(464,128657693196491),(469,74962293200719307437891782),(475,3357663238224448061471),(477,495439944778072134),(478,495439944778072078),(479,495439944778039310),(480,495439394686681102),(484,1085496718316085297),(486,1121528264047337679),(495,116562259992721),(498,132506990649543),(503,4464621008333423509521),(506,7600761162795520892959),(511,968389379210018962),(512,2332724720236450689190755142156294),(514,16174973137),(515,1117025214511292585),(516,1085496716839846064),(518,4280162589091381600311),(525,16174817433),(526,13892821145),(532,136903963254977),(535,136904701657257),(536,64683361205121973517738066),(537,531473140380385302),(538,531472590289027094),(545,16711614645),(548,16644980855),(549,355810211233259546),(550,4501419935183594053661),(551,549489187821797402),(554,132505983516829),(556,1638560),(559,14832697501),(560,14362001441),(561,1117021364273741935),(562,136352327991353),(563,463918595744325646),(564,1302673),(565,9187577560621528006842),(572,120960238952593),(575,13959930001),(576,194621209395299),(577,130307833077937),(579,15705358563),(580,16242229475),(581,16242262243),(582,29922832695026112912244742),(584,132505044263069),(586,1085497266461343889),(588,1121523863450353816),(591,133053591912571),(592,5313018107287874822170),(593,8855486620552029077654),(600,8855486620551492485288),(602,132506655105200),(606,117658348617751),(609,869283244070625334),(610,1117010363922989166),(611,132505111339181),(612,9150670557827942711496),(618,36876296263881447094837295),(629,1085495617529675945),(637,1080994218401956011),(651,544971292731129894),(657,13490184337),(662,132502963200081),(663,133605428469948),(665,132506923532405),(671,133053792870464),(674,409860003831472150),(677,136905506594969),(683,9150688575523980214422),(696,129756399468732),(700,1302657),(703,72543703340386949700075551),(704,576527830432440367),(711,16241778811),(718,16174547101),(722,131957100494959),(725,1085494517749588166),(727,133606367961295),(728,136905641132239),(729,14429577351),(732,1310801),(733,1053929179525505054),(734,936862532081139847),(735,2312442300355490579888528234397714),(736,14942159955973048975366),(737,14315123789751604543522),(739,14647165183078376472610),(740,120960172171409),(741,131950053294161),(742,3186987),(743,16712097976),(744,711649014735487006),(746,1085482419764977679),(747,4464404830053214715921),(749,1035908187906162790),(750,1094498968695120058),(752,13959930009),(753,1080944184179867760),(754,132506923434160),(756,1121528264047427791),(757,702641815480746012),(758,1116991675178483832),(763,391843406298734618),(764,1044962122311327951),(770,4722659249284775665693),(781,684627416971264024),(788,14832771217),(797,1053922586415644778),(798,74962367014719950362837190),(809,16241926267),(811,8634013089029695045803),(812,133055739781327),(825,9150670557278186832060),(826,1704136),(828,80273610948662),(830,837749804301860922),(832,864771402066083904),(834,927840490828922958),(835,14765203601),(836,136350046019614),(838,80273610948698),(839,544965794837291033),(840,4243165518152532975642),(841,116009685147786),(843,98968060395688),(845,576523981604872279),(847,508942495779250208),(848,118211392749703),(850,1121530463137849543),(851,131953140301854),(852,116562125734086),(853,8855279414832968810608),(854,1058462474557808840),(855,1121529909959033000),(856,72544035462844520008785970),(858,128656685785142),(863,864778000343449633),(874,131957100691567),(879,174242850776866923983668606799832529756177),(900,9150449853946866901047),(907,72544183117882244614504478),(908,4722911454162711928864),(913,1080966172666748955),(932,1089998118249488541),(933,131956832059503),(934,113813011112078),(935,29080310734375971270807793811272753174),(936,1121528814205984976),(937,131956831797359),(938,4058499894839557218321),(939,4722659247634904252433),(940,265729972281516054),(941,6420237140058287759494),(942,576527829895405623),(943,1094503917638443206),(944,136905507037410),(945,1035930175721955355),(946,73148535414754917602287639),(947,355801964828868625),(948,4243043903368260198426),(949,74962330121229603585056975),(950,118211460325511),(951,4722875425365424463904),(952,247715573772001294),(953,954876934013632657),(954,118210788794503),(955,15704998011),(956,136354878636151),(958,409860003831472142),(959,136905574195431),(960,16644751479),(961,16644882551),(962,481917598943272974),(963,1094477525801844870),(965,113812742217870),(966,118211527385238),(967,36574359983911165934223398),(968,1044962122310992040),(969,72846340956976084891861126),(970,38689795484593007452479513),(971,102266997989522),(972,16375980203),(973,132506923630800),(974,136905506832562),(975,16174522521),(976,16174932128),(977,12952387614),(978,7932820615056929751176),(979,16174882976),(980,136355684163789),(981,707150362641645626),(982,13892837529),(983,576523981604839483),(984,1695904),(985,1040449725382910154),(986,576527830231138359),(987,1810632),(988,14765252761),(989,132505044336838),(990,131957099815024),(991,134156593627341),(992,136353267245134),(993,117658348347422),(994,4464643538427195088921),(995,10738057270),(996,1080977170870689822),(997,7084265876919165763648),(998,1117025761380720704),(999,9150449822065325097024),(1000,136905506963634),(1001,1094504467595583658),(1002,16175046865),(1004,14832312465),(1005,1253521),(1006,968388282987126926),(1007,517964540790104090),(1008,1053909390396850243),(1009,16712098024),(1010,118210990121095),(1012,132504909906065),(1013,8670987639222433071242),(1014,62871780463815627174445190),(1015,16241320039),(1016,1080992564033478686),(1017,1035941174596984862),(1018,1053955573106466846),(1019,8486340029205837258813),(1020,1531950),(1021,927847083804196911),(1023,1094503917571096746),(1024,1035945575864721494),(1025,16711852201),(1026,131955691208861),(1027,9187559534128390611151),(1028,9150670557827942449320),(1029,64877025058838),(1030,131957100232815),(1031,7084401006900166336668),(1032,129206173802669),(1033,1040445877024571527),(1034,4501487472134567878682),(1035,596758434229898198144056254608),(1036,129207784546474),(1037,517946946456313882),(1038,1089976671128141934),(1039,7084382987553988771984),(1040,126449877377063),(1041,2028404386284037923462673126735878),(1042,4169428061659701960721),(1043,1121529913650340019),(1045,576525630872313915),(1046,9150639008432972570679),(1047,4501523500931586908202),(1048,391843957598208031),(1049,936819095599808568),(1050,136905506914492),(1052,1116998270905163831),(1053,9150639005139001606187),(1054,1121523866068074670),(1056,1058472916629209118),(1057,132505379938511),(1058,4058747597217444741134),(1059,129207784038539),(1060,463901001410535438),(1061,1117024664419311718),(1062,132506923581610),(1063,7489927596308643373082),(1064,4722659249284775673885),(1065,132505916399761),(1066,8634008583782410600586),(1067,134156593750236),(1068,1053956125748215946),(1069,7084261359569871495198),(1070,36876591447815424003498039),(1071,4169459582458711384078),(1073,4464643520833666670617),(1074,4353949547791953354774),(1075,702593979610554382),(1076,414381199000559647),(1077,15839494325),(1078,995413728840712327),(1079,1085497268072218825),(1081,118211594559689),(1082,9150688575525389566132),(1083,16175038671),(1085,8966153565948933161160),(1087,1080959577744744497),(1088,1080969473349263407),(1089,265742616665235481),(1090,9150233649832362909775),(1091,292759816382890001),(1092,1040445877025054862),(1093,680108418610380838),(1094,118211393167510),(1095,968387733030002838),(1096,1040449725315760270),(1097,936862535503962271),(1098,1085485721589465289),(1100,8154429270512010625174),(1103,116562259968199),(1105,7084401006900703273116),(1106,62266542547499606532677654),(1107,1121528813870096557),(1108,1022375945392742442),(1110,1121530463741853896),(1111,117112149631127),(1112,8634004054889317974046),(1113,13490462865),(1114,4868169537454203083427150177714190),(1115,1679520),(1116,4353895502396998934550),(1117,711647911263723535),(1118,131948845293658),(1119,927828394320977935),(1120,7600923336367873310753),(1121,355810211233259542),(1122,133605831188693),(1123,4722659249284238778385),(1124,553978492321464352),(1125,16712106153),(1126,648548036309671951),(1127,783705503623798799),(1128,131953878589552),(1129,8855274911783164182555),(1132,576527830633791591),(1133,2028466290842674116885172300431366),(1135,1099011915513651410),(1136,16376365229),(1137,1121529911972421813),(1139,355801964828901393),(1141,1121528813870252208),(1142,136904768495777),(1144,7600896253739697168406),(1145,711654513233231905),(1146,247715573772009497),(1148,133605428265141),(1149,117655663566870),(1150,129207784562893),(1151,409845160357371926),(1152,136905507045596),(1153,1035946125889749192),(1154,123615100291544634567647238),(1155,16712081615),(1156,2040049),(1157,265729972281516046),(1158,864778000343957537),(1159,544997684231815238),(1160,133606502006965),(1161,7084337942760413921424),(1162,13893116057),(1164,355801414938869777),(1165,1094503917571203285),(1166,9187573052624927908041),(1167,1099011914909532372),(1169,14430126215),(1170,1117024659587473438),(1172,132505044336775),(1173,8634116679519987949772),(1174,136905305669845),(1175,1941709),(1177,133605428207773),(1180,129207381893308),(1181,3357699264821437128733),(1182,9150269678076404564000),(1183,1040455772629491847),(1184,174242850776899110727548675399889912594463),(1186,133605831123122),(1187,13758898335),(1188,9187573055373639852232),(1189,1062978719843991756),(1190,927828388281180175),(1191,35667370430758769427931215),(1192,16376496341),(1193,16309387477),(1194,16376496328),(1195,126457662529583),(1196,1679563),(1197,127008023134415),(1198,4722659247085215547417),(1199,15436791927),(1200,265729422391386126),(1202,1085496717041303721),(1203,13960282269),(1204,15638167753),(1205,481935193277063238),(1206,1085496717980688557),(1207,569508638951706712825812877359),(1208,576525630670856271),(1209,1040455773166624942),(1210,98967590600758),(1211,8634116676221453066444),(1212,1053956675907190982),(1214,711654509071835169),(1215,103916332540050),(1216,1053968769125048378),(1218,1121529914053157077),(1219,1094501717474189519),(1220,1099010266179010764),(1221,9187559541275551695048),(1222,1094506666551582924),(1223,132506990551228),(1224,134156190752941),(1225,508950193568473105),(1226,98967590625448),(1227,1053937981860438159),(1228,72846488431803294284185632),(1229,963853886832238615),(1230,409875396927135769),(1232,129757137608891),(1233,391843406298734606),(1234,4058747614811778531342),(1235,1085496717980844236),(1237,113257147588662),(1238,9187559539076595622088),(1239,1085496716772851885),(1240,16711852216),(1242,11744493598),(1243,481935193277063182),(1246,133055337062601),(1247,72846488431799445993488416),(1249,4501275802401184669725),(1250,6862598652675005603862),(1251,132506923532469),(1252,8929309628392195866825),(1254,1062978719844114637),(1255,6862837357200896417807),(1256,114363102224523),(1257,118211594150041),(1258,16711590041),(1259,136905507086557),(1260,129757137477805),(1261,133055337103558),(1262,133056410869961),(1263,1085494518957662409),(1264,8375371313497647243314),(1265,129207381868717),(1266,1040449725651320982),(1267,74961886858873346871123982),(1268,132506990485703),(1269,132506990485680),(1270,837755294745616398),(1271,133605092925590),(1272,1094504467595583690),(1273,133605831139541),(1274,1044962121573015718),(1275,133605830860978),(1276,132506923376839),(1277,136904768299161),(1278,6862891406991749799958),(1279,932356186829086859),(1281,127008761258150),(1282,1067481768171782315),(1283,8966180598543021744334),(1284,127008022642823),(1286,1085496717242679497),(1287,133605830910133),(1288,576527830432489575),(1289,16175038676),(1290,129206509478058),(1291,1058460825156141226),(1292,1058466872939839676),(1293,136904768495769),(1294,133055337078985),(1296,1121528813870399662),(1297,1117025764266959021),(1299,129207381631133),(1300,1058470171206344843),(1301,7084346957107501006992),(1302,14765433011),(1303,3357663238223441420305),(1305,1058460275534078091),(1306,1121529913046376658),(1307,1121529913046393045),(1308,133605092409491),(1309,247715023881977881),(1311,3357699267022003896351),(1312,8634044614779057307849),(1313,74962293200719307907694799),(1314,1085497268072095913),(1315,132506923376816),(1316,121510196502728),(1318,1117024662808698958),(1319,1044962120431968425),(1320,136904701190297),(1321,130306356682952),(1322,936862535436583047),(1323,7084067686645966045206),(1324,4722659249833927507985),(1325,1094492920844198035),(1326,14765686991),(1327,936862535235526815),(1328,118211594543305),(1329,1053956125546889354),(1330,8892389117548708896974),(1331,120960171901073),(1332,14765400237),(1333,1121529913046163637),(1334,16241647739),(1335,481935743771074586),(1336,409845160357371918),(1338,8855121781696299016225),(1339,120960507445393),(1340,9003074027855427272736),(1342,74055635522307258066354322),(1343,1117024664687747178),(1344,118210788909194),(1345,9150670557827942441133),(1346,1049465171377447046),(1347,1035907082286850064),(1348,1094498968359354514),(1349,576527830432489519),(1350,752184158818066482),(1351,1040455772025503878),(1352,127008023109782),(1354,136903225057464),(1355,68611041800172174246895671),(1357,136355549028442),(1358,1040455773166624934),(1360,7342335626572483805222),(1362,968389380619354264),(1363,8855274904080005603375),(1364,1085495067773624465),(1365,8596646656944328073263),(1367,128107534688406),(1368,1581102),(1370,3357573164031870754841),(1371,127008760782983),(1373,1121528813870399654),(1374,121509927714973),(1375,13892845725),(1377,16242262139),(1379,837768498281513018),(1380,810742502202261534),(1381,121510397894802),(1383,1094503917571063974),(1384,8486466157489234174016),(1385,1094503917638443174),(1386,1117025214175502509),(1387,129207784399021),(1388,129207784300717),(1389,9150670557278186635437),(1390,132506722140336),(1391,132506923630768),(1392,136905507045564),(1393,14228791441),(1394,1085496717980590253),(1395,133605831123152),(1396,133605830893749),(1397,1085494518957547689),(1399,133051511169054),(1400,1121523315976511662),(1401,1058470171474780360),(1402,1121528814205984944),(1403,134703866249397),(1404,4726373434563130295001223171268778),(1405,136905036882101),(1406,211686776753012753),(1407,4243192539750297198647),(1408,62265509529859517418168362),(1409,134156593750204),(1411,4464621008333423632416),(1414,136905507037415),(1415,8854941606369753817102),(1416,8744747597768737390773),(1417,4501523517975896342554),(1418,515045623493308057539496787994),(1419,9150666051479267508390),(1420,869283249371987984),(1421,8707921672960638042284),(1422,73450951463264431780536494),(1423,932341339932188702),(1424,8855504605810728960144),(1425,1117025764669620397),(1426,124806650757288),(1427,98967590600871),(1428,1117025764334076084),(1429,8855148803289835233310),(1430,8486430102296889712670),(1431,1040418382992457758),(1432,136905372786901),(1433,810742502202212376),(1434,1053941280395296874),(1435,128656685883470),(1436,569500174699681124342946840590),(1438,4058499894839288782865),(1439,1085480223561449648),(1442,128658296397871),(1443,85765866643483),(1445,69517477865425720410857519),(1446,9187564043226314031272),(1447,517946396499173398),(1448,1053944571010342955),(1449,517946396499173414),(1450,711654509138894875),(1451,7600743148397011410975),(1453,7896044219949998620695),(1454,117657944973335),(1455,810742502202146832),(1456,1035926881885814886),(1457,136905573769387),(1458,355801414670401553),(1459,3357519108191891464209),(1460,614061785242755238289490698271),(1461,1117019159478525991),(1463,4058639521273291857951),(1464,131955220668463),(1465,391843957598109727),(1466,1226677109833320969141501487879933566155636742),(1467,409857804741091353),(1468,806210858115325990),(1469,4722659249834464370713),(1470,4353697344012589121555),(1471,1116971876787626000),(1472,968367938397724810),(1473,355810761995763743),(1474,576527830432210991),(1475,409860003764289550),(1476,136905372786872),(1479,128656685785135),(1480,8855301948225745174700),(1481,133605495578802),(1482,8486213926217247629345),(1484,7932775558715596824650),(1485,1117025764267008173),(1486,13959946393),(1487,1053955575388168256),(1488,355810211166109718),(1489,644064778452729887),(1490,1802273),(1491,16241279009),(1493,117570471193471488694116358),(1496,1080949679992332315),(1497,132506990280849),(1498,576527830432489551),(1499,1085496716705767594),(1500,1022419930287661190),(1501,10738704529),(1502,1703969),(1504,1094492369276207272),(1505,14765531293),(1506,16174547089),(1508,136905506693301),(1509,117570471175457090184601610),(1510,549504033309073455),(1512,3209999211442194341917),(1513,1085496718316142761),(1514,132502963724445),(1517,544971292731113504),(1519,1286297),(1520,73148867037286541061120032),(1521,508942495779258400),(1522,16712097961),(1523,1053968771004096598),(1524,3357573159633824243729),(1525,130306960687304),(1526,117653784223767),(1528,134702188298408),(1529,837719562094108699),(1531,13960224925),(1532,13893116049),(1533,1085494517749383337),(1534,508942496047685664),(1535,409863302299230222),(1538,9150395803062139101241),(1539,810742502202245148),(1540,8486213898726973644817),(1541,1080962878159519856),(1542,1067482314907189278),(1543,1099011914909302969),(1544,864793391291850816),(1545,128105185681579),(1546,1089970077414260855),(1547,15436013683),(1550,124807523311784),(1551,16643973210),(1552,1053944577990287390),(1553,1099010266178789557),(1554,136355146326136),(1555,128658296496230),(1558,3947959048583220944913),(1559,1080963428250927248),(1560,7600896314764337471503),(1561,594281948618326302528408772638),(1562,1089973375009251358),(1563,6862891388849807941646),(1564,102265185591326),(1565,136351925067834),(1566,409853406694580241),(1567,16241868923),(1568,102264782938136),(1569,136355548946544),(1570,126454038716440),(1571,133051108515864),(1572,12483256374),(1573,98967590600794),(1574,1085496718316282025),(1575,1116994970222583835),(1576,3209945155602215018513),(1578,508932599234945041),(1579,8892389113697733558444),(1580,1117019163908300858),(1581,136355684073591),(1582,7084234306634415071249),(1583,1058470170803527819),(1584,113262180917326),(1585,10537345169),(1586,62266210569203409022738474),(1587,7416311780443507851297),(1588,355820106770759697),(1589,4169459600052776476686),(1590,130304208887976),(1591,1089973374606598168),(1592,102264246067216),(1593,711652313672663073),(1594,1080990366889271354),(1596,4169428079254035619857),(1597,576525631207882843),(1598,1035913683047768091),(1601,1053968767111782428),(1602,128658296397914),(1603,8633724803119682150415),(1604,71335294263840300300902575),(1605,132506923270320),(1606,15638012064),(1607,128658297176175),(1608,15839330492),(1609,126456320450662),(1610,1116994970424639603),(1611,391236206129603897594650820632),(1612,86871888060443),(1613,1085466478122246234),(1614,1117024664419237999),(1615,1080990361922691111),(1616,105561371533376),(1617,133054732394574),(1618,1035941176878686272),(1619,837749804301860987),(1620,133605092925618),(1621,105565599522880),(1624,74962330125735402235445422),(1625,1085496712611577990),(1626,9150670557278186627245),(1627,8892389113697934983342),(1629,4501298320399321505818),(1630,128656685785191),(1631,1053968767246000158),(1632,16711909557),(1633,1085462078800461854),(1634,9003002005453882687644),(1635,4501487489178541875226),(1637,121509860958346),(1638,15436013658),(1639,1117019164310954048),(1640,936862535571259531),(1643,1094492920978464918),(1644,72846488431846734121148561),(1645,74958714018875625324142618),(1646,14228775112),(1647,1121528264047321288),(1648,118207567536275),(1649,126457662595150),(1650,1049465170840576134),(1651,131956831346800),(1652,1040449725315235974),(1653,69823399119559065517736070),(1654,8929192522154144628882),(1655,70727768834179844021018648),(1656,14765236369),(1657,1058472920455184591),(1658,1286289)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574519 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b02049c1250269 0x24c4be89990586 0x2bec581872f0542 0x27464d80a1093e) (w 0x13b424a83eb04be 0x1cc2c18c3f0b3e 0x25c04886530a7e 0x163c03680070016)) (q (w 0x1cc2c182df1586 0x194c29f858f055e 0x3384065809e8127 0x311c0a680cb17da) (w 0x1b0404987710576 0x2c0488aef00be 0x1cc2c1806d000e 0x56c3d840938b1e))) (q (q (w 0x2c04b8093013b 0xca42c7806d000e 0x167c3b7406d987e 0x1cbc16189988127) (w 0x116c35f409795f6 0x56c02086be813f 0x416583872e8143 0x28429f82af0afa)) (q (w 0x160c3958b9114da 0x163c13281d100e6 0xf7c44441258ca6 0x2c0288a7c826b) (w 0x12241af81351996 0x165c27084250752 0x7ac27a8a69028e 0x2b0c61f8269024a)))) (q (q (q (w 0x1b04329806d0b1e 0x25a028c0730b06 0x25e2cf8c9b02f6 0x16a42cf89411945) (w 0x160c34586fb0e4a 0x2bbc2c782af00e6 0x8dc329853f14da 0xf4424e8488824b)) (q (w 0x494421879b102e 0x166c5818425012e 0x30fc050805109da 0x14fc536806d1586) (w 0x1cc2c186c10ca6 0xc4c4be833880a3 0x167c11b805105fe 0x194c29f8a6d187e))) (q (q (w 0x181a028c0730b06 0xb6c0ec8031167a 0x25e169857c8063 0x122456b85831896) (w 0x1cac3ca8c470926 0x29b4577805115be 0x14fc2cf858f055e 0x1cc2c186c10ca6)) (q (w 0x311c4fd8c3f1586 0x167c56f872b0f2a 0x14fc5368aef1586 0x163c15780510ca6) (w 0x49603985830d82 0x16a415c8527092d 0x2fb209ac1b50b4e 0x12b409a80cb087e))))) (q (q (q (q (w 0xabc5368aef024a 0x1cc2c186c10b1e 0x6d42d382b6824b 0x14fc161858f055e) (w 0x1cc2c186c10ca6 0x41e0b38106826b 0x252a0a3c59f0ead 0x13b42f283f1092a)) (q (w 0xb0c0a3860705be 0x4d40688c47020e 0x124c24481250e5e 0x2bbc2c782af1586) (w 0x1b04329853f14da 0x49602880730b06 0x167c3ed86df0c0d 0x1a2c37d87250b52))) (q (q (w 0x14fc1218a6d15de 0x160c2c782af0ca6 0x1e2c651413580e6 0x1dc444380750c0e) (w 0x1b409a8c4701a2 0x14fc3608a6d15de 0x160c2c782af0ca6 0x1a1c303406d80e6)) (q (w 0x5940b3809f188e 0x194c29f8a6d15de 0x1b404fc0730b06 0x2f4c24f857080db) (w 0x1cac27685e5148e 0x2b0c092872700da 0x1b602880730b06 0x122410683c309bd)))) (q (q (q (w 0x291c2b8849f17a6 0x14456184ed0bca 0x24b4579412580da 0x1224395809d020a) (w 0x1d4083801a820b 0x2b0c2d481051946 0x90c34586fb0e4a 0x163c1578795188e)) (q (w 0x4943958a6d15de 0x1b04329853f0b3e 0x312a082c0730b06 0x16a43c7410795ae) (w 0xabc0da806d06c2 0x49439585a70b1e 0x4d603985830d82 0x25c0e08031020d))) (q (q (w 0x30fc2d4838706d6 0x122403680511586 0x1cbc2cf8795188e 0x6d45c18ca3026a) (w 0x1cac12186c10e4e 0x14fc0398583024a 0x2bbc2c782af0ca6 0x1caa018c10514da)) (q (w 0x1cc2c181250126 0x163c15786530a7e 0x15f424e810680a3 0x311c39789d514a2) (w 0x14415d82c10586 0x1b040368031013e 0x1cc2c18ac3187e 0x1a5a018c6530a7e)))))) (q (q (q (q (q (w 0x1d4c1634051849a 0x1ce22f8cf080db 0x1052049c3a7142d 0x284204bc57b0842) (w 0x1d43fc409f8ab6 0xf4c1d383d0820b 0x4962a38356820f 0x17c430a8c510c91)) (q (w 0x16d42f641358c72 0x242c09a41c19816 0x198a09ac14d16b6 0x13ac56e41d996ae) (w 0x8601d802083ef 0x7a618881e905f9 0x1c6210fc59f14b1 0x1f6c30642658b3e))) (q (q (w 0x99617f826484d3 0x2812141c3b900ad 0x1bba14ac2fd064e 0x1fb2150c6cf0b12) (w 0xc9461042b18562 0x197c0af85fe85b7 0x18c216fc0710c86 0x19ac0b2816704d2)) (q (w 0x9a637787770652 0x9a42c383290141 0x2863bb83210eee 0x402134c5470a71) (w 0xd744c6410187c2 0xea62878b6e874f 0x1e3a1f8c50118d5 0x59c0a3449589fe)))) (q (q (q (w 0x127e1ad8948828f 0x31ea270c50d1089 0x15a445c44e58ac6 0xe7601d839c89d7) (w 0xac210fc167043d 0xfac66c42b1800a 0x14fe27b859a8a4f 0xb1a2b6c01f0f9d)) (q (w 0x7c19c45758b6e 0x156c24a4583865e 0x27e2da809e892b 0x4ca2adc3e714c9) (w 0x17dc06241338a1e 0x16de65086ee8b1f 0x1dfa2e2c5870e69 0x162436845df8a8e))) (q (q (w 0xca43bb45898e02 0x194e0da80e48c93 0x2c9234ac3210eed 0xbf235fc311061e) (w 0x2b840e783b309f6 0x121c25986bf0b32 0x1f442a387e31196 0x30943bb842d1586)) (q (w 0x16641d98ae089f7 0x12ec25c86bf06be 0x1e7461247058a8e 0xb3227dcac309f6) (w 0x1c6606f82cd864e 0x1c6238ec85b0cb5 0x2f8a38cc7770142 0x5c05747218496))))) (q (q (q (q (w 0x2dcc4188307007a 0x5e19b89a30bee 0x1cb633585870ccd 0x1ef45ea83eb0cad) (w 0x167c19d869f046e 0x18340508657855e 0x1cb406f82af110e 0x16dc09582c30c92)) (q (w 0xbf419384fb0d2a 0x193c18985f7021a 0x1ddc0508b371276 0x161c324872d0256) (w 0x192438c872c8e63 0x1cc639887198256 0xabc44386570c0d 0xc4c08682fd064e))) (q (q (w 0x1ddc050864b0bee 0x13ec34a85b70586 0x4ac324872d01be 0x5c38c8b370e62) (w 0xb0c39687310df6 0xb8c27d812b0b6e 0x167c32486950eee 0x5e0508ac30a4a)) (q (w 0x85c15783270eed 0x14942d385bf0566 0x41459b44fb9586 0x4e40a580cb1522) (w 0x5c06287770142 0x123424784968b7f 0x85c11e806909f6 0xc243fc85a70b52)))) (q (q (q (w 0x1ddc171812b060e 0x309c050859f066e 0x35c06e814b0676 0x16fc09580a10b3e) (w 0x19da10bc0a10272 0x85c0c8818d0a2e 0x646161812a831b 0x6343bb83290e59)) (q (w 0x161c325418d8322 0x3f421e42178c9e 0x8c09d813d018e 0x154023804d1122) (w 0x256c01140fd8336 0x2c0fa82070b36 0x121c5dc82fd01fa 0x32a429e85410a9e))) (q (q (w 0xc4c1938017018a 0x166207ec7771586 0x14c444881f58046 0x1d3422f423d890e) (w 0x9043aa43078046 0x31c0bc860d0613 0x27dc183813b027a 0x76c02a8047047a)) (q (w 0x49c0f482fd132e 0xabc07e84110c76 0x31465485a9064e 0x1ddc1898ac3002e) (w 0x1fe1ef807e818f 0x2cdc03f85d70c19 0x28419382af0896 0x2b0c00b80c51952))))))) (q (q (q (q (q (q (w 0x161c06387770256 0x634324872d042e 0x44407486a0818f 0x4ac324872d11ea) (w 0x49e00b80c50142 0x49c59b81050295 0x284324872d0eee 0x5e41848606824f)) (q (w 0x11c02683070276 0x10440ed868d00aa 0x1eac07e82af05fa 0x23d40888127064e) (w 0xb8c10b8313018e 0x19243bb812b0e5a 0x31405085a9031a 0x16da023cac3002e))) (q (q (w 0x11e02387770642 0x1f4424387050fc5 0x32a40238777184a 0x11e5618017018a) (w 0x1e6401182830731 0x5c0628547106a 0x43419082fd1586 0x2242063c777008e)) (q (w 0x121c0118295132e 0x14ec2cc85970f32 0xbf45618017018a 0x1ddc023810d064e) (w 0x121c298895a81fb 0x682093cac30046 0x1364cb804d0b66 0x1544e8874d0ae1)))) (q (q (q (w 0x21642b8876c8277 0x1044026813b032e 0x8c2c681270a82 0xbf45618017018a) (w 0x1ddc023810d064e 0x294c1e7404d81fa 0x211461341278e9a 0x10e209dc0750b52)) (q (w 0x4ec575836d0a62 0xd7c5618017018a 0x2cdc34f87bd09ee 0x81c6368997024e) (w 0x153c026859b052a 0x31c612819101fa 0x76c15785b70e5a 0xbf419383210652))) (q (q (w 0x5c0628ca90142 0x1ddc023810d1586 0x64419b40178256 0xbfc0508bfc809b) (w 0x5c157830d0b6e 0x13461240c78eee 0x2b0c050859f021e 0x5c18685b705fe)) (q (w 0x312c06387bd0eee 0x11c194872d022a 0xc4c10b830f0622 0x1ddc1938777002e) (w 0x11e44285ca802f 0x16d432a81130dc1 0x183a026c13f11a6 0x23e2050c6130b6a))))) (q (q (q (q (w 0x2cb424a40c7862a 0x1994338866d0cd2 0x436065814e81fb 0x1942087c15f0c95) (w 0x219a093c6550b6a 0x16d4370413b82be 0x8c48f41798dba 0x6462338668831b)) (q (w 0x1a5a0f4cc370cb9 0x304c28d4207945a 0x2064277820d0a3e 0x18ac06886c0842f) (w 0xa562af82c6847b 0x198c38581210da5 0xc260908cc6860f 0x1236208827d0a81))) (q (q (w 0x19c2247cab50c4d 0x1c2435b44958e3a 0x1bc4161874489f7 0x85c4d345178d92) (w 0x1adc2b486d8842f 0x1af424786d28a37 0x2402247c6630e16 0x17ca107c835041e)) (q (w 0x16fe32f866d0496 0x1b942ff8a2f0d9d 0x1c422e5c65f0dd2 0x14231dc66d00ea) (w 0x142c39d4051849e 0x24bc2ca46498e2a 0x5c29a8a131312 0x4b452045358062)))) (q (q (q (w 0x8c22b84530f6e 0x99461246578062 0x2684480859b0b6e 0x195c239815b0256) (w 0x1662132c0310eee 0xe141af854d05ea 0x14d2332c46f0872 0x9941d786650816)) (q (w 0x1ddc00b865708de 0x171441042658062 0x1aa21d7c12b036a 0x14d637284390816) (w 0x171626f8c6d09cd 0x195e37884ff0dd9 0x1a8635b85850d95 0xc201ac0350161))) (q (q (w 0x1e72354c4bf0fc6 0x332c524800b0f2e 0x173c5b183b909c6 0x151c58184ed0042) (w 0x1aa601886a90eee 0x8c630894f0031 0x1d8423d84d70962 0x12b435485a70b52)) (q (w 0x1ddc3db84b91926 0x151c3f188cb0062 0x12c60188ae10062 0x1abc18b88331955) (w 0xa143f188cb0716 0xc42a3859f0576 0x12c42c982ff0f6e 0xc2258c0310b9e)))))) (q (q (q (q (q (w 0xa642e744d797ca 0x83c41a84d70d5e 0x1cba258c0310962 0x135e25886e10b16) (w 0x34004800f194d 0x210c66888948013 0x14fc1af459386ce 0x2dc143453f88be)) (q (w 0x4b466887b28d53 0x1c161b9895b083e 0x1c2348cb550d21 0x3032384c15b01c2) (w 0x1c663348cbf09fe 0x193438d899d0c5d 0x15fa398c6690e4e 0xdea2bfc5a908b6))) (q (q (w 0x18c21bdc3a113f2 0x18cc28287b713f2 0xc9c4c047478c5e 0x2aa412889128edf) (w 0x6743cd8b45055e 0xf9c3d887b7070e 0x10b4229845b06f6 0x15fc353477b81f2)) (q (w 0x1a9e1c9877b0ea6 0x1d2c2bf87ad0cd9 0x32142268c828aff 0xe1c4f4879b0e32) (w 0xf9c3d881730f6e 0x1a9c3a3857f06f6 0x16a422d8451085a 0x1e6c5f3437b8726)))) (q (q (q (w 0xf9c3db8367070e 0x269c01184888d4f 0xdec35383a11002 0x1d1a1d0c4570a22) (w 0x15fe1d083930afe 0x2e74226c44d0cd1 0x13fc393864d0c5e 0x16a422d84510afe)) (q (w 0xe843a583c30726 0x13fc19587308aff 0x1c7a07cc0f90ea6 0xd9c2bf80f906f6) (w 0x116c1d0874b0f6e 0x1cac538866c81f3 0x17c22d837b8ca2 0x1d4c07c874d011e))) (q (q (w 0x1edc3a587b102b6 0x4542fb86c48743 0x1c9c326871b0cd2 0x1ec40ad83a109fe) (w 0x1edc3a68367011e 0x3e422d874b0ea6 0x224c5388718811f 0x2d146428c83055e)) (q (w 0x1edc54289e90f36 0xf3c0ad842d00be 0xf9c3d889290d4e 0x3e604780f908b6) (w 0x3e464784ed07c9 0x1c419c408f811e 0x11944df40718b46 0x1c45ce87a702b6))))) (q (q (q (q (w 0x32942a7859705fe 0x8dc1298251164a 0x275c2f28649196a 0x122420287b712ca) (w 0x323c15784ed134e 0x115c229845b12ae 0x1c9c226864c80e3 0x8b415740f98b52)) (q (w 0x1ec40aa80f90a1a 0x1eec1e885e50726 0x114403883e712f2 0x1c6047845708b6) (w 0x114407c84ff06f5 0xe4c3a98a5f08b6 0xf841e8805f0796 0x1c43a5808f0f6e))) (q (q (w 0x1c6038874b013a 0x116c19187db1219 0x23c19182de811f 0xd43db408f88b6) (w 0x114c22d81a705aa 0x8c50e8476806b 0x119c301409d8f6e 0x119c32640f98c16)) (q (w 0x5540af819082ab 0x191c0af866282ab 0x16e445f80f902aa 0x1ec4157809d08c2) (w 0x1b6a047c08f08b6 0xdc20aac6dd09fa 0x18fa0c8c45708a6 0x199a116c64b081a)))) (q (q (q (w 0x8b434886c117a2 0xb562db82c6845b 0xce608a8b550c81 0x16a1b8cb470dae) (w 0x21ba019c25b0066 0xc14372405b89f2 0x128435e437b8c8e 0x4d21d0c13901be)) (q (w 0x9745fd413591e6 0xf960ae81388797 0x1036276895312c9 0x10b637481670c0d) (w 0x1b02226c5071669 0x2f9435744a197e6 0x16e61278bd28aff 0xb52348c07517fd))) (q (q (w 0x58432842d5803e 0x111430b46a78cda 0x61c3d347198ce2 0x1db467587b28e37) (w 0x24b41b386ac8e3f 0x8467983d1079e 0x76437247318772 0x36e06d8b7c83b3)) (q (w 0x1d1e5618279002d 0x70e0e281c3092d 0x1aba064c4f50191 0x20d42e78be50532) (w 0xdb45408a02838b 0xf8c0fa4299890a 0x277c21c85ab0a62 0x14ba0fac53f06da)))))))) (q (q (q (q (q (q (q (w 0x19540fa852f88ba 0x7d637a82ff060a 0x15ea298c9770045 0x1e6c378453f981e) (w 0x38c07486808e9b 0x544538865e8ef7 0x107c32186e9087a 0x11dc43b896702b6)) (q (w 0x17c27184ef06be 0xaba3c4c3e7079e 0xf3c02f823109c2 0x76c1f387b30dda) (w 0x98a3c4c6b90f12 0x14823c7c5e50156 0xf5442482371556 0x143c1f883bf0de2))) (q (q (w 0x119415b43f186ca 0x1ae41f885fe8f2b 0x1f2c15785b30dce 0x1c02f808900f6) (w 0x9c0148acf0dda 0xf5c1ca843480f7 0x329456883bf0782 0x1f404685ff0dca)) (q (w 0x4c33f86eb00be 0x1bb437385670dd2 0x2262e9818e80fb 0x7ec08f811b0242) (w 0xabc2708849029e 0x17c35c80df00fa 0x4c33f86e3099a 0x1b9c374807b0cbe)))) (q (q (q (w 0x9c0148acf0dda 0x9e18989388027 0xa4012843f0025 0x12b4257874c8027) (w 0x56c5dd890c8053 0x17c1938091029a 0x1a04075877b0cbe 0x1b3a03dc0cb0026)) (q (w 0x3ac32f807b170e 0x1a04374805f0196 0x1a04208843d0026 0x143424d407b8026) (w 0x484086407d836a 0x56c2e5410d8d9e 0x10fc1bf838508e2 0x8c32f8327021a))) (q (q (w 0x17c043808300ee 0x1de03d86e90026 0x1bd423789ad17d5 0x14d41b083c7121e) (w 0xee437687890de2 0x20c1b385348107 0x211c271847b0772 0x4c048875b009e)) (q (w 0x1e403d401380ee 0x83c0e240138026 0x13b44e689a6809f 0x183c0b3866c80ef) (w 0x1e7c62e40798de2 0x1e7c2f7407b8bfe 0x1ee03d816502ce 0x21a2041c45b05bd))))) (q (q (q (q (w 0xe7c4ff410d8806 0x47e67483730237 0x113a0e2c1d30f35 0x90436f41d38242) (w 0xe56216866686ff 0xf1e30780630cd9 0x2f8a1ebc39b0fd5 0x2afc48643f18576)) (q (w 0x2744271444f82b6 0x56c0704471873e 0x12be38486468937 0x2c5a136c1a704d9) (w 0x132a0eac4a503aa 0x310a0ebc38f03ae 0x168419b80f503ea 0x1594042856b018a))) (q (q (w 0x7d62af86f50f06 0x5bc32a8bbb0c25 0xe3e0ad855f02d6 0x314548802308e5) (w 0x1e0c2b280850ad6 0xe3c31b84a581ce 0x56c2af83250dea 0x3121c7c56b018a)) (q (w 0x12960b9856b094a 0x129431b846503e9 0xc9437082af071e 0x7d62af83290656) (w 0x13a1c7c55f0ce2 0x177c0fa44a58046 0x2aea0fac565010a 0x212265cb27164a)))) (q (q (q (w 0xd7a29ac5650bbe 0x21ac3df851513ea 0x81c2f68ca90a9e 0x81e534824f0452) (w 0xcb412e80c70bd9 0xaba103ca69040e 0x8dc191826116d2 0xecc24185308a2b)) (q (w 0x20c2f6854f14f2 0xcb4129824f049a 0x168410385150dea 0x19c4171856b018a) (w 0x12143a0823703ea 0x157c29a8565010a 0x15ac10380c48767 0x14d41718565010a))) (q (q (w 0x8a103c1f50abe 0x1594042820712e6 0x81e2b580c50766 0x17e454e85190455) (w 0x239c38a422b86e6 0x59c60f81210456 0x94c12886130dea 0x15ac06283b3040e)) (q (w 0x7d42af85350ce2 0xd7c3f48cda840f 0x15940428ba513e6 0x15ac06289df040e) (w 0x14d43388c1f0242 0x14d438a81f50abe 0xf9c1e8422b8abe 0x2e8c2b580c506e6)))))) (q (q (q (q (q (w 0x2e942af8671183e 0x8ae11581f50a6a 0x9462b5895b0189 0x25fa052c5ad0149) (w 0x15346548599016e 0x294309817b087a 0xb8c2b580c507aa 0x94438a83970ce2)) (q (w 0x159404284850e82 0x7d41158c1f0abe 0x81c29040a58a6a 0x307c5d28544840f) (w 0x7d42af85350ce2 0x81c24e84410196 0x8ac2b580c5014a 0x19c42d38308814b))) (q (q (w 0x307c2af84850e82 0xff429a81f50456 0x81e2b28085014a 0xdcc4218ba307a1) (w 0x102c5d282070e2a 0x15ac0628c1f014a 0x7d43388565010a 0x1c7a052c55f0a6a)) (q (w 0x81e01181f586e6 0x8c10389871085 0x15ac06280a5040f 0x8a052c565010a) (w 0x2140528783120e 0x8ae2b580c50aca 0xd7c205854908d5 0x147c64481f284a3)))) (q (q (q (w 0x2edc1cd84ef135e 0x13041a441f387ba 0x159402780848613 0x29605287830456) (w 0x8ae20283f310f5 0x1e0a1a4c8731205 0x3142b28085094a 0x55c33443738ad6)) (q (w 0x121c06587310a8a 0x22b429f815b111a 0x151c24f812d0f62 0x1594042856b018a) (w 0x15a43c180a505c6 0x10e2042c373199a 0xcac33841578d4a 0xc9c03043739076))) (q (q (w 0xece0688afc80c3 0x166a220c15f0415 0x2072235c31109f2 0xb04365449d8152) (w 0x5bc00f81b2894b 0x2a437986350c22 0x2a43798635094a 0x2e9c00f833a8367)) (q (w 0x1792260c0a90de6 0x6cc1fc84c1046e 0x1bcc5d386b317c2 0x1bcc31a84a50152) (w 0x2b0c40e41b38152 0x1acc0d9873f0a12 0x1d9444341b38152 0x1e840b9866f0d96))))) (q (q (q (q (w 0x143439c80a90de6 0x143c38983330c22 0x6cc35985030e86 0x2a4018849c8153) (w 0x17944ec878e8153 0x131c591417389da 0x18405441b38f1e 0x2a60e88a4e80c3)) (q (w 0xfec382886d19d1 0x2dea0e8c47708e6 0x11da24ec32f003e 0x157421944a5830e) (w 0x45c3214433888a 0x145667a85ee8983 0x56c0b8837f0c2d 0x146631686250c32))) (q (q (w 0x11bc509840b0691 0x164c30d434990ee 0xf9c0fa453194b6 0x1466287851883eb) (w 0x10f433280b704fd 0xfb4654840b145a 0x2de103846f1426 0x11b4011876d0a61)) (q (w 0x2dc1a487b708a6 0x23fc30b43ed84e6 0x9cc065815b02a6 0x284c22d86150c56) (w 0x272431883971732 0x114420289bd0c4e 0x284c018862b0f6e 0xc4c2cd453187da)))) (q (q (q (w 0x48427486150c42 0xe5c0a584cf022a 0xc44d3863108fa 0x184139815b0c56) (w 0x142c1ae83ed0912 0x17bc30b80650c5e 0x21dc313846f07f2 0x33ba23ec53108a6)) (q (w 0x5dc00f862b134e 0x114c43b862708fa 0x12243f7853106ba 0x11f61f682730c5e) (w 0x32c0d687950c3d 0x122c1b0843f0956 0x155a267c4cd12d6 0x18c44e3885702a6))) (q (q (w 0x16e45994153899e 0xabc31889c7144e 0x62c0328519136e 0x284c59881530c2e) (w 0xfb413989dd0f6e 0x7c23e81f50c4e 0x239a04cc0990c46 0x5dc19086170672)) (q (w 0x189c139815b1786 0xfe42f7862b03ea 0x11f44ee87b708de 0xf54315809907da) (w 0x156423783f90bde 0x1edc5098b310c6e 0xfb4030847d13ba 0x140c62081de8133))))))) (q (q (q (q (q (q (w 0xca431180990c66 0xce627e882a82a7 0x54e19581530c39 0xfb602781910fc5) (w 0x133e1c7847d80c2 0x4fc0a98c450aca 0x1c1401141538c3e 0xabc08f86268a33)) (q (w 0x140c28086310c5e 0x243208fc4fd09fe 0x187a298c15b0082 0x248c0dd83fd152e) (w 0x140c08f862f055e 0x264319826b09fe 0x187a29ac061003e 0x31bc03085350aca))) (q (q (w 0x59c28a45358c42 0x54c30b8623121a 0xabc24281ba8a2b 0x140c08f86310c5e) (w 0x18aa08fc4fd09fe 0x14d20ddca0903fe 0x246c1d3456787da 0x2b8c1f785ee8b27)) (q (w 0x188c237861f0b26 0x26431985350a2a 0x8a1f7c5670c6e 0x6ec1f7851919d2) (w 0x185c31085350a2a 0x311416341bb82a6 0x264319811f003e 0x47e29a8c410376)))) (q (q (q (w 0x29c409c80150801 0x186403089bd0c4e 0xe0c29884510c5a 0x185c31581150f6e) (w 0x5622d861502a6 0x223407785b314a9 0x5401183e114b6 0x18aa00ac1530f6e)) (q (w 0x189c30a810514e2 0x47c30b83e919ea 0x54c00a846f0a62 0x4161bf87f8802b) (w 0x17ba0ddc5030ff1 0x186400a8531020a 0x188c00f862d0c4a 0x47c0dd81530c2e))) (q (q (w 0x189a00ac0990c66 0xa243b3410591ce 0x454315411f80ca 0x520a9c6271232) (w 0x5dc64b41bb8642 0x2f0c144c15b0312 0x54011838388e6 0xfbe31381bb0c42)) (q (w 0x188400a83830c4d 0x28741fd43838376 0x22cc3db4401875a 0xfbc1c184010a2b) (w 0xa221c1c099002a 0x189c1c1847717ee 0xa260dd8621002a 0x121a1c1c46f0cb2))))) (q (q (q (q (w 0x151c2bf853f1322 0xe0c1f6cbc907da 0xf341c1c1bb002a 0x60a1f7c0990512) (w 0x185c1f78a910196 0x11cc5e1815b02ee 0x2641448383100e 0x185a144c1bb002a)) (q (w 0x56c0bb862b0a8a 0xfa454881d10196 0x6ec31083e107b6 0x11620e8c0150132) (w 0x2641ad83890312 0x2a342544383802a 0xf6e1c2838b0f1a 0x56c1f7c11f0c2d))) (q (q (w 0xf6c1fd88b7128e 0x9d41c18ae30bde 0x157c0dd862100c2 0x5430f82890c6e) (w 0x744313850107aa 0x17ba1c1c0990c66 0x56c0c4817707de 0x14041c1802308e6)) (q (w 0x26431981d10c4e 0x335a0e8c3d5002a 0x185c3ac81530196 0x6240bb86150bde) (w 0x6ec310815b0302 0x1ec40114153802a 0x1820a9c15308e6 0x18bc27f81530f5e)))) (q (q (q (w 0x16d40dd862103a2 0xa2431b80990c66 0x1edc02f87dc8133 0x185c0ad846f1216) (w 0x11dc0c0861502ee 0x2640dd8621002a 0x17bc30b8113020a 0x6040c481770c2a)) (q (w 0x188404c847702b6 0x18204cc0150376 0x1d840304105959e 0x17ec03286bc82a7) (w 0x184c03287148377 0x199c57e860683a3 0x56c020864e8513 0xe0e0a7814d0226))) (q (q (w 0x18c3878bf90c19 0x2d5451d43db80ea 0x6040bb864f0cd6 0xfbe139801f0d8e) (w 0x5dc32788830cd5 0x116600f86c70302 0x9ca28cc3250cd5 0x106c318445988b2)) (q (w 0x1cf400f86db08b2 0x242a22cc01f0642 0x5dc327866b07b6 0xc8436d815b0302) (w 0x3441c14535803e 0xc8436d86c707b6 0x7c3188519003e 0xe2454a835e8707)))))) (q (q (q (q (q (w 0xe0c16c87db116e 0x29fc29a87b108ee 0xe0e00f84590a22 0x5e2138c271003d) (w 0x7c190827104e6 0x19021edc38303c6 0x197422d81e902ba 0x18843d88c3108e6)) (q (w 0xe0c0f1832507b6 0x1b320f4c01f0642 0x19721edc6c90b6a 0x5dc31085fd0766) (w 0x7345a881870312 0x56c1c181e3003e 0x120c23b41e383d2 0xd1c34b82970b2e))) (q (q (w 0x7a600f825704ba 0xe0e02f83d1117d 0x28222cc0d10131 0x7c2d181890eaa) (w 0x10402682f28907 0x4940bc89250a23 0xd1c1ab82970502 0x167c0f48321064a)) (q (w 0x49613781e3003e 0xc840bc859f0a21 0x7a600f8325124a 0x914319868f0e89) (w 0x61c0c484830142 0xc9449283db03d2 0x7dc5f841e9803e 0x101428f84f909ee)))) (q (q (q (w 0x7a6137854d03d2 0x13a425a84d114fd 0x165c2cc847b090e 0x9fc05f81e90a72) (w 0x78c2d1859f0502 0x7a600f8321024a 0xe1c24383ab0319 0x63622987b7096a)) (q (w 0xd5e00f832113d9 0xd5c32d84eb0cd1 0x12d425e83870706 0x1aa405f843d0f6e) (w 0x11b4290818d050e 0x116c0ad81870312 0xa5c5168399069a 0x9bc0f481a90522))) (q (q (w 0x7c1928321024a 0xb5c1f68280824b 0x7c19081250076 0x6361ac8b3e824b) (w 0x7c26183210d6d 0xa1e5e1801e83d3 0x29c23a83b50065 0x17c3d888bf15c6)) (q (w 0x115c01940a7803e 0xce00f8ae308ea 0x284093813b02f1 0x29c01985cf124a) (w 0xc6418b83a70d2e 0xc941a0833d0502 0x494149801f0642 0x57c5ae814c814f))))) (q (q (q (q (w 0xcfc053413b80c6 0x3a053c125003e 0x10aa007c01f04ba 0xfcc20287b70a9a) (w 0x14e42c8846e867b 0x2cc19e8bfb090e 0x25fc05f800f0d2e 0xc5c053830d0502)) (q (w 0x3e0928293003e 0x2112053c59f105d 0x18c4b040b38b46 0x4962a08060817f) (w 0xdac1c383470f25 0x114c3d889791256 0xa0622b801f0f6e 0x5dc45f87710cc5))) (q (q (w 0x1edc13988b302b6 0x7c25286270d7a 0xa063ea82810faa 0x62431383b30c05) (w 0x198c139815b030e 0x21dc00f86bd0af2 0x27ac2b842818502 0x167c269433d8a3e)) (q (w 0xc94564433f8b46 0x95c5af875506af 0x244419e823704c2 0x2b1a1b5c01f0b46) (w 0xe0e59a8b5f185a 0x104c05a83430545 0x31c22980230a7a 0x9840e683830a9e)))) (q (q (q (w 0x13e400f800f046e 0x78c14083b906d6 0x121c57482a28687 0x14f420984b5016a) (w 0x153c06384530046 0xa041dc801f001e 0xe0e2c6846e8547 0x2c944a2853b080a)) (q (w 0xdac27c83430546 0x89a151c00f03c6 0x12d43c885990a26 0x2b2403a80b316c2) (w 0x78c10a8975064a 0xa8c2458281003e 0x1554509422789f2 0xfbc31843438b32))) (q (q (w 0xdae1408b5514de 0x13a41b58b4b0e51 0x1b6461880b286d7 0x12941b583210d6e) (w 0x114c22d8405096a 0x78c00f834308a2 0x89c2bc82810772 0x2c02059c2a300c2)) (q (w 0xa041dc81e30b46 0x2cc1308237064a 0x9845d940b3803e 0x2cc4c74227803e) (w 0xc94632851e84c3 0x984113801f0b46 0xa041dc81e30166 0x167c4e183568167))))))))) (q (q (q (q (q (q (q (q (w 0xc546038ac7003e 0xbfc1868319062e 0x2ce00f81e30166 0x19c2ea8b1908e9) (w 0x9ca113c01f00ea 0x4d2130c01f0682 0x18fa09ac2470132 0x9ca151c5fb017e)) (q (w 0x4d20f4c28103d2 0x61c0ad85790642 0x9cc00f81890302 0x4d60f4828100ea) (w 0x291427485bb067d 0x2ce400f85790cd6 0x15e409a865b0502 0x4d60f185a30166))) (q (q (w 0x4d40fb8453044d 0x9742bc8281031a 0x2ce0598261003e 0x249405fc0bf0141) (w 0x1b2442f85fa826b 0x63605981e30b46 0x7c0c481770269 0x45c54d41358166)) (q (w 0x7de3d888be83d3 0x78c3348b2b0555 0xd1464642278166 0x98600f857b0aee) (w 0x25e40ad88bf13d9 0x115c1c5838708ee 0xa0600f88b308b6 0x20f40fb808f13d9)))) (q (q (q (w 0xc8410a828111da 0x7c459845b064a 0xa0457882268503 0x7c19282151166) (w 0x24bc4c542278f6e 0x122c113859b0852 0x2cc00f832107da 0x11dc3148472844f)) (q (w 0x233c0c642818312 0x78c62a418d842a 0x2cc14085fb0d92 0x196a19fc227003e) (w 0x89c19f8343864a 0x30b435e4227803e 0x196c12281770f62 0x1adc140818d0bf6))) (q (q (w 0xc3405986c70d92 0x1e120c6c01f044e 0x19ac595865d03ee 0x89c18680b30af2) (w 0xd0411341f7803e 0xb443574245803e 0x29a168c7d10a8e 0x1840c682ff03c6)) (q (w 0x89c18b831505a2 0x1d52007c01f001e 0x78c2d185fd154e 0x7c113830d0166) (w 0x9140fb400f801e 0xa0400f400f801e 0x2fc093400f801e 0x5e41d380410066))))) (q (q (q (q (w 0x7c1928925039a 0x49a053c00f0166 0x29c05fc181026a 0x1840e68179003e) (w 0x308a053c00f0166 0x1f6c17041358a9e 0x63618b8255069a 0x7040c684410141)) (q (w 0x5e40f4801f026a 0x4d6059800f039a 0x2cc09a83251249 0x49a09ac01f001e) (w 0x2cc00781350082 0x3c0e68179017e 0x2fe00f80b300c2 0x29e05f81a5014d))) (q (q (w 0x167c09381e905e5 0xc840bc827503c6 0x3c1ed80a7003e 0x116c143400f8166) (w 0xc5c18a81c0814f 0x29c00740b3803e 0x29e0b183b2801f 0x276c030822d0189)) (q (w 0x9841c283ed0a86 0xc9419084510f6e 0x11dc05fc473003e 0x1adc05385fc826b) (w 0xa043d88389026a 0x7c190804108ee 0xe2405f865c826b 0x10447984770f62)))) (q (q (q (w 0x7c1908281064a 0x17bc09d8614817f 0x23cc05f81350132 0x7c19282810082) (w 0x286205fc01f0076 0x26c447684b90f6e 0x3c05f83450682 0x2a9c4b74135803e)) (q (w 0x2c4c144413b8b46 0xd7c4de80c5097a 0x32643f583d70726 0x6042cf83cd1452) (w 0x1841a289b10276 0x73410a83ed0912 0x6240bb8909001e 0x4d400f80bf02b6))) (q (q (w 0x22d40da810a83c7 0x23b40038ce48217 0x42c0bb89db19da 0x4ec0c085a31932) (w 0x7341f683451362 0x22fc0ad8909026a 0x2fc0bb818903c6 0x242c35b410b803e)) (q (w 0x18fc32d88cf039a 0x6240ad82150216 0x2fc00f81770302 0xf6c02688f4817f) (w 0xd340ad81811916 0x49a085c00f003e 0x116c068812107ca 0x2c0c2cc83db1536)))))) (q (q (q (q (q (w 0x3c171810b053a 0x5e2085c01f062a 0x3c08583211916 0x2492085c01f062a) (w 0x18ca09ac5791916 0x18dc645813b8b6a 0x2fc00781350216 0x1e9a085c01f062a)) (q (w 0x3c4e387b7068e 0x30ba0bbc10b003e 0x42c10a81770a2a 0x30bc0c48473003e) (w 0x7c085821502ee 0x5de50380608217 0x78e2e385d90615 0x249405088f317d1))) (q (q (w 0x7a40c4818c83d3 0x116c190832502f2 0x70427a859b1536 0x7c059800f0216) (w 0xc8462b418d817e 0x3c10a801f164a 0x95c18b8c8a83d3 0x3c00f818d03d2)) (q (w 0x29c09a410b8216 0x18da053c00f017e 0x114c239413b8276 0x62402080338066) (w 0x4ec0d280a70142 0x3c0858c4d07b6 0xeca053c0bf003e 0xc941c0892511e6)))) (q (q (q (w 0x96c1ed80a10276 0x42c62680bf014e 0x2492053c01f001e 0x2840b483250766) (w 0xc6409383db0276 0x42c62680bf014e 0xca0c6c01f001e 0x29c18c818d0312)) (q (w 0xce08581a5003e 0x2494190888302f1 0x29e1ed801f064a 0x7c0538381024d) (w 0xc340f740a7817e 0x9742038c8b081a 0x5e4053813a82f3 0x7c05f810b0066))) (q (q (w 0x11ca019c00f042a 0x7c0c380a7806a 0x37c06240bf8066 0x57c2cd8139013a) (w 0x1340e0812709ea 0xd3409a82cf0082 0x7c48a83db030e 0x13605987db0142)) (q (w 0x119c2cd809d0189 0x13204ec2151642 0x2fc059809d0642 0x28403381871096) (w 0x7c48a8a4d008e 0x11e00780330fb6 0x2e6a026c1cd0099 0x1341338b21163a))))) (q (q (q (q (w 0xcc3ed8215003e 0x29c0078047039a 0x3e00f8033030e 0x3c00f841b0065) (w 0x7c019818704e2 0xce3ce8060801f 0x1b02023c4591335 0x44c32a404d938a)) (q (w 0x3c558409d86e6 0x7e262800f803e 0x25c2050c00f058d 0x28e403040a7801e) (w 0x2fe22b892a8167 0x42e48687db05bd 0x49e07080230d0d 0x1a1a09ac3f50dc9))) (q (q (w 0x1bb209dc7a70f6e 0x2ed20bcc60b02ce 0x2ddc328418d801e 0x19b4319872b0d92) (w 0x17cc0b285ee8383 0x5bc0b38616839b 0x268c250416f839a 0x3c3da41cd8742)) (q (w 0x7be3e9806083d3 0x1af20fbc00f04d5 0x3c5c2422783d2 0x9160078294845b) (w 0x18212ac27900c1 0x153c030425b84f6 0x98629d806084bb 0x182133c53900c1)))) (q (q (q (w 0x1e1c030426b890a 0x9e6292848a84e3 0xcea13dc53700c1 0x3c19a4287801e) (w 0xa5629284148513 0x182163c54700c1 0x3c2b942d18a9a 0xbce007856e85c3)) (q (w 0x182185c40b00c1 0x149420b430d881e 0xcd620880608633 0x18219dc54900c1) (w 0x3c19b427d84fa 0xcfe29287cc866f 0x1821abc5250911 0x3c3ae436b9202))) (q (q (w 0xe1e4a9806086e7 0x1821ccc98500c1 0x1d7c03043a193e6 0xece4628060874f) (w 0x1821dac94500c1 0x247403043cd946e 0xf6e4f8806087af 0x28721f2c52513b9)) (q (w 0x247c03043ef8a4a 0x102e29289bc87eb 0x182207c00f0f5d 0x296c03044118c7a) (w 0x105e007895c882b 0x231a20dca6b00c1 0x149443a4429801e 0x11062928a228857))))))) (q (q (q (q (q (q (w 0x18222ccae700c1 0x3c34d446d8fa2 0x120e007882a88eb 0x182242c5251645) (w 0x1774030448995c2 0x12d64fb80608917 0x182261c5251651 0x2a2403044c591c6)) (q (w 0x134e507806089a3 0x182275c83500c1 0x2c3403045118b9e 0x14663ff80608a27) (w 0x1d5a13bc27700c1 0x14941524521801e 0x14d62928c14854b 0x316a29bc00f11b1))) (q (q (w 0x14943b545398a4a 0x14f629285568a77 0x18229fc5251735 0x127c030454191be) (w 0x151e6548060893f 0x1822a4c5251961 0x149461a454d99ae 0x112629284488a9f)) (q (w 0x24f2011c02300c1 0x3c3a74555801e 0x159e00788b08aaf 0x1ea22b7c82700c1) (w 0x3c00d45718a4a 0x139600784e48037 0x8422b9cbc100c1 0x9a40304211801e)))) (q (q (q (w 0x15e63f1806084d3 0x28a2c8c9d700c1 0x3c30240a38a4a 0x167e00788508b27) (w 0x71a2d0cad300c1 0x149404b41c78a4a 0xc62928030812f 0x1822d1c5251585)) (q (w 0x83c03045b3946a 0x15fe2bf8060841f 0x182206c40d00c1 0x24cc03040c7818e) (w 0x16ee29286a08b6b 0x1822c0c00f0b01 0x123403045c797ca 0x81e1038060891b))) (q (q (w 0xdfa297c52f00c1 0xa64030437f801e 0x173e0078a8a8533 0x6ca036c00f00d9) (w 0x8ac03041b38a4a 0x13e02780608457 0x1822e9c9ef00c1 0x4c03045af8b5e)) (q (w 0x175629287488027 0x1821a4c34900c1 0x2dc03045d99726 0x3e0078338816f) (w 0x18219cc5250801 0x94403043ed87da 0x1006488806084a3 0x182093c12700c1))))) (q (q (q (q (w 0x2dfc2ff40618a96 0x312416184d68a4b 0x17765b880a08a97 0x2822acc5590141) (w 0x1d2c05045df8ac2 0x1b4c28386da8bdf 0x180e22480a08bf3 0x1af2302c0310141)) (q (w 0x13dc57b40a7814e 0x28227bc59b0b32 0x14241574611971e 0x29e05386c68c2b) (w 0x1b2230cc8bd0e51 0x11a30dc6c709fa 0x1b54050461d830e 0x18b640680a08c53))) (q (q (w 0x7da31acc170141 0x1f6c2fd463d8892 0x19662b185ce8c8f 0x1e9421d80b50535) (w 0x1edc2298385071a 0x28205ac0e701e2 0x148c32d429b9892 0x18fc0b4815d0bf6)) (q (w 0x57630f87b708b6 0x191a0b6c16d0c8d 0x5b435c834302be 0x116c31f415d82ba) (w 0x2eea0aecba502ba 0x257c050416d82b6 0x191e0c087b08877 0x57419385210d39)))) (q (q (q (w 0x32c54884bc8a43 0x1b2412585548cc7 0x5745e188770d72 0x199622d8cf50bf6) (w 0x8a337c9b50d39 0x1812343c7810892 0x305c36286c909fe 0xd8c46d86c08d1f)) (q (w 0x33c06683bd077e 0x6ec20c850b029a 0x21dc50983d50d7a 0x19dc361845b08de) (w 0x33d4078865b02ba 0x1a3c362817d0c3e 0x1992066c68f0b3a 0x11dc4b3817d0202))) (q (q (w 0x92c1f840cf819a 0x297421086c90af6 0x7d60ae895b03ea 0x1ae40fa811f0d79) (w 0x11bc2fd8bc307aa 0x158c0628cf50baa 0x196c0ae86050892 0x322a0fac0cd01e2)) (q (w 0x8dc19b836385fe 0x574598855508ca 0x17545e18a130d72 0x1e7c28386c7019a) (w 0x7d435e85010d92 0xefe25e8766877b 0x17ec0ae879f077a 0x1af428086c919ea)))))) (q (q (q (q (q (w 0xef6078865b03ea 0x33e1de83e7019d 0x198c09c83270941 0x196c0ae8abf02fa) (w 0x1a741de80cd01e2 0x7d406786c90a06 0x186c28986c4819b 0x33e36480cd09fe)) (q (w 0x17a20fac0cd08f9 0x1b020fac1f508b6 0x7d40dd83bd8efa 0x1adc078865b02ba) (w 0x5740e641f599ea 0x3c432d8cf50376 0xe641a441cd818a 0x7341f8c0231426))) (q (q (w 0x12620e6c1f5019a 0x1e7c4b38309097e 0x734323830987ce 0x107433241cd83ea) (w 0xef20e6c1cd03eb 0x33d40dd86b702ba 0x6ee078865b039a 0x17ec0dd84650a41)) (q (w 0x5f40c086b919ea 0xfc41df41cd8082 0x3c432d815d0d7a 0x1040be8cf50bf6) (w 0x73418480cd039a 0xdfa0e6c0410302 0x57435d86770d86 0x33d42fd80f10cb6)))) (q (q (q (w 0x33c02081810d72 0x7d4193869d039a 0x57408f40cf8376 0xf6428080f10cb6) (w 0x73436480cf0d7a 0x1af41df8cf50bf6 0x17ec020817d019e 0x3c432d815d19ea)) (q (w 0x47e0528c3a819f 0x1e0c08f820708d5 0x6ee2b580c50aca 0x122410383110db1) (w 0x159427c81bb041e 0x15ac06280a50ad2 0x2820ddc0a1014b 0x268c06241cd8962))) (q (q (w 0xc265a280a0840f 0xef60d483110985 0x95e27c82570679 0x147a19ec45706bd) (w 0x56c13943bf880a 0x2bd41268b4c87b3 0x116c2cd43f1834a 0x95a20cc4f9063a)) (q (w 0x2d4c32e4257862e 0x167c36d431796e6 0x6ea25fc64f0dde 0xcdc36741bb8062) (w 0x2b5c5a287f88987 0x2b943b7451f8db2 0x6ec28f850d055e 0x84541451f86ae))))) (q (q (q (q (w 0x13e4285850d055e 0x19343b486ec8a43 0x95c20c852118fa 0xc40f4451f8a3e) (w 0x6ee28f81ba8a43 0x12142a189e107e1 0xd7a28fc4f90b2e 0x14ac049854312a2)) (q (w 0x1ba22eac47b04f2 0x150c17982c30982 0x213404e87b711c2 0x14744f584ad0baa) (w 0x80c263881b05da 0x147c17f88a70412 0x106427c82e304ea 0x95c01880a50376))) (q (q (w 0x9e41f981c4813b 0xfc42598751114e 0x13ec26141c589f2 0x121417f809d05db) (w 0x95c0dd81c5077a 0xbca04ec4f907b2 0x164410741bb8586 0x83e03880a0838b)) (q (w 0x16c3db43bd814a 0x32ac2a589be80b7 0xf6402d83bd09ae 0x101427c82e304ae) (w 0x16e04e84f9070e 0x16c2cd8209077d 0x16e04e84f9070e 0x8260e2846b05d9)))) (q (q (q (w 0xb54014c02905e5 0x165c2a181ab0dda 0x21bc03882ed0622 0xf6402d82090f6e) (w 0x13e41c38405014a 0xb5612b809d038a 0x2e742ff8c3d0929 0x190c16a88390fb6)) (q (w 0xabc20c81ab0dd2 0x8243db886f15aa 0x71402d8387080a 0x13e41ec8257013a) (w 0x14941bf849485ab 0xcdc41c87db173a 0x1bd434c87070e66 0x2b5403882af05aa))) (q (q (w 0xe1c3db840510de 0x16c10481c509f2 0x16e1ec8257013a 0x10143db886f0779) (w 0xbfc2cd8597084a 0x16da0e2c4f900b6 0x29437a86ed0052 0x10143db886f0a86)) (q (w 0x12242cd8597084a 0x27427c805b05fe 0xa1a014c1c504ae 0x5a052cadb046e) (w 0x2941d78c2516f2 0xabc1ec81c50052 0x10143db886f15aa 0x12242cd8597084a)))))))) (q (q (q (q (q (q (w 0x27427c805b05fe 0xb0c19889e68053 0xb140f140a580c6 0x19fc37486f50efa) (w 0x125403180a50dd6 0x20e43ed8b9d0a4a 0x1c41578029051a 0x1edc202886f15aa)) (q (w 0x122412b83d903f2 0x166c2cb8425013a 0xa627c805b05fe 0x1cd428380210da9) (w 0x2762e7866c80b7 0x7a2052c0050291 0x140c3d141498a06 0x5a429185fe838b))) (q (q (w 0x243432186230f6e 0x11a406141e388b6 0xc9422d890d03c6 0x78c63387b683c7) (w 0x7a20f1c45b02b6 0x177415741f98b46 0x158c3d880310656 0x2e7405a84610f4e)) (q (w 0x56c0f18453067a 0x6b413c84a6816b 0xaec16c83170a7e 0xf9405884610642) (w 0x23c1c58385071a 0x56c0d487b7094a 0xb7c0ae845303c6 0x43456341a9816a)))) (q (q (q (w 0x8261678ac91896 0xc541a68323185d 0x118419082090162 0x1c6c1c6808f07ca) (w 0x56c01a845308a2 0x6a405a82df03c6 0x2d416f87b7094a 0x1f640f1403583c6)) (q (w 0x153c04e408f806a 0x8d40df83d28163 0x1404364408d811a 0x1dfc14e84ca816b) (w 0x6a6127824d1712 0x1a120dfc0d30931 0x8262d2824f089a 0xabc126c50d0141))) (q (q (w 0x56c09b82de84af 0x4da022c04b008a 0x1260be804900a6 0x12e1578615190d) (w 0xa22029c3e908f1 0x166445682ff092a 0x190a09bc65f0b7e 0xabc32a85f10bae)) (q (w 0x5341938115119e 0x56c0be89fd0272 0x41406588ad08e6 0x152a08ac02d0056) (w 0x181c143837f0ff2 0x1a2c39286e9085a 0x257c06588fb022a 0x456016802b020a))))) (q (q (q (q (w 0xabc193808d12a9 0xac08a82371102 0x4dc050801d005a 0xac082895f003a) (w 0x141e9835d074a 0x108407b802d004a 0x2b2c18c841306b6 0x1c9a046c0950172)) (q (w 0x151408ac72b09fe 0xc9c63a847302b6 0x7409b808d0ea6 0xf4c1d2810506b6) (w 0x32c04a8acb0842 0x14209835d004a 0x3dc01683190056 0x1442a408d8172))) (q (q (w 0x23442b8025005a 0x10841ae8acb01ee 0x25402980b90826 0x42016c0b91596) (w 0x19e42f185db104a 0x77c37440538ba2 0x1b3a046c545190a 0x13404684fb0aae)) (q (w 0x2562a28618811b 0x17aa07bc0850a35 0x59c0af86810c8e 0x20458f8011029a) (w 0x2e4065805f004a 0x46016843714c6 0x9407783330121 0x10dc05c801114c6)))) (q (q (q (w 0xc9c33e4011805a 0x56c0c2877d0122 0x3bc02f868d08ee 0x24605c80250ba2) (w 0x66c04883c509cd 0x4405c8025032e 0x30140ad8556804b 0x22b423982af0d02)) (q (w 0x19e4029801d0a6a 0x67c0d081a319d2 0x32c07785d1032e 0x29241f383e90172) (w 0xc2c21083d307c2 0x10dc01283d1025a 0x2d3c63a4053805a 0x9b466281f5006e))) (q (q (w 0xc4191823508ca 0xde4568c17064e 0x4f417f8b4f0985 0x56c0c5846503ea) (w 0x79c02c84730646 0xf9c1f488ad006e 0x108421183e11492 0xde193812d0616)) (q (w 0x2a416e857b0409 0x1374191823504da 0x4bc01b84a9153a 0xfa408383d3064e) (w 0xf44096842107ce 0x183c44386f0806f 0x159402cc5cf0cda 0xfa41a2818b019e)))))) (q (q (q (q (q (w 0xfa402c409187ce 0x173c0e0405987ce 0x15ec22480591786 0xc41f384730122) (w 0x14c0748037055e 0x4b4524830b0842 0x941e883d307c2 0x2e406586930022)) (q (w 0x18b2008c02d086e 0x272012c44907ce 0xe7c1e9805f029a 0x1124239815b004a) (w 0xf9c185841f0062 0x32c15882af025a 0x960168011086e 0xb400884370561))) (q (q (w 0x25c07f8472806f 0xdc096830b083e 0x14077802d004a 0xf4a012c0b90022) (w 0xde02282df0092 0x14ec38b83270119 0x11cc07f857b0892 0x108400e8279006e)) (q (w 0xf9c524830b0846 0x9941f083e9025a 0x21c4ff83d100aa 0x1407780250236) (w 0x32c01684370022 0x22bc09640118172 0x2e7407940258022 0x5441e8402d8172)))) (q (q (q (w 0x94008843708ee 0xb404585bc806f 0x460128011006e 0xd8421b84350189) (w 0x2c42012c3fd0196 0x28a462f827f12fe 0x9ac1ed8197076a 0x2982016c35b0a32)) (q (w 0x3dc05040378022 0x1265b88ab0808b 0x14e37c80df11f5 0xd44157861509a9) (w 0x1b44266858906aa 0x198406f880a80b3 0x256c0088a90810f 0xc8419180588117))) (q (q (w 0xeec29687e0811b 0xd441a783270b12 0x1c1a048c507099a 0x26c2748bdb0ea2) (w 0xf041dd87e107aa 0x1b8c2668351069e 0x142046c507011a 0x2342c480170e8e)) (q (w 0x24411b82530c02 0xca43304017899a 0xd3c02c83a900a3 0x1bdc00b82af06a2) (w 0x2362c386fa802f 0x15ac048c08b0df1 0x26e0458052812f 0x23400b80970141))))) (q (q (q (w 0x162054c3270c2a 0x25c04380a90656 0x5e00b8091002e 0x180202cc3f908fd) (w 0x1894023805916ca 0x242c36840598f3e 0x21e032815f064e 0x18041fc82530bc9)) (q (w 0x1c0402c8645010e 0x8dc1b14059802e 0x21e16182870356 0x12b422f85330375) (w 0x246276851d148e 0x1bdc04dc0970135 0x161442e405980b2 0x74a054c35306aa))) (q (q (w 0xea205cc35306a2 0x26c37b8351069e 0x14402cc0590d46 0x9ac0148b1a8137) (w 0x5c380832b0136 0x1c0427680590cc2 0x15940544017802e 0xca43684017802e)) (q (w 0x5e02c8661002e 0x198437d858b0171 0x166193832b0da2 0xd3c02c807d0d45) (w 0x5c37f856906aa 0x2f 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,15089733908562725388294),(4,837768498281513083),(6,98967590600843),(7,64878770217019),(8,14161666199),(9,4766935774263614445664891015413824),(10,118210386133016),(11,16173785143),(12,14362820694),(13,18278913346430690420807794767205490702),(14,14765531289),(15,136353804140654),(16,16712081486),(17,121510464962674),(18,116011832631414),(19,1058466872469971101),(20,16174653495),(22,4766938251655071719450795664523378),(23,1085481322133446801),(24,1007731),(25,136903291977842),(26,995381289220464673),(27,118211393167511),(28,55616786528941771397922950),(29,16712081601),(31,1193225992035504769351963476334033625973735442),(32,1310877),(34,1035930177064779831),(35,83566574952471),(36,131955221340271),(37,8633859932003519160335),(38,837699219652599830),(39,16711909490),(40,12549906462),(41,963835195940069407),(43,1121528812259508302),(44,1433667),(45,1121524965511651430),(46,8855301932278463569979),(48,136901345615986),(54,1080990366084055158),(56,15436849263),(57,13423059089),(59,1085496717980967118),(60,8855301933380123099169),(61,8892195420977785741343),(62,4353895526037841174575),(63,968390482009923719),(65,995401081369526305),(66,126451823632439),(67,8892389055965251952672),(68,14905446625006609326090),(69,15503909071),(70,8255266883),(71,121506504794145),(72,596758129821416697581024059447),(73,129206643695786),(74,72544182753036242931408918),(75,1040445321362563127),(76,14429650968),(78,8855148791199837839390),(79,67078330392679),(80,8188248174),(81,8892389110950296559731),(82,69823804979456633365446795),(83,1053955570421948470),(85,132506923434153),(86,136905372786745),(87,282270278373146871828672757766),(88,72542412077306790464053278),(89,118207567519858),(90,131948845064246),(91,132506655055986),(93,136905573802137),(95,1053969321230467279),(96,66496823744058005826723980),(97,702645114417717281),(98,1753174),(99,120959232548978),(100,129207784669357),(102,10537033782),(103,1286198),(105,136905372786857),(109,4353823447002319732755),(112,13892845713),(114,544983387358937113),(120,1302685),(122,4169256924873861890073),(123,126456320417847),(124,69520835334965726346870798),(126,614090803521191651587400187934),(128,136904701501641),(129,941312800562167822),(130,1058472919313989746),(133,105563720744993),(134,4243165518152532975647),(135,702611022107893777),(136,128653062004760),(138,131956831281242),(140,1058470171138973835),(143,1117025211222253623),(145,132505916383377),(146,124258908258418),(147,968361891083722866),(149,15704481846),(150,14228791503),(152,9150287688078612226075),(153,72542633375163836296192038),(154,7600923335263932129311),(156,17594266632214),(157,132501889818769),(163,4538191806897808728081),(164,549502384041549871),(165,17594266632206),(166,17594266599438),(167,17044175241230),(169,136904970092658),(170,1080992565912526906),(171,9187577554025263587538),(172,136355146293354),(174,442401),(182,10537279521),(183,711652313672458273),(185,72846451592402331382431888),(187,8707921675711766184050),(188,8486367044206531452959),(189,132505379938449),(193,837755294745616406),(198,67078129066063),(199,10994736881380184383498),(200,136904835915997),(202,91819019944070),(203,94018043199622),(204,98416089710726),(206,132506722099376),(212,1121528813869998255),(213,544971293066715168),(216,8892393620048488743069),(217,614091105937086966688518373491),(219,1121523315976298665),(222,294663884419202946561789394975),(223,9187564043776405536920),(225,4353927053985890902057),(226,106110456291358),(227,1085492317383893107),(228,136905372827879),(230,136901680873582),(231,121510397894811),(232,9150512881256066441231),(234,9150666051479267647654),(235,136355549880457),(236,7600923336368410181665),(239,67078129041473),(241,14832304161),(242,1360508812254935739502189928356846109486022690),(244,67077927714871),(247,1062978720179241074),(249,8892389103253648261258),(251,64878904459323),(252,128650578870327),(255,680093575471693855),(258,1117024664621293736),(259,963800558974787598),(260,70729761316759426506784879),(261,211686776753045521),(262,1062978719844016334),(263,126458669252726),(264,292764215570325529),(265,128655343706227),(267,1085496717980844212),(268,34760712756848120325087279),(271,4538191809096831983633),(275,927808601166037070),(277,8892366589653826519154),(278,67078128787503),(284,4353823459647710224415),(286,83568923762711),(290,67078330368055),(291,2914833287466285522969),(294,67078128984111),(296,9187446934790850691186),(298,102816485367922),(299,95665699864679),(301,99517816004722),(302,16443154546),(304,134155586650226),(306,15705235579),(307,134155586912370),(308,136904365981810),(309,129208120270962),(312,842271545871089778),(313,1974432),(315,927828392308236318),(316,15705333875),(317,124808731189362),(318,102816350888050),(319,102266662445202),(320,1581201),(321,136905372590272),(322,15839207605),(323,35737886392352),(324,35738154893360),(330,116562393710707),(332,8671010164368401842290),(333,102262501130294),(335,1302574),(336,1053947878404218944),(337,5756032701782938738719),(338,136353804116083),(339,1085497268072161425),(340,13959946385),(341,463901001410535466),(342,4390617853758443618327),(343,1425454),(355,16712114290),(358,842216563175317526),(360,16443416690),(363,1121528264315601077),(365,1053948428160032798),(367,864778000343892001),(368,545000433077911608),(370,8892393620046274076817),(377,545000433883349048),(380,116010960453811),(387,927843788423544859),(388,1053968764830138415),(389,118211795902578),(390,117112149532786),(409,13892788369),(410,118211661160562),(411,35738154893344),(412,72543703606147162779549811),(413,136905641074802),(415,1116998268691046464),(417,12952453150),(420,1085493968799195250),(427,15436898419),(437,136905037152370),(440,837756402578743323),(441,67077591982135),(445,7600923335263932358715),(446,4353724365611158781977),(447,2231312664359215134748017422491665),(448,1581213),(449,16443613392),(451,15839436914),(452,1080981022584717456),(455,136347428249630),(456,1117005970171084857),(458,864777999538143265),(460,1121528813870293106),(462,136905372819534),(464,124259244089458),(467,1058473471284658290),(468,355825057190502431),(469,74962293200719307437891782),(473,124259646742642),(474,124259109585010),(475,3357663238224448061471),(477,495439944778072134),(480,495439394686681102),(483,8855148803294063091727),(484,1085496718316085297),(485,1085494517749522601),(486,1121520566459342962),(491,9187537021627811831922),(492,1974305),(493,1062978720179503218),(495,116562259992721),(498,127008023060595),(502,136902151192690),(503,118211527385203),(506,1099002568255373426),(511,968389379210018962),(512,129754990026866),(514,16174973137),(515,1117025214511292585),(516,1085496716839846064),(517,118211393167475),(518,1085496716504146034),(519,63229301415995),(520,74962256311735308865028210),(522,968387732828217458),(523,292764215570333721),(525,1121520564580032626),(526,13892821145),(532,292766414593564689),(533,9150688572223633391731),(535,136904701657257),(536,64683361205121973517738066),(537,544983388365463574),(538,531472590289027094),(541,126458199490670),(544,1117021912754921587),(545,16711614645),(548,16643973235),(549,355810211233259546),(551,932350686586404897),(554,132505983516829),(556,124259109830770),(559,14832697501),(560,14362001441),(561,1117021364273741935),(562,136352327991353),(563,463918595744325646),(564,1302673),(566,136904365719666),(568,1062978718636040331),(570,63229301448791),(574,16711999602),(576,194621209395299),(577,64878568890427),(578,1117025211356913779),(579,15705358563),(580,136905036890226),(581,1017931727581429874),(582,1017931725836279922),(583,7600896314770645958688),(584,132505044263069),(586,1116998271307816990),(588,1121523863450353816),(589,13892722721),(590,292766964819157017),(591,1121528264047370354),(592,102258205515803),(593,8855486620552029077654),(594,13960224921),(599,5829873731719403937820),(600,16711630971),(602,124256962101362),(606,117658348617751),(607,70729244834935410900008992),(610,1121511768487010418),(612,9150670557827942711496),(613,9187564043223227007144),(615,1040396942515298334),(616,1017928976990093426),(617,124257364779122),(619,12483256440),(624,463901001343385614),(626,63229301317719),(629,136903963148402),(635,1085488469898657973),(637,1116998273186873401),(648,16711614578),(649,136904970133618),(650,14832640145),(651,1117024661869035577),(652,1058472919582457970),(656,7718420535),(658,1116998270368292880),(659,8892393606853006991505),(663,117110606110834),(664,105563720712225),(667,67078330368103),(668,136354877857907),(670,9150688560678224183411),(672,1099007517198532722),(674,409860003831472150),(675,118211795632242),(676,74962293205220706565341299),(677,102262836305977),(678,968388832742522994),(679,837756400364838942),(682,1116976274834063392),(684,67078330409070),(685,1085496718450770129),(691,1053955573106524190),(694,1116998268892332096),(695,1121525513992953970),(696,136355616759923),(697,963869287847886962),(698,549505682912428097),(700,16712007794),(703,136901278662770),(704,67078129016879),(705,35738154827808),(711,963800558974787610),(712,136905372704882),(713,292766415130451997),(718,16174547101),(719,292766415130460189),(720,1058473471284396146),(721,15704481907),(722,131957100494959),(725,1085494517749588166),(727,128656887898226),(728,136905641132239),(729,1121520566325100658),(730,120958427046002),(732,1085496718316134569),(733,102262836715574),(736,14942159955973048975366),(737,14315123789751604543522),(738,1058470170803470504),(739,16711491698),(740,120960172171409),(741,62266764097634108738895904),(742,3186987),(743,67078129066031),(745,118211795402866),(748,121510330515570),(750,1080977168454828079),(751,67077927714919),(752,13959930009),(753,1080944184179867760),(754,132506923434160),(758,1116991675178483832),(759,1080990368231538806),(763,391843406298734618),(764,1053955574985515066),(769,136347630067822),(776,1053955570690605103),(778,11677851755),(780,131957099716698),(781,131957099716662),(782,869283242459783191),(788,1080992568865407094),(790,1080992565107310710),(794,126452025417838),(797,8855364983772758269967),(798,136347160264763),(803,13893116061),(804,1117019165250486383),(809,4464575984431777832985),(811,1080990367291924544),(812,549502384041812015),(817,1040445323980505111),(823,3624255518),(825,9150670557278186832060),(826,1704136),(835,136354274590839),(836,136350046019614),(840,3357663241522982936605),(842,15705055355),(843,98968060395688),(847,508942495779250208),(851,8855148809891133005857),(853,8855279414832968810608),(854,1058462474557808840),(856,72544035462844520008785970),(858,128656685785142),(863,124807254859944),(874,131957100691567),(907,72544183117882244614504478),(908,9150296712869919252510),(910,864777997994369054),(912,508942495779127313),(913,1080966172666748955),(918,128653464657950),(933,131956832059503),(936,1121528814205984976),(937,131956831797359),(940,265729972281516054),(945,1035930175721955355),(947,355801964828868625),(948,4243043903368260198426),(953,954876934013632657),(954,118210788794503),(955,15704998011),(956,136354878636151),(958,409860003831472142),(960,16644751479),(961,16644882551),(965,113812742217870),(968,1044962122310992040),(971,102266997989522),(973,132506923630800),(975,16174522521),(976,16174932128),(977,12952387614),(982,13892837529),(984,1695904),(987,1810632),(988,14765252761),(990,131957099815024),(992,136353267245134),(993,117658348347422),(994,4464643538427195088921),(995,10738057270),(996,1080977170870689822),(1005,1253521),(1007,517964540790104090),(1010,118210990121095),(1016,1080992564033478686),(1017,1035941174596984862),(1018,1053955573106466846),(1019,8486340029205837258813),(1020,1531950),(1021,927847083804196911),(1025,16711852201),(1026,131955691208861),(1028,9150670557827942449320),(1030,131957100232815),(1031,7084401006900166336668),(1032,129206173802669),(1033,1040445877024571527),(1034,4501487472134567878682),(1036,129207784546474),(1037,517946946456313882),(1039,7084382987553988771984),(1040,126449877377063),(1041,2028404386284037923462673126735878),(1046,9150639008432972570679),(1056,1058472916629209118),(1057,132505379938511),(1060,463901001410535438),(1062,132506923581610),(1063,7489927596308643373082),(1065,132505916399761),(1073,4464643520833666670617),(1074,4353949547791953354774),(1077,15839494325),(1079,1085497268072218825),(1083,16175038671),(1087,1080959577744744497),(1088,1080969473349263407),(1091,292759816382890001),(1093,680108418610380838),(1094,118211393167510),(1095,968387733030002838),(1100,8154429270512010625174),(1103,116562259968199),(1105,7084401006900703273116),(1106,62266542547499606532677654),(1108,1022375945392742442),(1115,1679520),(1117,711647911263723535),(1119,927828394320977935),(1120,7600923336367873310753),(1121,355810211233259542),(1124,553978492321464352),(1125,16712106153),(1126,648548036309671951),(1128,131953878589552),(1136,16376365229),(1141,1121528813870252208),(1144,7600896253739697168406),(1145,711654513233231905),(1149,117655663566870),(1150,129207784562893),(1151,409845160357371926),(1154,123615100291544634567647238),(1155,16712081615),(1156,2040049),(1157,265729972281516046),(1159,544997684231815238),(1162,13893116057),(1174,136905305669845),(1175,1941709),(1180,129207381893308),(1183,1040455772629491847),(1190,927828388281180175),(1195,126457662529583),(1196,1679563),(1199,15436791927),(1204,15638167753),(1206,1085496717980688557),(1210,98967590600758),(1216,1053968769125048378),(1225,508950193568473105),(1226,98967590625448),(1233,391843406298734606),(1234,4058747614811778531342),(1237,113257147588662),(1247,72846488431799445993488416),(1251,132506923532469),(1255,6862837357200896417807),(1257,118211594150041),(1258,16711590041),(1263,1085494518957662409),(1265,129207381868717),(1266,1040449725651320982),(1281,127008761258150),(1284,127008022642823),(1286,1085496717242679497),(1289,16175038676),(1290,129206509478058),(1293,136904768495769),(1296,1121528813870399662),(1301,7084346957107501006992),(1302,14765433011),(1305,1058460275534078091),(1309,247715023881977881),(1311,3357699267022003896351),(1313,74962293200719307907694799),(1320,136904701190297),(1323,7084067686645966045206),(1326,14765686991),(1331,120960171901073),(1336,409845160357371918),(1338,8855121781696299016225),(1339,120960507445393),(1347,1035907082286850064),(1351,1040455772025503878),(1352,127008023109782),(1354,136903225057464),(1360,7342335626572483805222),(1362,968389380619354264),(1367,128107534688406),(1368,1581102),(1370,3357573164031870754841),(1371,127008760782983),(1374,121509927714973),(1375,13892845725),(1379,837768498281513018),(1380,810742502202261534),(1381,121510397894802),(1387,129207784399021),(1388,129207784300717),(1390,132506722140336),(1391,132506923630768),(1393,14228791441),(1394,1085496717980590253),(1401,1058470171474780360),(1402,1121528814205984944),(1404,4726373434563130295001223171268778),(1406,211686776753012753),(1407,4243192539750297198647),(1409,134156593750204),(1411,4464621008333423632416),(1415,8854941606369753817102),(1418,515045623493308057539496787994),(1421,8707921672960638042284),(1426,124806650757288),(1427,98967590600871),(1429,8855148803289835233310),(1431,1040418382992457758),(1432,136905372786901),(1434,1053941280395296874),(1435,128656685883470),(1442,128658296397871),(1446,9187564043226314031272),(1447,517946396499173398),(1448,1053944571010342955),(1459,3357519108191891464209),(1461,1117019159478525991),(1464,131955220668463),(1466,1226677109833320969141501487879933566155636742),(1472,968367938397724810),(1473,355810761995763743),(1476,136905372786872),(1479,128656685785135),(1482,8486213926217247629345),(1487,1053955575388168256),(1488,355810211166109718),(1489,644064778452729887),(1493,117570471193471488694116358),(1496,1080949679992332315),(1501,10738704529),(1502,1703969),(1505,14765531293),(1506,16174547089),(1509,117570471175457090184601610),(1510,549504033309073455),(1513,1085496718316142761),(1517,544971292731113504),(1519,1286297),(1521,508942495779258400),(1526,117653784223767),(1531,13960224925),(1533,1085494517749383337),(1540,8486213898726973644817),(1544,864793391291850816),(1547,15436013683),(1550,124807523311784),(1551,16643973210),(1552,1053944577990287390),(1554,136355146326136),(1561,594281948618326302528408772638),(1564,102265185591326),(1565,136351925067834),(1568,102264782938136),(1569,136355548946544),(1572,12483256374),(1573,98967590600794),(1575,1116994970222583835),(1579,8892389113697733558444),(1580,1117019163908300858),(1583,1058470170803527819),(1584,113262180917326),(1585,10537345169),(1588,355820106770759697),(1592,102264246067216),(1593,711652313672663073),(1594,1080990366889271354),(1596,4169428079254035619857),(1605,132506923270320),(1607,128658297176175),(1608,15839330492),(1609,126456320450662),(1610,1116994970424639603),(1612,86871888060443),(1614,1117024664419237999),(1615,1080990361922691111),(1618,1035941176878686272),(1621,105565599522880),(1625,1085496712611577990),(1627,8892389113697934983342),(1629,4501298320399321505818),(1630,128656685785191),(1631,1053968767246000158),(1632,16711909557),(1633,1085462078800461854),(1634,9003002005453882687644),(1639,1117019164310954048),(1646,14228775112),(1647,1121528264047321288),(1649,126457662595150),(1651,131956831346800),(1658,1286289)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2574519 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f61aa834f00f9 0x14204dc6ff0ad2 0x140c11082b70286 0xb0c00b87030486) (w 0x140c04680a080a3 0x1802046c0170e06 0x198408581671776 0x2a6194815b0dc6)) (q (w 0x6f405cc08b0ded 0x1c0c05483290cc2 0x15a437f86e3002e 0x236046856b0df2) (w 0xd3c1d480b900a5 0x159403e86ff06a2 0x1bfa054c6a30cc2 0xca4054407d80fa))) (q (q (w 0x23438085130153 0x169c351807d0d46 0xd541a7890e8173 0xbca077c0170e06) (w 0x16842e184ad051e 0x1a0c37e81ad035e 0x3cc02886a281e7 0x40fe818f0b9a)) (q (w 0x3bc37f82c305c6 0x1892000c6a30e02 0x9bc08482b501f6 0x150c2a08261004a) (w 0x56c13582f305c2 0x16840ea84ad03ae 0x410e81ad020a 0x5c38182430a06)))) (q (q (q (w 0x3bc37f826b0586 0xa2438086a30e0e 0xb0c00b87030486 0xb0c14386a30e0e) (w 0x90c2d380b90e0e 0x23400b87030dc6 0x1a8a000c0a90d46 0x9600b87030b9e)) (q (w 0xde4028c1b90209 0x7c40f58197132a 0xf34246835f1032 0x1c1c37c841b07ae) (w 0x9ac012855f0ad6 0x2a4000809b0e02 0x1802000c6a3011a 0x198403383d50552))) (q (q (w 0xd3c1d483c10776 0x9637b850306a2 0x1a8a000c3210001 0xee400b8703004a) (w 0x404b80f6802f 0x1f2000c0170dee 0x1bdc35180258116 0x1eb43124067802e)) (q (w 0x19c37c88fb01aa 0x19e00b86f70002 0x1984000802500a5 0x1a8c00b86f700ce) (w 0xc142c1400180b2 0x9605f846e802f 0x812000c0010d75 0xe8c409812d0676))))) (q (q (q (q (w 0x17140f7881909e2 0x134414b82fb0d2e 0xe9c0e58267024a 0x9ac55b8007000a) (w 0x156c2084053820a 0xd6c1da84590ade 0x2c9a02cc3a704d6 0xa640648411138e)) (q (w 0x164209808b0046 0x14003851300a6 0x4141d381cb04d6 0xd7c011896880a7) (w 0x8bc24588190116 0x2a3c1d38105064e 0x16ca033c05304d6 0x4b42ad8205061a))) (q (q (w 0x72c0ca83a307a2 0x134402c841280fb 0x146440c807d0016 0x414193822f0466) (w 0x14c1358a8f074e 0xe0c1fa400b80ce 0x7bc1af838506da 0x14e005826b1032)) (q (w 0xbd41e18805063d 0x28b423784730682 0x213427a82d10b32 0x146402983b50766) (w 0x14e005826b03de 0x33d40c482d11989 0x28b41c283fb06be 0xfd202cc46f08e6)))) (q (q (q (w 0x1641d9858d0046 0x1504186802c80b3 0xda41af87b705a2 0x9ac17d805906ee) (w 0x13cc276805309b6 0x227c1c1402d8016 0x13cc0168261076a 0x832016c00b04d6)) (q (w 0x5dc2374053825a 0x9ac016838700a6 0x14c1b486ac80a7 0x2c016838707b6) (w 0xb625c84988017 0x13a029cae308dd 0x59446140598046 0x1f60b2824680cf))) (q (q (w 0x13cc26c83a106bd 0x16a431d8222811b 0x1dca04bcc9f03b6 0xcbc440809706ce) (w 0x25e1ad803107b6 0x10f404dc335032d 0x842054cb810fca 0x2cc075866d012e)) (q (w 0x136436483210de2 0x7b4157848d09ba 0x7c401880a90c66 0x19c19086f0812f) (w 0x19b4319871100cf 0x2e400883fe8173 0x7b415780cb01da 0x25c0cb80310152)))))) (q (q (q (q (q (w 0x65c1b7843f03e2 0x324204bc1f1012e 0xc404b82f7011a 0x25e0188602811b) (w 0x188c2ff81630cbd 0x5ac2cf40a982de 0x10f4504809a8173 0x13cc1ed881900aa)) (q (w 0x15613583a113ca 0xa1a04dc21500d9 0x2a4406240d58436 0x1b24076c0cb01be) (w 0x145c0ef80d5029a 0x271a06ac09b065e 0x28ca03bc21700ee 0x18ec53840ef87be))) (q (q (w 0x82c079c60f01de 0xc4c08586511762 0x1cac19382fd055e 0x3ee19083290cda) (w 0x29c431d80ef078d 0x19440858327055e 0xc8433680fb0d56 0x178c395808d0652)) (q (w 0x3ca077c3350616 0x42c19382af028e 0x145c37886ab0ca2 0x151c019832101f6) (w 0xca40f8866d0e56 0x10541af40ef81de 0x178c0468547142a 0xaba079c03101de)))) (q (q (q (w 0x19b4193863300ce 0x2cc06580eb01c6 0x3bc2f180f30e22 0x1f6c30740678062) (w 0x1bc403e8633043e 0xbfc388866d0d92 0x23417e83290642 0x412059c327055e)) (q (w 0x1f431940eb86f2 0x19b419382af0eea 0xc8437880670d92 0x4a2077c7110652) (w 0xdbc1af8329004e 0x14011854701de 0x160598067000e 0x1dd43198a75082d))) (q (q (w 0xc9c1ba807f10fe 0x1bc436480670a8e 0xdf431940078642 0xabc0458c9f0eea) (w 0x1bc4364832706ea 0x10e2013c26f0642 0x9ec1578c9f1542 0x317c39b832708f6)) (q (w 0x9c0cc839f0a32 0x169c2d4800704fa 0x1e3de808d0062 0x9ac27983a10149) (w 0x1d12013c32703de 0x9c37881530d62 0x9ec445843c80cf 0x169c1578c9f00ce))))) (q (q (q (q (w 0x664013826f0d92 0xc9c190800504fa 0x1ef4018808d000e 0x1413786b0804f) (w 0xc8437884eb0e8a 0xc400383270046 0x1c00282f50f7a 0x3aa002c7bd0062)) (q (w 0x9c0028a090056 0x268a002c7bd0062 0x2c3a003c66d0c76 0x1d4a013c66d0c76) (w 0x2e2015c80d0016 0x2c2d240678582 0x219436e407f8e96 0x4b41fd408d8aca))) (q (q (w 0x22dc54a833b15c6 0x61c16c80bb08ee 0x1600288d0814b 0xa059c0010b81) (w 0x448240038002 0x2ee0008b748173 0x208a075c0011795 0x45d540ef8002)) (q (w 0x2be00080ae81e7 0xfa00dc0010035 0x41bf403f8002 0xce55280328003) (w 0x22c673832700d9 0x3fe00280a081f7 0x3fa002c00501f5 0x310c00287110a1e)))) (q (q (q (w 0x1402c8327055e 0xbe193802e800b 0x36a07dc13f06e1 0x14142ef40db8ad6) (w 0x4162ae87c481ff 0x8aa083c5650b01 0x4fc041410987ce 0x46e17188a48107)) (q (w 0xb7a092c6890e2d 0x22c00c407b80f6 0x4be29c80a08253 0x4de3f880df0c35) (w 0x22da09ecc210b01 0x11c40f9414382b6 0x18ca0a3c3dd09de 0x1a9c03c816518c6))) (q (q (w 0x2320a8c6f10cda 0x163a0b5c2c101a2 0x2a4400c41778116 0x2342fb818f8196) (w 0x171c25141958e46 0x143c55841978af2 0x1bc4281829e8333 0x67e1b485aa8337)) (q (w 0xa7a0d0caff0dd1 0x142c4d241a38a1e 0x1c2c280872a835b 0x6ee13a8862835f) (w 0x6f618d845f09ed 0x6a0e0c25f17f5 0x48436741cb8486 0x14840ae41d38dd2))))))) (q (q (q (q (q (q (w 0x75e1c780a083ab 0xbc40ee81e101dd 0x145423941e185de 0xfbc23b41e782b6) (w 0x191c0ad802308be 0x11cc19281e711e6 0xfbc01141e782b6 0x11dc32381eb88be)) (q (w 0x23c23941ed88e6 0x7b60ad81ed03df 0x1e5c13f81a70071 0x3a421385d90642) (w 0x8c2a6812d01c6 0x7b401cc47708e6 0x49a071c15b03ce 0x56c0f380e303de))) (q (q (w 0x38e0f380e318c6 0x572074c50303ed 0x140c55841e7848a 0x17fc0b4864283db) (w 0x7ac23940c38186 0x22644e94169957e 0x30c04c40e781ce 0x11cc071816901ce)) (q (w 0x56c0a1847702b6 0x38c085409988d2 0x5a2061c16d0132 0x26406182df02b6) (w 0x59c306409981c6 0x30414a40c3965e 0x3061ae83ad0762 0x2f606080bd0529)))) (q (q (q (w 0x2ef201bc0371119 0xbc15740998132 0x56c020810a805f 0x14940b384948083) (w 0x38e08386308183 0x95a073c5030395 0x31c59a41078646 0x1692063c6c70052)) (q (w 0x21dc65e41438116 0x1ba20b4c49300e2 0x1144086416d89ca 0x7be3e180a083d7) (w 0x2820f8ccab0141 0x100c36b41f38eee 0x7d6295852904ea 0x1b120fec9c71591))) (q (q (w 0x153c05042059356 0x1cec28287408417 0x87604f866c842f 0x87e36484ff0d89) (w 0x192c39782c30b25 0x195c05042218d82 0x97418d8b028447 0x8be4af85ee8457)) (q (w 0xe24080030bcd 0x98a119c37308c1 0x2c0c172842b034e 0x8d627684851916) (w 0xc742c183c90bd9 0x95e11a82ff0636 0x18f401885590dc1 0x56c5e2807a84bb))))) (q (q (q (q (w 0x97405b878084bf 0x97400587770142 0x271c051827284bb 0x1dc2dc8029164a) (w 0xee436d86b704c3 0x97428782af0a0e 0x118c13086cc84cf 0x204457c8ade84db)) (q (w 0x166c4ba88a30406 0x9cc06780a3138e 0x1dc2dc857104c2 0x1e7c31840a389da) (w 0x1ad441681bb097e 0x16b41dc826d0146 0x97428782af0a0e 0x28e09f825f04ce))) (q (q (w 0x62101c0cb0ba5 0x4e406580df00aa 0x14bc56e40558242 0x82424e84b705fe) (w 0x1e7c2da8631166a 0xa42c9864f08b6 0x2e7c35a882d0bf2 0xabc28383b90016)) (q (w 0x28e051825d0a1e 0x8261f3886f0ce9 0x1b9438a80870d79 0x28c276820904bb) (w 0x89e01882268413 0x89c12fc3e70049 0x6c2113c0a30412 0x24411a859b0452)))) (q (q (q (w 0x6f429e41b189da 0x9e44ef845f0b32 0xdec00c80cb0362 0x206c2fb82b505fe) (w 0x1c5435e839104ea 0x4fc37286d3060e 0x1ada0d8c5ad0146 0x8a637081bd810e)) (q (w 0x824113825f0361 0x82651f80188363 0x28c36986bd016e 0x210c0cf42278362) (w 0x6720cfc45d08be 0x12d20cec4b7049e 0x24fc2b98cb304b6 0x9ac2dc8ae50232))) (q (q (w 0x4fc19680250116 0x89c1f381b1044e 0x16d40ce8c4a8233 0xa41968221033e) (w 0x1b5c051870b027e 0x6c408c86c10dd2 0x7643cf81348233 0x11443ef4135827e)) (q (w 0x4d41f58476833b 0x28c08c815b00f6 0x63436e40a3827e 0x170a08cc4490da6) (w 0x7443be40eb81d6 0xfec1c480bc833f 0x5f43ed83e5087a 0x17406580190bc2)))))) (q (q (q (q (q (w 0x206c04685f70c66 0x484364851702d6 0x63405180310232 0x189a046c0310892) (w 0x206c0dd837b17be 0x48404687150d7a 0xc405184490232 0x6bc2ac872e811b)) (q (w 0x23601880a3011a 0x28c36485170329 0x9d40f240bd811a 0x17dc0c782b48233) (w 0xc0c1808119057e 0x484249824b0b06 0x13f4301411984ea 0x1a6439984490232))) (q (q (w 0xad208cc6cd0dc2 0x184c3ed8465008e 0x1b8436682750232 0x100c11c41198892) (w 0xf4404583610032 0x1c842fe83e90102 0x1adc27d8b07055e 0x23405e81190892)) (q (w 0x10a431f41198062 0x3342fd824b02fb 0x48404580190bee 0xf3c4278018819b) (w 0x4843be805f0116 0x2f408c80cd07d2 0x2d3a05ec08d0062 0x1b04161808b17da)))) (q (q (q (w 0x23405e86d70e5e 0x28c09f8150811b 0x1f6c46040bd811a 0x4fc050850103b2) (w 0xc405e8099054a 0xccc31940bd811a 0x318c31040cd80f2 0x3045a741198bfa)) (q (w 0x20458a40c182ba 0x52415780c107d2 0x33425781190242 0x4fc201815d01be) (w 0x59c23080310146 0x23404c816502c2 0x18aa040c0bd0772 0x2f404083950666))) (q (q (w 0x20609f808d02ca 0x236018818d0dc9 0x151405ec0df0251 0x23408cc6b90183) (w 0x5b2046c6cf0dd2 0x26423086e50a02 0x2340ad87b1011a 0x28c040833f0de2)) (q (w 0x2360518c428103 0x1b2405080550b49 0x1cac46886dd011a 0x29da02ac0810146) (w 0x18dc06581850ba6 0x1b340cf8ab50a8a 0x11942c9408d8f02 0x17ec067863f0fb6))))) (q (q (q (q (w 0xe5c4c9808d0abe 0x307c3e086871876 0x1ddc02a80a102b2 0x28c040807f0016) (w 0x1fe2ae812880ab 0x1e02046c1550141 0x2a0a8c0550116 0x28c04641598102)) (q (w 0x5b60ac877702a2 0xfa0c2c0c10d99 0x18fc2a2830501b2 0x1b0c33b80cf0d8e) (w 0x48416182c90596 0x33c2cf863e807f 0x22c00c803f0182 0x1540ac816d030a))) (q (q (w 0x1ddc30c81de807f 0x28c0a8803f0016 0x14042b6403f8102 0xfc3788cab0dca) (w 0x1ba436781190146 0x1e040f9403f807e 0x28c2d280558132 0x299a060c03f02b2)) (q (w 0xccc31840d988b6 0x59409f80cc8233 0xfc0ac8054819b 0x13f408c80c280ab) (w 0x3040ac80cd00aa 0x4fc01f80a302ca 0x13f40f340558102 0x1bd437881590dde)))) (q (q (q (w 0x28c01f80551956 0x1562c2822c807f 0x6a040c0b50d79 0x44c65d401b846e) (w 0x2d617582b88147 0x2a2046c7770119 0x2a60ad841d14ce 0x1da060c0870dc1)) (q (w 0xfc09740c386ae 0x3cc39285c2819b 0x40c38a40f38242 0x33d443b846f03a2) (w 0x28e051865508b6 0x1924081c07110ed 0x137c0ed83930146 0x28e1ab84ed109a))) (q (q (w 0x14e405182170141 0x28e370803f192a 0x32540518c9d0141 0x18ba051c03f0a72) (w 0x832097c64d0f3e 0x284038846f10ee 0xfc29c835709da 0x3340818c8e82a3)) (q (w 0x1932081c151007e 0x5ac364415197be 0x31d402e841d0c66 0x6ec10f41598e96) (w 0x544317416b98ea 0x31d4182815909fe 0x54440d821e82a3 0x31d408a812102d6)))))))) (q (q (q (q (q (q (q (w 0xfc29c8103019a 0x322a051c0310146 0xbc2066c84d044a 0x76c06682ff03a6) (w 0x1b3c1ab8549109a 0x33601f80a31822 0x1bbc3768c1101fd 0x88c05180cd007e)) (q (w 0xfc0518c110a72 0x336203840c8147 0x3fe01f8c590141 0x48439785370e4d) (w 0x22081c03f01fe 0xcb40148091049e 0x135c2d3813f0d6e 0x54605187770456))) (q (q (w 0x17f412584fb050d 0x544391815999ea 0x23220a8c10301f6 0x40c0a882e90a96) (w 0x54651d86208207 0x5443ed87210bf9 0x1b7435b81590c82 0x13ec3708777037a)) (q (w 0x290a07fc0ff0206 0x2820a8c4870742 0x5ae01f81598f06 0x5b61b385d306bd) (w 0x6160a8843f028e 0x322c4048091101d 0x24601484ed04a6 0xc0c12480eb0569)))) (q (q (q (w 0x6ac5f182e70602 0x162c392868b0b4e 0xabc638809111a2 0x318403a806500d6) (w 0x52c26b87770b4e 0x5ac01f8c490a96 0x3372032c10301fe 0x4e406585d3111a)) (q (w 0x162c032813917da 0x40c05180ff02d6 0x13b450684c880cb 0x26041148c7480d7) (w 0x612048c065007e 0xe1c50940eb8196 0x85c07fc4ed00e2 0x3ac09c4103993a))) (q (q (w 0x3fc43b8c8e81d7 0x194051803f00e2 0x17427f87f681ff 0x14bc096838280bb) (w 0xbfc02e859b0b32 0xb0c038874b066e 0x24408180ff043e 0x17601f80a300ca)) (q (w 0x282032c16d087d 0x74c65580eb194a 0x174051803f199e 0x1ba436786b90412) (w 0x333c655822300ba 0x223a02ec03f00ba 0x2462a683cf0736 0x1d2c09a850b025d))))) (q (q (q (q (w 0x2e52051c16502c2 0x28c09f81790666 0x1e6199807881d7 0xd940d684470869) (w 0x31c46318c4081ff 0x113c3cf80788207 0x5ac05180eb09fe 0xfc09f810b0206)) (q (w 0x1e602e816502ce 0x1e401f877903e1 0x1ea051c05d0132 0x195c652850d005e) (w 0x17403c86ed0146 0x5ea017c13f007e 0x1763cd85770aa2 0x23ac0e082531699))) (q (q (w 0x1e4598817a80f3 0x1ee0e6802e80f3 0xdaa051c4b10c69 0x80464540eb89da) (w 0x40e65b884d18ae 0x1e203dc56100f5 0x176259805d04f2 0xb4c57a84f912e9)) (q (w 0x34c5c481a90932 0x18740c140798966 0x1edc069c4731786 0x8c069412d87ca) (w 0x2ac204bc09701a7 0x4be00c80df11e2 0xedc5584097812e 0x1b0435e86b7026b)))) (q (q (q (w 0x1b8204bc0970297 0x4b40974161848a 0xfb404b412d8296 0x230c5584097825a) (w 0x4be0dc8b26825b 0x91205ec0bd012d 0x2f409c8c4f0062 0x1ada05ec565039a)) (q (w 0x22c00c856303ee 0x7a05ec0bd012e 0x25c0658a911892 0x242c31f401f809a) (w 0xb645c480a482cb 0x7c05e813f097a 0x13404b80cb1522 0x2c34a8372803f))) (q (q (w 0x22c00f80bd0032 0x191c07d401f812e 0x1852052c139012f 0x66435e40bd8646) (w 0x7c0f686c882cf 0x140c39185f682d7 0x5ac1918019055e 0x720b5c08b003e)) (q (w 0x22c319801903d6 0x1cac36e87450376 0xabc28185ad0d92 0x67400c416d803e) (w 0x1b04250808b10ee 0x218c48a80e282f3 0x16a436d874104ea 0x38e30a82af0b5a)))))) (q (q (q (q (q (w 0x1d641f38bf70c95 0x5b40bc80df147e 0x1edc4e341298252 0xa42768ac710de) (w 0x38c09483e70796 0x38e00f816d02f2 0x31a094c00b0d8d 0xac1f383cb017e)) (q (w 0x2c00f861501c6 0x124015c32301c6 0x59c00f40bf803e 0x187413940c78056) (w 0xac0638ab111e2 0x5ac024402b817e 0x7e015803b003e 0x7c0ae80990465))) (q (q (w 0x1260ea801e8057 0x7430781630c65 0x1cac08684510b92 0x118402485030dba) (w 0x76157801f0132 0x11840ad81eb08e5 0x107432040498132 0x17f40b1815f0c42)) (q (w 0x76191801c817f 0xc400e8b710055 0x56c3d0401d9562 0x31e1ec801e8057) (w 0x1ddc316401d803a 0x57404c84610ad6 0x740058323003e 0x305c0fb401d818e)))) (q (q (q (w 0x8fc11d80ee803f 0x38e17582ab018f 0x125c62784ad1435 0xacc0798481057a) (w 0xbac0ee823f0bce 0x8f427088490172 0x1d8c07b814501ba 0x484345801d1042)) (q (w 0xae403780e28173 0x208439280b9029a 0x48408e87630e46 0xa05cc01d01ee) (w 0x133405c40038326 0x6d405a84e08173 0x26423080df0282 0x38e1918752816b))) (q (q (w 0x2ba077cba118c1 0x1bc15c82b70516 0x22201ec03d036a 0x212402181fb0166) (w 0x35c06e814509c2 0x532021c2af0896 0x152201ec139007a 0x11a044c3570646)) (q (w 0x29605286b7122a 0x19ec26683230085 0x4b435b801d0db2 0x1b2021c0a50da6) (w 0x1b600e8c170646 0x4e2052ca3f0229 0xabc03680430172 0x2be00e83230ea6))))) (q (q (q (q (w 0x187400c80e10071 0x1f1a059c0df008e 0x24205cc3b9030e 0x1b0405c84bd1746) (w 0x10c09f80cb0166 0x2bc026406d80da 0x7c021404d80da 0x7e00e804d0e96)) (q (w 0x1b606f80d30031 0x1b436081350d79 0x7e0268043003e 0x4e408d8cf501f5) (w 0x10c026801f015f 0x18740938038803f 0xe66248bed047a 0x162c01c83810305))) (q (q (w 0x7e021801f0b0a 0x305c02381070d89 0x7c1f384a5003a 0x3ea01cc0970272) (w 0x19425e40438922 0x10c09c404d8196 0x51c1f384a5009a 0xe609f801f0072)) (q (w 0x7c01c801d0185 0x17f422a81228087 0x1b40c187670302 0x1b4057404d8da6) (w 0x10c01c801f009a 0x10c01c814a8087 0x7c00e80888073 0x1002021c0390962)))) (q (q (q (w 0x1ec42f280090696 0x31242768029019a 0xe4258801f07ce 0x1004004404d8086) (w 0xa403b80cd183a 0x7c0268c4909da 0x2602180390962 0x7e0ad80e1017d)) (q (w 0x7c0f480490229 0x17bc004815d003a 0x74004809912be 0xae01580088073) (w 0xac05089571561 0x26400e895f0072 0x7c004402b8012 0x181c20e810e803f))) (q (q (w 0x78201cc13f18e6 0xa2c06381c30176 0x36c15b82b90006 0x182c30485f5150e) (w 0x1a40378063078e 0x126c01c8121029e 0x133409f8323055e 0x57423080df12be)) (q (w 0xac00f80e30132 0x56c3d0801d0012 0x26411740038012 0x7e0048003003a) (w 0xc1c07f80b50dad 0xabc45f814f0ec6 0xc00f8bc50646 0x744af815b027e))))))) (q (q (q (q (q (q (w 0x57404c846101be 0x245407740038012 0xabc0da80e51882 0x135c1c080fb0646) (w 0x118406f801d1926 0xc004815d0132 0x1e0a004c1f30007 0x1b540048c1707da)) (q (w 0x4e2001c003003a 0x6045e240098c3a 0x53408d89ce803f 0xc1a015c13f091e) (w 0x4fc0a0876301fe 0x2ac201cc09908c2 0x31cc01c814f117e 0x11c00f84910056))) (q (q (w 0x4fc067879f01ee 0xa00ec003003a 0xa8c35b400384e6 0x3ec19182af0012) (w 0xc0c4815b003a 0xc0e2866c8007 0x7600181d68013 0x82a00fc0810141)) (q (w 0xbe4134402b8f92 0xd04645403988da 0x12c40224043868e 0x3dc2c087a28093) (w 0xb6a026c0031842 0x30e404f40658006 0xc338866d0cd2 0x22fc4244069864a)))) (q (q (q (w 0x337a036c7a31656 0x13941f6406f806e 0x1bc03640818032 0xa0427f86670102) (w 0xc94001866d0cd2 0x10c139406980d2 0xc026866a8087 0x13619280690086)) (q (w 0xaba034c21504c5 0x8543a9406d8462 0x20610a880c80df 0x1e42044c215103d) (w 0x8545104097842a 0x2ce10a8a8e815f 0x40a05ac2151635 0x6dc15740b9842a))) (q (q (w 0x2fe10a8a2a8177 0x5ca063cad9055d 0x8540d940d3842a 0x12e10a804a81af) (w 0x95a06dc5b9055d 0x1e415740dd842a 0x38604c846080f3 0x38e02685210015)) (q (w 0x38c032808b03dd 0x1361928003009a 0x7607187770039 0x13400180e31865) (w 0xec14083251562 0xc94004801d803a 0x2f433540098086 0xc94004801d0006))))) (q (q (q (q (w 0x1b1420786b68013 0x241a1401d843e 0x21c10e40038006 0xc017865f0cd2) (w 0x26001802f1872 0x1fca01dc09f0cd1 0xec33680a10f42 0x3dc0048c3902b6)) (q (w 0xa7c004c003005e 0x214c1f380d28077 0x114038806f12ae 0x10e00480030076) (w 0x2f6a022c0031955 0x11400184691102 0x11602180090076 0x152c1c38405137d))) (q (q (w 0x11427680311956 0x31c2022c0430006 0x1ec46308c7908d2 0x3840ad8c9311a2) (w 0x2402280430076 0x26022815b04e6 0xbc004829f0ce1 0x1cec07b824d0006)) (q (w 0x2600484d70012 0x23f4496840b06bd 0x124004403b86ae 0x19a427f866c8087) (w 0xa7c0628c75014a 0x24021874b0076 0x56c3d885ee8077 0x2425880f70076)))) (q (q (q (w 0xec107804e8077 0x26c00484b101ee 0xee07b80090962 0x42c0ad8abd0151) (w 0x1161dc839c8087 0xea026c0090076 0x3aa026c04d0186 0x2401d804d0b22)) (q (w 0xee14f865c8013 0xaa026c29f0cbd 0x22c001803f071e 0x10c2015c29f0012) (w 0x100c062841d0e32 0x196062838f0cce 0x19464c87690c71 0x197c2a780a10f92))) (q (q (w 0x2401f838f0cba 0xae14f802b0006 0x1ee2032c44514ad 0x18e201ac7db006a) (w 0x36c0fe406f8b3e 0x1be037802908b6 0x1c60ad8bc502dd 0x1c43cf813b05bd)) (q (w 0x197432f806f02b6 0x2401f86710e3a 0xae14f802b0006 0x2c2032c0650c45) (w 0x2c1c36e406f871e 0xc01586e10d9e 0xe3c07486f080e3 0xc004803f0056)))))) (q (q (q (q (q (w 0x8640f4409f80e2 0xac1618585050e 0x1d1204fc09f00e2 0xfc1c7809f0b9e) (w 0x161401580030012 0x3c401a407180e2 0x1b3c0cd81f6806b 0xfc015806f071e)) (q (w 0x58204fc0030012 0x29601586dd0a06 0xd453a81e314cd 0x7dc2818b7102b6) (w 0x1bc1c78031014a 0xc004803f0056 0x7da01ac09f00e2 0x2401f86cf071e))) (q (q (w 0x11ec0d0406f8006 0x31400186cf0172 0xac03787fb0116 0x1be0018009006a) (w 0xfc1c781f70181 0x1bc01a80030012 0x1ec40ba80d680e3 0x21c01a409f87ce)) (q (w 0x27c38a406f80de 0x1c4287806f0ce2 0xac0018009007e 0xae01a83d9006a) (w 0xac01ac00b0011 0xfe14284428057 0x1544470841f02ad 0xd7a037c3e506be)))) (q (q (q (w 0x7d2038c3e51006 0xf0c33a40a58aca 0x17142558a030746 0x15da006c00d164e) (w 0x342a98cc10322 0x2ec4ca400d885e 0x115c40c80b510d6 0x25a006c00d09e6)) (q (w 0x69406380c90322 0x2754016400d801a 0xb65928cc10f6e 0x31404bc5430149) (w 0x11ec25880711196 0x1c6004802b001a 0xaec00183370b95 0x12ec04580f10afa))) (q (q (w 0x24e418f807305fe 0x1c41ac81a708ae 0x24015800d005a 0x29406240738006) (w 0x16542a1847b0962 0xb4038845709e6 0xc004802b001a 0xb404c8072805b)) (q (w 0x12c404b88e0805b 0xb403780c508f6 0x1c6004802b001a 0x1edc25c80970aed) (w 0x12c403780c500e2 0x24015800d08f6 0x25644f14009805a 0x26016800908ae))))) (q (q (q (q (w 0x2e2452882d30995 0x260048034801b 0x2410985650c51 0x18c4033864e8057) (w 0xd60bf80d8805b 0x19e004821303d1 0x31409b80950fe1 0x19c01581550286)) (q (w 0x102015c29f0012 0xae015829f0006 0x84c01580810141 0xb5a015c5650012) (w 0x2423680390526 0xbc01d406f8056 0x11f4243403b8006 0xac01d806f80de))) (q (q (w 0x1bc370403b8012 0x1b3c004802b160e 0xee01d86dd0006 0x3842b580090119) (w 0xbc0eb403b8076 0xbc02640718006 0xa7c092404d8006 0x243bb8003005e)) (q (w 0x1be015800900de 0xbc1c78c210139 0x1ce03780090006 0x2403780810399) (w 0x11f4042408d80e6 0xec0158073011a 0x1bc04081f280e7 0x133c042406f8012)))) (q (q (q (w 0xac039813f00de 0x1604026402b8076 0xa84015811f0dde 0x32fa01dc0030012) (w 0x19c3fa804d84be 0xc01780090056 0x13413b4067853e 0x47c001802f0142)) (q (w 0xac004877700ce 0x4f4335404d853e 0x47c001802f0012 0x1dda033c04d0056) (w 0xb2037c0710012 0x1b6c3d887ad02e2 0xec0378509171e 0xb60048067009a))) (q (q (w 0xa44288403b8092 0x16a01cc46d0072 0xac004803b02d2 0x340df4009805a) (w 0xa400180090966 0x1672004c02d0056 0x2b419b400d82e2 0xb6004865a8057)) (q (w 0xa7c01dc003005e 0x76004801c8093 0x4e2026c011032d 0x16e22182d30cc6) (w 0x1b02033c00300f5 0x138a037c09103fe 0x1bc1cd892f00da 0x2844af803704a2))))))))) (q (q (q (q (q (q (q (w 0xc01784b100ce 0x2410f86c50d6e 0x240ae80090cde 0x3e60b800e80cf) (w 0x3c2438039005d 0xc35b86c90d8e 0x24337800900ce 0x16c2d88cc4801f)) (q (w 0x40435b8c990f6e 0x33c001865b005e 0x57414f8009001e 0xbc337400f8012) (w 0xc00783b90042 0x14340ac400f8012 0x8600780090d8a 0x8601080091891))) (q (q (w 0x19aa01cc00902b9 0x16ec5e6405b8b02 0x19e00480030d72 0x1b22036cc491799) (w 0xec0078067013e 0x133409480090006 0x120a033c0210012 0x1adc03386c70a12)) (q (w 0x82033c00f0012 0x24366806700fe 0x19e565804e8043 0x5a010c9070041) (w 0x5e067863f0486 0xc35c86b70d92 0x84007806f8012 0x14a007c00902ba)))) (q (q (q (w 0x17ec21d849f0046 0x312401784a118d2 0xc35c865b0d7a 0x74007874b0012) (w 0x7a00ec06f053e 0x124258800f0012 0x1ae403686c8803f 0x7e00f80090006)) (q (w 0xc35c80170d6d 0x2436480490012 0x2b8c2a88cc4802f 0xf943db846f1982) (w 0x6400480cf0006 0x7400b801f0ac6 0x44c63485fb08fa 0x33c35e865b0c7e))) (q (q (w 0x2400186b90d6e 0x8600e8017001e 0x11ca017c94d02c9 0x82024c4770672) (w 0x5f42fd4053853e 0x2400186b90d6e 0x126440804902e2 0x14c02484690041)) (q (w 0x3c00185630032 0x5a00cc021003e 0x57400e801908fa 0x2410240178012) (w 0x8c1a44019801e 0x1b14050856112be 0x12c400b800f0012 0x1e200ec0190076))))) (q (q (q (q (w 0x7e00b80090006 0x2435b80cf005d 0x7401d801f001e 0x76004815d005a) (w 0x112402a401f853e 0x3c00486b70d7a 0x143c0518021803e 0x7c004800f0d7a)) (q (w 0x740068016805b 0x18fc182802a801b 0x2400186b90d6e 0xb40068021002e) (w 0x6414d400d8072 0x7200cc0090f06 0x2400786bd0346 0x84004829a8043))) (q (q (w 0x45c40a829e8043 0x312409480cf0c7e 0x33c31f83050d82 0x2400186b90d6e) (w 0xe00c800d003a 0x3c001800d00b1 0x144c4af80208033 0x29a006c003001a)) (q (w 0x2ba00ec009001e 0x2d4400e895f1152 0x7c00c800d0d8e 0x1af400180170d82) (w 0x257a001c009001e 0x2620283990212 0xa006c06704d1 0xc84001400f85c6)))) (q (q (q (w 0x6612a8002802f 0xa00ec30f0005 0xbf4001401f84e2 0xae3fc80028043) (w 0xa016c3290005 0xbdc001402f85ea 0xee13e80028073 0xa024c4410005)) (q (w 0x134c0014053898a 0x19e62f800280ab 0xa036c6bf0005 0x25b4001406f95ae) (w 0x16002800280e3 0xf2001c2cd0005 0x2f6c32f400f801e 0x11ca01ec6710cb6))) (q (q (w 0x42c0ad8cf50106 0x1e604d802a80e7 0xc403c407b982e 0x2c1c0154079982e) (w 0x2dac5c1871480ff 0xf9c4ab407f80fe 0x21344ca80ab0c6a 0xac03c835700e2)) (q (w 0x1c460b830880e3 0x93436240718056 0x1c6018807080f3 0x1ec03884ed007d) (w 0x2fc1fb89be807f 0x21342768c8b0ce6 0xfc39d82c3003a 0x69c1ab802b0dda)))))) (q (q (q (q (q (w 0x93400b807b00e2 0xac03c8c170056 0x305c0158309182e 0x1c600b86b8807f) (w 0x23a01fc031007d 0xfc0ad847308b6 0xd601a8bb0807f 0x12c37782110231)) (q (w 0x7e4284821b171e 0x53203cc0170056 0x1e40fc8b8f01da 0x159402d803f0056) (w 0x15d202dc5a30056 0x1b3435c802b0a12 0xfc05780170892 0x16c36385a304f2))) (q (q (w 0x39c03840798056 0x1c601586c30cee 0x1ee36186770395 0x18fa038c0710d91) (w 0x1c2040c6c114e2 0x1e602d865b00f2 0x20e2b185cf0055 0x253404584750189)) (q (w 0x16c363850900f2 0x330a02dc03f0056 0x5c32f8029010e 0xc40a4407980b6) (w 0x1e601580790cda 0x8b2042c01704b9 0xc401580850aca 0xe4049408580b6)))) (q (q (q (w 0x15440e38a9506be 0x1742bb80690112 0x2bc57a87510966 0xac01484ed010a) (w 0xe601f805b002e 0x159401885dd0055 0xd40bb40398072 0xc41038149078e)) (q (w 0x16c015808b008a 0xd601c8079007e 0x17601c808b007d 0x18c2ff87db00c9) (w 0x1bd406f802b1346 0x1f6c06b4063802e 0xd4031406587ce 0x18e03c805d018a))) (q (q (w 0xac018814901a9 0xd401c80790aca 0x374098403980c6 0x5c09c80870e5e) (w 0x31406f80630072 0xac03c803500ba 0x1ae201ac03f00b6 0x1af4287801700f6)) (q (w 0x13b40e440398056 0xac4a680390d92 0xfc01a865b00b6 0x31432c86c88073) (w 0xee4045803100ae 0x5c01a802b0072 0x744ba4039807e 0x6c5e985e50812))))) (q (q (q (q (w 0x253428780710092 0x19dc32d802b0d7a 0x16c00b86b90d86 0x6e01a8039007e) (w 0x19dc32d80e70055 0xd400b86b90d86 0x53403286628093 0x5c01580490d92)) (q (w 0x6c01c865b00b6 0x19d201cc035007e 0x1b2427683eb054e 0xe446680310106) (w 0x196c00d808b018a 0xfc015805b006a 0xc600085fa8037 0x19a00ec01d05ad))) (q (q (w 0x10400d4035873e 0x90c2aa401b802e 0x17fc63c86f08073 0x6a01fc6e50dda) (w 0x73c010401b805a 0x165c00c805309b2 0x171c027806d05ba 0x660a982c70a22)) (q (w 0x9a010c01b00b2 0x6c00540278d3e 0x1ae412386e48093 0x5434f804f8cbe) (w 0xac01084650132 0x1dc036859a80a7 0x14c00284ed019a 0x14e010801b0046)))) (q (q (q (w 0x1194013804f0c45 0x2c9412c818a804f 0x9cc509840108b6 0x1dc1c3806d1012) (w 0x14c401384ed019a 0xac0248053018a 0x144a010c0210036 0x3c38640278036)) (q (w 0x18fc34886c0809f 0x1a7c0024053819e 0x15ac4a6814c80af 0x176023800280b7) (w 0x18fa031c6b90dca 0x17402940658d22 0x6c05b40538056 0x11c07a8005009e))) (q (q (w 0xac00d80530d7a 0xaa023c063002a 0x33c040404f80fa 0x13e0158075009e) (w 0x13c671847d0f81 0x5400d8063008e 0xc59b81de802b 0xac0108b8f00c6)) (q (w 0x12f402d8015097a 0x14c40158015018a 0x11bc00480568007 0x159c34487c30046) (w 0x185c160802b0036 0xc32f85310cb6 0x62001c02d0042 0x15a400740098036))))))) (q (q (q (q (q (w 0x188c35c86ed01a2 0x6c04580158cbe 0x13200cc0030056 0x6c019801b0116) (w 0x1401c80188043 0x6c00180210056 0x280c09780b28033 0xed40378af306d2)) (q (w 0x6c015826b096a 0x1d1464f80e48043 0x142019c6c90c66 0x1bc00f869706ee) (w 0x9ac0108055006a 0x194c37a401f8036 0x8631186b90dda 0xd606284650d3e))) (q (q (w 0x183c1b0805f0f15 0x1d1444381051346 0xd433686c90c66 0x31425e80090042) (w 0xc00f802b0032 0x1ac0088aae8013 0x4627684c90f36 0x210c339802f0a8d)) (q (w 0x6c483801107c6 0x116c0c54011803e 0x1ec443b84c90a4e 0x24276804507ce) (w 0xa004c003003e 0x54015401f8116 0xa0c0a840158036 0xc00d8019003e)))) (q (q (q (w 0x171c16e40198012 0x2400d801d0a22 0x6c2d78024803b 0xca00fc0090006) (w 0xac00f801d006a 0xa0c00ec019018a 0x41461240218006 0x1b32012c1df0222)) (q (w 0x54012861f0866 0x842d783ab06c2 0x7400f8b4512be 0x2400c80c5097a) (w 0x14c400d80030056 0xaa001c017005a 0x1222004c01b001e 0x171c2bf806d09ea))) (q (q (w 0x54c001801b00c2 0x1c01540158036 0x1bb406f8008800f 0x90c03f40198d72) (w 0xac007873a803b 0xac583801b0f06 0x3340348808801f 0x1f6c00d802b09da)) (q (w 0x1a00fc0490006 0x7a003c02b003a 0x1f6c099801f8052 0x6d400a80030dca) (w 0x1ae400d800b0dda 0x32c04840218056 0x6406280090026 0x1e0c35c86ed0042))))) (q (q (q (q (w 0x2600a801b0016 0x8c1a4801d0009 0x4e00d800b0056 0x4c062801f000d) (w 0x2400a801b0016 0x33c03286bc800f 0x2401580070d82 0x3c1018a5c800f)) (q (w 0x4401b80050f6e 0x23fc2f840058036 0x31406f8afd0c0e 0x1f6c20e8005001f) (w 0x6c00580030056 0x1600a8009000e 0x19dc00187db0061 0xac362850d0d86))) (q (q (w 0x6c0058009000a 0x90400a803c800b 0x197c00187db0be6 0x3022002c02b000a) (w 0xfc1ea80f908ce 0x2eec23b88c11176 0x56c0158043004e 0x42c001879f01c2)) (q (w 0x1cc0024007800a 0x6d420e80fc8013 0x1c00488410cd2 0x264085815d0f3e) (w 0xc00d802b000a 0x340268058800b 0x6c23682690076 0x26156814c800f)))) (q (q (q (w 0xa005c01b08f9 0x3c095400d97be 0xac3ed800d04ca 0x1439680050006) (w 0x17ec2848000801f 0x633b86c30d8e 0x17fc3218b670dd1 0x3400187db0056)) (q (w 0x18444408008801b 0xac04580b7117e 0x1f6c00780050036 0x77a004c00d0006) (w 0x1e0406f814d0096 0x140158009018a 0x2c00187db001e 0xac0068001001a))) (q (q (w 0x600187db000a 0x562003c909000d 0x121c003802b168a 0x600780050002) (w 0xf40058487000d 0x432f85f30482 0x14001802b0fb6 0xb802d0082)) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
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
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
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
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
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
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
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
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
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
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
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
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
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
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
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
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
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
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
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
  intro h91 h95 h97 h108 h109 h112 h114 h126 h184
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u206 := (R u184 Z3826 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s2574519 := ⟨⟨⟨⟨⟨(R u1 Z14 1),(R u82 Z1103 82),Z2070,Z3904⟩,⟨Z336,(R Z1283 u91 91),Z2512,Z3988⟩,⟨Z608,Z1501,(R u63 Z2814 63),Z4093⟩,⟨(R u112 Z819 112),(R Z1796 u97 97),(R u63 Z3135 63),(R u112 Z819 112)⟩⟩,⟨⟨(R u65 Z117 65),(R (R Z1154 u31 31) u151 151),(R u98 Z2151 98),Z3924⟩,⟨Z387,(R u82 Z1334 82),Z2630,Z4019⟩,⟨Z634,(R u127 (R u95 Z1583 95) 127),(R (R Z2910 u119 119) u128 128),Z4121⟩,⟨(R u82 Z902 82),(R (R Z1899 u97 97) u109 109),(R u63 Z3233 63),(R u82 Z902 82)⟩⟩,⟨⟨(R u1 Z207 1),Z1190,(R (R Z2222 u111 111) u123 123),Z3945⟩,⟨Z486,Z1400,Z2691,(R (R Z4040 u91 91) u109 109)⟩,⟨Z726,(R u95 Z1635 95),(R (R Z2964 u123 123) u125 125),Z4160⟩,⟨(R Z969 u91 91),(R Z1984 u167 167),Z3325,(R Z969 u91 91)⟩⟩,⟨⟨Z305,Z1228,(R u63 Z2394 63),Z3967⟩,⟨Z539,(R Z1444 u91 91),(R (R Z2748 u119 119) u125 125),Z4063⟩,⟨Z780,Z1746,(R u63 Z3029 63),Z780⟩,⟨Z1037,(R u112 Z2042 112),Z3756,Z1037⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u82 Z1113 82),Z2089,Z3910⟩,⟨Z343,Z1288,(R (R Z2538 u97 97) u114 114),Z3996⟩,⟨(R Z616 u108 108),Z1514,(R u63 Z2821 63),Z4103⟩,⟨(R u112 Z823 112),(R u98 Z1829 98),(R u63 Z3139 63),(R u112 Z823 112)⟩⟩,⟨⟨(R u65 Z127 65),(R u95 Z1160 95),(R u98 Z2163 98),Z3929⟩,⟨Z404,Z1349,(R (R Z2645 u119 119) u123 123),(R Z4024 u109 109)⟩,⟨(R Z666 u109 109),(R u127 (R u95 Z1595 95) 127),(R Z2933 u185 185),(R Z4128 u109 109)⟩,⟨(R u82 Z910 82),(R u98 Z1936 98),(R u63 Z3238 63),(R u82 Z910 82)⟩⟩,⟨⟨(R u65 Z227 65),Z1200,(R Z2297 u173 173),Z3950⟩,⟨(R Z510 u66 66),Z1407,(R Z2697 u114 114),(R Z4046 u91 91)⟩,⟨(R (R Z747 u31 31) u143 143),Z1644,Z2994,(R (R Z747 u31 31) u143 143)⟩,⟨(R u82 Z998 82),Z1997,Z3491,(R u82 Z998 82)⟩⟩,⟨⟨Z314,Z1232,(R u63 Z2401 63),Z3975⟩,⟨Z547,Z1457,Z2753,(R Z4069 u109 109)⟩,⟨Z788,Z1778,(R u63 Z3036 63),Z788⟩,⟨Z1057,(R u112 Z2046 112),Z3849,Z1057⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u82 Z1121 82),Z2106,Z3915⟩,⟨Z347,(R u82 Z1316 82),(R u34 (R u18 Z2561 18) 34),Z4008⟩,⟨Z620,(R u126 Z1535 126),Z2859,Z4110⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z1850 u108 108),(R u126 Z3222 126),(R u18 (R u1 Z838 1) 18)⟩⟩,⟨⟨Z184,(R u95 Z1169 95),(R Z2193 u171 171),Z3935⟩,⟨(R u65 Z434 65),Z1361,Z2656,Z4030⟩,⟨Z671,Z1617,Z2946,Z4147⟩,⟨Z926,(R u98 Z1944 98),(R u63 Z3244 63),Z926⟩⟩,⟨⟨(R u65 Z237 65),Z1217,Z2329,Z3957⟩,⟨Z518,Z1433,(R Z2722 u181 181),Z4051⟩,⟨Z755,(R u34 (R u1 Z1666 1) 34),(R u126 Z3003 126),Z755⟩,⟨(R u82 Z1009 82),(R (R Z2009 u111 111) u119 119),Z3517,(R u82 Z1009 82)⟩⟩,⟨⟨Z318,Z1236,(R u112 (R (R Z2483 u108 108) u111 111) 112),Z3979⟩,⟨(R Z561 u91 91),(R (R Z1471 u31 31) u157 157),Z2783,Z4075⟩,⟨(R u112 Z807 112),Z1782,(R Z3094 u188 188),(R u112 Z807 112)⟩,⟨Z1069,Z2053,Z3896,Z1069⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1136,Z2117,Z3920⟩,⟨Z353,(R u82 Z1325 82),(R Z2619 u179 179),Z4013⟩,⟨Z630,(R u126 Z1542 126),Z2904,Z4116⟩,⟨(R u82 (R u65 Z864 65) 82),Z1867,(R (R u126 (R Z3226 u125 125) 126) u128 128),(R u82 (R u65 Z864 65) 82)⟩⟩,⟨⟨(R Z190 u66 66),Z1184,(R (R (R Z2217 u108 108) u111 111) u123 123),Z3940⟩,⟨(R u65 Z447 65),(R (R Z1367 u31 31) u155 155),Z2681,(R Z4035 u91 91)⟩,⟨Z720,(R (R Z1630 u31 31) u160 160),(R (R Z2959 u123 123) u125 125),Z4155⟩,⟨Z953,Z1958,(R u63 Z3273 63),Z953⟩⟩,⟨⟨(R Z296 u66 66),Z1224,(R u112 Z2370 112),Z3963⟩,⟨Z525,Z1439,Z2733,Z4059⟩,⟨(R Z772 u111 111),(R u98 Z1735 98),(R u63 Z3019 63),(R Z772 u111 111)⟩,⟨Z1021,Z2021,Z3601,Z1021⟩⟩,⟨⟨Z330,Z1268,(R (R u112 (R Z2487 u108 108) 112) u128 128),(R Z3984 u91 91)⟩,⟨Z565,Z1478,(R u126 Z2794 126),Z4081⟩,⟨Z814,Z1792,(R (R Z3119 u123 123) u128 128),Z814⟩,⟨Z1076,(R u112 Z2057 112),Z3900,Z1076⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u82 Z1107 82),Z2076,Z3906⟩,⟨Z340,(R Z1285 u91 91),Z2513,Z3989⟩,⟨(R Z613 u108 108),Z1502,(R u63 Z2815 63),Z4095⟩,⟨Z820,Z1799,(R u63 Z3136 63),Z820⟩⟩,⟨⟨(R u65 Z118 65),(R (R Z1155 u31 31) u151 151),(R u98 Z2152 98),Z3925⟩,⟨Z396,Z1337,(R (R Z2641 u119 119) u123 123),Z4020⟩,⟨Z638,(R u127 (R u95 Z1588 95) 127),(R Z2911 u128 128),Z4122⟩,⟨(R u82 Z903 82),(R (R Z1900 u97 97) u109 109),(R u63 Z3234 63),(R u82 Z903 82)⟩⟩,⟨⟨(R u1 Z211 1),Z1191,Z2231,Z3946⟩,⟨Z498,Z1401,Z2692,(R Z4042 u91 91)⟩,⟨Z729,(R u95 Z1637 95),Z2965,Z4162⟩,⟨(R u18 Z972 18),Z1985,Z3327,(R u18 Z972 18)⟩⟩,⟨⟨Z308,Z1229,(R u63 Z2396 63),Z3969⟩,⟨Z542,Z1447,(R (R Z2750 u119 119) u125 125),Z4065⟩,⟨Z782,Z1752,(R u63 Z3030 63),Z782⟩,⟨Z1038,Z2043,Z3765,Z1038⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u82 Z1115 82),Z2093,Z3912⟩,⟨Z344,(R u18 Z1290 18),(R (R Z2539 u97 97) u114 114),(R Z3997 u109 109)⟩,⟨(R Z617 u108 108),(R Z1522 u62 62),(R u63 Z2823 63),(R Z4104 u109 109)⟩,⟨Z824,(R u98 Z1837 98),(R u63 Z3140 63),Z824⟩⟩,⟨⟨(R u65 Z128 65),Z1161,(R Z2166 u108 108),(R Z3930 u109 109)⟩,⟨Z405,Z1350,(R (R Z2646 u119 119) u123 123),Z4026⟩,⟨(R Z667 u109 109),(R u127 (R u95 Z1599 95) 127),(R Z2934 u185 185),(R Z4129 u109 109)⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R u98 Z1937 98),(R u63 Z3239 63),(R (R u82 (R Z916 u66 66) 82) u114 114)⟩⟩,⟨⟨(R u65 Z231 65),Z1202,(R Z2299 u173 173),(R Z3951 u109 109)⟩,⟨Z512,Z1412,(R Z2699 u114 114),(R Z4047 u91 91)⟩,⟨(R (R Z748 u31 31) u143 143),Z1646,Z2995,(R (R Z748 u31 31) u143 143)⟩,⟨(R u82 Z1000 82),(R (R Z2005 u111 111) u119 119),Z3493,(R u82 Z1000 82)⟩⟩,⟨⟨Z315,Z1233,(R u63 Z2402 63),Z3976⟩,⟨Z551,Z1464,Z2757,Z4071⟩,⟨Z789,Z1779,(R u63 Z3037 63),Z789⟩,⟨Z1058,Z2047,Z3854,Z1058⟩⟩⟩,⟨⟨⟨Z88,Z1126,(R (R Z2112 u97 97) u109 109),Z3916⟩,⟨Z350,(R u82 Z1319 82),Z2594,Z4010⟩,⟨Z621,(R u126 Z1536 126),Z2897,Z4111⟩,⟨(R u18 (R u1 Z840 1) 18),Z1852,(R u126 Z3223 126),(R u18 (R u1 Z840 1) 18)⟩⟩,⟨⟨Z186,(R u95 Z1172 95),(R Z2195 u171 171),Z3936⟩,⟨(R u65 Z440 65),(R (R Z1363 u31 31) u155 155),Z2678,Z4031⟩,⟨Z674,(R (R Z1627 u31 31) u160 160),Z2947,Z4149⟩,⟨Z934,(R u98 Z1948 98),(R (R u63 (R Z3247 u31 31) 63) u191 191),Z934⟩⟩,⟨⟨(R u65 Z238 65),Z1218,(R u126 (R u112 Z2367 112) 126),Z3958⟩,⟨Z519,Z1436,(R Z2724 u181 181),Z4053⟩,⟨(R u95 Z756 95),(R u34 (R u1 Z1668 1) 34),(R u126 Z3004 126),(R u95 Z756 95)⟩,⟨(R u82 Z1010 82),(R (R Z2010 u111 111) u119 119),Z3524,(R u82 Z1010 82)⟩⟩,⟨⟨Z319,Z1247,(R (R u112 (R (R Z2484 u108 108) u111 111) 112) u128 128),Z3981⟩,⟨(R Z562 u91 91),(R (R Z1473 u31 31) u157 157),(R u126 Z2787 126),Z4076⟩,⟨(R u112 Z810 112),Z1789,(R Z3096 u188 188),(R u112 Z810 112)⟩,⟨Z1070,(R u112 Z2054 112),Z3897,Z1070⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1139,(R u34 Z2119 34),Z3921⟩,⟨Z362,(R u82 Z1328 82),(R Z2620 u179 179),Z4014⟩,⟨Z631,(R u126 Z1545 126),(R (R Z2906 u119 119) u128 128),Z4118⟩,⟨(R u82 (R u65 Z866 65) 82),Z1881,(R (R u126 (R Z3227 u125 125) 126) u128 128),(R u82 (R u65 Z866 65) 82)⟩⟩,⟨⟨(R Z191 u66 66),Z1186,(R (R Z2218 u108 108) u111 111),Z3942⟩,⟨(R u65 Z449 65),Z1394,Z2682,(R Z4036 u91 91)⟩,⟨Z721,(R (R Z1631 u31 31) u160 160),(R (R Z2960 u123 123) u125 125),Z4156⟩,⟨Z962,(R Z1979 u167 167),Z3317,Z962⟩⟩,⟨⟨(R Z298 u66 66),Z1225,(R u126 (R u112 Z2371 112) 126),(R Z3964 u91 91)⟩,⟨Z528,Z1440,Z2736,Z4060⟩,⟨Z777,(R u98 Z1736 98),(R u63 Z3023 63),Z777⟩,⟨Z1023,(R u112 Z2039 112),Z3613,Z1023⟩⟩,⟨⟨Z331,Z1271,Z2488,Z3985⟩,⟨Z572,(R u95 Z1484 95),(R Z2802 u114 114),(R Z4083 u109 109)⟩,⟨Z815,(R Z1793 u97 97),(R (R (R Z3120 u108 108) u123 123) u128 128),Z815⟩,⟨(R u18 Z1077 18),Z2060,(R Z3901 u91 91),(R u18 Z1077 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1108 82),Z2077,Z3907⟩,⟨Z341,Z1286,Z2525,Z3994⟩,⟨(R Z614 u108 108),Z1503,(R u63 Z2817 63),Z4097⟩,⟨(R u112 Z821 112),(R u98 Z1826 98),(R u63 Z3137 63),(R u112 Z821 112)⟩⟩,⟨⟨(R u65 Z125 65),(R u95 Z1157 95),(R u98 Z2160 98),Z3926⟩,⟨Z402,Z1343,(R (R Z2642 u119 119) u123 123),Z4022⟩,⟨Z650,(R u127 (R u95 Z1589 95) 127),Z2912,(R Z4125 u109 109)⟩,⟨(R u82 Z906 82),(R (R Z1903 u97 97) u109 109),(R u63 Z3235 63),(R u82 Z906 82)⟩⟩,⟨⟨(R u65 Z221 65),Z1192,Z2233,Z3947⟩,⟨(R Z506 u66 66),Z1403,Z2693,(R Z4044 u91 91)⟩,⟨Z735,(R u95 Z1638 95),(R Z2991 u62 62),Z4163⟩,⟨(R u18 Z985 18),Z1988,Z3328,(R u18 Z985 18)⟩⟩,⟨⟨Z309,Z1230,(R u63 Z2398 63),Z3970⟩,⟨Z543,Z1452,(R Z2751 u125 125),Z4067⟩,⟨Z783,Z1763,(R u63 Z3031 63),Z783⟩,⟨Z1048,Z2044,Z3773,Z1048⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u82 Z1119 82),Z2094,Z3913⟩,⟨Z345,(R u18 Z1299 18),(R u34 (R u18 Z2551 18) 34),(R Z3998 u109 109)⟩,⟨Z618,(R u126 Z1530 126),(R u63 Z2824 63),Z4108⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1838 98),(R u126 Z3220 126),(R u18 (R u1 Z833 1) 18)⟩⟩,⟨⟨(R u65 Z129 65),(R u95 Z1163 95),Z2170,Z3932⟩,⟨(R u1 Z417 1),Z1351,Z2647,Z4028⟩,⟨(R Z668 u109 109),(R u95 (R Z1600 u91 91) 95),(R Z2935 u185 185),(R Z4130 u109 109)⟩,⟨Z917,(R u98 Z1942 98),(R u63 Z3241 63),Z917⟩⟩,⟨⟨(R u65 Z232 65),Z1212,(R Z2300 u173 173),Z3955⟩,⟨Z513,Z1413,Z2700,(R Z4048 u91 91)⟩,⟨(R (R Z749 u31 31) u143 143),(R Z1658 u128 128),(R u126 Z2997 126),(R (R Z749 u31 31) u143 143)⟩,⟨(R u82 Z1007 82),(R Z2006 u111 111),Z3495,(R u82 Z1007 82)⟩⟩,⟨⟨Z316,Z1234,(R u112 Z2476 112),Z3977⟩,⟨Z556,(R (R Z1469 u31 31) u157 157),(R u126 Z2781 126),Z4073⟩,⟨Z791,Z1780,Z3071,Z791⟩,⟨Z1064,(R u112 Z2051 112),Z3866,Z1064⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1129,(R (R Z2115 u97 97) u109 109),Z3918⟩,⟨Z351,(R u82 Z1322 82),(R Z2615 u179 179),Z4011⟩,⟨Z622,(R u126 Z1539 126),Z2898,Z4112⟩,⟨(R u82 (R u65 Z859 65) 82),Z1854,(R (R u126 (R Z3224 u125 125) 126) u128 128),(R u82 (R u65 Z859 65) 82)⟩⟩,⟨⟨Z187,(R Z1178 u119 119),(R Z2196 u171 171),Z3937⟩,⟨(R u65 Z441 65),(R (R Z1364 u31 31) u155 155),Z2679,Z4032⟩,⟨Z718,(R (R Z1628 u31 31) u160 160),Z2948,Z4153⟩,⟨Z935,(R u98 Z1949 98),(R u63 Z3269 63),Z935⟩⟩,⟨⟨(R u65 Z239 65),Z1222,(R u112 Z2368 112),Z3959⟩,⟨Z522,Z1437,(R Z2726 u181 181),Z4054⟩,⟨(R u95 Z758 95),(R u34 (R u1 Z1669 1) 34),(R u126 Z3010 126),(R u95 Z758 95)⟩,⟨(R u82 Z1011 82),Z2011,Z3559,(R u82 Z1011 82)⟩⟩,⟨⟨Z320,Z1248,(R (R u112 (R Z2485 u111 111) 112) u128 128),Z3982⟩,⟨(R Z563 u91 91),(R u95 Z1474 95),(R u126 Z2788 126),Z4077⟩,⟨(R u112 Z812 112),Z1790,Z3112,(R u112 Z812 112)⟩,⟨Z1072,(R u112 Z2055 112),Z3898,Z1072⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z1151 u31 31) u151 151),(R u34 Z2125 34),Z3922⟩,⟨Z382,(R u82 Z1329 82),Z2623,(R Z4017 u91 91)⟩,⟨Z632,(R u126 Z1546 126),(R (R Z2907 u119 119) u128 128),Z4119⟩,⟨(R u18 (R Z900 u2 2) 18),Z1882,(R (R u126 Z3229 126) u128 128),(R u18 (R Z900 u2 2) 18)⟩⟩,⟨⟨(R u1 Z205 1),Z1187,(R (R (R Z2219 u108 108) u111 111) u123 123),Z3943⟩,⟨(R u65 Z450 65),Z1398,Z2683,(R Z4038 u91 91)⟩,⟨Z722,(R u95 Z1633 95),(R (R Z2961 u123 123) u125 125),Z4158⟩,⟨(R Z964 u91 91),(R Z1982 u167 167),Z3318,(R Z964 u91 91)⟩⟩,⟨⟨(R Z299 u66 66),Z1226,(R u126 Z2374 126),Z3965⟩,⟨Z529,(R Z1441 u91 91),Z2745,Z4061⟩,⟨Z778,(R u98 Z1739 98),(R u63 Z3024 63),Z778⟩,⟨Z1025,Z2040,Z3632,Z1025⟩⟩,⟨⟨Z332,Z1280,Z2499,Z3986⟩,⟨Z592,(R Z1498 u125 125),(R u63 Z2808 63),Z4087⟩,⟨(R u112 Z816 112),(R Z1794 u97 97),(R (R (R Z3122 u108 108) u123 123) u128 128),(R u112 Z816 112)⟩,⟨(R u18 Z1081 18),Z2064,Z3902,(R u18 Z1081 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z1109 82),Z2083,(R Z3908 u109 109)⟩,⟨Z342,(R Z1287 u91 91),(R (R Z2537 u97 97) u114 114),Z3995⟩,⟨(R Z615 u108 108),Z1512,(R u63 Z2820 63),Z4099⟩,⟨(R u112 Z822 112),(R u98 Z1828 98),(R u63 Z3138 63),(R u112 Z822 112)⟩⟩,⟨⟨(R u65 Z126 65),Z1158,(R u98 Z2161 98),Z3928⟩,⟨Z403,Z1344,(R Z2644 u123 123),Z4023⟩,⟨Z652,(R u127 (R u95 Z1594 95) 127),Z2930,(R Z4127 u109 109)⟩,⟨(R u82 Z907 82),(R u98 Z1932 98),(R u63 Z3237 63),(R u82 Z907 82)⟩⟩,⟨⟨(R u65 Z226 65),Z1197,Z2294,Z3949⟩,⟨(R Z509 u66 66),Z1404,(R Z2696 u114 114),(R Z4045 u91 91)⟩,⟨(R (R Z745 u31 31) u143 143),(R u95 Z1640 95),(R u126 Z2992 126),Z4165⟩,⟨(R u82 Z997 82),Z1991,Z3488,(R u82 Z997 82)⟩⟩,⟨⟨Z310,Z1231,(R u63 Z2399 63),(R Z3971 u109 109)⟩,⟨Z545,Z1454,(R (R Z2752 u119 119) u125 125),Z4068⟩,⟨Z785,Z1777,(R u63 Z3035 63),Z785⟩,⟨Z1053,(R u112 Z2045 112),Z3774,Z1053⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u82 Z1120 82),Z2100,Z3914⟩,⟨Z346,(R u18 Z1306 18),(R u34 (R u18 Z2557 18) 34),Z4006⟩,⟨Z619,(R u126 Z1533 126),(R u63 Z2826 63),Z4109⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1841 98),(R u126 Z3221 126),(R u18 (R u1 Z836 1) 18)⟩⟩,⟨⟨(R u65 Z130 65),(R u95 Z1166 95),(R Z2191 u171 171),Z3934⟩,⟨(R u1 Z423 1),Z1355,Z2652,Z4029⟩,⟨(R Z670 u109 109),Z1606,(R Z2938 u185 185),(R Z4131 u109 109)⟩,⟨Z922,(R u98 Z1943 98),(R u63 Z3242 63),Z922⟩⟩,⟨⟨(R u65 Z233 65),Z1215,(R Z2302 u173 173),Z3956⟩,⟨Z517,Z1432,(R Z2721 u181 181),Z4050⟩,⟨(R (R Z750 u31 31) u143 143),(R u34 (R u1 Z1663 1) 34),(R u126 Z2998 126),(R (R Z750 u31 31) u143 143)⟩,⟨(R u82 Z1008 82),(R (R Z2008 u111 111) u119 119),Z3496,(R u82 Z1008 82)⟩⟩,⟨⟨Z317,Z1235,(R (R u112 (R (R Z2482 u108 108) u111 111) 112) u128 128),Z3978⟩,⟨(R Z559 u91 91),(R (R Z1470 u31 31) u157 157),Z2782,Z4074⟩,⟨Z794,Z1781,(R Z3093 u188 188),Z794⟩,⟨Z1065,(R u112 Z2052 112),Z3895,Z1065⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1135,(R (R Z2116 u97 97) u109 109),Z3919⟩,⟨Z352,(R u82 Z1323 82),(R Z2616 u179 179),Z4012⟩,⟨Z628,(R u126 Z1541 126),Z2901,(R Z4114 u109 109)⟩,⟨(R u82 (R u65 Z862 65) 82),Z1866,(R (R u126 (R Z3225 u125 125) 126) u128 128),(R u82 (R u65 Z862 65) 82)⟩⟩,⟨⟨(R Z188 u66 66),Z1182,Z2211,Z3938⟩,⟨(R u65 Z446 65),(R (R Z1366 u31 31) u155 155),Z2680,(R Z4034 u91 91)⟩,⟨Z719,(R (R Z1629 u31 31) u160 160),Z2958,Z4154⟩,⟨Z950,(R u98 Z1950 98),(R u63 Z3271 63),Z950⟩⟩,⟨⟨Z244,Z1223,(R u126 (R u112 Z2369 112) 126),Z3962⟩,⟨Z524,Z1438,Z2732,(R Z4055 u109 109)⟩,⟨(R u95 Z767 95),(R u34 (R Z1729 u2 2) 34),(R Z3015 u114 114),(R u95 Z767 95)⟩,⟨(R u82 Z1012 82),Z2018,Z3560,(R u82 Z1012 82)⟩⟩,⟨⟨Z329,Z1260,(R (R u112 (R (R Z2486 u108 108) u111 111) 112) u128 128),(R Z3983 u91 91)⟩,⟨(R Z564 u91 91),(R u95 Z1475 95),(R u126 Z2793 126),Z4079⟩,⟨(R u112 Z813 112),Z1791,(R (R (R Z3118 u108 108) u123 123) u128 128),(R u112 Z813 112)⟩,⟨Z1074,Z2056,Z3899,Z1074⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z1153 u31 31) u151 151),(R u98 Z2148 98),(R Z3923 u91 91)⟩,⟨Z384,(R u82 Z1332 82),Z2624,Z4018⟩,⟨Z633,Z1547,(R (R Z2909 u119 119) u128 128),Z4120⟩,⟨(R u82 Z901 82),Z1894,(R u63 Z3232 63),(R u82 Z901 82)⟩⟩,⟨⟨(R u1 Z206 1),Z1189,(R (R (R Z2221 u108 108) u111 111) u123 123),(R Z3944 u91 91)⟩,⟨(R u65 Z452 65),Z1399,Z2690,(R Z4039 u91 91)⟩,⟨Z724,(R u95 Z1634 95),(R Z2963 u125 125),Z4159⟩,⟨(R Z967 u91 91),(R Z1983 u167 167),Z3324,(R Z967 u91 91)⟩⟩,⟨⟨Z300,Z1227,(R u126 Z2375 126),Z3966⟩,⟨Z531,(R Z1442 u91 91),(R (R Z2747 u119 119) u125 125),Z4062⟩,⟨Z779,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u63 Z3025 63),Z779⟩,⟨Z1032,Z2041,Z3706,Z1032⟩⟩,⟨⟨Z333,(R Z1282 u91 91),Z2511,Z3987⟩,⟨Z597,Z1500,(R u63 Z2811 63),Z4091⟩,⟨(R u112 Z818 112),(R Z1795 u97 97),(R (R Z3123 u108 108) u128 128),(R u112 Z818 112)⟩,⟨(R u18 Z1087 18),Z2065,Z3903,(R u18 Z1087 18)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
